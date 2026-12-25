import Std
import JuliaLean.Registry.Types

/-!
# Lock, condition, event, and semaphore interleavings

Pinned Julia: f755f49a9e41380d7da126b3c1db9fe7f83dd027.
Task IDs are indices into finite lists. Every scheduler choice advances one
source operation; disabled choices stutter. Lock acquisition, predicate checks,
queue registration, guard release, notification claim, scheduling, reacquisition,
and return are separate operations. The condition park interface guarantees a
single winner. Cancellation and the implementation of that interface are open
refinement obligations. Memory-order annotations are recorded in source excerpts;
these interleaving models do not prove a hardware memory-model refinement.
-/

namespace JuliaLean.Interleave.ExtBase.Sync

/-- A finite interleaving contains arbitrary choices, including disabled ones. -/
def run {S : Type} (step : Nat → S → S) : List Nat → S → S
  | [], s => s
  | t :: rest, s => run step rest (step t s)

inductive EventPC where
  | waitFast | waitLock | waitCheck | waitEnqueue | waitUnlock | waiting
  | waitReacquire | waitReturn
  | notifyLock | notifyCheck | notifyClaim | notifySchedule (waiter : Nat)
  | notifyUnlock | reset | done
  deriving DecidableEq, BEq, Repr

/-
`base/lock.jl:701-706`.
```julia
mutable struct Event
    const notify::Threads.Condition
    const autoreset::Bool
    @atomic set::Bool
    Event(autoreset::Bool=false) = new(Threads.Condition(), autoreset, false)
end
```
-/
structure EventState where
  autoreset : Bool
  signalled : Bool := false
  guard : Option Nat := none
  tasks : List EventPC
  queue : List Nat := []
  pending : Nat := 0
  released : Nat := 0
  signals : Nat := 0
  deriving DecidableEq, BEq, Repr

/-- Update only a program counter; absent task IDs remain absent. -/
def eventAt (s : EventState) (t : Nat) (pc : EventPC) : EventState :=
  { s with tasks := s.tasks.set t pc }

/-
`base/lock.jl:708-758`.
```julia
function wait(e::Event; cancel::CancelTokenArg=DEFAULT_CANCEL)
    cancel = precheck_cancel_arg(cancel)
    if e.autoreset
        (@atomicswap :acquire_release e.set = false) && return
    else
        (@atomic e.set) && return # full barrier also
    end
    lock(e.notify; cancel) # acquire barrier
    locked = true
    try
        if e.autoreset
            (@atomicswap :acquire_release e.set = false) && return
        else
            e.set && return
        end
        locked = false
        wait(e.notify, resolve_cancel_token(cancel))
        locked = true
    finally
        locked && unlock(e.notify) # release barrier
    end
    nothing
end

function notify(e::Event)
    lock(e.notify) # acquire barrier
    try
        if e.autoreset
            if notify(e.notify, all=false) == 0
                @atomic :release e.set = true
            end
        elseif !e.set
            @atomic :release e.set = true
            notify(e.notify)
        end
    finally
        unlock(e.notify)
    end
    nothing
end

"""
    reset(::Event)

Reset an [`Event`](@ref) back into an un-set state. Then any future calls to `wait` will
block until [`notify`](@ref) is called again.
"""
function reset(e::Event)
    @atomic e.set = false # full barrier
    nothing
end
```
-/
/-
`base/condition.jl:417-434`.
```julia
function notify(c::GenericCondition, @nospecialize(arg), all, error)
    assert_havelock(c)
    cnt = 0
    while !isempty(c.waitq)
        w = popfirst!(waitqueue(c))
        # An entry whose wake was already claimed by an interrupter does not
        # count as woken: drop it and continue to the next waiter (the
        # interrupted task resumes via whatever its claimer scheduled and
        # will find its entry already unlinked).
        t = @atomic :monotonic w.task
        t isa Task || continue
        claim_wait(t, w) || continue
        schedule(t, arg, error=error)
        cnt += 1
        all || break
    end
    return cnt
end
```
-/
def eventStep (t : Nat) (s : EventState) : EventState :=
  match s.tasks[t]? with
  | some .waitFast =>
      if s.signalled then
        eventAt { s with signalled := if s.autoreset then false else s.signalled,
                         released := s.released + 1 } t .done
      else eventAt s t .waitLock
  | some .waitLock =>
      if s.guard.isNone then eventAt { s with guard := some t } t .waitCheck else s
  | some .waitCheck =>
      if s.guard = some t then
        if s.signalled then
          eventAt { s with signalled := if s.autoreset then false else s.signalled,
                           released := s.released + 1 } t .notifyUnlock
        else eventAt s t .waitEnqueue
      else s
  | some .waitEnqueue =>
      if s.guard = some t then eventAt { s with queue := s.queue ++ [t] } t .waitUnlock
      else s
  | some .waitUnlock =>
      if s.guard = some t then eventAt { s with guard := none } t .waiting else s
  | some .waiting => s
  | some .waitReacquire =>
      if s.guard.isNone then eventAt { s with guard := some t } t .waitReturn else s
  | some .waitReturn =>
      if s.guard = some t then
        eventAt { s with guard := none, pending := s.pending - 1 } t .done
      else s
  | some .notifyLock =>
      if s.guard.isNone then eventAt { s with guard := some t } t .notifyCheck else s
  | some .notifyCheck =>
      if s.guard = some t then
        if s.autoreset then eventAt s t .notifyClaim
        else if s.signalled then eventAt { s with signals := s.signals + 1 } t .notifyUnlock
        else eventAt { s with signalled := true, signals := s.signals + 1 } t .notifyClaim
      else s
  | some .notifyClaim =>
      if s.guard = some t then
        match s.queue with
        | [] => eventAt { s with
            signalled := if s.autoreset then true else s.signalled
            signals := if s.autoreset then s.signals + 1 else s.signals }
            t .notifyUnlock
        | w :: rest =>
          eventAt { s with queue := rest, pending := s.pending + 1,
                           released := s.released + 1,
                           signals := if s.autoreset then s.signals + 1 else s.signals }
                    t (.notifySchedule w)
      else s
  | some (.notifySchedule w) =>
      if s.guard = some t then
        eventAt (eventAt s w .waitReacquire) t
          (if s.autoreset then .notifyUnlock else .notifyClaim)
      else s
  | some .notifyUnlock =>
      if s.guard = some t then eventAt { s with guard := none } t .done else s
  | some .reset => eventAt { s with signalled := false } t .done
  | some .done | none => s

inductive EventProgram where
  | wait | notify | reset
  deriving DecidableEq, BEq, Repr

def EventProgram.initialPC : EventProgram → EventPC
  | .wait => .waitFast
  | .notify => .notifyLock
  | .reset => .reset

/-- Initially each actor performs one wait, notify, or reset call. -/
def eventInit (auto : Bool) (programs : List EventProgram) : EventState :=
  { autoreset := auto, tasks := programs.map EventProgram.initialPC }

/-- Count actual returned wait calls, distinguishing them from notifications. -/
def eventReturns (programs : List EventProgram) (s : EventState) : Nat :=
  ((List.range programs.length).filter fun t =>
    programs[t]? == some .wait && s.tasks[t]? == some .done).length

def EventReturnBound : Prop :=
  ∀ programs sched,
    let s := run eventStep sched (eventInit true programs)
    eventReturns programs s ≤ s.signals

/-- A stored signal cannot coexist with a forgotten parked waiter after the
notifier has released the condition guard. This is a safety formulation, not
an assertion that an unfair scheduler eventually runs the waiter. -/
def EventNoLostWake : Prop :=
  ∀ auto programs sched,
    let s := run eventStep sched (eventInit auto programs)
    s.guard = none → s.signalled = true → s.queue = []

/-- A release is committed when the atomic read consumes a signal or the
condition notifier wins a waiter claim. Every such authorization consumes one
notify. Reacquisition/return do not create another authorization. -/
def EventBudget (s : EventState) : Prop :=
  s.autoreset = true →
    s.released + (if s.signalled then 1 else 0) ≤ s.signals

/-- At most one successful autoreset wait per notify, for every finite schedule. -/
def EventAtMostOne : Prop :=
  ∀ programs sched,
    let s := run eventStep sched (eventInit true programs)
    s.released ≤ s.signals

inductive SemaphorePC where
  | acquireLock | acquireCheck | acquireUnlock
  | enqueue | releaseGuard | waiting | reacquire
  | held | releaseLock | releaseDecrement | releaseNotify
  | releaseSchedule (waiter : Nat) | releaseUnlock | done | error
  deriving DecidableEq, BEq, Repr

/-
`base/lock.jl:565-570`.
```julia
mutable struct Semaphore
    sem_size::Int
    curr_cnt::Int
    cond_wait::Threads.Condition
    Semaphore(sem_size) = sem_size > 0 ? new(sem_size, 0, Threads.Condition()) : throw(ArgumentError("Semaphore size must be > 0"))
end
```
-/
structure SemaphoreState where
  capacity : Nat
  count : Nat := 0
  guard : Option Nat := none
  tasks : List SemaphorePC
  queue : List Nat := []
  acquires : Nat := 0
  releases : Nat := 0
  deriving DecidableEq, BEq, Repr

/-- Program-counter update, leaving the semaphore fields unchanged. -/
def semaphoreAt (s : SemaphoreState) (t : Nat) (pc : SemaphorePC) : SemaphoreState :=
  { s with tasks := s.tasks.set t pc }

/-
`base/lock.jl:578-597`.
```julia
function acquire(s::Semaphore; cancel::CancelTokenArg=DEFAULT_CANCEL)
    cancel = precheck_cancel_arg(cancel)
    lock(s.cond_wait; cancel)
    locked = true
    try
        if s.curr_cnt >= s.sem_size
            tok = resolve_cancel_token(cancel)
            while s.curr_cnt >= s.sem_size
                # a cancelled wait throws before the permit is taken
                locked = false
                wait(s.cond_wait, tok)
                locked = true
            end
        end
        s.curr_cnt = s.curr_cnt + 1
    finally
        locked && unlock(s.cond_wait)
    end
    return
end
```
-/
/-
`base/lock.jl:669-679`.
```julia
function release(s::Semaphore)
    lock(s.cond_wait)
    try
        s.curr_cnt > 0 || error("release count must match acquire count")
        s.curr_cnt -= 1
        notify(s.cond_wait; all=false)
    finally
        unlock(s.cond_wait)
    end
    return
end
```
-/
/-- The check-to-increment segment contains no guard release and no user code.
Every access that can change count holds this same guard, so it is represented
as one protected segment. Queue registration and guard release stay distinct. -/
def semaphoreStep (t : Nat) (s : SemaphoreState) : SemaphoreState :=
  match s.tasks[t]? with
  | some .acquireLock =>
      if s.guard.isNone then semaphoreAt { s with guard := some t } t .acquireCheck else s
  | some .acquireCheck =>
      if s.guard = some t then
        if s.count < s.capacity then
          semaphoreAt { s with count := s.count + 1, acquires := s.acquires + 1 } t .acquireUnlock
        else semaphoreAt s t .enqueue
      else s
  | some .acquireUnlock =>
      if s.guard = some t then semaphoreAt { s with guard := none } t .held else s
  | some .enqueue =>
      if s.guard = some t then semaphoreAt { s with queue := s.queue ++ [t] } t .releaseGuard
      else s
  | some .releaseGuard =>
      if s.guard = some t then semaphoreAt { s with guard := none } t .waiting else s
  | some .waiting => s
  | some .reacquire =>
      if s.guard.isNone then semaphoreAt { s with guard := some t } t .acquireCheck else s
  | some .held => semaphoreAt s t .releaseLock
  | some .releaseLock =>
      if s.guard.isNone then semaphoreAt { s with guard := some t } t .releaseDecrement else s
  | some .releaseDecrement =>
      if s.guard = some t then
        if s.count = 0 then semaphoreAt s t .error
        else semaphoreAt { s with count := s.count - 1, releases := s.releases + 1 } t .releaseNotify
      else s
  | some .releaseNotify =>
      if s.guard = some t then
        match s.queue with
        | [] => semaphoreAt s t .releaseUnlock
        | w :: rest => semaphoreAt { s with queue := rest } t (.releaseSchedule w)
      else s
  | some (.releaseSchedule w) =>
      if s.guard = some t then semaphoreAt (semaphoreAt s w .reacquire) t .releaseUnlock else s
  | some .releaseUnlock | some .error =>
      if s.guard = some t then semaphoreAt { s with guard := none } t .done else s
  | some .done | none => s

/-- Source constructor succeeds precisely for a positive, representable Int size.
The mathematical carrier is justified by the bound theorem below; no increment
is possible at capacity, so a representable capacity rules out Int overflow. -/
def semaphoreInit (capacity tasks : Nat) : SemaphoreState :=
  { capacity := capacity, tasks := List.replicate tasks .acquireLock }

/-- Capacity and exact permit accounting, independently of scheduling fairness. -/
def SemaphoreInvariant (s : SemaphoreState) : Prop :=
  s.count ≤ s.capacity ∧ s.count + s.releases = s.acquires

/-- At most capacity released, unreleased acquisitions under every schedule. -/
def SemaphoreBound : Prop :=
  ∀ capacity tasks sched,
    let s := run semaphoreStep sched (semaphoreInit capacity tasks)
    s.count ≤ capacity ∧ s.count + s.releases = s.acquires

inductive LockPC where
  | entry | fastRead | fastCAS (expected : UInt8) | initialize | publish
  | holding | releaseCheck | decrement | clearOwner | unlockCAS
  | unlockGuard | notifyClaim | notifySchedule (waiter : Nat) | unlockFlag
  | unlockGuardRelease | releaseAgain
  | slowRead | slowCAS (expected : UInt8) | spin | parkCAS (expected : UInt8)
  | parkGuard | parkCheck | parkEnqueue | parkRelease | waiting | done | error
  deriving DecidableEq, BEq, Repr

structure LockThread where
  pc : LockPC := .entry
  targetDepth : Nat := 1
  depth : Nat := 0
  iteration : Nat := 1
  deriving DecidableEq, BEq, Repr

/-
`base/lock.jl:48-85`.
```julia
mutable struct ReentrantLock <: AbstractLock
    # offset = 16
    @atomic locked_by::Union{Task, Nothing}
    # offset32 = 20, offset64 = 24
    reentrancy_cnt::UInt32
    # offset32 = 24, offset64 = 28
    #
    # This atomic integer holds the current state of the lock instance. Only the two lowest bits
    # are used. See `LOCKED_BIT` and `PARKED_BIT` for the bitmask for these bits.
    #
    # # State table:
    #
    # PARKED_BIT | LOCKED_BIT | Description
    #     0      |     0      | The lock is not locked, nor is anyone waiting for it.
    # -----------+------------+------------------------------------------------------------------
    #     0      |     1      | The lock is locked by exactly one task. No other task is
    #            |            | waiting for it.
    # -----------+------------+------------------------------------------------------------------
    #     1      |     0      | The lock is not locked. One or more tasks are parked.
    # -----------+------------+------------------------------------------------------------------
    #     1      |     1      | The lock is locked by exactly one task. One or more tasks are
    #            |            | parked waiting for the lock to become available.
    #            |            | In this state, PARKED_BIT is only ever cleared when the cond_wait lock
    #            |            | is held (i.e. on unlock). This ensures that
    #            |            | we never end up in a situation where there are parked tasks but
    #            |            | PARKED_BIT is not set (which would result in those tasks
    #            |            | potentially never getting woken up).
    @atomic havelock::UInt8
    # offset32 = 28, offset64 = 32
    cond_wait::ThreadSynchronizer # 1 word (mutable, held by reference)
    # offset32 = 32, offset64 = 40
    # sizeof32 = 16, sizeof64 = 24
    # now add padding to make this a full cache line to minimize false sharing between objects
    _::NTuple{Int === Int32 ? 3 : 4, Int}
    # offset32 = 44, offset64 = 72 == sizeof+offset
    # sizeof32 = 28, sizeof64 = 56

    ReentrantLock() = new(nothing, 0x0000_0000, 0x00, ThreadSynchronizer())
```
-/
structure LockState where
  owner : Option Nat := none
  count : UInt32 := 0
  word : UInt8 := 0
  guard : Option Nat := none
  queue : List Nat := []
  tasks : List LockThread
  deriving DecidableEq, BEq, Repr

/-- Update the actor local state, preserving the shared lock fields. -/
def lockAt (s : LockState) (t : Nat) (th : LockThread) : LockState :=
  { s with tasks := s.tasks.set t th }

/-
`base/lock.jl:165-184`.
```julia
@inline function trylock(rl::ReentrantLock)
    ct = current_task()
    if rl.locked_by === ct
        rl.reentrancy_cnt += 0x0000_0001
        return true
    end
    return _trylock(rl, ct)
end
@noinline function _trylock(rl::ReentrantLock, ct::Task)
    GC.disable_finalizers()
    state = (@atomic :monotonic rl.havelock) & PARKED_BIT
    if (@atomicreplace :acquire rl.havelock state => (state | LOCKED_BIT)).success
        rl.reentrancy_cnt = 0x0000_0001
        @atomic :release rl.locked_by = ct
        return true
    end
    GC.enable_finalizers()
    return false
end

```
-/
/-
`base/lock.jl:194-257`.
```julia
@inline function lock(rl::ReentrantLock; cancel::CancelTokenArg=DEFAULT_CANCEL)
    cancel = precheck_cancel_arg(cancel)
    trylock(rl) || (@noinline function slowlock(rl::ReentrantLock, cancel::CancelTokenArg)
        Threads.lock_profiling() && Threads.inc_lock_conflict_count()
        # resolve the scoped default once; a cancelled acquisition throws the
        # CancellationRequest without the lock held
        tok = resolve_cancel_token(cancel)
        c = rl.cond_wait
        ct = current_task()
        iteration = 1
        while true
            state = @atomic :monotonic rl.havelock
            # Grab the lock if it isn't locked, even if there is a queue on it
            if state & LOCKED_BIT == 0
                GC.disable_finalizers()
                result = (@atomicreplace :acquire :monotonic rl.havelock state => (state | LOCKED_BIT))
                if result.success
                    rl.reentrancy_cnt = 0x0000_0001
                    @atomic :release rl.locked_by = ct
                    # Mirror the park path's refusal (see wait_no_relock): a
                    # token that got cancelled while we were spinning must
                    # not hand out the lock - release it and deliver.
                    if tok !== nothing && iscancelled(tok.source)
                        unlock(rl)
                        checkcancel(tok.source)
                    end
                    return
                end
                GC.enable_finalizers()
                continue
            end

            if state & PARKED_BIT == 0
                # If there is no queue, try spinning a few times
                if iteration <= MAX_SPIN_ITERS
                    Base.yield()
                    iteration += 1
                    continue
                end

                # If still not locked, try setting the parked bit
                @atomicreplace :monotonic :monotonic rl.havelock state => (state | PARKED_BIT)
            end

            # lock the `cond_wait`
            lock(c.lock)

            # Last check before we wait to make sure `unlock` did not win the race
            # to the `cond_wait` lock and cleared the parked bit
            state = @atomic :acquire rl.havelock
            if state != LOCKED_BIT | PARKED_BIT
                unlock(c.lock)
                continue
            end

            # It was locked, so now wait for the unlock to notify us
            wait_no_relock(c, tok)

            # Loop back and try locking again
            iteration = 1
        end
    end)(rl, cancel)
    return
end
```
-/
/-
`base/lock.jl:315-348`.
```julia
@inline function unlock(rl::ReentrantLock)
    rl.locked_by === current_task() ||
        error(rl.reentrancy_cnt == 0x0000_0000 ? "unlock count must match lock count" : "unlock from wrong thread")
    (@noinline function _unlock(rl::ReentrantLock)
        n = rl.reentrancy_cnt - 0x0000_0001
        rl.reentrancy_cnt = n
        if n == 0x0000_00000
            @atomic :monotonic rl.locked_by = nothing
            result = (@atomicreplace :release :monotonic rl.havelock LOCKED_BIT => 0x00)
            if result.success
                return true
            else
                (@noinline function notifywaiters(rl)
                    cond_wait = rl.cond_wait
                    lock(cond_wait)

                    notify(cond_wait, all=false)
                    if !isempty(cond_wait.waitq)
                        @atomic :release rl.havelock = PARKED_BIT
                    else
                        # We may have won the race to the `cond_wait` lock as a task was about to park
                        # but we unlock anyway as any parking task will retry
                        @atomic :release rl.havelock = 0x00
                    end

                    unlock(cond_wait)
                end)(rl)
                return true
            end
        end
        return false
    end)(rl) && GC.enable_finalizers()
    nothing
end
```
-/
def lockStep (t : Nat) (s : LockState) : LockState :=
  match s.tasks[t]? with
  | none => s
  | some th =>
    match th.pc with
    | .entry =>
      if s.owner = some t then
        lockAt { s with count := s.count + 1 } t
          { th with pc := .holding, depth := th.depth + 1 }
      else lockAt s t { th with pc := .fastRead }
    | .fastRead => lockAt s t { th with pc := .fastCAS (s.word &&& 2) }
    | .fastCAS expected =>
      if s.word = expected then
        lockAt { s with word := expected ||| 1 } t { th with pc := .initialize }
      else lockAt s t { th with pc := .slowRead }
    | .initialize => lockAt { s with count := 1 } t { th with pc := .publish }
    | .publish => lockAt { s with owner := some t } t
        { th with pc := .holding, depth := th.depth + 1 }
    | .holding =>
      lockAt s t { th with pc := if th.depth < th.targetDepth then .entry else .releaseCheck }
    | .releaseCheck =>
      lockAt s t { th with pc := if s.owner = some t then .decrement else .error }
    | .decrement =>
      let n := s.count - 1
      lockAt { s with count := n } t
        { th with pc := if n = 0 then .clearOwner else .releaseAgain, depth := th.depth - 1 }
    | .clearOwner => lockAt { s with owner := none } t { th with pc := .unlockCAS }
    | .unlockCAS =>
      if s.word = 1 then lockAt { s with word := 0 } t { th with pc := .releaseAgain }
      else lockAt s t { th with pc := .unlockGuard }
    | .unlockGuard =>
      if s.guard.isNone then lockAt { s with guard := some t } t { th with pc := .notifyClaim }
      else s
    | .notifyClaim =>
      if s.guard = some t then
        match s.queue with
        | [] => lockAt s t { th with pc := .unlockFlag }
        | w :: rest => lockAt { s with queue := rest } t { th with pc := .notifySchedule w }
      else s
    | .notifySchedule w =>
      if s.guard = some t then
        match s.tasks[w]? with
        | none => s
        | some wt => lockAt (lockAt s w { wt with pc := .slowRead, iteration := 1 }) t
            { th with pc := .unlockFlag }
      else s
    | .unlockFlag =>
      if s.guard = some t then
        lockAt { s with word := if s.queue.isEmpty then 0 else 2 } t
          { th with pc := .unlockGuardRelease }
      else s
    | .unlockGuardRelease =>
      if s.guard = some t then lockAt { s with guard := none } t { th with pc := .releaseAgain }
      else s
    | .releaseAgain =>
      lockAt s t { th with pc := if th.depth = 0 then .done else .releaseCheck }
    | .slowRead =>
      if s.word &&& 1 = 0 then lockAt s t { th with pc := .slowCAS s.word }
      else if s.word &&& 2 = 0 then
        if th.iteration ≤ 40 then lockAt s t { th with pc := .spin }
        else lockAt s t { th with pc := .parkCAS s.word }
      else lockAt s t { th with pc := .parkGuard }
    | .slowCAS expected =>
      if s.word = expected then
        lockAt { s with word := expected ||| 1 } t { th with pc := .initialize }
      else lockAt s t { th with pc := .slowRead }
    | .spin => lockAt s t { th with pc := .slowRead, iteration := th.iteration + 1 }
    | .parkCAS expected =>
      let next := if s.word = expected then { s with word := expected ||| 2 } else s
      lockAt next t { th with pc := .parkGuard }
    | .parkGuard =>
      if s.guard.isNone then lockAt { s with guard := some t } t { th with pc := .parkCheck }
      else s
    | .parkCheck =>
      if s.guard = some t then
        if s.word = 3 then lockAt s t { th with pc := .parkEnqueue }
        else lockAt { s with guard := none } t { th with pc := .slowRead }
      else s
    | .parkEnqueue =>
      if s.guard = some t then
        lockAt { s with queue := s.queue ++ [t] } t { th with pc := .parkRelease }
      else s
    | .parkRelease =>
      if s.guard = some t then lockAt { s with guard := none } t { th with pc := .waiting }
      else s
    | .waiting | .done | .error => s

/-- Each actor acquires the same lock to the requested nesting depth, then
performs exactly that many matching unlocks. Zero requests behave as depth one.
All UInt32 arithmetic above has the source word wrapping behavior. -/
def lockInit (depths : List Nat) : LockState :=
  { tasks := depths.map (fun n => { targetDepth := max 1 n }) }

/-- No two distinct actors have outstanding logical lock acquisitions. -/
def LockMutualExclusion : Prop :=
  ∀ (depths sched : List Nat) (i j : Nat) (a b : LockThread),
    (run lockStep sched (lockInit depths)).tasks[i]? = some a →
    (run lockStep sched (lockInit depths)).tasks[j]? = some b →
    0 < a.depth → 0 < b.depth → i = j

/-- The bounded-recursion version leaves UInt32 wraparound outside its domain. -/
def LockMutualExclusionBelowWordBound : Prop :=
  ∀ depths, (∀ n ∈ depths, n < 2^32) →
    ∀ (sched : List Nat) (i j : Nat) (a b : LockThread),
    (run lockStep sched (lockInit depths)).tasks[i]? = some a →
    (run lockStep sched (lockInit depths)).tasks[j]? = some b →
    0 < a.depth → 0 < b.depth → i = j

/-- Queued waiters retain PARKED_BIT until a notifier owns their handoff. -/
def LockParkedBit : Prop :=
  ∀ depths sched,
    let s := run lockStep sched (lockInit depths)
    s.queue ≠ [] → s.word &&& 2 = 2

theorem eventStep_budget (s : EventState) (t : Nat) (h : EventBudget s) :
    EventBudget (eventStep t s) := by
  cases hpc : s.tasks[t]? with
  | none => simpa [eventStep, hpc] using h
  | some pc =>
    cases pc <;> by_cases hg : s.guard = some t <;>
      by_cases hf : s.guard = none <;>
      cases ha : s.autoreset <;> cases hs : s.signalled <;>
      simp_all [eventStep, eventAt, EventBudget]
    all_goals cases hq : s.queue <;> (try simp_all [eventAt]) <;> omega

theorem eventStep_autoreset (s : EventState) (t : Nat) :
    (eventStep t s).autoreset = s.autoreset := by
  cases hpc : s.tasks[t]? with
  | none => simp [eventStep, hpc]
  | some pc =>
    cases pc <;> by_cases hg : s.guard = some t <;>
      by_cases hf : s.guard = none <;>
      cases ha : s.autoreset <;> cases hs : s.signalled <;>
      simp_all [eventStep, eventAt]
    all_goals cases hq : s.queue <;> simp_all [eventAt]

theorem eventRun_budget (s : EventState) (sched : List Nat) (h : EventBudget s) :
    EventBudget (run eventStep sched s) := by
  induction sched generalizing s with
  | nil => exact h
  | cons t rest ih => exact ih _ (eventStep_budget s t h)

theorem eventRun_autoreset (s : EventState) (sched : List Nat) :
    (run eventStep sched s).autoreset = s.autoreset := by
  induction sched generalizing s with
  | nil => rfl
  | cons t rest ih => simp only [run, ih, eventStep_autoreset]

theorem event_at_most_one : EventAtMostOne := by
  intro programs sched
  have h := eventRun_budget (eventInit true programs) sched (by simp [EventBudget, eventInit])
  have hh := h (eventRun_autoreset (eventInit true programs) sched)
  omega

theorem semaphoreStep_invariant (s : SemaphoreState) (t : Nat)
    (h : SemaphoreInvariant s) : SemaphoreInvariant (semaphoreStep t s) := by
  cases hpc : s.tasks[t]? with
  | none => simpa [semaphoreStep, hpc] using h
  | some pc =>
    cases pc <;> by_cases hg : s.guard = some t <;>
      by_cases hf : s.guard = none <;> by_cases hlt : s.count < s.capacity <;>
      by_cases hz : s.count = 0 <;>
      simp [semaphoreStep, hpc, hg, hf, hlt, semaphoreAt, SemaphoreInvariant]
    all_goals try simp [hz, semaphoreAt, SemaphoreInvariant]
    all_goals simp only [SemaphoreInvariant] at h
    all_goals first | omega | skip
    all_goals cases hq : s.queue <;> (try simp [semaphoreAt]) <;> omega

theorem semaphoreStep_capacity (s : SemaphoreState) (t : Nat) :
    (semaphoreStep t s).capacity = s.capacity := by
  cases hpc : s.tasks[t]? with
  | none => simp [semaphoreStep, hpc]
  | some pc =>
    cases pc <;> by_cases hg : s.guard = some t <;>
      by_cases hf : s.guard = none <;> by_cases hlt : s.count < s.capacity <;>
      by_cases hz : s.count = 0 <;>
      simp [semaphoreStep, hpc, hg, hf, hlt, semaphoreAt]
    all_goals try simp [hz, semaphoreAt]
    all_goals cases hq : s.queue <;> (try simp [semaphoreAt]) <;> rfl

theorem semaphoreRun_invariant (s : SemaphoreState) (sched : List Nat)
    (h : SemaphoreInvariant s) : SemaphoreInvariant (run semaphoreStep sched s) := by
  induction sched generalizing s with
  | nil => exact h
  | cons t rest ih => exact ih _ (semaphoreStep_invariant s t h)

theorem semaphoreRun_capacity (s : SemaphoreState) (sched : List Nat) :
    (run semaphoreStep sched s).capacity = s.capacity := by
  induction sched generalizing s with
  | nil => rfl
  | cons t rest ih => simp only [run, ih, semaphoreStep_capacity]

theorem semaphore_bound : SemaphoreBound := by
  intro capacity tasks sched
  have h := semaphoreRun_invariant (semaphoreInit capacity tasks) sched (by
    simp [SemaphoreInvariant, semaphoreInit])
  have hc := semaphoreRun_capacity (semaphoreInit capacity tasks) sched
  constructor
  · exact Nat.le_trans h.1 (Nat.le_of_eq hc)
  · exact h.2

/-- Acquire CAS cannot match a lock-free expectation while another winner's
LOCKED_BIT remains set, including the interval before owner publication. -/
def LockCASExclusion : Prop :=
  ∀ (current expected : UInt8), current &&& 1 = 1 → expected &&& 1 = 0 →
    current ≠ expected

theorem lock_cas_exclusion : LockCASExclusion := by
  intro current expected hc he same
  subst expected
  have impossible : (1 : UInt8) = 0 := hc.symm.trans he
  contradiction

/-- Every modeled source Int update remains in the signed 64-bit range when
its constructor capacity is representable. Counter histories are ghost Nats. -/
def SemaphoreIntRange : Prop :=
  ∀ capacity tasks sched, 0 < capacity → capacity ≤ 2^63 - 1 →
    (run semaphoreStep sched (semaphoreInit capacity tasks)).count ≤ 2^63 - 1

theorem semaphore_int_range : SemaphoreIntRange := by
  intro capacity tasks sched _ hc
  exact Nat.le_trans (semaphore_bound capacity tasks sched).1 hc


private theorem sync_list_set_same {α : Type} (xs : List α) (i : Nat)
    (a b : α) (h : (xs.set i a)[i]? = some b) : b = a := by
  induction xs generalizing i with
  | nil => simp [List.set] at h
  | cons x xs ih =>
    cases i with
    | zero => simpa [List.set] using h.symm
    | succ i => exact ih i (by simpa [List.set] using h)

private theorem sync_list_set_other {α : Type} (xs : List α) (i j : Nat)
    (a : α) (h : j ≠ i) : (xs.set i a)[j]? = xs[j]? := by
  induction xs generalizing i j with
  | nil => simp [List.set]
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (h rfl)
      | succ j => simp [List.set]
    | succ i =>
      cases j with
      | zero => simp [List.set]
      | succ j =>
        simpa [List.set] using ih i j (fun he => h (congrArg Nat.succ he))

private def SyncWord (w : UInt8) : Prop :=
  w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3

private def SyncPark (w : UInt8) (g : Option Nat) (ts : List LockThread) : Prop :=
  ∀ i a, ts[i]? = some a → a.pc = .parkEnqueue → g = some i → w = 3

private def SyncParkShape (w : UInt8) (g : Option Nat)
    (q : List Nat) (ts : List LockThread) : Prop :=
  SyncWord w ∧ (q ≠ [] → w = 2 ∨ w = 3) ∧ SyncPark w g ts

private def SyncParkInvariant (s : LockState) : Prop :=
  SyncParkShape s.word s.guard s.queue s.tasks

private theorem sync_park_update (w : UInt8) (g : Option Nat)
    (ts : List LockThread) (t : Nat) (a : LockThread)
    (hold : ∀ i b, i ≠ t → ts[i]? = some b → b.pc = .parkEnqueue →
      g = some i → w = 3)
    (hnew : a.pc = .parkEnqueue → g = some t → w = 3) :
    SyncPark w g (ts.set t a) := by
  intro i b hi hp hg
  by_cases hit : i = t
  · subst i
    have hb : b = a := sync_list_set_same ts t a b hi
    subst b
    exact hnew hp hg
  · exact hold i b hit
      ((sync_list_set_other ts t i a hit).symm.trans hi) hp hg

private theorem sync_park_shape_at (w : UInt8) (g : Option Nat)
    (q : List Nat) (ts : List LockThread) (t : Nat) (a : LockThread)
    (h : SyncParkShape w g q ts)
    (hnew : a.pc = .parkEnqueue → g = some t → w = 3) :
    SyncParkShape w g q (ts.set t a) := by
  refine ⟨h.1, h.2.1, ?_⟩
  exact sync_park_update w g ts t a
    (fun i b _ hi hp hg => h.2.2 i b hi hp hg) hnew

private theorem sync_park_shape_guard_at (w : UInt8)
    (q : List Nat) (ts : List LockThread) (t : Nat) (a : LockThread)
    (hw : SyncWord w) (hq : q ≠ [] → w = 2 ∨ w = 3)
    (hnew : a.pc = .parkEnqueue → w = 3) :
    SyncParkShape w (some t) q (ts.set t a) := by
  refine ⟨hw, hq, ?_⟩
  apply sync_park_update
  · intro i b hne hi hp hg
    have he : t = i := Option.some.inj hg
    exact False.elim (hne he.symm)
  · intro hp _
    exact hnew hp

private theorem sync_park_shape_none_at (w : UInt8)
    (q : List Nat) (ts : List LockThread) (t : Nat) (a : LockThread)
    (hw : SyncWord w) (hq : q ≠ [] → w = 2 ∨ w = 3) :
    SyncParkShape w none q (ts.set t a) := by
  refine ⟨hw, hq, ?_⟩
  intro i b hi hp hg
  cases hg

private theorem sync_park_shape_word (w v : UInt8) (g : Option Nat)
    (q : List Nat) (ts : List LockThread)
    (h : SyncParkShape w g q ts) (hv : SyncWord v)
    (hq : w = 2 ∨ w = 3 → v = 2 ∨ v = 3)
    (hr : w = 3 → v = 3) : SyncParkShape v g q ts := by
  refine ⟨hv, fun hne => hq (h.2.1 hne), ?_⟩
  intro i a hi hp hg
  exact hr (h.2.2 i a hi hp hg)

private theorem sync_park_shape_queue (w : UInt8) (g : Option Nat)
    (q q' : List Nat) (ts : List LockThread)
    (h : SyncParkShape w g q ts) (hq : q' ≠ [] → w = 2 ∨ w = 3) :
    SyncParkShape w g q' ts := by
  exact ⟨h.1, hq, h.2.2⟩

private theorem sync_park_shape_or_one (w : UInt8) (g : Option Nat)
    (q : List Nat) (ts : List LockThread) (h : SyncParkShape w g q ts) :
    SyncParkShape (w ||| 1) g q ts := by
  apply sync_park_shape_word w (w ||| 1) g q ts h
  · rcases h.1 with hw | hw | hw | hw <;> simp only [hw, SyncWord] <;> decide
  · intro hp
    rcases hp with hw | hw <;> simp only [hw] <;> decide
  · intro hw
    simp only [hw] <;> decide

private theorem sync_park_shape_or_two (w : UInt8) (g : Option Nat)
    (q : List Nat) (ts : List LockThread) (h : SyncParkShape w g q ts) :
    SyncParkShape (w ||| 2) g q ts := by
  apply sync_park_shape_word w (w ||| 2) g q ts h
  · rcases h.1 with hw | hw | hw | hw <;> simp only [hw, SyncWord] <;> decide
  · intro hp
    rcases hp with hw | hw <;> simp only [hw] <;> decide
  · intro hw
    simp only [hw] <;> decide

private theorem sync_park_shape_unlock_one (w : UInt8) (g : Option Nat)
    (q : List Nat) (ts : List LockThread) (h : SyncParkShape w g q ts)
    (hw : w = 1) : SyncParkShape 0 g q ts := by
  apply sync_park_shape_word w 0 g q ts h
  · exact Or.inl rfl
  · intro hp
    have he : (1 : UInt8) = 2 ∨ (1 : UInt8) = 3 := by simpa only [hw] using hp
    exact False.elim ((by decide : ¬ ((1 : UInt8) = 2 ∨ (1 : UInt8) = 3)) he)
  · intro hp
    have he : (1 : UInt8) = 3 := hw.symm.trans hp
    exact False.elim ((by decide : (1 : UInt8) ≠ 3) he)

private theorem sync_park_step (s : LockState) (t : Nat)
    (h : SyncParkInvariant s) : SyncParkInvariant (lockStep t s) := by
  have hs : SyncParkShape s.word s.guard s.queue s.tasks := h
  cases ht : s.tasks[t]? with
  | none => simpa [lockStep, ht] using h
  | some a =>
    cases hp : a.pc with
    | entry =>
      by_cases ho : s.owner = some t
      · simpa [lockStep, ht, hp, ho, lockAt, SyncParkInvariant] using
          sync_park_shape_at s.word s.guard s.queue s.tasks t
            { a with pc := .holding, depth := a.depth + 1 } hs
            (by intro he; cases he)
      · simpa [lockStep, ht, hp, ho, lockAt, SyncParkInvariant] using
          sync_park_shape_at s.word s.guard s.queue s.tasks t
            { a with pc := .fastRead } hs (by intro he; cases he)
    | fastRead =>
      simpa [lockStep, ht, hp, lockAt, SyncParkInvariant] using
        sync_park_shape_at s.word s.guard s.queue s.tasks t
          { a with pc := .fastCAS (s.word &&& 2) } hs (by intro he; cases he)
    | fastCAS expected =>
      by_cases he : s.word = expected
      · subst expected
        simpa [lockStep, ht, hp, lockAt, SyncParkInvariant] using
          sync_park_shape_at (s.word ||| 1) s.guard s.queue s.tasks t
            { a with pc := .«initialize» }
            (sync_park_shape_or_one s.word s.guard s.queue s.tasks hs)
            (by intro hc; cases hc)
      · simpa [lockStep, ht, hp, he, lockAt, SyncParkInvariant] using
          sync_park_shape_at s.word s.guard s.queue s.tasks t
            { a with pc := .slowRead } hs (by intro hc; cases hc)
    | «initialize» =>
      simpa [lockStep, ht, hp, lockAt, SyncParkInvariant] using
        sync_park_shape_at s.word s.guard s.queue s.tasks t
          { a with pc := .publish } hs (by intro he; cases he)
    | publish =>
      simpa [lockStep, ht, hp, lockAt, SyncParkInvariant] using
        sync_park_shape_at s.word s.guard s.queue s.tasks t
          { a with pc := .holding, depth := a.depth + 1 } hs (by intro he; cases he)
    | holding =>
      simpa [lockStep, ht, hp, lockAt, SyncParkInvariant] using
        sync_park_shape_at s.word s.guard s.queue s.tasks t
          { a with pc := if a.depth < a.targetDepth then .entry else .releaseCheck }
          hs (by intro he; split at he <;> cases he)
    | releaseCheck =>
      simpa [lockStep, ht, hp, lockAt, SyncParkInvariant] using
        sync_park_shape_at s.word s.guard s.queue s.tasks t
          { a with pc := if s.owner = some t then .decrement else .error }
          hs (by intro he; split at he <;> cases he)
    | decrement =>
      simpa [lockStep, ht, hp, lockAt, SyncParkInvariant] using
        sync_park_shape_at s.word s.guard s.queue s.tasks t
          { a with pc := if s.count - 1 = 0 then .clearOwner else .releaseAgain,
                   depth := a.depth - 1 }
          hs (by intro he; split at he <;> cases he)
    | clearOwner =>
      simpa [lockStep, ht, hp, lockAt, SyncParkInvariant] using
        sync_park_shape_at s.word s.guard s.queue s.tasks t
          { a with pc := .unlockCAS } hs (by intro he; cases he)
    | unlockCAS =>
      by_cases hw : s.word = 1
      · simpa [lockStep, ht, hp, hw, lockAt, SyncParkInvariant] using
          sync_park_shape_at 0 s.guard s.queue s.tasks t
            { a with pc := .releaseAgain }
            (sync_park_shape_unlock_one s.word s.guard s.queue s.tasks hs hw)
            (by intro he; cases he)
      · simpa [lockStep, ht, hp, hw, lockAt, SyncParkInvariant] using
          sync_park_shape_at s.word s.guard s.queue s.tasks t
            { a with pc := .unlockGuard } hs (by intro he; cases he)
    | unlockGuard =>
      by_cases hg : s.guard = none
      · simpa [lockStep, ht, hp, hg, lockAt, SyncParkInvariant] using
          sync_park_shape_guard_at s.word s.queue s.tasks t
            { a with pc := .notifyClaim } hs.1 hs.2.1 (by intro he; cases he)
      · simpa [lockStep, ht, hp, hg] using h
    | notifyClaim =>
      by_cases hg : s.guard = some t
      · cases hq : s.queue with
        | nil =>
          simpa [lockStep, ht, hp, hg, hq, lockAt, SyncParkInvariant] using
            sync_park_shape_at s.word s.guard s.queue s.tasks t
              { a with pc := .unlockFlag } hs (by intro he; cases he)
        | cons w rest =>
          have hr : SyncParkShape s.word s.guard rest s.tasks :=
            sync_park_shape_queue s.word s.guard s.queue rest s.tasks hs
              (fun _ => hs.2.1 (by simp [hq]))
          simpa [lockStep, ht, hp, hg, hq, lockAt, SyncParkInvariant] using
            sync_park_shape_at s.word s.guard rest s.tasks t
              { a with pc := .notifySchedule w } hr (by intro he; cases he)
      · simpa [lockStep, ht, hp, hg] using h
    | notifySchedule w =>
      by_cases hg : s.guard = some t
      · cases hw : s.tasks[w]? with
        | none => simpa [lockStep, ht, hp, hg, hw] using h
        | some b =>
          have hfirst : SyncParkShape s.word s.guard s.queue
              (s.tasks.set w { b with pc := .slowRead, iteration := 1 }) :=
            sync_park_shape_at s.word s.guard s.queue s.tasks w
              { b with pc := .slowRead, iteration := 1 } hs (by intro he; cases he)
          simpa [lockStep, ht, hp, hg, hw, lockAt, SyncParkInvariant] using
            sync_park_shape_at s.word s.guard s.queue
              (s.tasks.set w { b with pc := .slowRead, iteration := 1 }) t
              { a with pc := .unlockFlag } hfirst (by intro he; cases he)
      · simpa [lockStep, ht, hp, hg] using h
    | unlockFlag =>
      by_cases hg : s.guard = some t
      · by_cases hq : s.queue = []
        · simpa [lockStep, ht, hp, hg, hq, lockAt, SyncParkInvariant] using
            sync_park_shape_guard_at 0 s.queue s.tasks t
              { a with pc := .unlockGuardRelease } (Or.inl rfl)
              (fun hn => False.elim (hn hq)) (by intro he; cases he)
        · have hne : s.queue.isEmpty = false := by
            cases he : s.queue with
            | nil => exact False.elim (hq he)
            | cons a as => rfl
          simpa [lockStep, ht, hp, hg, hne, lockAt, SyncParkInvariant] using
            sync_park_shape_guard_at 2 s.queue s.tasks t
              { a with pc := .unlockGuardRelease } (Or.inr (Or.inr (Or.inl rfl)))
              (fun _ => Or.inl rfl) (by intro he; cases he)
      · simpa [lockStep, ht, hp, hg] using h
    | unlockGuardRelease =>
      by_cases hg : s.guard = some t
      · simpa [lockStep, ht, hp, hg, lockAt, SyncParkInvariant] using
          sync_park_shape_none_at s.word s.queue s.tasks t
            { a with pc := .releaseAgain } hs.1 hs.2.1
      · simpa [lockStep, ht, hp, hg] using h
    | releaseAgain =>
      simpa [lockStep, ht, hp, lockAt, SyncParkInvariant] using
        sync_park_shape_at s.word s.guard s.queue s.tasks t
          { a with pc := if a.depth = 0 then .done else .releaseCheck }
          hs (by intro he; split at he <;> cases he)
    | slowRead =>
      by_cases hl : s.word &&& 1 = 0
      · simpa [lockStep, ht, hp, hl, lockAt, SyncParkInvariant] using
          sync_park_shape_at s.word s.guard s.queue s.tasks t
            { a with pc := .slowCAS s.word } hs (by intro he; cases he)
      · by_cases hk : s.word &&& 2 = 0
        · by_cases hi : a.iteration ≤ 40
          · simpa [lockStep, ht, hp, hl, hk, hi, lockAt, SyncParkInvariant] using
              sync_park_shape_at s.word s.guard s.queue s.tasks t
                { a with pc := .spin } hs (by intro he; cases he)
          · simpa [lockStep, ht, hp, hl, hk, hi, lockAt, SyncParkInvariant] using
              sync_park_shape_at s.word s.guard s.queue s.tasks t
                { a with pc := .parkCAS s.word } hs (by intro he; cases he)
        · simpa [lockStep, ht, hp, hl, hk, lockAt, SyncParkInvariant] using
            sync_park_shape_at s.word s.guard s.queue s.tasks t
              { a with pc := .parkGuard } hs (by intro he; cases he)
    | slowCAS expected =>
      by_cases he : s.word = expected
      · subst expected
        simpa [lockStep, ht, hp, lockAt, SyncParkInvariant] using
          sync_park_shape_at (s.word ||| 1) s.guard s.queue s.tasks t
            { a with pc := .«initialize» }
            (sync_park_shape_or_one s.word s.guard s.queue s.tasks hs)
            (by intro hc; cases hc)
      · simpa [lockStep, ht, hp, he, lockAt, SyncParkInvariant] using
          sync_park_shape_at s.word s.guard s.queue s.tasks t
            { a with pc := .slowRead } hs (by intro hc; cases hc)
    | spin =>
      simpa [lockStep, ht, hp, lockAt, SyncParkInvariant] using
        sync_park_shape_at s.word s.guard s.queue s.tasks t
          { a with pc := .slowRead, iteration := a.iteration + 1 }
          hs (by intro he; cases he)
    | parkCAS expected =>
      by_cases he : s.word = expected
      · subst expected
        simpa [lockStep, ht, hp, lockAt, SyncParkInvariant] using
          sync_park_shape_at (s.word ||| 2) s.guard s.queue s.tasks t
            { a with pc := .parkGuard }
            (sync_park_shape_or_two s.word s.guard s.queue s.tasks hs)
            (by intro hc; cases hc)
      · simpa [lockStep, ht, hp, he, lockAt, SyncParkInvariant] using
          sync_park_shape_at s.word s.guard s.queue s.tasks t
            { a with pc := .parkGuard } hs (by intro hc; cases hc)
    | parkGuard =>
      by_cases hg : s.guard = none
      · simpa [lockStep, ht, hp, hg, lockAt, SyncParkInvariant] using
          sync_park_shape_guard_at s.word s.queue s.tasks t
            { a with pc := .parkCheck } hs.1 hs.2.1 (by intro he; cases he)
      · simpa [lockStep, ht, hp, hg] using h
    | parkCheck =>
      by_cases hg : s.guard = some t
      · by_cases hw : s.word = 3
        · simpa [lockStep, ht, hp, hg, hw, lockAt, SyncParkInvariant] using
            sync_park_shape_at s.word s.guard s.queue s.tasks t
              { a with pc := .parkEnqueue } hs (fun _ _ => hw)
        · simpa [lockStep, ht, hp, hg, hw, lockAt, SyncParkInvariant] using
            sync_park_shape_none_at s.word s.queue s.tasks t
              { a with pc := .slowRead } hs.1 hs.2.1
      · simpa [lockStep, ht, hp, hg] using h
    | parkEnqueue =>
      by_cases hg : s.guard = some t
      · have hw : s.word = 3 := hs.2.2 t a ht hp hg
        have hq : SyncParkShape s.word s.guard (s.queue ++ [t]) s.tasks :=
          sync_park_shape_queue s.word s.guard s.queue (s.queue ++ [t]) s.tasks hs
            (fun _ => Or.inr hw)
        simpa [lockStep, ht, hp, hg, lockAt, SyncParkInvariant] using
          sync_park_shape_at s.word s.guard (s.queue ++ [t]) s.tasks t
            { a with pc := .parkRelease } hq (by intro he; cases he)
      · simpa [lockStep, ht, hp, hg] using h
    | parkRelease =>
      by_cases hg : s.guard = some t
      · simpa [lockStep, ht, hp, hg, lockAt, SyncParkInvariant] using
          sync_park_shape_none_at s.word s.queue s.tasks t
            { a with pc := .waiting } hs.1 hs.2.1
      · simpa [lockStep, ht, hp, hg] using h
    | waiting => simpa [lockStep, ht, hp] using h
    | done => simpa [lockStep, ht, hp] using h
    | error => simpa [lockStep, ht, hp] using h

private theorem sync_park_run (s : LockState) (sched : List Nat)
    (h : SyncParkInvariant s) : SyncParkInvariant (run lockStep sched s) := by
  induction sched generalizing s with
  | nil => exact h
  | cons t rest ih => exact ih _ (sync_park_step s t h)

private theorem sync_park_init (depths : List Nat) :
    SyncParkInvariant (lockInit depths) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Or.inl rfl
  · intro h
    exact False.elim (h rfl)
  · intro i a hi hp hg
    cases hg

private def SyncSignalPC (auto : Bool) (queue : List Nat) : EventPC → Prop
  | .waitEnqueue | .waitUnlock => False
  | .notifyClaim | .notifySchedule _ => queue = [] ∨ auto = false
  | _ => queue = []

private def SyncSignalShape (auto signal : Bool) (guard : Option Nat)
    (queue : List Nat) (tasks : List EventPC) : Prop :=
  signal = true → (guard = none → queue = []) ∧
    ∀ i pc, guard = some i → tasks[i]? = some pc → SyncSignalPC auto queue pc

private def SyncSignalInvariant (s : EventState) : Prop :=
  SyncSignalShape s.autoreset s.signalled s.guard s.queue s.tasks

private theorem sync_signal_false (auto : Bool) (guard : Option Nat)
    (queue : List Nat) (tasks : List EventPC) :
    SyncSignalShape auto false guard queue tasks := by
  intro h
  cases h

private theorem sync_signal_at (auto signal : Bool) (guard : Option Nat)
    (queue : List Nat) (tasks : List EventPC) (t : Nat) (newpc : EventPC)
    (h : SyncSignalShape auto signal guard queue tasks)
    (hnew : signal = true → guard = some t → SyncSignalPC auto queue newpc) :
    SyncSignalShape auto signal guard queue (tasks.set t newpc) := by
  intro hs
  refine ⟨(h hs).1, ?_⟩
  intro i pc hg hi
  by_cases hit : i = t
  · subst i
    have hp : pc = newpc := sync_list_set_same tasks t newpc pc hi
    subst pc
    exact hnew hs hg
  · exact (h hs).2 i pc hg
      ((sync_list_set_other tasks t i newpc hit).symm.trans hi)

private theorem sync_signal_guard_at (auto signal : Bool)
    (queue : List Nat) (tasks : List EventPC) (t : Nat) (newpc : EventPC)
    (hnew : signal = true → SyncSignalPC auto queue newpc) :
    SyncSignalShape auto signal (some t) queue (tasks.set t newpc) := by
  intro hs
  refine ⟨?_, ?_⟩
  · intro h
    cases h
  · intro i pc hg hi
    have ht : t = i := Option.some.inj hg
    subst i
    have hp : pc = newpc := sync_list_set_same tasks t newpc pc hi
    subst pc
    exact hnew hs

private theorem sync_signal_none (auto signal : Bool)
    (queue : List Nat) (tasks : List EventPC)
    (hq : signal = true → queue = []) :
    SyncSignalShape auto signal none queue tasks := by
  intro hs
  refine ⟨fun _ => hq hs, ?_⟩
  intro i pc hg hi
  cases hg

private theorem sync_signal_step (s : EventState) (t : Nat)
    (h : SyncSignalInvariant s) : SyncSignalInvariant (eventStep t s) := by
  have hs : SyncSignalShape s.autoreset s.signalled s.guard s.queue s.tasks := h
  cases ht : s.tasks[t]? with
  | none => simpa [eventStep, ht] using h
  | some pc =>
    cases pc with
    | waitFast =>
      cases hx : s.signalled with
      | false =>
        simpa [eventStep, ht, hx, eventAt, SyncSignalInvariant] using
          sync_signal_false s.autoreset s.guard s.queue (s.tasks.set t .waitLock)
      | true =>
        cases ha : s.autoreset with
        | false =>
          have hh := sync_signal_at s.autoreset s.signalled s.guard s.queue s.tasks t .done hs
            (fun he hg => (hs he).2 t .waitFast hg ht)
          simpa [eventStep, ht, hx, ha, eventAt, SyncSignalInvariant, SyncSignalPC] using hh
        | true =>
          simpa [eventStep, ht, hx, ha, eventAt, SyncSignalInvariant] using
            sync_signal_false true s.guard s.queue (s.tasks.set t .done)
    | waitLock =>
      by_cases hg : s.guard = none
      · have hh := sync_signal_guard_at s.autoreset s.signalled s.queue s.tasks t .waitCheck
          (fun he => (hs he).1 hg)
        simpa [eventStep, ht, hg, eventAt, SyncSignalInvariant] using hh
      · simpa [eventStep, ht, hg] using h
    | waitCheck =>
      by_cases hg : s.guard = some t
      · cases hx : s.signalled with
        | false =>
          simpa [eventStep, ht, hg, hx, eventAt, SyncSignalInvariant] using
            sync_signal_false s.autoreset s.guard s.queue (s.tasks.set t .waitEnqueue)
        | true =>
          cases ha : s.autoreset with
          | false =>
            have hh := sync_signal_guard_at s.autoreset s.signalled s.queue s.tasks t .notifyUnlock
              (fun he => (hs he).2 t .waitCheck hg ht)
            simpa [eventStep, ht, hg, hx, ha, eventAt, SyncSignalInvariant] using hh
          | true =>
            simpa [eventStep, ht, hg, hx, ha, eventAt, SyncSignalInvariant] using
              sync_signal_false true s.guard s.queue (s.tasks.set t .notifyUnlock)
      · simpa [eventStep, ht, hg] using h
    | waitEnqueue =>
      by_cases hg : s.guard = some t
      · have hh := sync_signal_guard_at s.autoreset s.signalled
          (s.queue ++ [t]) s.tasks t .waitUnlock (fun he => by
            have hf : False := (hs he).2 t .waitEnqueue hg ht
            exact False.elim hf)
        simpa [eventStep, ht, hg, eventAt, SyncSignalInvariant] using hh
      · simpa [eventStep, ht, hg] using h
    | waitUnlock =>
      by_cases hg : s.guard = some t
      · have hh := sync_signal_none s.autoreset s.signalled s.queue
          (s.tasks.set t .waiting) (fun he => by
            have hf : False := (hs he).2 t .waitUnlock hg ht
            exact False.elim hf)
        simpa [eventStep, ht, hg, eventAt, SyncSignalInvariant] using hh
      · simpa [eventStep, ht, hg] using h
    | waiting => simpa [eventStep, ht] using h
    | waitReacquire =>
      by_cases hg : s.guard = none
      · have hh := sync_signal_guard_at s.autoreset s.signalled s.queue s.tasks t .waitReturn
          (fun he => (hs he).1 hg)
        simpa [eventStep, ht, hg, eventAt, SyncSignalInvariant] using hh
      · simpa [eventStep, ht, hg] using h
    | waitReturn =>
      by_cases hg : s.guard = some t
      · have hh := sync_signal_none s.autoreset s.signalled s.queue (s.tasks.set t .done)
          (fun he => (hs he).2 t .waitReturn hg ht)
        simpa [eventStep, ht, hg, eventAt, SyncSignalInvariant] using hh
      · simpa [eventStep, ht, hg] using h
    | notifyLock =>
      by_cases hg : s.guard = none
      · have hh := sync_signal_guard_at s.autoreset s.signalled s.queue s.tasks t .notifyCheck
          (fun he => (hs he).1 hg)
        simpa [eventStep, ht, hg, eventAt, SyncSignalInvariant] using hh
      · simpa [eventStep, ht, hg] using h
    | notifyCheck =>
      by_cases hg : s.guard = some t
      · cases ha : s.autoreset with
        | true =>
          have hh := sync_signal_guard_at s.autoreset s.signalled s.queue s.tasks t .notifyClaim
            (fun he => Or.inl ((hs he).2 t .notifyCheck hg ht))
          simpa [eventStep, ht, hg, ha, eventAt, SyncSignalInvariant] using hh
        | false =>
          cases hx : s.signalled with
          | true =>
            have hh := sync_signal_guard_at s.autoreset s.signalled s.queue s.tasks t .notifyUnlock
              (fun he => (hs he).2 t .notifyCheck hg ht)
            simpa [eventStep, ht, hg, ha, hx, eventAt, SyncSignalInvariant] using hh
          | false =>
            have hh := sync_signal_guard_at false true s.queue s.tasks t .notifyClaim
              (fun _ => Or.inr rfl)
            simpa [eventStep, ht, hg, ha, hx, eventAt, SyncSignalInvariant] using hh
      · simpa [eventStep, ht, hg] using h
    | notifyClaim =>
      by_cases hg : s.guard = some t
      · cases hq : s.queue with
        | nil =>
          have hh := sync_signal_guard_at s.autoreset
            (if s.autoreset then true else s.signalled) [] s.tasks t .notifyUnlock
            (fun _ => rfl)
          simpa [eventStep, ht, hg, hq, eventAt, SyncSignalInvariant] using hh
        | cons w rest =>
          have hh := sync_signal_guard_at s.autoreset s.signalled rest s.tasks t
            (.notifySchedule w) (fun he => by
              have hc : s.queue = [] ∨ s.autoreset = false :=
                (hs he).2 t .notifyClaim hg ht
              rcases hc with hempty | hauto
              · have hf : (w :: rest : List Nat) = [] := hq.symm.trans hempty
                cases hf
              · exact Or.inr hauto)
          simpa [eventStep, ht, hg, hq, eventAt, SyncSignalInvariant] using hh
      · simpa [eventStep, ht, hg] using h
    | notifySchedule w =>
      by_cases hg : s.guard = some t
      · have hh := sync_signal_guard_at s.autoreset s.signalled s.queue
          (s.tasks.set w .waitReacquire) t
          (if s.autoreset then .notifyUnlock else .notifyClaim) (fun he => by
            have hc : s.queue = [] ∨ s.autoreset = false :=
              (hs he).2 t (.notifySchedule w) hg ht
            cases ha : s.autoreset with
            | false => simpa [ha, SyncSignalPC] using (Or.inr ha : s.queue = [] ∨ s.autoreset = false)
            | true =>
              have hq : s.queue = [] := by
                rcases hc with hq | ha'
                · exact hq
                · have hf : true = false := ha.symm.trans ha'
                  cases hf
              simpa [ha, SyncSignalPC] using hq)
        simpa [eventStep, ht, hg, eventAt, SyncSignalInvariant] using hh
      · simpa [eventStep, ht, hg] using h
    | notifyUnlock =>
      by_cases hg : s.guard = some t
      · have hh := sync_signal_none s.autoreset s.signalled s.queue (s.tasks.set t .done)
          (fun he => (hs he).2 t .notifyUnlock hg ht)
        simpa [eventStep, ht, hg, eventAt, SyncSignalInvariant] using hh
      · simpa [eventStep, ht, hg] using h
    | reset =>
      simpa [eventStep, ht, eventAt, SyncSignalInvariant] using
        sync_signal_false s.autoreset s.guard s.queue (s.tasks.set t .done)
    | done => simpa [eventStep, ht] using h

private theorem sync_signal_run (s : EventState) (sched : List Nat)
    (h : SyncSignalInvariant s) : SyncSignalInvariant (run eventStep sched s) := by
  induction sched generalizing s with
  | nil => exact h
  | cons t rest ih => exact ih _ (sync_signal_step s t h)

private theorem sync_signal_init (auto : Bool) (programs : List EventProgram) :
    SyncSignalInvariant (eventInit auto programs) := by
  apply sync_signal_false

-- A claimed wake carries one unit until the notifier transfers it.  A wait
-- actor carries one unit from authorization through its final return.
private def erLate : EventPC → Nat
  | .waitFast | .waitLock | .waitCheck | .waitEnqueue | .waitUnlock | .waiting => 0
  | _ => 1

private def erClaim : EventPC → Nat
  | .notifySchedule _ => 1
  | _ => 0

private def erCredit (p : Option EventProgram) (pc : EventPC) : Nat :=
  (if p = some .wait then erLate pc else 0) + erClaim pc

private def erScore : List EventProgram → List EventPC → Nat
  | _, [] => 0
  | ps, pc :: pcs => erCredit ps[0]? pc + erScore ps.tail pcs

private theorem erScore_set (ps : List EventProgram) (pcs : List EventPC)
    (i : Nat) (old new : EventPC) (hi : pcs[i]? = some old) :
    erScore ps (pcs.set i new) + erCredit ps[i]? old =
      erScore ps pcs + erCredit ps[i]? new := by
  induction pcs generalizing ps i with
  | nil => simp at hi
  | cons pc pcs ih =>
    cases i with
    | zero =>
      have hpc : pc = old := Option.some.inj hi
      subst pc
      simp [erScore, List.set, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    | succ i =>
      have htail : pcs[i]? = some old := hi
      have hh := ih ps.tail i htail
      cases ps <;>
        simp [erScore, List.set, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] at hh ⊢
      all_goals omega

private theorem erScore_set_le (ps : List EventProgram) (pcs : List EventPC)
    (i : Nat) (new : EventPC) :
    erScore ps (pcs.set i new) ≤ erScore ps pcs + erCredit ps[i]? new := by
  induction pcs generalizing ps i with
  | nil => simp [erScore, List.set]
  | cons pc pcs ih =>
    cases i with
    | zero =>
      simp [erScore, List.set] <;> omega
    | succ i =>
      have hh := ih ps.tail i
      cases ps <;> simp [erScore, List.set] at hh ⊢ <;> omega

private theorem erCredit_reacquire (p : Option EventProgram) :
    erCredit p .waitReacquire ≤ 1 := by
  by_cases hp : p = some .wait <;> simp [erCredit, erLate, erClaim, hp]

private theorem erScore_step (ps : List EventProgram) (s : EventState) (t : Nat)
    (h : erScore ps s.tasks ≤ s.released) :
    erScore ps (eventStep t s).tasks ≤ (eventStep t s).released := by
  have update (old new : EventPC) (delta : Nat)
      (hpc : s.tasks[t]? = some old)
      (hc : erCredit ps[t]? new ≤ erCredit ps[t]? old + delta) :
      erScore ps (s.tasks.set t new) ≤ s.released + delta := by
    have hh := erScore_set ps s.tasks t old new hpc
    omega
  cases hpc : s.tasks[t]? with
  | none => simpa [eventStep, hpc] using h
  | some pc =>
    cases pc with
    | waitFast =>
      cases hs : s.signalled with
      | false =>
        simpa [eventStep, hpc, hs, eventAt] using
          update .waitFast .waitLock 0 hpc (by simp [erCredit, erLate, erClaim])
      | true =>
        simpa [eventStep, hpc, hs, eventAt] using
          update .waitFast .done 1 hpc (by
            by_cases hp : ps[t]? = some .wait <;>
              simp [erCredit, erLate, erClaim, hp])
    | waitLock =>
      cases hg : s.guard.isNone with
      | false => simpa [eventStep, hpc, hg] using h
      | true =>
        simpa [eventStep, hpc, hg, eventAt] using
          update .waitLock .waitCheck 0 hpc (by simp [erCredit, erLate, erClaim])
    | waitCheck =>
      by_cases hg : s.guard = some t
      · cases hs : s.signalled with
        | false =>
          simpa [eventStep, hpc, hg, hs, eventAt] using
            update .waitCheck .waitEnqueue 0 hpc (by simp [erCredit, erLate, erClaim])
        | true =>
          simpa [eventStep, hpc, hg, hs, eventAt] using
            update .waitCheck .notifyUnlock 1 hpc (by
              by_cases hp : ps[t]? = some .wait <;>
                simp [erCredit, erLate, erClaim, hp])
      · simpa [eventStep, hpc, hg] using h
    | waitEnqueue =>
      by_cases hg : s.guard = some t
      · simpa [eventStep, hpc, hg, eventAt] using
          update .waitEnqueue .waitUnlock 0 hpc (by simp [erCredit, erLate, erClaim])
      · simpa [eventStep, hpc, hg] using h
    | waitUnlock =>
      by_cases hg : s.guard = some t
      · simpa [eventStep, hpc, hg, eventAt] using
          update .waitUnlock .waiting 0 hpc (by simp [erCredit, erLate, erClaim])
      · simpa [eventStep, hpc, hg] using h
    | waiting => simpa [eventStep, hpc] using h
    | waitReacquire =>
      cases hg : s.guard.isNone with
      | false => simpa [eventStep, hpc, hg] using h
      | true =>
        simpa [eventStep, hpc, hg, eventAt] using
          update .waitReacquire .waitReturn 0 hpc (by simp [erCredit, erLate, erClaim])
    | waitReturn =>
      by_cases hg : s.guard = some t
      · simpa [eventStep, hpc, hg, eventAt] using
          update .waitReturn .done 0 hpc (by simp [erCredit, erLate, erClaim])
      · simpa [eventStep, hpc, hg] using h
    | notifyLock =>
      cases hg : s.guard.isNone with
      | false => simpa [eventStep, hpc, hg] using h
      | true =>
        simpa [eventStep, hpc, hg, eventAt] using
          update .notifyLock .notifyCheck 0 hpc (by simp [erCredit, erLate, erClaim])
    | notifyCheck =>
      by_cases hg : s.guard = some t
      · cases ha : s.autoreset with
        | true =>
          simpa [eventStep, hpc, hg, ha, eventAt] using
            update .notifyCheck .notifyClaim 0 hpc (by simp [erCredit, erLate, erClaim])
        | false =>
          cases hs : s.signalled with
          | true =>
            simpa [eventStep, hpc, hg, ha, hs, eventAt] using
              update .notifyCheck .notifyUnlock 0 hpc (by simp [erCredit, erLate, erClaim])
          | false =>
            simpa [eventStep, hpc, hg, ha, hs, eventAt] using
              update .notifyCheck .notifyClaim 0 hpc (by simp [erCredit, erLate, erClaim])
      · simpa [eventStep, hpc, hg] using h
    | notifyClaim =>
      by_cases hg : s.guard = some t
      · cases hq : s.queue with
        | nil =>
          simpa [eventStep, hpc, hg, hq, eventAt] using
            update .notifyClaim .notifyUnlock 0 hpc (by simp [erCredit, erLate, erClaim])
        | cons w rest =>
          simpa [eventStep, hpc, hg, hq, eventAt] using
            update .notifyClaim (.notifySchedule w) 1 hpc (by simp [erCredit, erLate, erClaim])
      · simpa [eventStep, hpc, hg] using h
    | notifySchedule w =>
      by_cases hg : s.guard = some t
      · let next : EventPC := if s.autoreset then .notifyUnlock else .notifyClaim
        have hc : erCredit ps[t]? (.notifySchedule w) = erCredit ps[t]? next + 1 := by
          cases ha : s.autoreset <;> simp [next, ha, erCredit, erLate, erClaim]
        have hb : erScore ps ((s.tasks.set w .waitReacquire).set t next) ≤ s.released := by
          by_cases hwt : w = t
          · subst w
            have hu := update (.notifySchedule t) next 0 hpc (by omega)
            simpa only [List.set_set, Nat.add_zero] using hu
          · have hw := erScore_set_le ps s.tasks w .waitReacquire
            have hwc := erCredit_reacquire ps[w]?
            have ht : (s.tasks.set w .waitReacquire)[t]? = some (.notifySchedule w) := by
              exact (sync_list_set_other s.tasks w t .waitReacquire (Ne.symm hwt)).trans hpc
            have hu := erScore_set ps (s.tasks.set w .waitReacquire)
              t (.notifySchedule w) next ht
            omega
        simpa [eventStep, hpc, hg, eventAt, next] using hb
      · simpa [eventStep, hpc, hg] using h
    | notifyUnlock =>
      by_cases hg : s.guard = some t
      · simpa [eventStep, hpc, hg, eventAt] using
          update .notifyUnlock .done 0 hpc (by simp [erCredit, erLate, erClaim])
      · simpa [eventStep, hpc, hg] using h
    | reset =>
      simpa [eventStep, hpc, eventAt] using
        update .reset .done 0 hpc (by simp [erCredit, erLate, erClaim])
    | done => simpa [eventStep, hpc] using h

private theorem erScore_initial (ps : List EventProgram) :
    erScore ps (ps.map EventProgram.initialPC) = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> simp [erScore, erCredit, erLate, erClaim, EventProgram.initialPC, ih]

private theorem erScore_run (ps : List EventProgram) (sched : List Nat) (s : EventState)
    (h : erScore ps s.tasks ≤ s.released) :
    erScore ps (run eventStep sched s).tasks ≤ (run eventStep sched s).released := by
  induction sched generalizing s with
  | nil => exact h
  | cons t rest ih => exact ih (eventStep t s) (erScore_step ps s t h)

private def erDoneCount : List EventProgram → List EventPC → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | p :: ps, pc :: pcs =>
    (if p = .wait ∧ pc = .done then 1 else 0) + erDoneCount ps pcs

private theorem erDoneCount_le (ps : List EventProgram) (pcs : List EventPC) :
    erDoneCount ps pcs ≤ erScore ps pcs := by
  induction ps generalizing pcs with
  | nil => simp [erDoneCount]
  | cons p ps ih =>
    cases pcs with
    | nil => simp [erDoneCount, erScore]
    | cons pc pcs =>
      have hh := ih pcs
      cases p <;> cases pc <;> simp [erDoneCount, erScore, erCredit, erLate, erClaim] <;> omega

private theorem erReturns_eq (ps : List EventProgram) (pcs : List EventPC) :
    ((List.range ps.length).filter fun i =>
      ps[i]? == some .wait && pcs[i]? == some .done).length = erDoneCount ps pcs := by
  induction ps generalizing pcs with
  | nil => simp [erDoneCount]
  | cons p ps ih =>
    cases pcs with
    | nil => simp [erDoneCount]
    | cons pc pcs =>
      have hp : (p == .wait) = decide (p = .wait) := by cases p <;> rfl
      have hc : (pc == .done) = decide (pc = .done) := by cases pc <;> rfl
      rw [List.length_cons, List.range_succ_eq_map]
      by_cases hd : p = .wait ∧ pc = .done
      · obtain ⟨rfl, rfl⟩ := hd
        have hwait : (EventProgram.wait == .wait) = true := rfl
        have hdone : (EventPC.done == .done) = true := rfl
        simp [List.filter_map, Function.comp_def, erDoneCount, ih, Nat.add_comm,
          List.filter_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, hwait, hdone]
      · simp [List.filter_map, Function.comp_def, erDoneCount, ih,
          List.filter_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, hp, hc, hd]

private theorem event_returns_le_released (ps : List EventProgram) (sched : List Nat) :
    eventReturns ps (run eventStep sched (eventInit true ps)) ≤
      (run eventStep sched (eventInit true ps)).released := by
  have hs := erScore_run ps sched (eventInit true ps) (by
    simp [eventInit, erScore_initial])
  have hc := erDoneCount_le ps (run eventStep sched (eventInit true ps)).tasks
  rw [eventReturns, erReturns_eq]
  omega

private theorem event_return_bound_all (ps : List EventProgram) (sched : List Nat) :
    eventReturns ps (run eventStep sched (eventInit true ps)) ≤
      (run eventStep sched (eventInit true ps)).signals := by
  exact Nat.le_trans (event_returns_le_released ps sched) (event_at_most_one ps sched)

private theorem sync_uint32_add_one (n : Nat) :
    UInt32.ofNat n + 1 = UInt32.ofNat (n + 1) := by
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat]
  exact (Nat.add_mod n 1 (2^32)).symm

private theorem sync_uint32_cycle : UInt32.ofNat (2^32 + 1) = 1 := by
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_ofNat', UInt32.toNat_ofNat]

private theorem sync_run_append {S : Type} (step : Nat → S → S)
    (xs ys : List Nat) (s : S) :
    run step (xs ++ ys) s = run step ys (run step xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons t xs ih => exact ih (step t s)

/-- The long prefix is kept symbolic: each recursive case adds two source steps. -/
private def SyncOverflowPairs : Nat → List Nat
  | 0 => []
  | n + 1 => 0 :: 0 :: SyncOverflowPairs n

private def SyncOverflowState (target k : Nat) : LockState :=
  { owner := some 0, count := UInt32.ofNat (k + 1), word := 1,
    tasks := [
      { pc := .holding, targetDepth := target, depth := k + 1 },
      { targetDepth := 1 }] }

private def SyncOverflowResult (n : Nat) : LockState :=
  { owner := some 1, count := 1, word := 1,
    tasks := [
      { pc := .releaseAgain, targetDepth := n + 1, depth := n },
      { pc := .holding, targetDepth := 1, depth := 1 }] }

private theorem sync_overflow_pair (target k : Nat) (hk : k + 1 < target) :
    lockStep 0 (lockStep 0 (SyncOverflowState target k)) =
      SyncOverflowState target (k + 1) := by
  have hfirst : lockStep 0 (SyncOverflowState target k) =
      lockAt (SyncOverflowState target k) 0
        { pc := .entry, targetDepth := target, depth := k + 1 } := by
    simp only [SyncOverflowState, lockStep, List.getElem?_cons_zero, hk, if_pos]
  rw [hfirst]
  simp only [SyncOverflowState, lockStep, lockAt, List.set, List.getElem?_cons_zero,
    Option.some.injEq, if_pos, sync_uint32_add_one]

private theorem sync_overflow_pairs (target k n : Nat) (hn : k + n + 1 ≤ target) :
    run lockStep (SyncOverflowPairs n) (SyncOverflowState target k) =
      SyncOverflowState target (k + n) := by
  induction n generalizing k with
  | zero => simp [SyncOverflowPairs, run]
  | succ n ih =>
    have hk : k + 1 < target := by omega
    simp only [SyncOverflowPairs, run]
    rw [sync_overflow_pair target k hk]
    have hh := ih (k + 1) (by omega)
    have he : k + 1 + n = k + (n + 1) := by omega
    simpa only [he] using hh

private theorem sync_overflow_init (target : Nat) (ht : 1 ≤ target) :
    run lockStep [0, 0, 0, 0, 0] (lockInit [target, 1]) =
      SyncOverflowState target 0 := by
  have hm : max 1 target = target := Nat.max_eq_right ht
  simp [run, lockStep, lockInit, lockAt, SyncOverflowState, hm]

private theorem sync_overflow_finish (n : Nat) (hc : UInt32.ofNat (n + 1) = 1) :
    run lockStep [0, 0, 0, 0, 0, 1, 1, 1, 1, 1]
      (SyncOverflowState (n + 1) n) = SyncOverflowResult n := by
  simp [run, lockStep, lockAt, SyncOverflowState, SyncOverflowResult, hc]

private def SyncOverflowSchedule : List Nat :=
  [0, 0, 0, 0, 0] ++
    (SyncOverflowPairs (2^32) ++ [0, 0, 0, 0, 0, 1, 1, 1, 1, 1])

private theorem sync_overflow_run :
    run lockStep SyncOverflowSchedule (lockInit [2^32 + 1, 1]) =
      SyncOverflowResult (2^32) := by
  unfold SyncOverflowSchedule
  rw [sync_run_append]
  rw [sync_overflow_init (2^32 + 1) (by omega)]
  rw [sync_run_append]
  rw [sync_overflow_pairs (2^32 + 1) 0 (2^32) (by omega)]
  simp only [Nat.zero_add]
  exact sync_overflow_finish (2^32) sync_uint32_cycle

private def syncMutexOutside : LockPC → Prop
  | .entry | .fastRead | .releaseAgain | .unlockGuardRelease
  | .slowRead | .spin | .parkGuard | .parkCheck | .parkEnqueue | .parkRelease
  | .waiting | .done | .error => True
  | .fastCAS expected | .slowCAS expected => expected = 0 ∨ expected = 2
  | .parkCAS expected => expected = 1
  | _ => False

private def syncMutexBounds (th : LockThread) : Prop :=
  1 ≤ th.targetDepth ∧ th.targetDepth < 2^32 ∧ th.depth ≤ th.targetDepth ∧
    (th.pc = .entry → th.depth < th.targetDepth)

private def syncMutexFree (s : LockState) : Prop :=
  s.owner = none ∧ s.count = 0 ∧ (s.word = 0 ∨ s.word = 2)

private def syncMutexHolder (s : LockState) (t : Nat) (th : LockThread) : Prop :=
  (s.word = 1 ∨ s.word = 3) ∧
    match th.pc with
    | .«initialize» => th.depth = 0 ∧ s.owner = none ∧ s.count = 0
    | .publish => th.depth = 0 ∧ s.owner = none ∧ s.count = 1
    | .entry | .holding | .releaseCheck | .decrement | .releaseAgain =>
        0 < th.depth ∧ s.owner = some t ∧ s.count.toNat = th.depth
    | .clearOwner => th.depth = 0 ∧ s.owner = some t ∧ s.count = 0
    | .unlockCAS | .unlockGuard | .notifyClaim | .notifySchedule _ | .unlockFlag =>
        th.depth = 0 ∧ s.owner = none ∧ s.count = 0
    | _ => False

private structure SyncMutexInv (s : LockState) (token : Option Nat) : Prop where
  free : token = none → syncMutexFree s
  present : ∀ t, token = some t → ∃ th, s.tasks[t]? = some th
  thread : ∀ t th, s.tasks[t]? = some th →
    syncMutexBounds th ∧
      if token = some t then syncMutexHolder s t th
      else th.depth = 0 ∧ syncMutexOutside th.pc

private theorem syncMutexMappedLookup {α β : Type} (xs : List α) (f : α → β)
    (i : Nat) (y : β) (h : (xs.map f)[i]? = some y) :
    ∃ x ∈ xs, f x = y := by
  induction xs generalizing i y with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero =>
      have he : f x = y := by simpa using h
      exact ⟨x, by simp, he⟩
    | succ i =>
      have ht : (xs.map f)[i]? = some y := by simpa using h
      obtain ⟨z, hz, he⟩ := ih i y ht
      exact ⟨z, by simp [hz], he⟩

private theorem syncMutexHolder_owner (s : LockState) (t : Nat) (th : LockThread)
    (h : syncMutexHolder s t th) : s.owner = none ∨ s.owner = some t := by
  cases hpc : th.pc <;> simp_all [syncMutexHolder]

private theorem syncMutexInv_owner (s : LockState) (token : Option Nat)
    (h : SyncMutexInv s token) (t : Nat) (ho : s.owner = some t) : token = some t := by
  cases token with
  | none =>
    have hn : s.owner = none := (h.free rfl).1
    have hn' : (none : Option Nat) = some t := hn.symm.trans ho
    cases hn'
  | some r =>
    obtain ⟨th, ht⟩ := h.present r rfl
    have hv : syncMutexHolder s r th := by simpa using (h.thread r th ht).2
    cases syncMutexHolder_owner s r th hv with
    | inl hn =>
      have hn' : (none : Option Nat) = some t := hn.symm.trans ho
      cases hn'
    | inr hr => exact hr.symm.trans ho

private theorem syncMutexInv_word (s : LockState) (token : Option Nat)
    (h : SyncMutexInv s token) :
    s.word = 0 ∨ s.word = 1 ∨ s.word = 2 ∨ s.word = 3 := by
  cases token with
  | none =>
    cases (h.free rfl).2.2 with
    | inl h0 => exact Or.inl h0
    | inr h2 => exact Or.inr (Or.inr (Or.inl h2))
  | some r =>
    obtain ⟨th, ht⟩ := h.present r rfl
    have hv : syncMutexHolder s r th := by simpa using (h.thread r th ht).2
    cases hv.1 with
    | inl h1 => exact Or.inr (Or.inl h1)
    | inr h3 => exact Or.inr (Or.inr (Or.inr h3))

private theorem syncMutexInv_none_of_free_word (s : LockState) (token : Option Nat)
    (h : SyncMutexInv s token) (hw : s.word = 0 ∨ s.word = 2) : token = none := by
  cases token with
  | none => rfl
  | some r =>
    obtain ⟨th, ht⟩ := h.present r rfl
    have hv : syncMutexHolder s r th := by simpa using (h.thread r th ht).2
    rcases hw with h0 | h2 <;> rcases hv.1 with h1 | h3 <;> simp_all

private theorem syncMutexInv_owner_ne (s : LockState) (token : Option Nat)
    (h : SyncMutexInv s token) (t : Nat) (ht : token ≠ some t) : s.owner ≠ some t := by
  intro ho
  exact ht (syncMutexInv_owner s token h t ho)

private theorem syncMutexInv_positive_owner (s : LockState) (token : Option Nat)
    (h : SyncMutexInv s token) (t : Nat) (th : LockThread)
    (ht : s.tasks[t]? = some th) (hd : 0 < th.depth) : s.owner = some t := by
  have hv := (h.thread t th ht).2
  by_cases he : token = some t
  · simp only [if_pos he] at hv
    cases hpc : th.pc <;> simp_all [syncMutexHolder]
  · simp only [if_neg he] at hv
    omega

private theorem syncMutexInv_excludes (s : LockState) (token : Option Nat)
    (h : SyncMutexInv s token) (i j : Nat) (a b : LockThread)
    (ha : s.tasks[i]? = some a) (hb : s.tasks[j]? = some b)
    (hda : 0 < a.depth) (hdb : 0 < b.depth) : i = j := by
  have hia := syncMutexInv_positive_owner s token h i a ha hda
  have hjb := syncMutexInv_positive_owner s token h j b hb hdb
  exact Option.some.inj (hia.symm.trans hjb)

private theorem syncMutexInv_init (depths : List Nat)
    (hdepths : ∀ n ∈ depths, n < 2^32) : SyncMutexInv (lockInit depths) none := by
  constructor
  · intro _
    simp [lockInit, syncMutexFree]
  · intro t ht
    cases ht
  · intro t th ht
    have hm : (depths.map (fun n => ({ targetDepth := max 1 n } : LockThread)))[t]? =
        some th := ht
    obtain ⟨n, hn, he⟩ := syncMutexMappedLookup depths
      (fun n => ({ targetDepth := max 1 n } : LockThread)) t th hm
    subst th
    have hnlt : n < 2^32 := hdepths n hn
    have hmlo : 1 ≤ max 1 n := by omega
    have hmhi : max 1 n < 2^32 := by omega
    constructor
    · simp only [syncMutexBounds]
      exact ⟨hmlo, hmhi, by omega, fun _ => by omega⟩
    · simp [syncMutexOutside]

private theorem sync_mutex_set_present (ts : List LockThread) (i : Nat)
    (old new : LockThread) (hi : ts[i]? = some old) :
    (ts.set i new)[i]? = some new := by
  induction ts generalizing i with
  | nil => simp at hi
  | cons th ts ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i hi

private theorem sync_mutex_at (s : LockState) (token : Option Nat)
    (t : Nat) (old new : LockThread)
    (h : SyncMutexInv s token) (ht : s.tasks[t]? = some old)
    (hnew : syncMutexBounds new ∧
      if token = some t then syncMutexHolder s t new
      else new.depth = 0 ∧ syncMutexOutside new.pc) :
    SyncMutexInv (lockAt s t new) token := by
  refine ⟨?_, ?_, ?_⟩
  · intro hn
    exact h.free hn
  · intro i hi
    by_cases hit : i = t
    · subst i
      exact ⟨new, sync_mutex_set_present s.tasks t old new ht⟩
    · obtain ⟨th, hth⟩ := h.present i hi
      exact ⟨th, (sync_list_set_other s.tasks t i new hit).trans hth⟩
  · intro i th hi
    by_cases hit : i = t
    · subst i
      have he : th = new := sync_list_set_same s.tasks t new th hi
      subst th
      exact hnew
    · exact h.thread i th ((sync_list_set_other s.tasks t i new hit).symm.trans hi)

private theorem sync_mutex_resources (s s' : LockState) (token : Option Nat)
    (h : SyncMutexInv s token) (htasks : s'.tasks = s.tasks)
    (ho : s'.owner = s.owner) (hc : s'.count = s.count)
    (hf : (s.word = 0 ∨ s.word = 2) → (s'.word = 0 ∨ s'.word = 2))
    (hh : (s.word = 1 ∨ s.word = 3) → (s'.word = 1 ∨ s'.word = 3)) :
    SyncMutexInv s' token := by
  refine ⟨?_, ?_, ?_⟩
  · intro hn
    have hold := h.free hn
    exact ⟨ho.trans hold.1, hc.trans hold.2.1, hf hold.2.2⟩
  · intro i hi
    obtain ⟨th, hth⟩ := h.present i hi
    exact ⟨th, by simpa only [htasks] using hth⟩
  · intro i th hi
    have hold := h.thread i th (by simpa only [htasks] using hi)
    refine ⟨hold.1, ?_⟩
    by_cases hiToken : token = some i
    · have held : syncMutexHolder s i th := by
        simpa only [hiToken, if_pos] using hold.2
      simp only [hiToken, if_pos]
      refine ⟨hh held.1, ?_⟩
      simpa only [ho, hc] using held.2
    · simpa only [hiToken, reduceCtorEq, ite_false] using hold.2

private theorem sync_mutex_actor (s s' : LockState) (token nextToken : Option Nat)
    (t : Nat) (old new : LockThread)
    (h : SyncMutexInv s token) (ht : s.tasks[t]? = some old)
    (before : token = none ∨ token = some t)
    (after : nextToken = none ∨ nextToken = some t)
    (htasks : s'.tasks = s.tasks.set t new)
    (hfree : nextToken = none → syncMutexFree s')
    (hnew : syncMutexBounds new ∧
      if nextToken = some t then syncMutexHolder s' t new
      else new.depth = 0 ∧ syncMutexOutside new.pc) :
    SyncMutexInv s' nextToken := by
  refine ⟨hfree, ?_, ?_⟩
  · intro i hi
    have hit : i = t := by
      rcases after with hn | hn
      · have he : (none : Option Nat) = some i := hn.symm.trans hi
        cases he
      · exact (Option.some.inj (hn.symm.trans hi)).symm
    subst i
    refine ⟨new, ?_⟩
    simpa only [htasks] using sync_mutex_set_present s.tasks t old new ht
  · intro i th hi
    have hget : (s.tasks.set t new)[i]? = some th := by
      simpa only [htasks] using hi
    by_cases hit : i = t
    · subst i
      have he : th = new := sync_list_set_same s.tasks t new th hget
      subst th
      exact hnew
    · have hold := h.thread i th
        ((sync_list_set_other s.tasks t i new hit).symm.trans hget)
      have hOldToken : token ≠ some i := by
        intro he
        rcases before with hn | hn
        · have hf : (none : Option Nat) = some i := hn.symm.trans he
          cases hf
        · exact hit (Option.some.inj (he.symm.trans hn))
      have hNewToken : nextToken ≠ some i := by
        intro he
        rcases after with hn | hn
        · have hf : (none : Option Nat) = some i := hn.symm.trans he
          cases hf
        · exact hit (Option.some.inj (he.symm.trans hn))
      refine ⟨hold.1, ?_⟩
      simpa only [hOldToken, hNewToken, reduceCtorEq, ite_false] using hold.2

private theorem mutex_uint32_add_one (c : UInt32) (h : c.toNat + 1 < 2^32) :
    (c + 1).toNat = c.toNat + 1 := by
  rw [UInt32.toNat_add]
  change (c.toNat + 1) % 2^32 = c.toNat + 1
  exact Nat.mod_eq_of_lt h

private theorem mutex_uint32_sub_one (c : UInt32) (h : 0 < c.toNat) :
    (c - 1).toNat = c.toNat - 1 := by
  have hle : (1 : UInt32) ≤ c := by
    apply UInt32.le_iff_toNat_le.mpr
    change 1 ≤ c.toNat
    omega
  have hh := UInt32.toNat_sub_of_le c 1 hle
  simpa only [show (1 : UInt32).toNat = 1 from rfl] using hh

private theorem mutex_uint32_zero_iff (c : UInt32) :
    c = 0 ↔ c.toNat = 0 := by
  constructor
  · intro h
    subst c
    rfl
  · intro h
    apply UInt32.toNat_inj.mp
    simpa only [UInt32.toNat_zero] using h

private theorem mutex_uint32_sub_one_zero_iff (c : UInt32) (h : 0 < c.toNat) :
    c - 1 = 0 ↔ c.toNat = 1 := by
  rw [mutex_uint32_zero_iff, mutex_uint32_sub_one c h]
  omega

private theorem mutex_uint32_sub_one_zero_iff_pred (c : UInt32) (h : 0 < c.toNat) :
    c - 1 = 0 ↔ c.toNat - 1 = 0 := by
  rw [mutex_uint32_zero_iff, mutex_uint32_sub_one c h]

private theorem mutex_uint32_add_depth (c : UInt32) (depth target : Nat)
    (hc : c.toNat = depth) (hd : depth < target) (ht : target < 2^32) :
    (c + 1).toNat = depth + 1 := by
  have hb : c.toNat + 1 < 2^32 := by omega
  rw [mutex_uint32_add_one c hb, hc]

private theorem mutex_uint32_sub_depth (c : UInt32) (depth : Nat)
    (hc : c.toNat = depth) (hd : 0 < depth) :
    (c - 1).toNat = depth - 1 := by
  have hp : 0 < c.toNat := by omega
  rw [mutex_uint32_sub_one c hp, hc]

private theorem mutex_uint32_sub_depth_zero (c : UInt32) (depth : Nat)
    (hc : c.toNat = depth) (hd : 0 < depth) :
    c - 1 = 0 ↔ depth - 1 = 0 := by
  have hp : 0 < c.toNat := by omega
  rw [mutex_uint32_sub_one_zero_iff_pred c hp, hc]

private theorem sync_mutex_zero_bounds (old new : LockThread)
    (hb : syncMutexBounds old) (ht : new.targetDepth = old.targetDepth)
    (hd : new.depth = 0) : syncMutexBounds new := by
  have hlo : 1 ≤ new.targetDepth := by simpa only [ht] using hb.1
  have hhi : new.targetDepth < 2^32 := by simpa only [ht] using hb.2.1
  exact ⟨hlo, hhi, by omega, fun _ => by omega⟩

private theorem sync_mutex_outside_at (s : LockState) (token : Option Nat)
    (hs : SyncMutexInv s token) (t : Nat) (old new : LockThread)
    (hget : s.tasks[t]? = some old) (hout : token ≠ some t)
    (htarget : new.targetDepth = old.targetDepth) (hdepth : new.depth = 0)
    (hpc : syncMutexOutside new.pc) : SyncMutexInv (lockAt s t new) token := by
  apply sync_mutex_at s token t old new hs hget
  refine ⟨sync_mutex_zero_bounds old new (hs.thread t old hget).1 htarget hdepth, ?_⟩
  simpa only [if_neg hout] using (And.intro hdepth hpc)

private theorem sync_mutex_word_or_two (s : LockState) (token : Option Nat)
    (h : SyncMutexInv s token) : SyncMutexInv { s with word := s.word ||| 2 } token := by
  apply sync_mutex_resources s { s with word := s.word ||| 2 } token h rfl rfl rfl
  · intro hf
    rcases hf with hw | hw <;> simp only [hw] <;> decide
  · intro hh
    rcases hh with hw | hw <;> simp only [hw] <;> decide

private theorem sync_mutex_masked_expected (w : UInt8)
    (h : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3) : w &&& 2 = 0 ∨ w &&& 2 = 2 := by
  rcases h with hw | hw | hw | hw <;> simp only [hw] <;> decide

private theorem sync_mutex_free_expected (w : UInt8)
    (h : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3) (hl : w &&& 1 = 0) :
    w = 0 ∨ w = 2 := by
  rcases h with hw | hw | hw | hw
  · exact Or.inl hw
  · have hb : (1 : UInt8) &&& 1 = 0 := by simpa only [hw] using hl
    exact False.elim ((by decide : ¬ ((1 : UInt8) &&& 1 = 0)) hb)
  · exact Or.inr hw
  · have hb : (3 : UInt8) &&& 1 = 0 := by simpa only [hw] using hl
    exact False.elim ((by decide : ¬ ((3 : UInt8) &&& 1 = 0)) hb)

private theorem sync_mutex_park_expected (w : UInt8)
    (h : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3)
    (hl : ¬ w &&& 1 = 0) (hp : w &&& 2 = 0) : w = 1 := by
  rcases h with hw | hw | hw | hw
  · have hb : w &&& 1 = 0 := by simp only [hw]; decide
    exact False.elim (hl hb)
  · exact hw
  · have hb : w &&& 1 = 0 := by simp only [hw]; decide
    exact False.elim (hl hb)
  · have hb : (3 : UInt8) &&& 2 = 0 := by simpa only [hw] using hp
    exact False.elim ((by decide : ¬ ((3 : UInt8) &&& 2 = 0)) hb)

private theorem sync_mutex_acquire_cas (s : LockState) (token : Option Nat)
    (hs : SyncMutexInv s token) (t : Nat) (th : LockThread)
    (hget : s.tasks[t]? = some th) (hout : token ≠ some t)
    (expected : UInt8) (he : s.word = expected) (hexp : expected = 0 ∨ expected = 2) :
    SyncMutexInv (lockAt { s with word := expected ||| 1 } t
      { th with pc := .«initialize» }) (some t) := by
  have hw : s.word = 0 ∨ s.word = 2 := by simpa only [he] using hexp
  have hn : token = none := syncMutexInv_none_of_free_word s token hs hw
  have hf := hs.free hn
  have hz : th.depth = 0 := by
    have hh : th.depth = 0 ∧ syncMutexOutside th.pc := by
      simpa only [if_neg hout] using (hs.thread t th hget).2
    exact hh.1
  apply sync_mutex_actor s
    (lockAt { s with word := expected ||| 1 } t { th with pc := .«initialize» })
    token (some t) t th { th with pc := .«initialize» } hs hget
    (Or.inl hn) (Or.inr rfl) rfl
  · intro hbad
    cases hbad
  · refine ⟨sync_mutex_zero_bounds th { th with pc := .«initialize» }
        (hs.thread t th hget).1 rfl hz, ?_⟩
    simp only [if_pos rfl]
    change ((expected ||| 1) = 1 ∨ (expected ||| 1) = 3) ∧
      th.depth = 0 ∧ s.owner = none ∧ s.count = 0
    refine ⟨?_, hz, hf.1, hf.2.1⟩
    rcases hexp with hx | hx <;> simp only [hx] <;> decide

private theorem syncMutexInv_step_outside (s : LockState) (token : Option Nat)
    (hs : SyncMutexInv s token) (t : Nat) (th : LockThread)
    (hget : s.tasks[t]? = some th) (hout : token ≠ some t) :
    ∃ token', SyncMutexInv (lockStep t s) token' := by
  have hb := (hs.thread t th hget).1
  have ho : th.depth = 0 ∧ syncMutexOutside th.pc := by
    simpa only [if_neg hout] using (hs.thread t th hget).2
  have hw := syncMutexInv_word s token hs
  cases hpc : th.pc with
  | entry =>
    have hown := syncMutexInv_owner_ne s token hs t hout
    refine ⟨token, ?_⟩
    simpa [lockStep, hget, hpc, hown] using
      sync_mutex_outside_at s token hs t th { th with pc := .fastRead }
        hget hout rfl ho.1 (by trivial)
  | fastRead =>
    refine ⟨token, ?_⟩
    simpa [lockStep, hget, hpc] using
      sync_mutex_outside_at s token hs t th { th with pc := .fastCAS (s.word &&& 2) }
        hget hout rfl ho.1 (sync_mutex_masked_expected s.word hw)
  | fastCAS expected =>
    have hx : expected = 0 ∨ expected = 2 := by simpa [syncMutexOutside, hpc] using ho.2
    by_cases he : s.word = expected
    · refine ⟨some t, ?_⟩
      simpa [lockStep, hget, hpc, he] using
        sync_mutex_acquire_cas s token hs t th hget hout expected he hx
    · refine ⟨token, ?_⟩
      simpa [lockStep, hget, hpc, he] using
        sync_mutex_outside_at s token hs t th { th with pc := .slowRead }
          hget hout rfl ho.1 (by trivial)
  | «initialize» => exact False.elim (by simpa [syncMutexOutside, hpc] using ho.2)
  | publish => exact False.elim (by simpa [syncMutexOutside, hpc] using ho.2)
  | holding => exact False.elim (by simpa [syncMutexOutside, hpc] using ho.2)
  | releaseCheck => exact False.elim (by simpa [syncMutexOutside, hpc] using ho.2)
  | decrement => exact False.elim (by simpa [syncMutexOutside, hpc] using ho.2)
  | clearOwner => exact False.elim (by simpa [syncMutexOutside, hpc] using ho.2)
  | unlockCAS => exact False.elim (by simpa [syncMutexOutside, hpc] using ho.2)
  | unlockGuard => exact False.elim (by simpa [syncMutexOutside, hpc] using ho.2)
  | notifyClaim => exact False.elim (by simpa [syncMutexOutside, hpc] using ho.2)
  | notifySchedule w => exact False.elim (by simpa [syncMutexOutside, hpc] using ho.2)
  | unlockFlag => exact False.elim (by simpa [syncMutexOutside, hpc] using ho.2)
  | unlockGuardRelease =>
    by_cases hg : s.guard = some t
    · have hr := sync_mutex_resources s { s with guard := none } token hs
        rfl rfl rfl (fun h => h) (fun h => h)
      refine ⟨token, ?_⟩
      simpa [lockStep, hget, hpc, hg] using
        sync_mutex_outside_at { s with guard := none } token hr t th
          { th with pc := .releaseAgain } hget hout rfl ho.1 (by trivial)
    · exact ⟨token, by simpa [lockStep, hget, hpc, hg] using hs⟩
  | releaseAgain =>
    refine ⟨token, ?_⟩
    simpa [lockStep, hget, hpc, ho.1] using
      sync_mutex_outside_at s token hs t th { th with pc := .done }
        hget hout rfl ho.1 (by trivial)
  | slowRead =>
    by_cases hl : s.word &&& 1 = 0
    · refine ⟨token, ?_⟩
      simpa [lockStep, hget, hpc, hl] using
        sync_mutex_outside_at s token hs t th { th with pc := .slowCAS s.word }
          hget hout rfl ho.1 (sync_mutex_free_expected s.word hw hl)
    · by_cases hk : s.word &&& 2 = 0
      · by_cases hi : th.iteration ≤ 40
        · refine ⟨token, ?_⟩
          simpa [lockStep, hget, hpc, hl, hk, hi] using
            sync_mutex_outside_at s token hs t th { th with pc := .spin }
              hget hout rfl ho.1 (by trivial)
        · refine ⟨token, ?_⟩
          simpa [lockStep, hget, hpc, hl, hk, hi] using
            sync_mutex_outside_at s token hs t th { th with pc := .parkCAS s.word }
              hget hout rfl ho.1 (sync_mutex_park_expected s.word hw hl hk)
      · refine ⟨token, ?_⟩
        simpa [lockStep, hget, hpc, hl, hk] using
          sync_mutex_outside_at s token hs t th { th with pc := .parkGuard }
            hget hout rfl ho.1 (by trivial)
  | slowCAS expected =>
    have hx : expected = 0 ∨ expected = 2 := by simpa [syncMutexOutside, hpc] using ho.2
    by_cases he : s.word = expected
    · refine ⟨some t, ?_⟩
      simpa [lockStep, hget, hpc, he] using
        sync_mutex_acquire_cas s token hs t th hget hout expected he hx
    · refine ⟨token, ?_⟩
      simpa [lockStep, hget, hpc, he] using
        sync_mutex_outside_at s token hs t th { th with pc := .slowRead }
          hget hout rfl ho.1 (by trivial)
  | spin =>
    refine ⟨token, ?_⟩
    simpa [lockStep, hget, hpc] using
      sync_mutex_outside_at s token hs t th { th with pc := .slowRead, iteration := th.iteration + 1 }
        hget hout rfl ho.1 (by trivial)
  | parkCAS expected =>
    by_cases he : s.word = expected
    · subst expected
      have hr := sync_mutex_word_or_two s token hs
      refine ⟨token, ?_⟩
      simpa [lockStep, hget, hpc] using
        sync_mutex_outside_at { s with word := s.word ||| 2 } token hr t th
          { th with pc := .parkGuard } hget hout rfl ho.1 (by trivial)
    · refine ⟨token, ?_⟩
      simpa [lockStep, hget, hpc, he] using
        sync_mutex_outside_at s token hs t th { th with pc := .parkGuard }
          hget hout rfl ho.1 (by trivial)
  | parkGuard =>
    by_cases hg : s.guard = none
    · have hr := sync_mutex_resources s { s with guard := some t } token hs
        rfl rfl rfl (fun h => h) (fun h => h)
      refine ⟨token, ?_⟩
      simpa [lockStep, hget, hpc, hg] using
        sync_mutex_outside_at { s with guard := some t } token hr t th
          { th with pc := .parkCheck } hget hout rfl ho.1 (by trivial)
    · exact ⟨token, by simpa [lockStep, hget, hpc, hg] using hs⟩
  | parkCheck =>
    by_cases hg : s.guard = some t
    · by_cases hw3 : s.word = 3
      · refine ⟨token, ?_⟩
        simpa [lockStep, hget, hpc, hg, hw3] using
          sync_mutex_outside_at s token hs t th { th with pc := .parkEnqueue }
            hget hout rfl ho.1 (by trivial)
      · have hr := sync_mutex_resources s { s with guard := none } token hs
          rfl rfl rfl (fun h => h) (fun h => h)
        refine ⟨token, ?_⟩
        simpa [lockStep, hget, hpc, hg, hw3] using
          sync_mutex_outside_at { s with guard := none } token hr t th
            { th with pc := .slowRead } hget hout rfl ho.1 (by trivial)
    · exact ⟨token, by simpa [lockStep, hget, hpc, hg] using hs⟩
  | parkEnqueue =>
    by_cases hg : s.guard = some t
    · have hr := sync_mutex_resources s { s with queue := s.queue ++ [t] } token hs
        rfl rfl rfl (fun h => h) (fun h => h)
      refine ⟨token, ?_⟩
      simpa [lockStep, hget, hpc, hg] using
        sync_mutex_outside_at { s with queue := s.queue ++ [t] } token hr t th
          { th with pc := .parkRelease } hget hout rfl ho.1 (by trivial)
    · exact ⟨token, by simpa [lockStep, hget, hpc, hg] using hs⟩
  | parkRelease =>
    by_cases hg : s.guard = some t
    · have hr := sync_mutex_resources s { s with guard := none } token hs
        rfl rfl rfl (fun h => h) (fun h => h)
      refine ⟨token, ?_⟩
      simpa [lockStep, hget, hpc, hg] using
        sync_mutex_outside_at { s with guard := none } token hr t th
          { th with pc := .waiting } hget hout rfl ho.1 (by trivial)
    · exact ⟨token, by simpa [lockStep, hget, hpc, hg] using hs⟩
  | waiting => exact ⟨token, by simpa [lockStep, hget, hpc] using hs⟩
  | done => exact ⟨token, by simpa [lockStep, hget, hpc] using hs⟩
  | error => exact ⟨token, by simpa [lockStep, hget, hpc] using hs⟩

private theorem syncMutex_set_overwrite (xs : List LockThread) (i : Nat)
    (a b : LockThread) : (xs.set i a).set i b = xs.set i b := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => simpa using congrArg (List.cons x) (ih i)

private theorem syncMutex_actor_held (s s' : LockState) (t : Nat)
    (old new : LockThread) (hs : SyncMutexInv s (some t))
    (hget : s.tasks[t]? = some old) (htasks : s'.tasks = s.tasks.set t new)
    (hb : syncMutexBounds new) (hv : syncMutexHolder s' t new) :
    SyncMutexInv s' (some t) := by
  apply sync_mutex_actor s s' (some t) (some t) t old new hs hget
    (Or.inr rfl) (Or.inr rfl) htasks
  · intro h
    cases h
  · exact ⟨hb, by simpa using hv⟩

private theorem syncMutex_actor_free (s s' : LockState) (t : Nat)
    (old new : LockThread) (hs : SyncMutexInv s (some t))
    (hget : s.tasks[t]? = some old) (htasks : s'.tasks = s.tasks.set t new)
    (hb : syncMutexBounds new) (hf : syncMutexFree s')
    (hd : new.depth = 0) (hp : syncMutexOutside new.pc) :
    SyncMutexInv s' none := by
  apply sync_mutex_actor s s' (some t) none t old new hs hget
    (Or.inr rfl) (Or.inl rfl) htasks
  · intro _
    exact hf
  · exact ⟨hb, by simpa using And.intro hd hp⟩

private theorem syncMutexInv_step_holder (s : LockState) (t : Nat)
    (hs : SyncMutexInv s (some t)) (th : LockThread)
    (hget : s.tasks[t]? = some th) :
    ∃ token', SyncMutexInv (lockStep t s) token' := by
  have hb := (hs.thread t th hget).1
  have hv : syncMutexHolder s t th := by simpa using (hs.thread t th hget).2
  cases hpc : th.pc <;> simp [syncMutexHolder, hpc] at hv
  case entry =>
    have hd : th.depth < th.targetDepth := hb.2.2.2 hpc
    have hc := mutex_uint32_add_depth s.count th.depth th.targetDepth
      hv.2.2.2 hd hb.2.1
    have ho := hv.2.2.1
    refine ⟨some t, ?_⟩
    simp only [lockStep, hget, hpc, ho, if_pos]
    apply syncMutex_actor_held s _ t th _ hs hget rfl
    · exact ⟨hb.1, hb.2.1, by dsimp; omega, by simp⟩
    · refine ⟨hv.1, ?_, rfl, hc⟩
      dsimp
      omega
  case «initialize» =>
    refine ⟨some t, ?_⟩
    simp only [lockStep, hget, hpc]
    apply syncMutex_actor_held s _ t th _ hs hget rfl
    · exact ⟨hb.1, hb.2.1, hb.2.2.1, by simp⟩
    · exact ⟨hv.1, hv.2.1, hv.2.2.1, rfl⟩
  case publish =>
    have hc : s.count.toNat = th.depth + 1 := by
      rw [hv.2.2.2, hv.2.1] <;> rfl
    refine ⟨some t, ?_⟩
    simp only [lockStep, hget, hpc]
    apply syncMutex_actor_held s _ t th _ hs hget rfl
    · exact ⟨hb.1, hb.2.1, by have hp := hb.1; rw [hv.2.1]; exact hp, by simp⟩
    · exact ⟨hv.1, by dsimp; omega, rfl, hc⟩
  case holding =>
    by_cases hd : th.depth < th.targetDepth
    · refine ⟨some t, ?_⟩
      simp only [lockStep, hget, hpc, hd, if_pos]
      apply syncMutex_actor_held s _ t th _ hs hget rfl
      · exact ⟨hb.1, hb.2.1, hb.2.2.1, fun _ => hd⟩
      · exact hv
    · refine ⟨some t, ?_⟩
      simp only [lockStep, hget, hpc, hd, if_neg]
      apply syncMutex_actor_held s _ t th _ hs hget rfl
      · exact ⟨hb.1, hb.2.1, hb.2.2.1, by simp⟩
      · exact hv
  case releaseCheck =>
    have ho := hv.2.2.1
    refine ⟨some t, ?_⟩
    simp only [lockStep, hget, hpc, ho, if_pos]
    apply syncMutex_actor_held s _ t th _ hs hget rfl
    · exact ⟨hb.1, hb.2.1, hb.2.2.1, by simp⟩
    · exact hv
  case decrement =>
    have hc := mutex_uint32_sub_depth s.count th.depth hv.2.2.2 hv.2.1
    have hziff := mutex_uint32_sub_depth_zero s.count th.depth hv.2.2.2 hv.2.1
    by_cases hz : s.count - 1 = 0
    · have hd : th.depth - 1 = 0 := hziff.mp hz
      refine ⟨some t, ?_⟩
      simp only [lockStep, hget, hpc, hz, if_pos]
      apply syncMutex_actor_held s _ t th _ hs hget rfl
      · exact ⟨hb.1, hb.2.1, by exact Nat.le_trans (Nat.sub_le _ _) hb.2.2.1, by simp⟩
      · exact ⟨hv.1, hd, hv.2.2.1, rfl⟩
    · have hd : 0 < th.depth - 1 := by
        have hn : th.depth - 1 ≠ 0 := fun h => hz (hziff.mpr h)
        omega
      refine ⟨some t, ?_⟩
      simp only [lockStep, hget, hpc, hz, if_neg]
      apply syncMutex_actor_held s _ t th _ hs hget rfl
      · exact ⟨hb.1, hb.2.1, by exact Nat.le_trans (Nat.sub_le _ _) hb.2.2.1, by simp⟩
      · exact ⟨hv.1, hd, hv.2.2.1, hc⟩
  case clearOwner =>
    refine ⟨some t, ?_⟩
    simp only [lockStep, hget, hpc]
    apply syncMutex_actor_held s _ t th _ hs hget rfl
    · exact ⟨hb.1, hb.2.1, hb.2.2.1, by simp⟩
    · exact ⟨hv.1, hv.2.1, rfl, hv.2.2.2⟩
  case unlockCAS =>
    by_cases hw : s.word = 1
    · refine ⟨none, ?_⟩
      simp only [lockStep, hget, hpc, hw, if_pos]
      apply syncMutex_actor_free s _ t th _ hs hget rfl
      · exact ⟨hb.1, hb.2.1, hb.2.2.1, by simp⟩
      · exact ⟨hv.2.2.1, hv.2.2.2, Or.inl rfl⟩
      · exact hv.2.1
      · trivial
    · refine ⟨some t, ?_⟩
      simp only [lockStep, hget, hpc, hw, if_neg]
      apply syncMutex_actor_held s _ t th _ hs hget rfl
      · exact ⟨hb.1, hb.2.1, hb.2.2.1, by simp⟩
      · exact hv
  case unlockGuard =>
    by_cases hg : s.guard.isNone = true
    · refine ⟨some t, ?_⟩
      simp only [lockStep, hget, hpc, hg, if_pos]
      apply syncMutex_actor_held s _ t th _ hs hget rfl
      · exact ⟨hb.1, hb.2.1, hb.2.2.1, by simp⟩
      · exact hv
    · exact ⟨some t, by simpa [lockStep, hget, hpc, hg] using hs⟩
  case notifyClaim =>
    by_cases hg : s.guard = some t
    · cases hq : s.queue with
      | nil =>
        refine ⟨some t, ?_⟩
        simp only [lockStep, hget, hpc, hg, if_pos, hq]
        apply syncMutex_actor_held s _ t th _ hs hget rfl
        · exact ⟨hb.1, hb.2.1, hb.2.2.1, by simp⟩
        · exact hv
      | cons w rest =>
        refine ⟨some t, ?_⟩
        simp only [lockStep, hget, hpc, hg, if_pos, hq]
        apply syncMutex_actor_held s _ t th _ hs hget rfl
        · exact ⟨hb.1, hb.2.1, hb.2.2.1, by simp⟩
        · exact hv
    · exact ⟨some t, by simpa [lockStep, hget, hpc, hg] using hs⟩
  case notifySchedule w =>
    by_cases hg : s.guard = some t
    · cases hwget : s.tasks[w]? with
      | none => exact ⟨some t, by simpa [lockStep, hget, hpc, hg, hwget] using hs⟩
      | some wt =>
        by_cases hwt : w = t
        · subst w
          refine ⟨some t, ?_⟩
          simp only [lockStep, hget, hpc, hg, if_pos, hwget]
          apply syncMutex_actor_held s _ t th { th with pc := .unlockFlag } hs hget
          · simp [lockAt, syncMutex_set_overwrite]
          · exact ⟨hb.1, hb.2.1, hb.2.2.1, by simp⟩
          · exact hv
        · have htw : (some t : Option Nat) ≠ some w := by
            intro he
            exact hwt (Option.some.inj he).symm
          have hwb := (hs.thread w wt hwget).1
          have hwv : wt.depth = 0 ∧ syncMutexOutside wt.pc := by
            simpa [htw] using (hs.thread w wt hwget).2
          let newWaiter : LockThread := { wt with pc := .slowRead, iteration := 1 }
          have hwb' : syncMutexBounds newWaiter :=
            ⟨hwb.1, hwb.2.1, hwb.2.2.1, by simp [newWaiter]⟩
          have hwi : SyncMutexInv (lockAt s w newWaiter) (some t) := by
            apply sync_mutex_at s (some t) w wt newWaiter hs hwget
            refine ⟨hwb', ?_⟩
            simpa [htw, newWaiter, syncMutexOutside] using hwv.1
          have hget' : (lockAt s w newWaiter).tasks[t]? = some th := by
            exact (sync_list_set_other s.tasks w t newWaiter (Ne.symm hwt)).trans hget
          have hfinal : SyncMutexInv
              (lockAt (lockAt s w newWaiter) t { th with pc := .unlockFlag }) (some t) := by
            apply sync_mutex_at (lockAt s w newWaiter) (some t) t th
              { th with pc := .unlockFlag } hwi hget'
            refine ⟨⟨hb.1, hb.2.1, hb.2.2.1, by simp⟩, ?_⟩
            simpa [syncMutexHolder, lockAt] using hv
          exact ⟨some t, by simpa [lockStep, hget, hpc, hg, hwget, newWaiter] using hfinal⟩
    · exact ⟨some t, by simpa [lockStep, hget, hpc, hg] using hs⟩
  case unlockFlag =>
    by_cases hg : s.guard = some t
    · refine ⟨none, ?_⟩
      simp only [lockStep, hget, hpc, hg, if_pos]
      apply syncMutex_actor_free s _ t th _ hs hget rfl
      · exact ⟨hb.1, hb.2.1, hb.2.2.1, by simp⟩
      · refine ⟨hv.2.2.1, hv.2.2.2, ?_⟩
        cases hq : s.queue.isEmpty <;> simp [hq, lockAt]
      · exact hv.2.1
      · trivial
    · exact ⟨some t, by simpa [lockStep, hget, hpc, hg] using hs⟩
  case releaseAgain =>
    have hd : th.depth ≠ 0 := by omega
    refine ⟨some t, ?_⟩
    simp only [lockStep, hget, hpc, hd, if_neg]
    apply syncMutex_actor_held s _ t th _ hs hget rfl
    · exact ⟨hb.1, hb.2.1, hb.2.2.1, by simp⟩
    · exact hv

private theorem syncMutexInv_step (s : LockState) (token : Option Nat)
    (hs : SyncMutexInv s token) (t : Nat) :
    ∃ token', SyncMutexInv (lockStep t s) token' := by
  cases hget : s.tasks[t]? with
  | none => exact ⟨token, by simpa [lockStep, hget] using hs⟩
  | some th =>
    by_cases ht : token = some t
    · subst token
      exact syncMutexInv_step_holder s t hs th hget
    · exact syncMutexInv_step_outside s token hs t th hget ht

private theorem syncMutexInv_run (s : LockState) (sched : List Nat)
    (token : Option Nat) (hs : SyncMutexInv s token) :
    ∃ token', SyncMutexInv (run lockStep sched s) token' := by
  induction sched generalizing s token with
  | nil => exact ⟨token, hs⟩
  | cons t rest ih =>
    obtain ⟨next, hn⟩ := syncMutexInv_step s token hs t
    exact ih (lockStep t s) next hn

private theorem syncMutex_bounded (depths : List Nat)
    (hd : ∀ n ∈ depths, n < 2^32) (sched : List Nat)
    (i j : Nat) (a b : LockThread)
    (ha : (run lockStep sched (lockInit depths)).tasks[i]? = some a)
    (hb : (run lockStep sched (lockInit depths)).tasks[j]? = some b)
    (hda : 0 < a.depth) (hdb : 0 < b.depth) : i = j := by
  obtain ⟨token, hs⟩ := syncMutexInv_run (lockInit depths) sched none
    (syncMutexInv_init depths hd)
  exact syncMutexInv_excludes (run lockStep sched (lockInit depths)) token hs
    i j a b ha hb hda hdb

/-- For Nat inputs, the displayed bounds are the unfolded predicate
`JuliaLean.Reasonable.ReasonableInt (n : Int)`. Output states stay unrestricted. -/
def EventReturnBoundReasonable : Prop :=
  ∀ (programs : List EventProgram) (sched : List Nat),
    programs.length ≤ 2^31 → sched.length ≤ 2^31 →
    (∀ t ∈ sched, t ≤ 2^31) →
    let s := run eventStep sched (eventInit true programs)
    eventReturns programs s ≤ s.signals

theorem EventReturnBoundReasonable_weaken : EventReturnBound → EventReturnBoundReasonable := by
  intro h programs sched _ _ _
  apply h programs sched

def EventNoLostWakeReasonable : Prop :=
  ∀ (auto : Bool) (programs : List EventProgram) (sched : List Nat),
    programs.length ≤ 2^31 → sched.length ≤ 2^31 →
    (∀ t ∈ sched, t ≤ 2^31) →
    let s := run eventStep sched (eventInit auto programs)
    s.guard = none → s.signalled = true → s.queue = []

theorem EventNoLostWakeReasonable_weaken : EventNoLostWake → EventNoLostWakeReasonable := by
  intro h auto programs sched _ _ _
  apply h auto programs sched

def LockMutualExclusionReasonable : Prop :=
  ∀ (depths : List Nat), depths.length ≤ 2^31 →
    (∀ n ∈ depths, n ≤ 2^31) →
    ∀ (sched : List Nat), sched.length ≤ 2^31 →
    (∀ t ∈ sched, t ≤ 2^31) →
    ∀ (i j : Nat) (a b : LockThread), i ≤ 2^31 → j ≤ 2^31 →
    (run lockStep sched (lockInit depths)).tasks[i]? = some a →
    (run lockStep sched (lockInit depths)).tasks[j]? = some b →
    0 < a.depth → 0 < b.depth → i = j

theorem LockMutualExclusionReasonable_weaken :
    LockMutualExclusion → LockMutualExclusionReasonable := by
  intro h depths _ _ sched _ _ i j a b _ _ ha hb hda hdb
  apply h depths sched i j a b
  · apply ha
  · apply hb
  · apply hda
  · apply hdb

def LockMutualExclusionBelowWordBoundReasonable : Prop :=
  ∀ (depths : List Nat), depths.length ≤ 2^31 →
    (∀ n ∈ depths, n ≤ 2^31) → (∀ n ∈ depths, n < 2^32) →
    ∀ (sched : List Nat), sched.length ≤ 2^31 →
    (∀ t ∈ sched, t ≤ 2^31) →
    ∀ (i j : Nat) (a b : LockThread), i ≤ 2^31 → j ≤ 2^31 →
    (run lockStep sched (lockInit depths)).tasks[i]? = some a →
    (run lockStep sched (lockInit depths)).tasks[j]? = some b →
    0 < a.depth → 0 < b.depth → i = j

theorem LockMutualExclusionBelowWordBoundReasonable_weaken :
    LockMutualExclusionBelowWordBound → LockMutualExclusionBelowWordBoundReasonable := by
  intro h depths _ _ hd sched _ _ i j a b _ _ ha hb hda hdb
  apply h depths hd sched i j a b
  · apply ha
  · apply hb
  · apply hda
  · apply hdb

def LockParkedBitReasonable : Prop :=
  ∀ (depths sched : List Nat), depths.length ≤ 2^31 →
    (∀ n ∈ depths, n ≤ 2^31) → sched.length ≤ 2^31 →
    (∀ t ∈ sched, t ≤ 2^31) →
    let s := run lockStep sched (lockInit depths)
    s.queue ≠ [] → s.word &&& 2 = 2

theorem LockParkedBitReasonable_weaken : LockParkedBit → LockParkedBitReasonable := by
  intro h depths sched _ _ _ _
  apply h depths sched

theorem EventNoLostWakeReasonable_proven : EventNoLostWakeReasonable := by
  intro auto programs sched _ _ _ s hg hs
  have h := sync_signal_run (eventInit auto programs) sched (sync_signal_init auto programs)
  exact (h hs).1 hg

theorem LockParkedBitReasonable_proven : LockParkedBitReasonable := by
  intro depths sched _ _ _ _ s hq
  have h := sync_park_run (lockInit depths) sched (sync_park_init depths)
  rcases h.2.1 hq with hw | hw
  · exact congrArg (fun w : UInt8 => w &&& 2) hw |>.trans (by decide)
  · exact congrArg (fun w : UInt8 => w &&& 2) hw |>.trans (by decide)

theorem EventReturnBoundReasonable_proven : EventReturnBoundReasonable := by
  intro programs sched _ _ _
  exact event_return_bound_all programs sched

theorem LockMutualExclusionReasonable_proven : LockMutualExclusionReasonable := by
  intro depths _ hd sched _ _ i j a b _ _ ha hb hda hdb
  have hd' : ∀ n ∈ depths, n < 2^32 := by
    intro n hn
    have h := hd n hn
    omega
  exact syncMutex_bounded depths hd' sched i j a b ha hb hda hdb

theorem LockMutualExclusionBelowWordBoundReasonable_proven :
    LockMutualExclusionBelowWordBoundReasonable := by
  intro depths _ _ hd sched _ _ i j a b _ _ ha hb hda hdb
  exact syncMutex_bounded depths hd sched i j a b ha hb hda hdb

theorem EventNoLostWake_proven : EventNoLostWake := by
  intro auto programs sched s hg hs
  have h := sync_signal_run (eventInit auto programs) sched (sync_signal_init auto programs)
  exact (h hs).1 hg

theorem LockParkedBit_proven : LockParkedBit := by
  intro depths sched s hq
  have h := sync_park_run (lockInit depths) sched (sync_park_init depths)
  rcases h.2.1 hq with hw | hw <;> exact (congrArg (fun w : UInt8 => w &&& 2) hw).trans (by decide)

theorem EventReturnBound_proven : EventReturnBound := by
  intro programs sched
  exact event_return_bound_all programs sched

theorem LockMutualExclusionBelowWordBound_proven : LockMutualExclusionBelowWordBound := by
  intro depths hd sched i j a b ha hb hda hdb
  exact syncMutex_bounded depths hd sched i j a b ha hb hda hdb

/-- This witness lies outside the reasonable tier: its initial nesting request
is `2^32 + 1`. The loop prefix is proved by induction, not expanded. -/

theorem LockMutualExclusion_refuted : ¬ LockMutualExclusion := by
  intro h
  let a : LockThread :=
    { pc := .releaseAgain, targetDepth := 2^32 + 1, depth := 2^32 }
  let b : LockThread := { pc := .holding, targetDepth := 1, depth := 1 }
  have ha : (run lockStep SyncOverflowSchedule (lockInit [2^32 + 1, 1])).tasks[0]? = some a := by
    rw [sync_overflow_run] <;> rfl
  have hb : (run lockStep SyncOverflowSchedule (lockInit [2^32 + 1, 1])).tasks[1]? = some b := by
    rw [sync_overflow_run] <;> rfl
  have hda : 0 < a.depth := by
    change 0 < 2^32
    omega
  have hdb : 0 < b.depth := by
    change 0 < 1
    omega
  have he : (0 : Nat) = 1 := h [2^32 + 1, 1] SyncOverflowSchedule 0 1 a b ha hb hda hdb
  cases he

def entries : List JuliaLean.Registry.Entry := [
  { id := "extbase-event-autoreset-budget", juliaFile := "base/lock.jl",
    juliaFns := ["Event", "wait(::Event)", "notify(::Event)", "reset(::Event)"],
    statement := "Each autoreset notification releases at most one wait under arbitrary finite interleavings.",
    source := "base/lock.jl:690-691", status := .proven,
    prop := ``EventAtMostOne, thm := some ``event_at_most_one,
    notes := "Release means atomic signal consumption or successful waiter claim. Cancellation/runtime and actual-return refinement remain open." },
  { id := "extbase-semaphore-capacity", juliaFile := "base/lock.jl",
    juliaFns := ["Semaphore", "acquire", "release"],
    statement := "Semaphore count never exceeds capacity and equals acquisitions minus matched releases.",
    source := "base/lock.jl:558-560", status := .proven,
    prop := ``SemaphoreBound, thm := some ``semaphore_bound, notes := "Source Int capacity is positive and representable; cancellation refinement remains open." },
  { id := "extbase-semaphore-int-range", juliaFile := "base/lock.jl",
    juliaFns := ["Semaphore", "acquire", "release"],
    statement := "Positive signed-64-bit capacity bounds every source counter update, preventing count overflow.",
    source := "base/lock.jl:565-570,578-597,669-679", status := .proven,
    prop := ``SemaphoreIntRange, thm := some ``semaphore_int_range },
  { id := "extbase-event-return-bound", juliaFile := "base/lock.jl",
    rprop := some ``EventReturnBoundReasonable,
    rweaken := some ``EventReturnBoundReasonable_weaken,
    rstatus := .proven,
    rthm := some ``EventReturnBoundReasonable_proven,
    juliaFns := ["wait(::Event)", "notify(::Event)"],
    statement := "Actual autoreset wait returns do not outnumber notifications.",
    source := "base/lock.jl:690-691", status := .proven, prop := ``EventReturnBound,
    thm := some ``EventReturnBound_proven,
    notes := "Every completed autoreset wait has a notification authorization, including waiters claimed before scheduling." },
  { id := "extbase-event-no-lost-wake", juliaFile := "base/lock.jl",
    rprop := some ``EventNoLostWakeReasonable,
    rweaken := some ``EventNoLostWakeReasonable_weaken,
    rstatus := .proven,
    rthm := some ``EventNoLostWakeReasonable_proven,
    juliaFns := ["wait(::Event)", "notify(::Event)", "reset(::Event)"],
    statement := "A stored signal and an idle condition guard imply no forgotten parked waiter.",
    source := "base/lock.jl:685-691,708-747", status := .proven, prop := ``EventNoLostWake,
    thm := some ``EventNoLostWake_proven,
    notes := "A stored signal and an unattended guard imply an empty wait queue." },
  { id := "extbase-lock-cas-exclusion", juliaFile := "base/lock.jl",
    juliaFns := ["_trylock", "lock"],
    statement := "An acquiring CAS cannot match a lock-free expectation while a previous winner's LOCKED_BIT remains set.",
    source := "base/lock.jl:173-184,206-218", status := .proven,
    prop := ``LockCASExclusion, thm := some ``lock_cas_exclusion,
    notes := "Covers the CAS-to-owner-publication interval; full logical ownership correspondence remains open." },
  { id := "extbase-lock-mutual-exclusion", juliaFile := "base/lock.jl",
    rprop := some ``LockMutualExclusionReasonable,
    rweaken := some ``LockMutualExclusionReasonable_weaken,
    rstatus := .proven,
    rthm := some ``LockMutualExclusionReasonable_proven,
    juliaFns := ["ReentrantLock", "lock", "trylock", "unlock"],
    statement := "Distinct tasks cannot simultaneously hold outstanding logical acquisitions, for arbitrary recursion depths.",
    source := "base/lock.jl:20-32,50-75,165-257,315-348", status := .todo,
    prop := ``LockMutualExclusion,
    notes := "The UInt32 nesting counter wraps; the full refutation has a runtime witness and awaits a bug record." },
  { id := "extbase-lock-mutual-exclusion-bounded-recursion", juliaFile := "base/lock.jl",
    rprop := some ``LockMutualExclusionBelowWordBoundReasonable,
    rweaken := some ``LockMutualExclusionBelowWordBoundReasonable_weaken,
    rstatus := .proven,
    rthm := some ``LockMutualExclusionBelowWordBoundReasonable_proven,
    juliaFns := ["ReentrantLock", "lock", "trylock", "unlock"],
    statement := "Mutual exclusion holds when every requested nesting depth is below 2^32.",
    source := "base/lock.jl:20-32,50-75,165-257,315-348", status := .proven,
    prop := ``LockMutualExclusionBelowWordBound,
    thm := some ``LockMutualExclusionBelowWordBound_proven,
    notes := "A unique acquisition token tracks each source phase under the recursion bound." },
  { id := "extbase-lock-parked-bit", juliaFile := "base/lock.jl",
    rprop := some ``LockParkedBitReasonable,
    rweaken := some ``LockParkedBitReasonable_weaken,
    rstatus := .proven,
    rthm := some ``LockParkedBitReasonable_proven,
    juliaFns := ["lock", "unlock"],
    statement := "Nonempty lock wait queues retain PARKED_BIT.",
    source := "base/lock.jl:66-74,238-253,328-341", status := .proven,
    prop := ``LockParkedBit,
    thm := some ``LockParkedBit_proven,
    notes := "The final guarded check makes queue insertion preserve PARKED_BIT." }
]

end JuliaLean.Interleave.ExtBase.Sync
