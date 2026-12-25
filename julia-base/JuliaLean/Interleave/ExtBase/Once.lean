import JuliaLean.Interleave.Core
import JuliaLean.Registry.Types
import JuliaLean.Reasonable
import Std

/-!
Once wrappers at Julia f755f49a9e41380d7da126b3c1db9fe7f83dd027.

Task and value numbers are identities, not Julia integer arithmetic. Each
initializer is an open callback: an enter transition starts it and a finish
transition supplies its value or its exception. Calls can interleave while a
callback is active. A task may recursively call its own wrapper. The process
lock is task-owned, so a different task blocks but the owner may reenter.

This file models ordinary execution after compilation, with well-typed process
initializer values and arbitrary initializer exceptions. Precompile field
replacement has no runtime data effect in this domain. Task-local IdDict dictionaries
are represented by their callback `get!` interface: a missing key invokes the
callback, a thrown callback does not insert, and a returned value is inserted
before the wrapper's final type assertion. The model does not include the
dictionary implementation, so that interface is a stated refinement boundary.

The imported lock protocol uses an unbounded recursion depth; Julia stores its
count in UInt32. Refinement therefore stops before recursion-count overflow.
The two-level counterexample and the nonrecursive cases do not approach it.
Protected instructions between callbacks are grouped into a transition. An
outer callback remains active after an inner callback publishes Hasrun, so
fast readers during that interval are represented. Precise instruction-level
weak-memory and result-store/return refinement remain open.
-/

namespace JuliaLean.Interleave.ExtBase.Once

open JuliaLean.Interleave

/-- Wrapper errors retain their Julia class: previousFailure/invalidState are
ErrorException, typeAssertion is TypeError, inexactConversion is InexactError,
and concurrencyViolation is ConcurrencyViolationError. The initializer case
labels an arbitrary exception object by identity. -/
inductive Error where
  | initializer (identity : Nat)
  | previousFailure
  | typeAssertion
  | inexactConversion
  | invalidState
  | concurrencyViolation
  deriving DecidableEq, BEq, Repr, Inhabited

deriving instance DecidableEq for Except

abbrev Outcome := Except Error Nat

/-
base/lock.jl:765-768.
const PerStateInitial       = 0x00
const PerStateHasrun        = 0x01
const PerStateErrored       = 0x02
const PerStateConcurrent    = 0x03
-/
inductive PerState where
  | initial
  | hasrun
  | errored
  | concurrent
  deriving DecidableEq, BEq, Repr, Inhabited

/-
base/lock.jl:801-812.
mutable struct OncePerProcess{T, F} <: Function
    value::Union{Nothing,T}
    @atomic state::UInt8 # 0=initial, 1=hasrun, 2=error
    @atomic allow_compile_time::Bool
    const initializer::F
    const lock::ReentrantLock

    function OncePerProcess{T,F}(initializer::F) where {T, F}
        once = new{T,F}(nothing, PerStateInitial, true, initializer, ReentrantLock())
        return once
    end
end
-/
structure Process where
  state : PerState := .initial
  value : Option Nat := none
  lock : ReentrantLockState := {}
  /-- Active initializer frames, with the innermost first. -/
  frames : List Nat := []
  /-- Observation counters and results are not fields of the Julia object. -/
  starts : Nat := 0
  results : List (Nat × Outcome) := []
  deriving DecidableEq, Repr

inductive ProcessAction where
  | enter (task : Nat)
  | finish (task : Nat) (outcome : Outcome)
  deriving DecidableEq, Repr

/-
base/lock.jl:847.
    return once.value::T
-/
def processValue (s : Process) : Outcome :=
  match s.value with
  | some value => .ok value
  | none => .error .typeAssertion

/-
base/lock.jl:817-848.
@inline function (once::OncePerProcess{T,F})() where {T,F}
    state = (@atomic :acquire once.state)
    if state != PerStateHasrun
        (@noinline function init_perprocesss(once::OncePerProcess{T,F}, state::UInt8) where {T,F}
            state == PerStateErrored && error("OncePerProcess initializer failed previously")
            once.allow_compile_time || __precompile__(false)
            lock(once.lock)
            try
                state = @atomic :monotonic once.state
                if state == PerStateInitial
                    ccall(:jl_set_precompile_field_replace, Cvoid, (Any, Any, Any),
                        once, :value, nothing)
                    ccall(:jl_set_precompile_field_replace, Cvoid, (Any, Any, Any),
                        once, :state, PerStateInitial)
                    once.value = once.initializer()
                elseif state == PerStateErrored
                    error("OncePerProcess initializer failed previously")
                elseif state != PerStateHasrun
                    error("invalid state for OncePerProcess")
                end
            catch
                state == PerStateErrored || @atomic :release once.state = PerStateErrored
                unlock(once.lock)
                rethrow()
            end
            state == PerStateHasrun || @atomic :release once.state = PerStateHasrun
            unlock(once.lock)
            nothing
        end)(once, state)
    end
    return once.value::T
end
-/
def processStep (s : Process) (action : ProcessAction) : Process :=
  match action with
  | .enter task =>
    if s.state = .hasrun then
      { s with results := s.results ++ [(task, processValue s)] }
    else if s.state = .errored then
      { s with results := s.results ++ [(task, .error .previousFailure)] }
    else
      match s.lock.tryAcquire task with
      | none => s
      | some acquired =>
        if s.state = .initial then
          { s with lock := acquired, frames := task :: s.frames, starts := s.starts + 1 }
        else
          { s with state := .errored, lock := (acquired.release task).getD acquired, results := s.results ++ [(task, .error .invalidState)] }
  | .finish task outcome =>
    match s.frames with
    | [] => s
    | owner :: rest =>
      if owner = task then
        match outcome with
        | .ok value =>
          { s with state := .hasrun, value := some value, frames := rest, lock := (s.lock.release task).getD s.lock, results := s.results ++ [(task, .ok value)] }
        | .error error =>
          { s with state := .errored, frames := rest, lock := (s.lock.release task).getD s.lock, results := s.results ++ [(task, .error error)] }
      else s

def processRun (actions : List ProcessAction) (s : Process := {}) : Process :=
  actions.foldl processStep s

/-- The at-most-once safety component of the unconditional wording at
base/lock.jl:773-775, including exceptions and same-task reentry. -/
def ProcessExactlyOnce : Prop :=
  ∀ actions : List ProcessAction, (processRun actions).starts ≤ 1

def processRecursiveTrace : List ProcessAction :=
  [.enter 0, .enter 0, .finish 0 (.ok 1), .finish 0 (.ok 11), .enter 0]

theorem processExactlyOnce_refuted : ¬ ProcessExactlyOnce := by
  intro h
  have impossible := h processRecursiveTrace
  change 2 ≤ 1 at impossible
  exact (by decide : ¬ 2 ≤ 1) impossible

def ProcessExactlyOnceReasonable : Prop :=
  ∀ actions : List ProcessAction,
    JuliaLean.Reasonable.ReasonableInt (actions.length : Int) →
    (processRun actions).starts ≤ 1

theorem ProcessExactlyOnceReasonable_weaken :
    ProcessExactlyOnce → ProcessExactlyOnceReasonable :=
  fun h actions _ => h actions

theorem ProcessExactlyOnceReasonable_refuted : ¬ ProcessExactlyOnceReasonable := by
  intro h
  have impossible := h processRecursiveTrace (by decide)
  change 2 ≤ 1 at impossible
  exact (by decide : ¬ 2 ≤ 1) impossible

theorem processRecursiveTrace_results :
    (processRun processRecursiveTrace).results =
      [(0, .ok 1), (0, .ok 11), (0, .ok 11)] := by
  decide

/-
base/lock.jl:1052-1063.
mutable struct OncePerTask{T, F} <: Function
    const initializer::F

    OncePerTask{T}(initializer::Type{U}) where {T, U} = new{T,Type{U}}(initializer)
    OncePerTask{T}(initializer::F) where {T, F} = new{T,F}(initializer)
    OncePerTask{T,F}(initializer::F) where {T, F} = new{T,F}(initializer)
    OncePerTask(initializer::Type{U}) where U = new{Base.promote_op(initializer), Type{U}}(initializer)
    OncePerTask(initializer) = new{Base.promote_op(initializer), typeof(initializer)}(initializer)
end
@inline function (once::OncePerTask{T,F})() where {T,F}
    get!(once.initializer, task_local_storage(), once)::T
end
-/
structure TaskValue where
  identity : Nat
  isT : Bool := true
  deriving DecidableEq, Repr

structure TaskSlot where
  cached : Option TaskValue := none
  pending : Nat := 0
  starts : Nat := 0
  results : List Outcome := []
  deriving DecidableEq, Repr

abbrev TaskWorld := Nat → TaskSlot

def taskInitial : TaskWorld := fun _ => {}

inductive TaskAction where
  | enter (task : Nat)
  | finish (task : Nat) (outcome : Except Error TaskValue)
  deriving DecidableEq, Repr

/-
base/lock.jl:1062.
    get!(once.initializer, task_local_storage(), once)::T
-/
/-- Final `::T`, after the dictionary has completed its insertion. -/
def taskAssert (value : TaskValue) : Outcome :=
  if value.isT then .ok value.identity else .error .typeAssertion

/-- Callback boundary for `get!` at base/lock.jl:1062. This deliberately
does not insert an in-progress sentinel: the Julia wrapper has none. -/
def taskSlotStep (s : TaskSlot) (action : TaskAction) : TaskSlot :=
  match action with
  | .enter _ =>
    match s.cached with
    | some value => { s with results := s.results ++ [taskAssert value] }
    | none => { s with pending := s.pending + 1, starts := s.starts + 1 }
  | .finish _ outcome =>
    if s.pending = 0 then s
    else
      match outcome with
      | .error error =>
        { s with pending := s.pending - 1, results := s.results ++ [.error error] }
      | .ok value =>
        { s with cached := some value, pending := s.pending - 1, results := s.results ++ [taskAssert value] }

/-
base/task.jl:364-370.
task_local_storage() = get_task_tls(current_task())
function get_task_tls(t::Task)
    if t.storage === nothing
        t.storage = IdDict()
    end
    return (t.storage)::IdDict{Any,Any}
end
-/
def taskStep (s : TaskWorld) (action : TaskAction) : TaskWorld :=
  let task := match action with | .enter task => task | .finish task _ => task
  fun other => if other = task then taskSlotStep (s task) action else s other

def taskRun (actions : List TaskAction) : TaskWorld :=
  actions.foldl taskStep taskInitial

/-- The at-most-once safety component of base/lock.jl:1024-1025, for every
task and all schedules, including a callback that raises an exception. -/
def TaskExactlyOnce : Prop :=
  ∀ (actions : List TaskAction) (task : Nat), (taskRun actions task).starts ≤ 1

def taskRetryTrace : List TaskAction :=
  [.enter 0, .finish 0 (.error (.initializer 7)),
   .enter 0, .finish 0 (.ok ⟨17, true⟩), .enter 0]

theorem taskExactlyOnce_refuted : ¬ TaskExactlyOnce := by
  intro h
  have impossible := h taskRetryTrace 0
  change 2 ≤ 1 at impossible
  exact (by decide : ¬ 2 ≤ 1) impossible

def TaskExactlyOnceReasonable : Prop :=
  ∀ (actions : List TaskAction) (task : Nat),
    JuliaLean.Reasonable.ReasonableInt (actions.length : Int) →
    JuliaLean.Reasonable.ReasonableInt (task : Int) →
    (taskRun actions task).starts ≤ 1

theorem TaskExactlyOnceReasonable_weaken :
    TaskExactlyOnce → TaskExactlyOnceReasonable :=
  fun h actions task _ _ => h actions task

theorem TaskExactlyOnceReasonable_refuted : ¬ TaskExactlyOnceReasonable := by
  intro h
  have impossible := h taskRetryTrace 0 (by decide) (by decide)
  change 2 ≤ 1 at impossible
  exact (by decide : ¬ 2 ≤ 1) impossible

theorem taskRetryTrace_results :
    (taskRun taskRetryTrace 0).results =
      [.error (.initializer 7), .ok 17, .ok 17] := by
  decide

/-- A task action cannot initialize, overwrite, or add a result to another
task's cache. This is the isolation promised by the per-task scope. -/
def TaskIsolation : Prop :=
  ∀ (s : TaskWorld) (task other : Nat), task ≠ other →
    taskStep s (.enter task) other = s other ∧
    ∀ outcome, taskStep s (.finish task outcome) other = s other

theorem taskIsolation_proven : TaskIsolation := by
  intro s task other different
  have different' : other ≠ task := Ne.symm different
  simp [taskStep, different']

/-- A throwing initializer propagates its original exception and leaves
the preexisting cache unchanged. -/
def TaskExceptionPropagation : Prop :=
  ∀ (s : TaskSlot) (task : Nat) (error : Error), s.pending ≠ 0 →
    (taskSlotStep s (.finish task (.error error))).cached = s.cached ∧
    (taskSlotStep s (.finish task (.error error))).results =
      s.results ++ [.error error]

theorem taskExceptionPropagation_proven : TaskExceptionPropagation := by
  intro s task error pending
  simp [taskSlotStep, pending]

/-- Once a typed value has been cached and all recursive callbacks have
returned, every call returns that value without another initialization. -/
def TaskCachedCall : Prop :=
  ∀ (s : TaskSlot) (task value : Nat), s.cached = some ⟨value, true⟩ →
    (taskSlotStep s (.enter task)).starts = s.starts ∧
    (taskSlotStep s (.enter task)).results = s.results ++ [.ok value]

theorem taskCachedCall_proven : TaskCachedCall := by
  intro s task value cached
  simp [taskSlotStep, cached, taskAssert]


/-- A quiescent initialized process wrapper remains initialized, with the
same value and initializer count, under any subsequent sequence of calls. -/
def ProcessCachedStable : Prop :=
  ∀ (actions : List ProcessAction) (s : Process) (value : Nat),
    s.state = .hasrun → s.value = some value → s.frames = [] →
    let after := processRun actions s
    after.state = .hasrun ∧ after.value = some value ∧
      after.frames = [] ∧ after.starts = s.starts

private theorem process_cached_step (s : Process) (value : Nat)
    (state : s.state = .hasrun) (cached : s.value = some value)
    (frames : s.frames = []) (action : ProcessAction) :
    (processStep s action).state = .hasrun ∧
    (processStep s action).value = some value ∧
    (processStep s action).frames = [] ∧
    (processStep s action).starts = s.starts := by
  cases action <;> simp [processStep, state, cached, frames]

theorem processCachedStable_proven : ProcessCachedStable := by
  intro actions
  induction actions with
  | nil =>
    intro s value state cached frames
    exact ⟨state, cached, frames, rfl⟩
  | cons action actions ih =>
    intro s value state cached frames
    have step := process_cached_step s value state cached frames action
    have later := ih (processStep s action) value step.1 step.2.1 step.2.2.1
    exact ⟨later.1, later.2.1, later.2.2.1, later.2.2.2.trans step.2.2.2⟩

/-- After a nonrecursive initialization has failed, future calls cannot
rerun the callback and always report the previous-failure error. -/
def ProcessFailureSticky : Prop :=
  ∀ (actions : List ProcessAction) (s : Process),
    s.state = .errored → s.frames = [] →
    let after := processRun actions s
    after.state = .errored ∧ after.frames = [] ∧ after.starts = s.starts

private theorem process_failed_step (s : Process)
    (state : s.state = .errored) (frames : s.frames = []) (action : ProcessAction) :
    (processStep s action).state = .errored ∧
    (processStep s action).frames = [] ∧
    (processStep s action).starts = s.starts := by
  cases action <;> simp [processStep, state, frames]

theorem processFailureSticky_proven : ProcessFailureSticky := by
  intro actions
  induction actions with
  | nil =>
    intro s state frames
    exact ⟨state, frames, rfl⟩
  | cons action actions ih =>
    intro s state frames
    have step := process_failed_step s state frames action
    have later := ih (processStep s action) step.1 step.2.1
    exact ⟨later.1, later.2.1, later.2.2.trans step.2.2⟩

/-- The initializer's exception is rethrown unchanged; the wrapper publishes
Errored and removes exactly that initializer frame. -/
def ProcessExceptionPropagation : Prop :=
  ∀ (s : Process) (task : Nat) (rest : List Nat) (error : Error),
    s.frames = task :: rest →
    let after := processStep s (.finish task (.error error))
    after.state = .errored ∧ after.frames = rest ∧
      after.results = s.results ++ [(task, .error error)]

theorem processExceptionPropagation_proven : ProcessExceptionPropagation := by
  intro s task rest error frames
  simp [processStep, frames]

/-- Once a task's callback stack is empty and its value is cached, arbitrary
later interleavings cannot change its value or invoke its initializer again. -/
def TaskCachedStable : Prop :=
  ∀ (actions : List TaskAction) (s : TaskWorld) (task : Nat) (value : TaskValue),
    (s task).cached = some value → (s task).pending = 0 →
    let after := actions.foldl taskStep s
    (after task).cached = some value ∧ (after task).pending = 0 ∧
      (after task).starts = (s task).starts

private theorem task_cached_slot_step (s : TaskSlot) (value : TaskValue)
    (cached : s.cached = some value) (pending : s.pending = 0) (action : TaskAction) :
    (taskSlotStep s action).cached = some value ∧
    (taskSlotStep s action).pending = 0 ∧
    (taskSlotStep s action).starts = s.starts := by
  cases action <;> simp [taskSlotStep, cached, pending]

private theorem task_cached_step (s : TaskWorld) (task : Nat) (value : TaskValue)
    (cached : (s task).cached = some value) (pending : (s task).pending = 0)
    (action : TaskAction) :
    (taskStep s action task).cached = some value ∧
    (taskStep s action task).pending = 0 ∧
    (taskStep s action task).starts = (s task).starts := by
  cases action with
  | enter caller =>
    by_cases same : task = caller
    · subst caller
      simpa [taskStep] using task_cached_slot_step (s task) value cached pending (.enter task)
    · simp [taskStep, same, cached, pending]
  | finish caller outcome =>
    by_cases same : task = caller
    · subst caller
      simpa [taskStep] using task_cached_slot_step (s task) value cached pending (.finish task outcome)
    · simp [taskStep, same, cached, pending]

theorem taskCachedStable_proven : TaskCachedStable := by
  intro actions
  induction actions with
  | nil =>
    intro s task value cached pending
    exact ⟨cached, pending, rfl⟩
  | cons action actions ih =>
    intro s task value cached pending
    have step := task_cached_step s task value cached pending action
    have later := ih (taskStep s action) task value step.1 step.2.1
    exact ⟨later.1, later.2.1, later.2.2.trans step.2.2⟩

/-
base/lock.jl:382-399.
function lock(f, l::AbstractLock)
    lock(l)
    try
        return f()
    finally
        unlock(l)
    end
end

# `@inline` keeps an uncontended `lock(f, l)` free of the call into its keyword body.
@inline function lock(f, l::ReentrantLock; cancel::CancelTokenArg=DEFAULT_CANCEL)
    lock(l; cancel)
    try
        return f()
    finally
        unlock(l)
    end
end

base/lock.jl:431-441.
macro lock(l, expr)
    quote
        temp = $(esc(l))
        lock(temp)
        try
            $(esc(expr))
        finally
            unlock(temp)
        end
    end
end
-/
structure BracketResult where
  lock : ReentrantLockState
  outcome : Outcome
  deriving DecidableEq, Repr

/-- The body must balance any acquisitions of its own. Its return/exception
is an input at the callback boundary; the wrapper then performs its finally.
A blocked acquisition is represented by none, so no body has yet executed. -/
def lockBracket (lock : ReentrantLockState) (task : Nat) (body : Outcome) :
    Option BracketResult := do
  let acquired ← lock.tryAcquire task
  let released ← acquired.release task
  pure { lock := released, outcome := body }

def ConsistentLock (lock : ReentrantLockState) : Prop :=
  match lock.owner with
  | none => lock.depth = 0
  | some _ => 0 < lock.depth

private theorem acquire_release_restores (lock acquired : ReentrantLockState) (task : Nat)
    (consistent : ConsistentLock lock) (got : lock.tryAcquire task = some acquired) :
    acquired.release task = some lock := by
  cases lock with
  | mk owner depth =>
    cases owner with
    | none =>
      have depthZero : depth = 0 := consistent
      subst depth
      simp [ReentrantLockState.tryAcquire] at got
      subst acquired
      simp [ReentrantLockState.release]
    | some owner =>
      have depthPositive : 0 < depth := consistent
      simp [ReentrantLockState.tryAcquire] at got
      rcases got with ⟨same, rfl⟩
      subst owner
      simp [ReentrantLockState.release, Nat.ne_of_gt depthPositive]

/-- The wrapper releases exactly its own acquisition, restoring the previous
owner/depth and preserving either the body value or its exception. This is
about the lock protocol interface; fixed-width recursion-count refinement is
not asserted. The callback balances acquisitions of its own. -/
def LockBracketRestores : Prop :=
  ∀ (lock acquired : ReentrantLockState) (task : Nat) (body : Outcome),
    ConsistentLock lock → lock.tryAcquire task = some acquired →
    lockBracket lock task body = some { lock := lock, outcome := body }

theorem lockBracketRestores_proven : LockBracketRestores := by
  intro lock acquired task body consistent got
  have released := acquire_release_restores lock acquired task consistent got
  simp [lockBracket, got, released]

/-
base/lock.jl:485-491.
struct Lockable{T, L <: AbstractLock}
    value::T
    lock::L
end

Lockable(value) = Lockable(value, ReentrantLock())
getindex(l::Lockable) = (assert_havelock(l.lock); l.value)

base/lock.jl:506-515.
function lock(f, l::Lockable)
    lock(l.lock) do
        f(l.value)
    end
end

# implement the rest of the Lock interface on Lockable
lock(l::Lockable) = lock(l.lock)
trylock(l::Lockable) = trylock(l.lock)
unlock(l::Lockable) = unlock(l.lock)
-/
structure Lockable where
  value : Nat
  lock : ReentrantLockState := {}
  deriving DecidableEq, Repr

/-- `assert_havelock` tests the locked flag and owner identity, not recursion
count (base/condition.jl:34-35; base/lock.jl:88,143-145). At the imported coarse
lock interface, owner.some represents a set locked flag. -/
/-
base/condition.jl:34-35.
assert_havelock(l::AbstractLock, tid::Task) =
    (islocked(l) && tid === current_task()) ? nothing : concurrency_violation()
base/lock.jl:88.
assert_havelock(l::ReentrantLock) = assert_havelock(l, l.locked_by)
base/lock.jl:143-145.
function islocked(rl::ReentrantLock)
    return (@atomic :monotonic rl.havelock) & LOCKED_BIT != 0
end
base/lock.jl:491.
getindex(l::Lockable) = (assert_havelock(l.lock); l.value)
-/
def lockableGet (l : Lockable) (task : Nat) : Outcome :=
  if l.lock.owner = some task then .ok l.value else .error .concurrencyViolation

def lockableWith (l : Lockable) (task : Nat) (body : Nat → Outcome) :
    Option BracketResult :=
  lockBracket l.lock task (body l.value)

/-- A successful indexed read requires ownership by this task, and returns
exactly the wrapped value. -/
def LockableReadOwned : Prop :=
  ∀ (l : Lockable) (task value : Nat),
    lockableGet l task = .ok value → l.lock.owner = some task ∧ value = l.value

theorem lockableReadOwned_proven : LockableReadOwned := by
  intro l task value returned
  unfold lockableGet at returned
  split at returned
  next owned =>
    cases returned
    exact ⟨owned, rfl⟩
  next unowned => contradiction

/-- Lockable passes the actual wrapped value to its callback and restores
entry ownership/depth, including when that callback raises an exception. -/
def LockableCallbackCleanup : Prop :=
  ∀ (l : Lockable) (acquired : ReentrantLockState) (task : Nat) (body : Nat → Outcome),
    ConsistentLock l.lock → l.lock.tryAcquire task = some acquired →
    lockableWith l task body = some { lock := l.lock, outcome := body l.value }

theorem lockableCallbackCleanup_proven : LockableCallbackCleanup := by
  intro l acquired task body consistent got
  exact lockBracketRestores_proven l.lock acquired task (body l.value) consistent got


/-
base/lock.jl:914-1019.
mutable struct OncePerThread{T, F} <: Function
    @atomic xs::AtomicMemory{T} # values
    @atomic ss::AtomicMemory{UInt8} # states: 0=initial, 1=hasrun, 2=error, 3==concurrent
    const initializer::F

    function OncePerThread{T,F}(initializer::F) where {T, F}
        xs, ss = AtomicMemory{T}(), AtomicMemory{UInt8}()
        once = new{T,F}(xs, ss, initializer)
        return once
    end
end
OncePerThread{T}(initializer::Type{U}) where {T, U} = OncePerThread{T,Type{U}}(initializer)
OncePerThread{T}(initializer::F) where {T, F} = OncePerThread{T,F}(initializer)
OncePerThread(initializer::Type{U}) where U = OncePerThread{Base.promote_op(initializer), Type{U}}(initializer)
OncePerThread(initializer) = OncePerThread{Base.promote_op(initializer), typeof(initializer)}(initializer)
@inline (once::OncePerThread{T,F})() where {T,F} = once[Threads.threadid()]
@inline function getindex(once::OncePerThread{T,F}, tid::Integer) where {T,F}
    tid = Int(tid)
    ss = @atomic :acquire once.ss
    xs = @atomic :monotonic once.xs
    # n.b. length(xs) >= length(ss)
    if tid <= 0 || tid > length(ss) || (@atomic :acquire ss[tid]) != PerStateHasrun
        (@noinline function init_perthread(once::OncePerThread{T,F}, tid::Int) where {T,F}
            local ss = @atomic :acquire once.ss
            local xs = @atomic :monotonic once.xs
            local len = length(ss)
            # slow path to allocate it
            nt = Threads.maxthreadid()
            0 < tid <= nt || throw(ArgumentError("thread id outside of allocated range"))
            if tid <= length(ss) && (@atomic :acquire ss[tid]) == PerStateErrored
                error("OncePerThread initializer failed previously")
            end
            newxs = xs
            newss = ss
            if tid > len
                # attempt to do all allocations outside of PerThreadLock for better scaling
                @assert length(xs) >= length(ss) "logical constraint violation"
                newxs = typeof(xs)(undef, len + nt)
                newss = typeof(ss)(undef, len + nt)
            end
            # uses state and locks to ensure this runs exactly once per tid argument
            lock(PerThreadLock)
            try
                ss = @atomic :monotonic once.ss
                xs = @atomic :monotonic once.xs
                if tid > length(ss)
                    if length(ss) == 0 # We are the first to initialize
                        ccall(:jl_set_precompile_field_replace, Cvoid, (Any, Any, Any),
                            once, :xs, xs)
                        ccall(:jl_set_precompile_field_replace, Cvoid, (Any, Any, Any),
                            once, :ss, ss)
                    end
                    @assert len <= length(ss) <= length(newss) "logical constraint violation"
                    fill_monotonic!(newss, PerStateInitial)
                    xs = copyto_monotonic!(newxs, xs)
                    ss = copyto_monotonic!(newss, ss)
                    @atomic :release once.xs = xs
                    @atomic :release once.ss = ss
                end
                state = @atomic :monotonic ss[tid]
                while state == PerStateConcurrent
                    # lost race, wait for notification this is done running elsewhere
                    # without releasing this thread
                    unlock(PerThreadLock)
                    while state == PerStateConcurrent
                        # spin loop until ready
                        ss = @atomic :acquire once.ss
                        state = @atomic :monotonic ss[tid]
                        GC.safepoint()
                    end
                    lock(PerThreadLock)
                    ss = @atomic :monotonic once.ss
                    state = @atomic :monotonic ss[tid]
                end
                if state == PerStateInitial
                    # won the race, drop lock in exchange for state, and run user initializer
                    @atomic :monotonic ss[tid] = PerStateConcurrent
                    result = try
                        unlock(PerThreadLock)
                        once.initializer()
                    catch
                        lock(PerThreadLock)
                        ss = @atomic :monotonic once.ss
                        @atomic :release ss[tid] = PerStateErrored
                        rethrow()
                    end
                    # store result and notify waiters
                    lock(PerThreadLock)
                    xs = @atomic :monotonic once.xs
                    @atomic :release xs[tid] = result
                    ss = @atomic :monotonic once.ss
                    @atomic :release ss[tid] = PerStateHasrun
                elseif state == PerStateErrored
                    error("OncePerThread initializer failed previously")
                elseif state != PerStateHasrun
                    error("invalid state for OncePerThread")
                end
            finally
                unlock(PerThreadLock)
            end
            nothing
        end)(once, tid)
        xs = @atomic :monotonic once.xs
    end
    return xs[tid]
end
-/
structure ThreadSlot where
  state : PerState := .initial
  value : Option Nat := none
  running : Option Nat := none
  starts : Nat := 0
  results : List (Nat × Outcome) := []
  deriving DecidableEq, Repr

inductive ThreadAction where
  | enter (task : Nat)
  | finish (task : Nat) (outcome : Outcome)
  /-- Assignment of a returned value may itself raise, outside the callback
  catch at base/lock.jl:992-999. The enclosing finally still unlocks. -/
  | storeFailure (task : Nat) (error : Error)
  deriving DecidableEq, Repr

/-- Projection onto one valid allocated thread ID. PerThreadLock serializes
these claim/publication transitions, and is released while the callback runs.
Different tasks can call the same slot. An enter on Concurrent is a spin poll;
it is not a scheduler yield. Atomic-memory allocation/copy and weak-memory
refinement are separate open obligations, not properties of this projection. -/
def threadStep (s : ThreadSlot) (action : ThreadAction) : ThreadSlot :=
  match action with
  | .enter task =>
    match s.state with
    | .initial => { s with state := .concurrent, running := some task, starts := s.starts + 1 }
    | .concurrent => s
    | .errored => { s with results := s.results ++ [(task, .error .previousFailure)] }
    | .hasrun =>
      let result := match s.value with
        | some value => .ok value
        | none => .error .typeAssertion
      { s with results := s.results ++ [(task, result)] }
  | .finish task outcome =>
    if s.running = some task then
      match outcome with
      | .ok value => { s with state := .hasrun, running := none, value := some value, results := s.results ++ [(task, .ok value)] }
      | .error error => { s with state := .errored, running := none, results := s.results ++ [(task, .error error)] }
    else s
  | .storeFailure task error =>
    if s.running = some task then
      { s with running := none, results := s.results ++ [(task, .error error)] }
    else s

def threadRun (actions : List ThreadAction) (s : ThreadSlot := {}) : ThreadSlot :=
  actions.foldl threadStep s

private def ThreadInvariant (s : ThreadSlot) : Prop :=
  s.starts ≤ 1 ∧ (s.state = .initial → s.starts = 0)

private theorem thread_step_invariant (s : ThreadSlot) (action : ThreadAction)
    (invariant : ThreadInvariant s) : ThreadInvariant (threadStep s action) := by
  rcases invariant with ⟨bound, initialZero⟩
  cases action with
  | enter task =>
    cases state : s.state with
    | initial =>
      have zero := initialZero state
      simp [threadStep, state, ThreadInvariant, zero]
    | concurrent => simpa [threadStep, state, ThreadInvariant] using bound
    | errored => simpa [threadStep, state, ThreadInvariant] using bound
    | hasrun => simpa [threadStep, state, ThreadInvariant] using bound
  | finish task outcome =>
    by_cases running : s.running = some task
    · cases outcome <;> simp [threadStep, running, ThreadInvariant, bound]
    · simpa [threadStep, running, ThreadInvariant] using And.intro bound initialZero
  | storeFailure task error =>
    by_cases running : s.running = some task <;>
      simpa [threadStep, running, ThreadInvariant] using And.intro bound initialZero

private theorem thread_run_invariant (actions : List ThreadAction) (s : ThreadSlot)
    (invariant : ThreadInvariant s) : ThreadInvariant (threadRun actions s) := by
  induction actions generalizing s with
  | nil => exact invariant
  | cons action actions ih =>
    exact ih (threadStep s action) (thread_step_invariant s action invariant)

/-- The state-claim invariant at base/lock.jl:953,989-992: for every valid
thread ID, every schedule starts its callback at most once, including failure. -/
def ThreadAtMostOnce : Prop :=
  ∀ actions : List ThreadAction, (threadRun actions).starts ≤ 1

theorem threadAtMostOnce_proven : ThreadAtMostOnce := by
  intro actions
  exact (thread_run_invariant actions {} (by simp [ThreadInvariant])).1

/-- A ready slot returns its published value to any task without another
initializer invocation. This proves poll enablement, not scheduler fairness. -/
def ThreadReadyPoll : Prop :=
  ∀ (s : ThreadSlot) (task value : Nat), s.state = .hasrun → s.value = some value →
    (threadStep s (.enter task)).results = s.results ++ [(task, .ok value)] ∧
    (threadStep s (.enter task)).starts = s.starts

theorem threadReadyPoll_proven : ThreadReadyPoll := by
  intro s task value state cached
  simp [threadStep, state, cached]

/-- An initializer exception publishes Errored and rethrows the same
exception; it is distinct from a result-store failure after that catch. -/
def ThreadExceptionPropagation : Prop :=
  ∀ (s : ThreadSlot) (task : Nat) (error : Error), s.running = some task →
    let after := threadStep s (.finish task (.error error))
    after.state = .errored ∧ after.running = none ∧
      after.results = s.results ++ [(task, .error error)]

theorem threadExceptionPropagation_proven : ThreadExceptionPropagation := by
  intro s task error running
  simp [threadStep, running]

/-- After publication (or a caught initialization failure), no unfinished
callback remains and later calls preserve the published state and count. -/
def ThreadPublishedStable : Prop :=
  ∀ (actions : List ThreadAction) (s : ThreadSlot),
    s.state ≠ .initial → s.running = none →
    let after := threadRun actions s
    after.state = s.state ∧ after.value = s.value ∧
      after.starts = s.starts ∧ after.running = none

private theorem thread_published_step (s : ThreadSlot) (action : ThreadAction)
    (notInitial : s.state ≠ .initial) (notRunning : s.running = none) :
    (threadStep s action).state = s.state ∧
    (threadStep s action).value = s.value ∧
    (threadStep s action).starts = s.starts ∧
    (threadStep s action).running = none := by
  cases action with
  | enter task => cases state : s.state <;> simp_all [threadStep]
  | finish task outcome => simp [threadStep, notRunning]
  | storeFailure task error => simp [threadStep, notRunning]

theorem threadPublishedStable_proven : ThreadPublishedStable := by
  intro actions
  induction actions with
  | nil =>
    intro s notInitial notRunning
    exact ⟨rfl, rfl, rfl, notRunning⟩
  | cons action actions ih =>
    intro s notInitial notRunning
    have step := thread_published_step s action notInitial notRunning
    have stateNotInitial : (threadStep s action).state ≠ .initial := by
      simpa [step.1] using notInitial
    have later := ih (threadStep s action) stateNotInitial step.2.2.2
    exact ⟨later.1.trans step.1, later.2.1.trans step.2.1,
      later.2.2.1.trans step.2.2.1, later.2.2.2⟩


/-- The source's Concurrent state means the initializer is running elsewhere
(base/lock.jl:975-976); it must not survive after the initializing call unwinds. -/
def ThreadNoAbandonedInitialization : Prop :=
  ∀ actions : List ThreadAction,
    let after := threadRun actions
    after.state = .concurrent → after.running ≠ none

def threadStoreFailureTrace : List ThreadAction :=
  [.enter 0, .storeFailure 0 .inexactConversion]

theorem threadNoAbandonedInitialization_refuted : ¬ ThreadNoAbandonedInitialization := by
  intro h
  have impossible := h threadStoreFailureTrace (by decide)
  exact impossible rfl

def ThreadNoAbandonedInitializationReasonable : Prop :=
  ∀ actions : List ThreadAction,
    JuliaLean.Reasonable.ReasonableInt (actions.length : Int) →
    let after := threadRun actions
    after.state = .concurrent → after.running ≠ none

theorem ThreadNoAbandonedInitializationReasonable_weaken :
    ThreadNoAbandonedInitialization → ThreadNoAbandonedInitializationReasonable :=
  fun h actions _ => h actions

theorem ThreadNoAbandonedInitializationReasonable_refuted :
    ¬ ThreadNoAbandonedInitializationReasonable := by
  intro h
  have impossible := h threadStoreFailureTrace (by decide) (by decide)
  exact impossible rfl

theorem threadStoreFailureTrace_results :
    (threadRun threadStoreFailureTrace).results = [(0, .error .inexactConversion)] ∧
    (threadRun threadStoreFailureTrace).state = .concurrent ∧
    (threadRun threadStoreFailureTrace).running = none := by
  decide

private theorem thread_abandoned_step (s : ThreadSlot) (action : ThreadAction)
    (concurrent : s.state = .concurrent) (notRunning : s.running = none) :
    threadStep s action = s := by
  cases action <;> simp [threadStep, concurrent, notRunning]

/-- An abandoned slot cannot produce any result or exception for a future
caller, regardless of the number or order of future polling actions. -/
def ThreadAbandonedNoCompletion : Prop :=
  ∀ (actions : List ThreadAction) (s : ThreadSlot),
    s.state = .concurrent → s.running = none →
    (threadRun actions s).results = s.results

private theorem thread_abandoned_run (actions : List ThreadAction) (s : ThreadSlot)
    (concurrent : s.state = .concurrent) (notRunning : s.running = none) :
    threadRun actions s = s := by
  induction actions with
  | nil => rfl
  | cons action actions ih =>
    simp only [threadRun, List.foldl_cons, thread_abandoned_step s action concurrent notRunning]
    exact ih

theorem threadAbandonedNoCompletion_proven : ThreadAbandonedNoCompletion := by
  intro actions s concurrent notRunning
  rw [thread_abandoned_run actions s concurrent notRunning]


/-- A callback does not call this same OncePerProcess recursively. This
restriction does not prevent independent tasks from concurrent first use. -/
def ProcessNonrecursiveAction (s : Process) : ProcessAction → Prop
  | .enter task => task ∉ s.frames
  | .finish _ _ => True

def ProcessNonrecursiveSchedule : Process → List ProcessAction → Prop
  | _, [] => True
  | s, action :: actions =>
    ProcessNonrecursiveAction s action ∧
      ProcessNonrecursiveSchedule (processStep s action) actions

private def ProcessNonrecursiveInvariant (s : Process) : Prop :=
  match s.state with
  | .initial =>
    (s.starts = 0 ∧ s.frames = [] ∧ s.lock = {}) ∨
    (s.starts = 1 ∧ ∃ task, s.frames = [task] ∧ s.lock = ⟨some task, 1⟩)
  | .hasrun | .errored => s.starts = 1 ∧ s.frames = [] ∧ s.lock = {}
  | .concurrent => False

private theorem process_nr_step (s : Process) (action : ProcessAction)
    (invariant : ProcessNonrecursiveInvariant s)
    (nonrecursive : ProcessNonrecursiveAction s action) :
    ProcessNonrecursiveInvariant (processStep s action) := by
  cases action with
  | enter task =>
    cases state : s.state with
    | initial =>
      have casesInitial :
          (s.starts = 0 ∧ s.frames = [] ∧ s.lock = {}) ∨
          (s.starts = 1 ∧ ∃ owner, s.frames = [owner] ∧ s.lock = ⟨some owner, 1⟩) := by
        simpa [ProcessNonrecursiveInvariant, state] using invariant
      rcases casesInitial with fresh | running
      · rcases fresh with ⟨starts, frames, lock⟩
        simp [processStep, state, lock, ReentrantLockState.tryAcquire,
          ProcessNonrecursiveInvariant, starts, frames]
      · rcases running with ⟨starts, owner, frames, lock⟩
        have different : owner ≠ task := by
          intro same
          subst owner
          simp [ProcessNonrecursiveAction, frames] at nonrecursive
        have different' : ¬ (owner == task) = true := by simpa using different
        simpa [processStep, state, lock, ReentrantLockState.tryAcquire, different'] using invariant
    | hasrun =>
      simpa [processStep, state, ProcessNonrecursiveInvariant] using invariant
    | errored =>
      simpa [processStep, state, ProcessNonrecursiveInvariant] using invariant
    | concurrent => simp [ProcessNonrecursiveInvariant, state] at invariant
  | finish task outcome =>
    cases state : s.state with
    | initial =>
      have casesInitial :
          (s.starts = 0 ∧ s.frames = [] ∧ s.lock = {}) ∨
          (s.starts = 1 ∧ ∃ owner, s.frames = [owner] ∧ s.lock = ⟨some owner, 1⟩) := by
        simpa [ProcessNonrecursiveInvariant, state] using invariant
      rcases casesInitial with fresh | running
      · rcases fresh with ⟨starts, frames, lock⟩
        simpa [processStep, frames] using invariant
      · rcases running with ⟨starts, owner, frames, lock⟩
        by_cases same : owner = task
        · subst owner
          cases outcome <;>
            simp [processStep, frames, lock, ReentrantLockState.release,
              ProcessNonrecursiveInvariant, starts]
        · simpa [processStep, frames, same] using invariant
    | hasrun =>
      have done : s.starts = 1 ∧ s.frames = [] ∧ s.lock = {} := by
        simpa [ProcessNonrecursiveInvariant, state] using invariant
      simpa [processStep, done.2.1] using invariant
    | errored =>
      have done : s.starts = 1 ∧ s.frames = [] ∧ s.lock = {} := by
        simpa [ProcessNonrecursiveInvariant, state] using invariant
      simpa [processStep, done.2.1] using invariant
    | concurrent => simp [ProcessNonrecursiveInvariant, state] at invariant

private theorem process_nr_run (actions : List ProcessAction) (s : Process)
    (invariant : ProcessNonrecursiveInvariant s)
    (nonrecursive : ProcessNonrecursiveSchedule s actions) :
    ProcessNonrecursiveInvariant (processRun actions s) := by
  induction actions generalizing s with
  | nil => exact invariant
  | cons action actions ih =>
    exact ih (processStep s action) (process_nr_step s action invariant nonrecursive.1) nonrecursive.2

/-- Concurrent first use by any number of distinct tasks invokes the
initializer at most once, even if it raises an exception. Same-task recursive
initialization is excluded explicitly because it refutes the broader claim. -/
def ProcessNonrecursiveAtMostOnce : Prop :=
  ∀ actions : List ProcessAction,
    ProcessNonrecursiveSchedule {} actions → (processRun actions).starts ≤ 1

theorem processNonrecursiveAtMostOnce_proven : ProcessNonrecursiveAtMostOnce := by
  intro actions nonrecursive
  have invariant := process_nr_run actions {} (by simp [ProcessNonrecursiveInvariant]) nonrecursive
  cases state : (processRun actions).state with
  | initial =>
    simp [ProcessNonrecursiveInvariant, state] at invariant
    rcases invariant with fresh | running <;> omega
  | hasrun =>
    simp [ProcessNonrecursiveInvariant, state] at invariant
    omega
  | errored =>
    simp [ProcessNonrecursiveInvariant, state] at invariant
    omega
  | concurrent => simp [ProcessNonrecursiveInvariant, state] at invariant


/-- A returned value of the wrong requested type is already cached before
OncePerTask's final TypeError. A future call fails without rerunning the
initializer; this differs from an exception thrown inside the callback. -/
def TaskWrongTypeCached : Prop :=
  ∀ (s : TaskSlot) (task identity : Nat), s.pending ≠ 0 →
    let returned := taskSlotStep s (.finish task (.ok ⟨identity, false⟩))
    returned.cached = some ⟨identity, false⟩ ∧
    returned.results = s.results ++ [.error .typeAssertion] ∧
    (taskSlotStep returned (.enter task)).starts = s.starts ∧
    (taskSlotStep returned (.enter task)).results =
      s.results ++ [.error .typeAssertion, .error .typeAssertion]

theorem taskWrongTypeCached_proven : TaskWrongTypeCached := by
  intro s task identity pending
  simp [taskSlotStep, pending, taskAssert, List.append_assoc]

def entries : List JuliaLean.Registry.Entry := [
  { id := "extbase-once-process-reentry"
    juliaFile := "base/lock.jl"
    juliaFns := ["OncePerProcess()"]
    statement := "The initializer is invoked at most once per process under all legal callback schedules."
    source := "base/lock.jl:773-775 (exactly once per process)"
    status := .refuted
    prop := ``ProcessExactlyOnce
    thm := some ``processExactlyOnce_refuted
    rprop := some ``ProcessExactlyOnceReasonable
    rweaken := some ``ProcessExactlyOnceReasonable_weaken
    rstatus := .refuted
    rthm := some ``ProcessExactlyOnceReasonable_refuted
    issue := "not searched"
    notes := "Same-task guarded recursion reenters ReentrantLock while state remains Initial. Two invocations return 1 and 11; 11 is cached. Documentation boundary, not a different-task race. Julia 1.13.2 check supplied; target master runtime not available." },
  { id := "extbase-once-task-exception-retry"
    juliaFile := "base/lock.jl"
    juliaFns := ["OncePerTask()"]
    statement := "The initializer is invoked at most once per task, including after exceptions."
    source := "base/lock.jl:1024-1025 (exactly once per Task)"
    status := .refuted
    prop := ``TaskExactlyOnce
    thm := some ``taskExactlyOnce_refuted
    rprop := some ``TaskExactlyOnceReasonable
    rweaken := some ``TaskExactlyOnceReasonable_weaken
    rstatus := .refuted
    rthm := some ``TaskExactlyOnceReasonable_refuted
    issue := "not searched"
    notes := "An exception prevents get! insertion; the next call runs the initializer again. This is useful retry behavior but exceeds unconditional exactly-once wording. Julia 1.13.2 check supplied; target master runtime not available." },
  { id := "extbase-once-task-isolation"
    juliaFile := "base/lock.jl"
    juliaFns := ["OncePerTask()", "task_local_storage()"]
    statement := "Calls and callback completions affect only the calling task's cache."
    source := "base/lock.jl:1024-1025; base/task.jl:364"
    status := .proven
    prop := ``TaskIsolation
    thm := some ``taskIsolation_proven },
  { id := "extbase-once-task-exception-propagation"
    juliaFile := "base/lock.jl"
    juliaFns := ["OncePerTask()"]
    statement := "A throwing callback propagates the identical exception and leaves the cache unchanged."
    source := "base/lock.jl:1062, get! callback interface"
    status := .proven
    prop := ``TaskExceptionPropagation
    thm := some ``taskExceptionPropagation_proven },
  { id := "extbase-once-task-cached-call"
    juliaFile := "base/lock.jl"
    juliaFns := ["OncePerTask()"]
    statement := "A cached typed value is returned without starting another initializer."
    source := "base/lock.jl:1025 (future calls in the same Task)"
    status := .proven
    prop := ``TaskCachedCall
    thm := some ``taskCachedCall_proven },
  { id := "extbase-once-process-cached-stable"
    juliaFile := "base/lock.jl"
    juliaFns := ["OncePerProcess()"]
    statement := "After all initializer frames return successfully, arbitrary later calls preserve the cached value and initializer count."
    source := "base/lock.jl:774-775"
    status := .proven
    prop := ``ProcessCachedStable
    thm := some ``processCachedStable_proven },
  { id := "extbase-once-process-failure-sticky"
    juliaFile := "base/lock.jl"
    juliaFns := ["OncePerProcess()"]
    statement := "After a nonrecursive initializer failure, arbitrary later calls cannot rerun initialization."
    source := "base/lock.jl:821, 836-840 (failure-state invariant)"
    status := .proven
    prop := ``ProcessFailureSticky
    thm := some ``processFailureSticky_proven },
  { id := "extbase-once-process-exception-propagation"
    juliaFile := "base/lock.jl"
    juliaFns := ["OncePerProcess()"]
    statement := "A callback exception is propagated unchanged and publishes the failed state."
    source := "base/lock.jl:836-840"
    status := .proven
    prop := ``ProcessExceptionPropagation
    thm := some ``processExceptionPropagation_proven },
  { id := "extbase-once-task-cached-stable"
    juliaFile := "base/lock.jl"
    juliaFns := ["OncePerTask()"]
    statement := "After callbacks finish, arbitrary later interleavings preserve the task's cached value and initializer count."
    source := "base/lock.jl:1024-1025"
    status := .proven
    prop := ``TaskCachedStable
    thm := some ``taskCachedStable_proven },
  { id := "extbase-lock-bracket-restores"
    juliaFile := "base/lock.jl"
    juliaFns := ["lock(f,l)", "@lock"]
    statement := "A balanced callback is followed by exactly the wrapper's release, restoring prior ownership/depth and preserving the body result or exception."
    source := "base/lock.jl:382-399, 415-423, 431-441"
    status := .proven
    prop := ``LockBracketRestores
    thm := some ``lockBracketRestores_proven
    notes := "At supplied lock protocol interface; UInt32 recursion-count overflow and cancellation before acquisition are outside this proof." },
  { id := "extbase-lockable-read-owned"
    juliaFile := "base/lock.jl"
    juliaFns := ["getindex(::Lockable)"]
    statement := "Successful indexed reads require ownership by the calling task and return the wrapped value."
    source := "base/lock.jl:463-467, 491"
    status := .proven
    prop := ``LockableReadOwned
    thm := some ``lockableReadOwned_proven },
  { id := "extbase-lockable-callback-cleanup"
    juliaFile := "base/lock.jl"
    juliaFns := ["lock(f,::Lockable)"]
    statement := "The callback receives the wrapped value and prior ownership/depth is restored for both return and exception."
    source := "base/lock.jl:496-501, 506-510"
    status := .proven
    prop := ``LockableCallbackCleanup
    thm := some ``lockableCallbackCleanup_proven
    notes := "Balanced callback and supplied lock protocol; fixed-width lock refinement remains open." },
  { id := "extbase-once-thread-at-most-once"
    juliaFile := "base/lock.jl"
    juliaFns := ["OncePerThread()", "getindex(::OncePerThread,tid)"]
    statement := "Every schedule invokes the initializer at most once for each valid thread ID, including exceptions and reentry."
    source := "base/lock.jl:876-879, 953, 989-992"
    status := .proven
    prop := ``ThreadAtMostOnce
    thm := some ``threadAtMostOnce_proven
    notes := "Per-slot protocol with PerThreadLock serializing transitions; atomic-memory growth and weak-memory refinement remain open." },
  { id := "extbase-once-thread-ready-poll"
    juliaFile := "base/lock.jl"
    juliaFns := ["getindex(::OncePerThread,tid)"]
    statement := "A task polling a successfully initialized slot returns its published value without restarting initialization."
    source := "base/lock.jl:877-879, 1018"
    status := .proven
    prop := ``ThreadReadyPoll
    thm := some ``threadReadyPoll_proven
    notes := "Poll enablement only; no scheduler fairness or task-switching guarantee is inferred." },
  { id := "extbase-once-thread-exception-propagation"
    juliaFile := "base/lock.jl"
    juliaFns := ["getindex(::OncePerThread,tid)"]
    statement := "An exception raised by the initializer publishes Errored and is rethrown unchanged."
    source := "base/lock.jl:993-999"
    status := .proven
    prop := ``ThreadExceptionPropagation
    thm := some ``threadExceptionPropagation_proven },
  { id := "extbase-once-thread-published-stable"
    juliaFile := "base/lock.jl"
    juliaFns := ["getindex(::OncePerThread,tid)"]
    statement := "With no active callback, a noninitial slot retains its state, value and initializer count under arbitrary later calls."
    source := "base/lock.jl:877-879, 943-945, 1005-1010"
    status := .proven
    prop := ``ThreadPublishedStable
    thm := some ``threadPublishedStable_proven },
  { id := "extbase-once-thread-store-failure"
    juliaFile := "base/lock.jl"
    juliaFns := ["getindex(::OncePerThread,tid)"]
    statement := "Every Concurrent slot still has an active initializing call able to publish its completion."
    source := "base/lock.jl:975-976 (running-elsewhere invariant), 991-1012"
    status := .refuted
    prop := ``ThreadNoAbandonedInitialization
    thm := some ``threadNoAbandonedInitialization_refuted
    rprop := some ``ThreadNoAbandonedInitializationReasonable
    rweaken := some ``ThreadNoAbandonedInitializationReasonable_weaken
    rstatus := .refuted
    rthm := some ``ThreadNoAbandonedInitializationReasonable_refuted
    issue := "not searched"
    notes := "Initializer returns1.5 for OncePerThread{Int}; conversion at value store1003 throws InexactError outside callback catch994-999. Finally unlocks but leaves Concurrent, with no initializer. Julia1.13.2 control completes; exact first error followed by3s second-call timeout. Target master runtime unavailable." },
  { id := "extbase-once-thread-abandoned-no-completion"
    juliaFile := "base/lock.jl"
    juliaFns := ["getindex(::OncePerThread,tid)"]
    statement := "Once a slot is Concurrent with no active initializing call, no finite future polling schedule can produce another return or exception."
    source := "base/lock.jl:974-987, 991-1012 (consequence of abandoned state)"
    status := .proven
    prop := ``ThreadAbandonedNoCompletion
    thm := some ``threadAbandonedNoCompletion_proven
    notes := "Unbounded induction over future schedules; runtime timeout alone is not used as a proof of nontermination." },
  { id := "extbase-once-process-nonrecursive-at-most-once"
    juliaFile := "base/lock.jl"
    juliaFns := ["OncePerProcess()"]
    statement := "All schedules without same-wrapper callback reentry invoke the process initializer at most once, including concurrent first use and exceptions."
    source := "base/lock.jl:773-775, 823-843"
    status := .proven
    prop := ``ProcessNonrecursiveAtMostOnce
    thm := some ``processNonrecursiveAtMostOnce_proven
    notes := "No finite thread/task bound; callback recursion restriction is explicit and necessary because the general documented wording is refuted separately." },
  { id := "extbase-once-task-wrong-type-cached"
    juliaFile := "base/lock.jl"
    juliaFns := ["OncePerTask()"]
    statement := "A returned wrong-type value is cached before the TypeError; later calls fail without rerunning the callback."
    source := "base/lock.jl:1062, insertion before final type assertion"
    status := .proven
    prop := ``TaskWrongTypeCached
    thm := some ``taskWrongTypeCached_proven
    notes := "This is distinct from a callback-thrown exception, which inserts no value and permits a retry." }
]

end JuliaLean.Interleave.ExtBase.Once
