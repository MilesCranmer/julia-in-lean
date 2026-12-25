import JuliaLean.CRuntime.Memory
import JuliaLean.Registry.Types

/-!
# Interleaving Semantics for Concurrent Julia Base and C Runtime Code

Shared concurrency primitives for `JuliaLean.Interleave` at Julia
`f755f49a9e41380d7da126b3c1db9fe7f83dd027`:

1. `ReentrantLockState` (`base/lock.jl:15-120`, `src/julia_locks.h:18-95`).
2. `SpinLockState` (`base/locks-mt.jl:12-60`).
3. `SharedVector` (`base/array.jl:1490-1535`): non-atomic multi-step `Vector`
   mutations (`pushfirstBegin`, `pushfirstFinish`) exposing intermediate
   `#undef` (`none`) slots and concurrent overwrite races.
4. `SharedDict` (`base/dict.jl:380-470`): non-atomic multi-step `Dict`
   mutations (`getInsertBegin`, `getInsertFinish`, `setBegin`, `setFinish`,
   `getBegin`, `getEnd`).
5. C11 mutex happens-before bridge on `JuliaLean.CRuntime.Memory.Candidate`.
-/

namespace JuliaLean.Interleave

open JuliaLean.CRuntime

abbrev ThreadId := Nat
abbrev TaskId := Nat

/-- State of a `ReentrantLock` (`base/lock.jl:15-120`) or recursive mutex
(`jl_mutex_t`, `src/julia_locks.h:18-95`). -/
structure ReentrantLockState where
  owner : Option Nat := none
  depth : Nat := 0
  deriving DecidableEq, Repr, Inhabited

namespace ReentrantLockState

def isFree (l : ReentrantLockState) : Bool :=
  l.owner.isNone

def heldBy (l : ReentrantLockState) (tid : Nat) : Bool :=
  l.owner == some tid && decide (0 < l.depth)

def tryAcquire (l : ReentrantLockState) (tid : Nat) : Option ReentrantLockState :=
  match l.owner with
  | none => some { owner := some tid, depth := 1 }
  | some cur =>
      if cur == tid then some { owner := some tid, depth := l.depth + 1 }
      else none

def release (l : ReentrantLockState) (tid : Nat) : Option ReentrantLockState :=
  match l.owner with
  | some cur =>
      if cur == tid && 0 < l.depth then
        if l.depth == 1 then some { owner := none, depth := 0 }
        else some { owner := some tid, depth := l.depth - 1 }
      else none
  | none => none

theorem tryAcquire_exclusive (l l' : ReentrantLockState) (t1 t2 : Nat)
    (h1 : l.heldBy t1 = true) (h2 : l.tryAcquire t2 = some l') : t1 = t2 := by
  unfold heldBy at h1
  unfold tryAcquire at h2
  cases hOwner : l.owner with
  | none =>
      simp [hOwner] at h1
  | some cur =>
      simp [hOwner] at h1 h2
      exact h1.1.symm.trans h2.1

end ReentrantLockState

/-- State of a non-reentrant `Threads.SpinLock` (`base/locks-mt.jl:12-60`). -/
structure SpinLockState where
  owner : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

namespace SpinLockState

def isFree (l : SpinLockState) : Bool :=
  l.owner.isNone

def heldBy (l : SpinLockState) (tid : Nat) : Bool :=
  l.owner == some tid

def trylock (l : SpinLockState) (tid : Nat) : Option SpinLockState :=
  if l.owner.isNone then some { owner := some tid } else none

def unlock (l : SpinLockState) (tid : Nat) : Option SpinLockState :=
  if l.owner == some tid then some { owner := none } else none

end SpinLockState

/-- Multi-step non-atomic `Vector{T}` (`base/array.jl`) where each slot holds
`Option α` (`none` represents an `#undef` uninitialized reference slot).
`activeMutators` tracks threads mid-mutation (`pushfirst!`) so overlapping
unsynchronized mutations expose the intermediate `#undef` slot and stale-length
overwrite of `base/array.jl`. -/
structure SharedVector (α : Type) where
  slots : List (Option α) := []
  activeMutators : Nat := 0
  corrupted : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace SharedVector

def length (v : SharedVector α) : Nat :=
  v.slots.length

def allDefined (v : SharedVector α) : Bool :=
  v.slots.all Option.isSome

def definedValues (v : SharedVector α) : List α :=
  v.slots.filterMap id

/-- Step 1 of `pushfirst!(v, x)` (`base/array.jl:1510-1535`):
reads the current length/slots and shifts elements right by 1, inserting an
`#undef` (`none`) slot at index 0 before the new element is stored. If another
mutator is already active, records a concurrent mutation race (`corrupted`). -/
def pushfirstBegin (v : SharedVector α) : SharedVector α × List (Option α) :=
  let race := 0 < v.activeMutators
  let snapshot := v.slots
  ({ slots := none :: snapshot,
     activeMutators := v.activeMutators + 1,
     corrupted := v.corrupted || race },
   snapshot)

/-- Step 2 of `pushfirst!(v, x)`: writes `some x` into slot 0 of the mutator's
shifted snapshot. -/
def pushfirstFinish (v : SharedVector α) (snapshot : List (Option α)) (x : α) : SharedVector α :=
  let race := 1 < v.activeMutators
  let newSlots :=
    if race then
      some x :: snapshot
    else
      match v.slots with
      | _ :: tail => some x :: tail
      | [] => [some x]
  { slots := newSlots,
    activeMutators := v.activeMutators - 1,
    corrupted := v.corrupted || race }

end SharedVector

/-- Multi-step non-atomic `Dict{K, V}` (`base/dict.jl:380-470`) tracking active
readers and writers so unsynchronized concurrent `get!`, `get`, and `setindex!`
expose stale reads and table races. -/
structure SharedDict (K V : Type) where
  entries : List (K × V) := []
  activeWriters : Nat := 0
  activeReaders : Nat := 0
  raced : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace SharedDict

variable [DecidableEq K]

def lookup (d : SharedDict K V) (k : K) : Option V :=
  (d.entries.find? (fun p => p.1 == k)).map Prod.snd

def getWithDefault (d : SharedDict K V) (k : K) (default : V) : V :=
  (d.lookup k).getD default

def insertOrUpdate (entries : List (K × V)) (k : K) (v : V) : List (K × V) :=
  match entries with
  | [] => [(k, v)]
  | (k', v') :: rest =>
      if k' == k then (k, v) :: rest
      else (k', v') :: insertOrUpdate rest k v

/-- Begin `get!(d, k, default)` (`base/dict.jl:450-470`). -/
def getInsertBegin (d : SharedDict K V) (k : K) (default : V) : SharedDict K V × V :=
  let race := 0 < d.activeWriters || 0 < d.activeReaders
  let val := d.getWithDefault k default
  let entries' :=
    match d.lookup k with
    | some _ => d.entries
    | none => insertOrUpdate d.entries k default
  ({ entries := entries',
     activeWriters := d.activeWriters + 1,
     activeReaders := d.activeReaders,
     raced := d.raced || race },
   val)

def getInsertFinish (d : SharedDict K V) : SharedDict K V :=
  { d with activeWriters := d.activeWriters - 1 }

/-- Begin `setindex!(d, v, k)` (`base/dict.jl:380-415`). -/
def setBegin (d : SharedDict K V) (k : K) (v : V) : SharedDict K V :=
  let race := 0 < d.activeWriters || 0 < d.activeReaders
  { entries := insertOrUpdate d.entries k v,
    activeWriters := d.activeWriters + 1,
    activeReaders := d.activeReaders,
    raced := d.raced || race }

def setFinish (d : SharedDict K V) : SharedDict K V :=
  { d with activeWriters := d.activeWriters - 1 }

/-- Begin `get(d, k, default)` (`base/dict.jl:435-448`). -/
def getBegin (d : SharedDict K V) (k : K) (default : V) : SharedDict K V × V :=
  let race := 0 < d.activeWriters
  ({ d with activeReaders := d.activeReaders + 1,
            raced := d.raced || race },
   d.getWithDefault k default)

def getEnd (d : SharedDict K V) : SharedDict K V :=
  { d with activeReaders := d.activeReaders - 1 }

end SharedDict

/-- C11 mutex synchronization (`JuliaLean.CRuntime.Memory`, C11 5.1.2.4p11):
an unlock of mutex `m` synchronizes-with a subsequent lock of `m`, ordering any
access sequenced before the unlock ahead of any access sequenced after the lock
in `Candidate.happensBefore`. -/
theorem mutex_orders_accesses {Loc Val : Type} [DecidableEq Loc] [DecidableEq Val]
    {c : Memory.Candidate Loc Val} {a1 unlockEv lockEv a2 : c.Id} {m : Nat}
    (hSeq1 : c.sequencedBefore a1 unlockEv = true)
    (hUnlock : (c.event unlockEv).action = .unlock m)
    (hLock : (c.event lockEv).action = .lock m)
    (hOrder : decide (unlockEv.val < lockEv.val) = true)
    (hSeq2 : c.sequencedBefore lockEv a2 = true) :
    c.happensBefore a1 a2 = true := by
  have hb1 : c.happensBefore a1 unlockEv = true :=
    Memory.Candidate.happensBefore_of_sequencedBefore hSeq1
  have hSync : c.synchronizesWith unlockEv lockEv = true := by
    unfold Memory.Candidate.synchronizesWith
    apply Bool.or_eq_true_iff.mpr
    right
    simp [hUnlock, hLock, hOrder]
  have hb2 : c.happensBefore unlockEv lockEv = true :=
    Memory.Candidate.happensBefore_of_synchronizesWith hSync
  have hb3 : c.happensBefore lockEv a2 = true :=
    Memory.Candidate.happensBefore_of_sequencedBefore hSeq2
  exact Memory.Candidate.happensBefore_trans (Memory.Candidate.happensBefore_trans hb1 hb2) hb3

end JuliaLean.Interleave
