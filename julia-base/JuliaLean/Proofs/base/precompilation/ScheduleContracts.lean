import JuliaLean.base.precompilation
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.precompilation.ScheduleContracts

open JuliaLean JuliaLean.base JuliaLean.base.precompilation JuliaLean.Reasonable JuliaLean.Registry
open JuliaLean.base.locks_mt (M loop)
open JuliaLean.base.pkgid (PkgId)

private def CachedHeight (Lock Spec W : Type) (ops : JuliaLean.base.set.DictRuntime PkgId)
    (liftDict : {A : Type} → dict.DictResult A → M PError (PriorityWorld Lock Spec W) A)
    (liftSet : {A : Type} → JuliaLean.base.set.Result A → M PError (PriorityWorld Lock Spec W) A)
    (estimate : Option Spec → M PError (PriorityWorld Lock Spec W) F64)
    (pkg : PkgId) (world : PriorityWorld Lock Spec W) : Prop :=
  ∀ cached,
    liftDict (dict.get ops.hash pkgid.eq world.1.height pkg ()) world =
      some (.ok (.inl cached, world)) →
    schedule_height_native ops liftDict liftSet estimate pkg world = some (.ok (cached, world))

def CachedHeightSkipsTraversal : Prop :=
  ∀ Lock Spec W ops liftDict liftSet estimate pkg world,
    CachedHeight Lock Spec W ops liftDict liftSet estimate pkg world

def CachedHeightSkipsTraversalReasonable : Prop :=
  ∀ Lock Spec W ops liftDict liftSet estimate pkg (world : PriorityWorld Lock Spec W),
    ReasonableShape [(world.1.height.size : Int)] →
    CachedHeight Lock Spec W ops liftDict liftSet estimate pkg world

theorem cachedHeight_weaken : CachedHeightSkipsTraversal → CachedHeightSkipsTraversalReasonable :=
  fun h Lock Spec W ops liftDict liftSet estimate pkg world _ =>
    h Lock Spec W ops liftDict liftSet estimate pkg world

theorem cachedHeight_proven : CachedHeightSkipsTraversal := by
  intro Lock Spec W ops liftDict liftSet estimate pkg world cached success
  unfold schedule_height_native
  unfold loop
  simp only [Bind.bind, Pure.pure, JuliaLean.base.locks_mt.instMonadM, success]
  unfold loop
  rfl

theorem cachedHeight_reasonable_proven : CachedHeightSkipsTraversalReasonable :=
  cachedHeight_weaken cachedHeight_proven

def EmptyGraphPriorityTables : Prop :=
  ∀ (W Lock Spec Task Queue Spin Entry Slot Source Token LockState Value : Type)
    (r : lock.Runtime PError W Lock Task Queue Spin Entry Slot Source Token LockState Value)
    (hash : PkgId → JInt .u64) tablesz
    (liftDict : {A : Type} → dict.DictResult A → M PError W A)
    (sources : dict.DictState PkgId (Option Spec)) before created after,
    liftDict (.ok (dict.dictEmpty PkgId (List PkgId))) before = some (.ok (dict.dictEmpty _ _, before)) →
    lock.newReentrantLock r before = some (.ok (created, after)) →
    new_schedule_priorities_native r hash tablesz liftDict (dict.dictEmpty _ _) sources before =
      some (.ok (⟨created, dict.dictEmpty _ _, sources, dict.dictEmpty _ _,
        dict.dictEmpty _ _, JuliaLean.base.set.emptySet⟩, after))

theorem emptyGraphPriorityTables_proven : EmptyGraphPriorityTables := by
  intro W Lock Spec Task Queue Spin Entry Slot Source Token LockState Value r hash tablesz
    liftDict sources before created after init alloc
  simp [new_schedule_priorities_native, reverseDependencyRows, Bind.bind, Pure.pure,
    JuliaLean.base.locks_mt.instMonadM, show (dict.dictEmpty PkgId (List PkgId)).size = 0 from rfl,
    init, alloc]

def PriorityLockFailureSkipsHeight : Prop :=
  ∀ (W Lock Spec Task Queue Spin Entry Slot Source Token LockState Value : Type)
    (r : lock.Runtime PError (PriorityWorld Lock Spec W) Lock Task Queue Spin Entry Slot Source Token LockState Value)
    (ops : JuliaLean.base.set.DictRuntime PkgId)
    (liftDict : {A : Type} → dict.DictResult A → M PError (PriorityWorld Lock Spec W) A)
    (liftSet : {A : Type} → JuliaLean.base.set.Result A → M PError (PriorityWorld Lock Spec W) A)
    (estimate : Option Spec → M PError (PriorityWorld Lock Spec W) F64) pkg before err after,
    lock.lock r before.1.lock .default before = some (.error (err, after)) →
    schedule_priority_native r ops liftDict liftSet estimate pkg before = some (.error (err, after))

theorem priorityLockFailure_proven : PriorityLockFailureSkipsHeight := by
  intro W Lock Spec Task Queue Spin Entry Slot Source Token LockState Value r
    ops liftDict liftSet estimate pkg before err after failed
  simp [schedule_priority_native, lock.lockReentrantBody, Bind.bind,
    JuliaLean.base.locks_mt.instMonadM, failed]

def PriorityLockFailureSkipsHeightReasonable : Prop :=
  ∀ (W Lock Spec Task Queue Spin Entry Slot Source Token LockState Value : Type)
    (r : lock.Runtime PError (PriorityWorld Lock Spec W) Lock Task Queue Spin Entry Slot Source Token LockState Value)
    (ops : JuliaLean.base.set.DictRuntime PkgId)
    (liftDict : {A : Type} → dict.DictResult A → M PError (PriorityWorld Lock Spec W) A)
    (liftSet : {A : Type} → JuliaLean.base.set.Result A → M PError (PriorityWorld Lock Spec W) A)
    (estimate : Option Spec → M PError (PriorityWorld Lock Spec W) F64) pkg before err after,
    ReasonableShape [(before.1.dependents.size : Int)] →
    lock.lock r before.1.lock .default before = some (.error (err, after)) →
    schedule_priority_native r ops liftDict liftSet estimate pkg before = some (.error (err, after))

theorem priorityLockFailure_weaken :
    PriorityLockFailureSkipsHeight → PriorityLockFailureSkipsHeightReasonable :=
  fun h W L S T Q P E I R K LS A r ops ld ls est pkg before err after _ failed =>
    h W L S T Q P E I R K LS A r ops ld ls est pkg before err after failed

theorem priorityLockFailure_reasonable_proven : PriorityLockFailureSkipsHeightReasonable :=
  priorityLockFailure_weaken priorityLockFailure_proven

def entries : List Entry := [
  { id := "precompilation-empty-graph-priority-tables", juliaFile := "base/precompilation.jl"
    juliaFns := ["SchedulePriorities"]
    statement := "An empty graph starts with no reverse dependencies or cached priorities and preserves the source table."
    source := "base/precompilation.jl:2630-2638", status := .proven
    prop := ``EmptyGraphPriorityTables, thm := some ``emptyGraphPriorityTables_proven },
  { id := "precompilation-priority-lock-before-height", juliaFile := "base/precompilation.jl"
    juliaFns := ["schedule_priority"]
    statement := "A lock acquisition error skips schedule height traversal and preserves the error state."
    source := "base/precompilation.jl:2640", status := .proven
    prop := ``PriorityLockFailureSkipsHeight, thm := some ``priorityLockFailure_proven
    rprop := some ``PriorityLockFailureSkipsHeightReasonable, rweaken := some ``priorityLockFailure_weaken
    rstatus := .proven, rthm := some ``priorityLockFailure_reasonable_proven },
  { id := "precompilation-cached-height-no-traversal", juliaFile := "base/precompilation.jl"
    juliaFns := ["schedule_height!"]
    statement := "A cache hit returns the stored priority without changing the visiting set or estimating source cost."
    source := "base/precompilation.jl:2643-2654", status := .proven
    prop := ``CachedHeightSkipsTraversal, thm := some ``cachedHeight_proven
    rprop := some ``CachedHeightSkipsTraversalReasonable, rweaken := some ``cachedHeight_weaken
    rstatus := .proven, rthm := some ``cachedHeight_reasonable_proven }
]

end JuliaLean.Proofs.base.precompilation.ScheduleContracts
