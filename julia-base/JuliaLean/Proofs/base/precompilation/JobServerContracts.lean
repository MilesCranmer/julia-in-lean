import JuliaLean.base.precompilation
import JuliaLean.Reasonable
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.precompilation.JobServerContracts

open JuliaLean JuliaLean.base.precompilation JuliaLean.base.env JuliaLean.Reasonable

set_option maxRecDepth 4096
open JuliaLean.Registry

/-- The source parses a representable, positive thread override before passing
it to the C jobserver. A width mismatch should not abort Julia precompilation. -/
def ThreadBudgetFitsCint : Prop :=
  ∀ cpu override budget,
    precompile_thread_budget cpu (some override) = .ok budget →
    budget.val ≤ IntTy.max .i32

def ThreadBudgetFitsCintReasonable : Prop :=
  ∀ cpu override budget (parsed : JInt64), ReasonableJInt cpu →
    ParsePrint.IntParse.tryparse .i64 (override.map fun b => JInt.lit .u8 b.toNat) =
      .ok (some parsed) → ReasonableJInt parsed →
    precompile_thread_budget cpu (some override) = .ok budget →
    budget.val ≤ IntTy.max .i32

theorem threadBudgetFitsCint_weaken : ThreadBudgetFitsCint → ThreadBudgetFitsCintReasonable :=
  fun h cpu override budget _ _ _ _ => h cpu override budget

private def budgetInput : Bytes := [50, 49, 52, 55, 52, 56, 51, 54, 52, 56]

private theorem budgetParses :
    ParsePrint.IntParse.tryparse .i64 (budgetInput.map fun b => JInt.lit .u8 b.toNat) =
      .ok (some (ji 2147483648)) := by
  decide

private theorem budgetWitness :
    precompile_thread_budget (ji 4) (some budgetInput) = .ok (ji 2147483648) := by
  simp only [precompile_thread_budget, Option.getD_some, budgetParses, bind, Except.bind]
  decide

private theorem budgetWitnessTooLarge : ¬ (ji 2147483648).val ≤ IntTy.max .i32 := by decide

theorem threadBudgetFitsCint_refuted : ¬ ThreadBudgetFitsCint := by
  intro h
  exact budgetWitnessTooLarge (h (ji 4) budgetInput (ji 2147483648) budgetWitness)

theorem threadBudgetFitsCint_reasonable_refuted : ¬ ThreadBudgetFitsCintReasonable := by
  intro h
  apply budgetWitnessTooLarge
  exact h (ji 4) budgetInput (ji 2147483648) (ji 2147483648)
    (by decide) budgetParses (by decide) budgetWitness

/-- Julia fails the conversion before issuing `jl_precompile_jobserver_create`. -/
theorem budgetWitnessSetup {P : Type} (j : JobserverOps (Except PError) P) :
    setup_precompile_jobserver j (ji 2147483648) = .error .inexactError := by
  rfl

def SetupRejectsBeforeCreate : Prop :=
  ∀ (World Cache WideKey WideBuffer Ptr : Type) platform
    (win : WindowsEnvOps World Cache String WideKey WideBuffer)
    (posix : PosixEnvOps World String Ptr) (calls : JobserverCalls World Ptr) (budget : JInt64),
    IntTy.max .i32 < budget.val →
    setup_precompile_jobserver_native platform win posix calls budget = pure (.error .inexactError)

def SetupRejectsBeforeCreateReasonable : Prop :=
  ∀ (World Cache WideKey WideBuffer Ptr : Type) platform
    (win : WindowsEnvOps World Cache String WideKey WideBuffer)
    (posix : PosixEnvOps World String Ptr) (calls : JobserverCalls World Ptr) (budget : JInt64),
    ReasonableJInt budget → IntTy.max .i32 < budget.val →
    setup_precompile_jobserver_native platform win posix calls budget = pure (.error .inexactError)

theorem setupRejects_weaken : SetupRejectsBeforeCreate → SetupRejectsBeforeCreateReasonable :=
  fun h world cache key buf ptr platform win posix calls budget _ =>
    h world cache key buf ptr platform win posix calls budget

theorem setupRejects_proven : SetupRejectsBeforeCreate := by
  intro world cache key buf ptr platform win posix calls budget overflow
  simp [setup_precompile_jobserver_native, overflow]

theorem setupRejects_reasonable_proven : SetupRejectsBeforeCreateReasonable :=
  setupRejects_weaken setupRejects_proven

def TeardownStopsOnDestroyError : Prop :=
  ∀ (World Cache WideKey WideBuffer Ptr : Type) platform
    (win : WindowsEnvOps World Cache String WideKey WideBuffer)
    (posix : PosixEnvOps World String Ptr) (calls : JobserverCalls World Ptr) before after err,
    calls.destroy before = some (.error (err, after)) →
    teardown_precompile_jobserver_native platform win posix calls before = some (.error (err, after))

theorem teardownStopsOnDestroyError_proven : TeardownStopsOnDestroyError := by
  intro world cache key buf ptr platform win posix calls before after err failure
  simp [teardown_precompile_jobserver_native, Bind.bind, JuliaLean.base.io.instMonadM, failure]

def FreeSlotAdmitsOnlyWaiter : Prop :=
  ∀ (priority : F64),
    let key : Key := (priority, ji (-1))
    worker_slot_waits (ji 0) (ji 1) [key] key = .ok false

def FreeSlotAdmitsOnlyWaiterReasonable : Prop :=
  ∀ (priority : F64), ReasonableFl priority →
    let key : Key := (priority, ji (-1))
    worker_slot_waits (ji 0) (ji 1) [key] key = .ok false

theorem freeSlotAdmits_weaken : FreeSlotAdmitsOnlyWaiter → FreeSlotAdmitsOnlyWaiterReasonable :=
  fun h p _ => h p

private def nanPriority : F64 := fl 0x7ff8000000000000

private theorem nanWaits : worker_slot_waits (ji 0) (ji 1)
    [(nanPriority, ji (-1))] (nanPriority, ji (-1)) = .ok true := by
  rfl

theorem freeSlotAdmits_refuted : ¬ FreeSlotAdmitsOnlyWaiter := by
  intro h
  have blocked := h nanPriority
  change worker_slot_waits (ji 0) (ji 1)
    [(nanPriority, ji (-1))] (nanPriority, ji (-1)) = .ok false at blocked
  rw [nanWaits] at blocked
  contradiction

theorem freeSlotAdmits_reasonable_refuted : ¬ FreeSlotAdmitsOnlyWaiterReasonable := by
  intro h
  have blocked := h nanPriority (Or.inl rfl)
  change worker_slot_waits (ji 0) (ji 1)
    [(nanPriority, ji (-1))] (nanPriority, ji (-1)) = .ok false at blocked
  rw [nanWaits] at blocked
  contradiction

def NonNaNSoleWaiterDoesNotWait : Prop :=
  ∀ (active limit : JInt64) (priority : F64) (seq : JInt64),
    active.val < limit.val → priority.isnan = false →
    worker_slot_waits active limit [(priority, seq)] (priority, seq) = .ok false

def NonNaNSoleWaiterDoesNotWaitReasonable : Prop :=
  ∀ (active limit : JInt64) (priority : F64) (seq : JInt64),
    ReasonableJInt active → ReasonableJInt limit → ReasonableFl priority → ReasonableJInt seq →
    active.val < limit.val → priority.isnan = false →
    worker_slot_waits active limit [(priority, seq)] (priority, seq) = .ok false

theorem nonNaNSoleWaiter_weaken :
    NonNaNSoleWaiterDoesNotWait → NonNaNSoleWaiterDoesNotWaitReasonable :=
  fun h active limit priority seq _ _ _ _ => h active limit priority seq

theorem nonNaNSoleWaiter_proven : NonNaNSoleWaiterDoesNotWait := by
  intro active limit priority seq free normal
  have notFull : ¬ (limit.val ≤ active.val) := by omega
  simp [worker_slot_waits, worker_waiting_maximum, worker_key_equal, notFull,
    JuliaLean.base.float.eq_float, JuliaLean.C.jlEqFloat, JuliaLean.Promotion.Fl.eq,
    normal, Bind.bind, Except.bind, pure, Except.pure]

theorem nonNaNSoleWaiter_reasonable_proven : NonNaNSoleWaiterDoesNotWaitReasonable :=
  nonNaNSoleWaiter_weaken nonNaNSoleWaiter_proven

def TaskLimitClampsExplicitNonpositiveValues : Prop :=
  ∀ windows cpu (raw : Bytes) parsed,
    ParsePrint.IntParse.tryparse .i64 (raw.map fun b => JInt.lit .u8 b.toNat) = .ok (some parsed) →
    parsed.val ≤ 0 → precompile_task_count windows cpu (some raw) = .ok (ji 1)

def TaskLimitClampsExplicitNonpositiveValuesReasonable : Prop :=
  ∀ windows cpu raw parsed, ReasonableJInt cpu → ReasonableJInt parsed →
    ParsePrint.IntParse.tryparse .i64 (raw.map fun b => JInt.lit .u8 b.toNat) = .ok (some parsed) →
    parsed.val ≤ 0 → precompile_task_count windows cpu (some raw) = .ok (ji 1)

theorem taskLimitClamps_weaken :
    TaskLimitClampsExplicitNonpositiveValues → TaskLimitClampsExplicitNonpositiveValuesReasonable :=
  fun h windows cpu raw parsed _ _ => h windows cpu raw parsed

theorem taskLimitClamps_proven : TaskLimitClampsExplicitNonpositiveValues := by
  intro windows cpu raw parsed parses nonpositive
  have hp : parsed.val ≤ 1 := by omega
  simp [precompile_task_count, parses, bind, Except.bind, pure, Except.pure, Int.max_eq_left hp]

theorem taskLimitClamps_reasonable_proven : TaskLimitClampsExplicitNonpositiveValuesReasonable :=
  taskLimitClamps_weaken taskLimitClamps_proven

theorem taskLimitInvalid :
    precompile_task_count false (ji 32) (some [110, 47, 97]) = .ok (ji 1) := by
  decide

def entries : List Entry := [
  { id := "precompilation-single-ordered-waiter-uses-free-slot", juliaFile := "base/precompilation.jl"
    juliaFns := ["_acquire_slot"]
    statement := "A sole waiter with a non-NaN priority need not wait when the worker limit has room."
    source := "base/precompilation.jl:110-122", status := .proven
    prop := ``NonNaNSoleWaiterDoesNotWait, thm := some ``nonNaNSoleWaiter_proven
    rprop := some ``NonNaNSoleWaiterDoesNotWaitReasonable, rweaken := some ``nonNaNSoleWaiter_weaken
    rstatus := .proven, rthm := some ``nonNaNSoleWaiter_reasonable_proven },
  { id := "precompilation-jobserver-rejects-cint-overflow", juliaFile := "base/precompilation.jl"
    juliaFns := ["setup_precompile_jobserver!"]
    statement := "An oversized jobserver budget fails conversion before the create call or any environment write."
    source := "base/precompilation.jl:20-28", status := .proven
    prop := ``SetupRejectsBeforeCreate, thm := some ``setupRejects_proven
    rprop := some ``SetupRejectsBeforeCreateReasonable, rweaken := some ``setupRejects_weaken
    rstatus := .proven, rthm := some ``setupRejects_reasonable_proven },
  { id := "precompilation-jobserver-teardown-order", juliaFile := "base/precompilation.jl"
    juliaFns := ["teardown_precompile_jobserver!"]
    statement := "If destruction fails, teardown preserves the error and any side effects and does not delete the environment variable."
    source := "base/precompilation.jl:30-34", status := .proven
    prop := ``TeardownStopsOnDestroyError, thm := some ``teardownStopsOnDestroyError_proven },
  { id := "precompilation-task-limit-positive-clamp", juliaFile := "base/precompilation.jl"
    juliaFns := ["do_precompile"]
    statement := "When a task override parses as a nonpositive Int, the driver chooses one task."
    source := "base/precompilation.jl:3314-3316", status := .proven
    prop := ``TaskLimitClampsExplicitNonpositiveValues, thm := some ``taskLimitClamps_proven
    rprop := some ``TaskLimitClampsExplicitNonpositiveValuesReasonable, rweaken := some ``taskLimitClamps_weaken
    rstatus := .proven, rthm := some ``taskLimitClamps_reasonable_proven },
  { id := "precompilation-thread-override-cint-overflow", juliaFile := "base/precompilation.jl"
    juliaFns := ["do_precompile"]
    statement := "The shared precompilation budget selected from a positive native Int override fits Cint."
    source := "base/precompilation.jl:3405-3408", status := .refuted
    prop := ``ThreadBudgetFitsCint, thm := some ``threadBudgetFitsCint_refuted
    rprop := some ``ThreadBudgetFitsCintReasonable, rweaken := some ``threadBudgetFitsCint_weaken
    rstatus := .refuted, rthm := some ``threadBudgetFitsCint_reasonable_refuted
    issue := "none found"
    notes := "Witness: JULIA_PRECOMPILE_THREADS=2147483648, with a parallel precompilation request and four effective CPU threads." },
  { id := "precompilation-nan-priority-blocks-free-slot", juliaFile := "base/precompilation.jl"
    juliaFns := ["_acquire_slot"]
    statement := "The sole queued worker is admitted when a slot is free, for every Float64 priority."
    source := "base/precompilation.jl:110-122", status := .todo
    prop := ``FreeSlotAdmitsOnlyWaiter
    rprop := some ``FreeSlotAdmitsOnlyWaiterReasonable, rweaken := some ``freeSlotAdmits_weaken
    notes := "Witness: a fresh WorkerLimiter(1, false) with priority NaN." }
]

end JuliaLean.Proofs.base.precompilation.JobServerContracts
