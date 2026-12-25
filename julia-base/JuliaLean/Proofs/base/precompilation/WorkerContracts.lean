import JuliaLean.base.precompilation
import JuliaLean.Reasonable
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.precompilation.WorkerContracts

open JuliaLean JuliaLean.base.precompilation JuliaLean.Reasonable JuliaLean.Registry
open JuliaLean.base.locks_mt (M loop)
open JuliaLean.base.condition (GenericCondition)

abbrev CondRuntime W Q L T E S C K I V :=
  JuliaLean.base.condition.Runtime PError W Q L T E S C K I V

private def FreshFields {W Q L T E S C K I V : Type}
    (r : CondRuntime W Q L T E S C K I V) (limit : JInt64) (server : Bool) : Prop :=
  ∀ before w fields after,
    new_worker_limiter_native r limit server before = some (.ok ((w, fields), after)) →
    w.max = limit ∧ w.jobserver = server ∧ fields.active.val = 0 ∧ fields.seq.val = 0 ∧
      fields.waiting.isEmpty = true ∧ fields.ntokens.val = 0

def WorkerStartsEmpty : Prop :=
  ∀ W Q L T E S C K I V (r : CondRuntime W Q L T E S C K I V) limit server, FreshFields r limit server

def WorkerStartsEmptyReasonable : Prop :=
  ∀ W Q L T E S C K I V (r : CondRuntime W Q L T E S C K I V) limit server,
    ReasonableJInt limit → FreshFields r limit server

theorem startsEmpty_weaken : WorkerStartsEmpty → WorkerStartsEmptyReasonable :=
  fun h W Q L T E S C K I V r limit server _ => h W Q L T E S C K I V r limit server

theorem startsEmpty_proven : WorkerStartsEmpty := by
  intro W Q L T E S C K I V r limit server before w fields after constructed
  simp only [new_worker_limiter_native, Bind.bind, Pure.pure, JuliaLean.base.locks_mt.instMonadM] at constructed
  split at constructed <;> simp_all
  rcases constructed with ⟨⟨rfl, rfl⟩, _⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem startsEmpty_reasonable_proven : WorkerStartsEmptyReasonable := startsEmpty_weaken startsEmpty_proven

private def TokenlessRelease {W Q L T E S C K I V : Type}
    (r : CondRuntime (WorkerWorld W) Q L T E S C K I V) : Prop :=
  ∀ post before, before.1.ntokens.val = 0 →
    release_worker_baseline_native r post before = some (.ok (false, before))

def TokenlessReleaseNeverPosts : Prop :=
  ∀ W Q L T E S C K I V (r : CondRuntime (WorkerWorld W) Q L T E S C K I V), TokenlessRelease r

theorem tokenlessRelease_proven : TokenlessReleaseNeverPosts := by
  intro W Q L T E S C K I V r post before noToken
  have loaded : (nativeLimiterOps r).loadNtokens before =
      some (.ok (before.1.ntokens, before)) := rfl
  unfold release_worker_baseline_native loop
  simp [Bind.bind, Pure.pure, JuliaLean.base.locks_mt.instMonadM, loaded, noToken]

private def NoJobserverRelease {W Q L T E S C K I V : Type}
    (r : CondRuntime (WorkerWorld W) Q L T E S C K I V)
    (w : WorkerLimiter (GenericCondition Q L)) : Prop :=
  ∀ post, w.jobserver = false → release_worker_native r w post = release_worker_slot_native r w

def NoJobserverDoesNotPost : Prop :=
  ∀ W Q L T E S C K I V (r : CondRuntime (WorkerWorld W) Q L T E S C K I V) w,
    NoJobserverRelease r w

theorem noJobserver_proven : NoJobserverDoesNotPost := by
  intro W Q L T E S C K I V r w post disabled
  simp [release_worker_native, disabled] <;> rfl

private def WorkerAcquireError {W Q L T E S C K I V : Type}
    (r : CondRuntime (WorkerWorld W) Q L T E S C K I V)
    (w : WorkerLimiter (GenericCondition Q L)) (priority : F64) : Prop :=
  ∀ token clock sleep debug cancel before e after,
    acquire_worker_slot_native r w priority before = some (.error (e, after)) →
    acquire_worker_native r w priority token clock sleep debug cancel before = some (.error (e, after))

def AcquireSlotFailureSkipsJobserver : Prop :=
  ∀ W Q L T E S C K I V (r : CondRuntime (WorkerWorld W) Q L T E S C K I V) w priority,
    WorkerAcquireError r w priority

def AcquireSlotFailureSkipsJobserverReasonable : Prop :=
  ∀ W Q L T E S C K I V (r : CondRuntime (WorkerWorld W) Q L T E S C K I V) w priority,
    ReasonableFl priority → WorkerAcquireError r w priority

theorem acquireFailure_weaken :
    AcquireSlotFailureSkipsJobserver → AcquireSlotFailureSkipsJobserverReasonable :=
  fun h W Q L T E S C K I V r w priority _ => h W Q L T E S C K I V r w priority

theorem acquireFailure_proven : AcquireSlotFailureSkipsJobserver := by
  intro W Q L T E S C K I V r w priority token clock sleep debug cancel before e after failed
  simp [acquire_worker_native, Bind.bind, JuliaLean.base.locks_mt.instMonadM, failed]

theorem acquireFailure_reasonable_proven : AcquireSlotFailureSkipsJobserverReasonable :=
  acquireFailure_weaken acquireFailure_proven

private def CallbackAcquisitionError {W Q L T E S C K I V A : Type}
    (r : CondRuntime (WorkerWorld W) Q L T E S C K I V)
    (w : WorkerLimiter (GenericCondition Q L)) (priority : F64)
    (body : M PError (WorkerWorld W) A) : Prop :=
  ∀ token clock sleep debug cancel post before e after,
    acquire_worker_native r w priority token clock sleep debug cancel before = some (.error (e, after)) →
    with_worker_native r w priority token clock sleep debug cancel post body before =
      some (.error (e, after))

def CallbackSkippedOnAcquireError : Prop :=
  ∀ W Q L T E S C K I V A (r : CondRuntime (WorkerWorld W) Q L T E S C K I V) w priority
    (body : M PError (WorkerWorld W) A), CallbackAcquisitionError r w priority body

def CallbackSkippedOnAcquireErrorReasonable : Prop :=
  ∀ W Q L T E S C K I V A (r : CondRuntime (WorkerWorld W) Q L T E S C K I V) w priority
    (body : M PError (WorkerWorld W) A), ReasonableFl priority → CallbackAcquisitionError r w priority body

theorem callbackAcquire_weaken :
    CallbackSkippedOnAcquireError → CallbackSkippedOnAcquireErrorReasonable :=
  fun h W Q L T E S C K I V A r w priority body _ => h W Q L T E S C K I V A r w priority body

theorem callbackAcquire_proven : CallbackSkippedOnAcquireError := by
  intro W Q L T E S C K I V A r w priority body token clock sleep debug cancel post before e after failed
  simp [with_worker_native, Bind.bind, JuliaLean.base.locks_mt.instMonadM, failed]

theorem callbackAcquire_reasonable_proven : CallbackSkippedOnAcquireErrorReasonable :=
  callbackAcquire_weaken callbackAcquire_proven

private def InactiveBaseline {W Q L T E S C K I V : Type}
    (r : CondRuntime (WorkerWorld W) Q L T E S C K I V)
    (start : JInt .u64) : Prop :=
  ∀ token clock sleep debug cancel initial started inactive,
    clock initial = some (.ok (start, started)) →
    token started = some (.ok (JInt.lit .i32 (-1), inactive)) →
    acquire_worker_baseline_native r token clock sleep debug cancel initial =
      some (.ok (false, inactive))

def InactiveBaselineSkipsCancelAndSleep : Prop :=
  ∀ W Q L T E S C K I V (r : CondRuntime (WorkerWorld W) Q L T E S C K I V) start,
    InactiveBaseline r start

def InactiveBaselineSkipsCancelAndSleepReasonable : Prop :=
  ∀ W Q L T E S C K I V (r : CondRuntime (WorkerWorld W) Q L T E S C K I V) start,
    ReasonableJInt start → InactiveBaseline r start

theorem inactiveBaseline_weaken :
    InactiveBaselineSkipsCancelAndSleep → InactiveBaselineSkipsCancelAndSleepReasonable :=
  fun h W Q L T E S C K I V r start _ => h W Q L T E S C K I V r start

theorem inactiveBaseline_proven : InactiveBaselineSkipsCancelAndSleep := by
  intro W Q L T E S C K I V r start token clock sleep debug cancel initial started inactive timeRead reply
  unfold acquire_worker_baseline_native
  simp only [Bind.bind, JuliaLean.base.locks_mt.instMonadM, timeRead]
  unfold loop
  simp [Bind.bind, Pure.pure, JuliaLean.base.locks_mt.instMonadM, reply] <;> rfl

theorem inactiveBaseline_reasonable_proven : InactiveBaselineSkipsCancelAndSleepReasonable :=
  inactiveBaseline_weaken inactiveBaseline_proven

private def WorkerReleaseLockFailure {W Q L T E S C K I V : Type}
    (r : CondRuntime (WorkerWorld W) Q L T E S C K I V) (w : WorkerLimiter (GenericCondition Q L))
    (before : WorkerWorld W) : Prop :=
  ∀ err after,
    JuliaLean.base.condition.lockCondition r w.cond before = some (.error (err, after)) →
    release_worker_slot_native r w before = some (.error (err, after))

def WorkerReleaseRequiresLock : Prop :=
  ∀ W Q L T E S C K I V (r : CondRuntime (WorkerWorld W) Q L T E S C K I V) w before,
    WorkerReleaseLockFailure r w before

def WorkerReleaseRequiresLockReasonable : Prop :=
  ∀ W Q L T E S C K I V (r : CondRuntime (WorkerWorld W) Q L T E S C K I V) w before,
    ReasonableJInt before.1.active → WorkerReleaseLockFailure r w before

theorem workerReleaseLock_weaken : WorkerReleaseRequiresLock → WorkerReleaseRequiresLockReasonable :=
  fun h W Q L T E S C K I V r w before _ => h W Q L T E S C K I V r w before

theorem workerReleaseLock_proven : WorkerReleaseRequiresLock := by
  intro W Q L T E S C K I V r w before err after failed
  simp [release_worker_slot_native, _release_slot, nativeLimiterOps, Bind.bind, failed]

theorem workerReleaseLock_reasonable_proven : WorkerReleaseRequiresLockReasonable :=
  workerReleaseLock_weaken workerReleaseLock_proven

def entries : List Entry := [
  { id := "precompilation-worker-slot-release-requires-lock", juliaFile := "base/precompilation.jl"
    juliaFns := ["_release_slot"]
    statement := "A condition lock error leaves the release without decrementing the active slot count or notifying waiters."
    source := "base/precompilation.jl:124-130", status := .proven
    prop := ``WorkerReleaseRequiresLock, thm := some ``workerReleaseLock_proven
    rprop := some ``WorkerReleaseRequiresLockReasonable, rweaken := some ``workerReleaseLock_weaken
    rstatus := .proven, rthm := some ``workerReleaseLock_reasonable_proven },
  { id := "precompilation-worker-initial-state", juliaFile := "base/precompilation.jl"
    juliaFns := ["WorkerLimiter"]
    statement := "A newly allocated worker limiter starts with zero active workers, sequence number, and tokens, and an empty wait vector."
    source := "base/precompilation.jl:62-63", status := .proven
    prop := ``WorkerStartsEmpty, thm := some ``startsEmpty_proven
    rprop := some ``WorkerStartsEmptyReasonable, rweaken := some ``startsEmpty_weaken
    rstatus := .proven, rthm := some ``startsEmpty_reasonable_proven },
  { id := "precompilation-baseline-inactive-skips-cancel-and-sleep", juliaFile := "base/precompilation.jl"
    juliaFns := ["_jobserver_acquire_baseline"]
    statement := "A torn-down jobserver ends baseline polling before invoking cancellation or sleeping."
    source := "base/precompilation.jl:75-96", status := .proven
    prop := ``InactiveBaselineSkipsCancelAndSleep, thm := some ``inactiveBaseline_proven
    rprop := some ``InactiveBaselineSkipsCancelAndSleepReasonable, rweaken := some ``inactiveBaseline_weaken
    rstatus := .proven, rthm := some ``inactiveBaseline_reasonable_proven },
  { id := "precompilation-baseline-release-no-token", juliaFile := "base/precompilation.jl"
    juliaFns := ["_jobserver_release_baseline"]
    statement := "A release with no baseline tokens returns false without touching the limiter or calling the C release primitive."
    source := "base/precompilation.jl:98-108", status := .proven
    prop := ``TokenlessReleaseNeverPosts, thm := some ``tokenlessRelease_proven },
  { id := "precompilation-worker-slot-error-before-jobserver", juliaFile := "base/precompilation.jl"
    juliaFns := ["Base.acquire(w::WorkerLimiter)"]
    statement := "If slot acquisition raises an error, the limiter preserves the error state and does not try to acquire a jobserver token."
    source := "base/precompilation.jl:132-143", status := .proven
    prop := ``AcquireSlotFailureSkipsJobserver, thm := some ``acquireFailure_proven
    rprop := some ``AcquireSlotFailureSkipsJobserverReasonable, rweaken := some ``acquireFailure_weaken
    rstatus := .proven, rthm := some ``acquireFailure_reasonable_proven },
  { id := "precompilation-worker-release-without-jobserver", juliaFile := "base/precompilation.jl"
    juliaFns := ["Base.release"]
    statement := "A jobserver-disabled release performs only the slot release and never posts a token."
    source := "base/precompilation.jl:145-149", status := .proven
    prop := ``NoJobserverDoesNotPost, thm := some ``noJobserver_proven },
  { id := "precompilation-worker-callback-skipped-on-acquire-error", juliaFile := "base/precompilation.jl"
    juliaFns := ["Base.acquire(f, w::WorkerLimiter)"]
    statement := "An acquire error preserves the world and skips both the callback and release."
    source := "base/precompilation.jl:151-158", status := .proven
    prop := ``CallbackSkippedOnAcquireError, thm := some ``callbackAcquire_proven
    rprop := some ``CallbackSkippedOnAcquireErrorReasonable, rweaken := some ``callbackAcquire_weaken
    rstatus := .proven, rthm := some ``callbackAcquire_reasonable_proven }
]

end JuliaLean.Proofs.base.precompilation.WorkerContracts
