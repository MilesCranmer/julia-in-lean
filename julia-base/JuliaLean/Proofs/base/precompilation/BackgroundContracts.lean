import JuliaLean.base.precompilation
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.precompilation.BackgroundContracts

open JuliaLean JuliaLean.base JuliaLean.base.precompilation JuliaLean.Reasonable JuliaLean.Registry
open JuliaLean.base.locks_mt (M)
open JuliaLean.base.pkgid (PkgId)

abbrev BackgroundLock T W Q P E I R K S A :=
  lock.Runtime PError (BackgroundWorld T W) T.Lock T.Tsk Q P E I R K S A

abbrev BackgroundTask T W Q E I R K S A :=
  task.Runtime PError (BackgroundWorld T W) T.Tsk Q T.Lock E I R K S A

def BackgroundTaskQueryLockFailure : Prop :=
  ∀ (T : Rt) (W Q P E I R K S A : Type) (lr : BackgroundLock T W Q P E I R K S A)
    (tr : BackgroundTask T W Q E I R K S A) before err after,
    lock.lock lr before.1.lock .default before = some (.error (err, after)) →
    is_precompiling_in_background_native lr tr before = some (.error (err, after))

theorem backgroundTaskQueryLock_proven : BackgroundTaskQueryLockFailure := by
  intro T W Q P E I R K S A lr tr before err after failed
  simp [is_precompiling_in_background_native, lock_BG_native_body, lock.lockReentrantBody,
    Bind.bind, failed]

private def PendingQueryLockFailure {T W Q P E I R K S A}
    (lr : BackgroundLock T W Q P E I R K S A) (tr : BackgroundTask T W Q E I R K S A)
    (pkg : PkgId) (before : BackgroundWorld T W) : Prop :=
  ∀ hash lookup liftDict err after,
    lock.lock lr before.1.lock .default before = some (.error (err, after)) →
    is_package_pending_native lr tr hash lookup liftDict pkg before = some (.error (err, after))

def PendingQueryRequiresLock : Prop :=
  ∀ (T : Rt) (W Q P E I R K S A : Type) (lr : BackgroundLock T W Q P E I R K S A)
    (tr : BackgroundTask T W Q E I R K S A) pkg before, PendingQueryLockFailure lr tr pkg before

def PendingQueryRequiresLockReasonable : Prop :=
  ∀ (T : Rt) (W Q P E I R K S A : Type) (lr : BackgroundLock T W Q P E I R K S A)
    (tr : BackgroundTask T W Q E I R K S A) (pkg : PkgId) before,
    ReasonableShape [(pkg.name.length : Int)] → PendingQueryLockFailure lr tr pkg before

theorem pendingQueryLock_weaken : PendingQueryRequiresLock → PendingQueryRequiresLockReasonable :=
  fun h T W Q P E I R K S A lr tr pkg before _ => h T W Q P E I R K S A lr tr pkg before

theorem pendingQueryLock_proven : PendingQueryRequiresLock := by
  intro T W Q P E I R K S A lr tr pkg before hash lookup liftDict err after failed
  simp [is_package_pending_native, lock_BG_native_body, lock.lockReentrantBody, Bind.bind, failed]

theorem pendingQueryLock_reasonable_proven : PendingQueryRequiresLockReasonable :=
  pendingQueryLock_weaken pendingQueryLock_proven

def SignalBroadcastRequiresLock : Prop :=
  ∀ (T : Rt) (W Q P E I R K S A CE CQ CL CT CW CK : Type)
    (lr : BackgroundLock T W Q P E I R K S A)
    (r : channels.Runtime CE (BackgroundWorld T W) T.SigChan CQ CL CT CW CK (JInt .i32))
    raise sig before err after,
    lock.lock lr before.1.lock .default before = some (.error (err, after)) →
    broadcast_signal_native lr r raise sig before = some (.error (err, after))

theorem signalBroadcastLock_proven : SignalBroadcastRequiresLock := by
  intro T W Q P E I R K S A CE CQ CL CT CW CK lr r raise sig before err after failed
  simp [broadcast_signal_native, lock_BG_native_body, lock.lockReentrantBody, Bind.bind, failed]

def SignalBroadcastRequiresLockReasonable : Prop :=
  ∀ (T : Rt) (W Q P E I R K S A CE CQ CL CT CW CK : Type)
    (lr : BackgroundLock T W Q P E I R K S A)
    (r : channels.Runtime CE (BackgroundWorld T W) T.SigChan CQ CL CT CW CK (JInt .i32))
    raise (sig : JInt .i32) before err after,
    ReasonableJInt sig →
    lock.lock lr before.1.lock .default before = some (.error (err, after)) →
    broadcast_signal_native lr r raise sig before = some (.error (err, after))

theorem signalBroadcastLock_weaken :
    SignalBroadcastRequiresLock → SignalBroadcastRequiresLockReasonable :=
  fun h T W Q P E I R K S A CE CQ CL CT CW CK lr r raise sig before err after _ =>
    h T W Q P E I R K S A CE CQ CL CT CW CK lr r raise sig before err after

theorem signalBroadcastLock_reasonable_proven : SignalBroadcastRequiresLockReasonable :=
  signalBroadcastLock_weaken signalBroadcastLock_proven


def SignalAllocationFailureSkipsRegistration : Prop :=
  ∀ (T : Rt) (W Q P E I R K S A CE CQ CL CT CW CK : Type)
    (lr : BackgroundLock T W Q P E I R K S A)
    (r : channels.Runtime CE (BackgroundWorld T W) T.SigChan CQ CL CT CW CK (JInt .i32))
    raise before err after,
    (channels.construct r (ji 32)).run before = some (.error (err, after)) →
    make_signal_channel_native lr r raise before = some (.error (raise err, after))

theorem signalAllocationFailure_proven : SignalAllocationFailureSkipsRegistration := by
  intro T W Q P E I R K S A CE CQ CL CT CW CK lr r raise before err after failed
  simp [make_signal_channel_native, lift_background_signal_channel, Bind.bind, failed]

def StopRequiresBackgroundLock : Prop :=
  ∀ (T : Rt) (W Q P E I R K S A CE CQ CL CT CW CK RE RQ RL RT RW RK RV : Type)
    (lr : BackgroundLock T W Q P E I R K S A) (tr : BackgroundTask T W Q E I R K S A)
    (sig : channels.Runtime CE (BackgroundWorld T W) T.SigChan CQ CL CT CW CK (JInt .i32))
    (raise : channels.Error CE CT → PError)
    (req : channels.Runtime RE (BackgroundWorld T W) T.ReqChan RQ RL RT RW RK RV)
    graceful before err after,
    lock.lock lr before.1.lock .default before = some (.error (err, after)) →
    stop_background_precompile_native lr tr sig raise req graceful before = some (.error (err, after))

theorem stopRequiresLock_proven : StopRequiresBackgroundLock := by
  intro T W Q P E I R K S A CE CQ CL CT CW CK RE RQ RL RT RW RK RV
    lr tr sig raise req graceful before err after failed
  simp [stop_background_precompile_native, lock_BG_native_body, lock.lockReentrantBody, Bind.bind, failed]

def NativeSignalRejectsOversizedInteger : Prop :=
  ∀ (T : Rt) (W Q P E I R K S A CE CQ CL CT CW CK : Type)
    (lr : BackgroundLock T W Q P E I R K S A)
    (r : channels.Runtime CE (BackgroundWorld T W) T.SigChan CQ CL CT CW CK (JInt .i32))
    raise sig world,
    IntTy.max .i32 < sig →
    broadcast_signal_integer_native lr r raise sig world = some (.error (.inexactError, world))

theorem nativeSignalWidth_proven : NativeSignalRejectsOversizedInteger := by
  intro T W Q P E I R K S A CE CQ CL CT CW CK lr r raise sig world large
  have invalid : ¬ (IntTy.min .i32 ≤ sig ∧ sig ≤ IntTy.max .i32) :=
    by omega
  simp [broadcast_signal_integer_native, JInt.convert, invalid] <;> rfl

def MarkCompletedRequiresBackgroundLock : Prop :=
  ∀ (T : Rt) (W Q P E I R K S A CQ CL CT CI CS CR CK CX CV : Type)
    (lr : BackgroundLock T W Q P E I R K S A)
    (r : condition.Runtime PError (BackgroundWorld T W) CQ CL CT CI CS CR CK CX CV)
    asCondition sets readSet writeSet
    (liftSet : {A : Type} → JuliaLean.base.set.Result A → M PError (BackgroundWorld T W) A)
    pkg before err after,
    lock.lock lr before.1.lock .default before = some (.error (err, after)) →
    mark_completed_pkgid_native lr r asCondition sets readSet writeSet liftSet pkg before =
      some (.error (err, after))

theorem markCompletedRequiresLock_proven : MarkCompletedRequiresBackgroundLock := by
  intro T W Q P E I R K S A CQ CL CT CI CS CR CK CX CV
    lr r asCondition sets readSet writeSet liftSet pkg before err after failed
  simp [mark_completed_pkgid_native, lock_BG_native_body, lock.lockReentrantBody, Bind.bind, failed]

def NativeSignalRejectsOversizedIntegerReasonable : Prop :=
  ∀ (T : Rt) (W Q P E I R K S A CE CQ CL CT CW CK : Type)
    (lr : BackgroundLock T W Q P E I R K S A)
    (r : channels.Runtime CE (BackgroundWorld T W) T.SigChan CQ CL CT CW CK (JInt .i32))
    raise sig world, ReasonableInt sig →
    IntTy.max .i32 < sig →
    broadcast_signal_integer_native lr r raise sig world = some (.error (.inexactError, world))

theorem nativeSignalWidth_weaken :
    NativeSignalRejectsOversizedInteger → NativeSignalRejectsOversizedIntegerReasonable :=
  fun h T W Q P E I R K S A CE CQ CL CT CW CK lr r raise sig world _ =>
    h T W Q P E I R K S A CE CQ CL CT CW CK lr r raise sig world

theorem nativeSignalWidth_reasonable_proven : NativeSignalRejectsOversizedIntegerReasonable :=
  nativeSignalWidth_weaken nativeSignalWidth_proven

def StopPollBackgroundError : Prop :=
  ∀ (T : Rt) (W Q P E I R K S A EQ EL ET EV : Type)
    (lr : lock.Runtime PError (StopState T W) T.Lock T.Tsk Q P E I R K S A)
    (events : lock.EventOps PError (StopState T W) T.Ev EQ EL ET EV) readEvents
    (liftDict : {A : Type} → dict.DictResult A → M PError (StopState T W) A) before err after,
    lock.lock lr before.background.lock .default before = some (.error (err, after)) →
    should_stop_native lr events readEvents liftDict before = some (.error (err, after))

theorem stopPollBackgroundError_proven : StopPollBackgroundError := by
  intro T W Q P E I R K S A EQ EL ET EV lr events readEvents ld before err after failed
  simp [should_stop_native, lock_BG_native_body, lock.lockReentrantBody, Bind.bind, failed]

def NoPendingPackageSkipsMonitor : Prop :=
  ∀ (T : Rt) (W Q P E I R K S A Stream Styled Printed Result : Type)
    (lr : BackgroundLock T W Q P E I R K S A) (tr : BackgroundTask T W Q E I R K S A)
    hash lookup (liftDict : {A : Type} → dict.DictResult A → M PError (BackgroundWorld T W) A)
    (lockIO : {A : Type} → Stream → M PError (BackgroundWorld T W) A → M PError (BackgroundWorld T W) A)
    (styled : Stream → Bytes → util.Color → M PError (BackgroundWorld T W) Styled)
    (line : Stream → Bytes → Bytes → M PError (BackgroundWorld T W) Printed)
    (monitor : Stream → Bool → PkgId → M PError (BackgroundWorld T W) Result)
    stderr infoColor pkg before after,
    is_package_pending_native lr tr hash lookup liftDict pkg before = some (.ok (false, after)) →
    wait_for_pending_package_native lr tr hash lookup liftDict lockIO styled line monitor stderr infoColor
      pkg before = some (.ok (false, after))

theorem noPendingPackage_proven : NoPendingPackageSkipsMonitor := by
  intro T W Q P E I R K S A Stream Styled Printed Result lr tr hash lookup ld lio styled line monitor
    stderr color pkg before after found
  simp [wait_for_pending_package_native, Bind.bind, Pure.pure, locks_mt.instMonadM, found]

def entries : List Entry := [
  { id := "precompilation-not-pending-skips-background-monitor", juliaFile := "base/precompilation.jl"
    juliaFns := ["wait_for_pending_package"]
    statement := "If the pending query returns false, the waiter returns false without printing or monitoring."
    source := "base/precompilation.jl:1476-1481", status := .proven
    prop := ``NoPendingPackageSkipsMonitor, thm := some ``noPendingPackage_proven },
  { id := "precompilation-stop-poll-background-lock-error", juliaFile := "base/precompilation.jl"
    juliaFns := ["should_stop"]
    statement := "A background lock error prevents the stop poll from touching session flags or notifying waiters."
    source := "base/precompilation.jl:2177-2194", status := .proven
    prop := ``StopPollBackgroundError, thm := some ``stopPollBackgroundError_proven },
  { id := "precompilation-mark-completed-requires-background-lock", juliaFile := "base/precompilation.jl"
    juliaFns := ["mark_completed_pkgid!"]
    statement := "A background lock error prevents the package insertion and condition notification."
    source := "base/precompilation.jl:1495-1501", status := .proven
    prop := ``MarkCompletedRequiresBackgroundLock, thm := some ``markCompletedRequiresLock_proven },
  { id := "precompilation-native-signal-width-check", juliaFile := "base/precompilation.jl"
    juliaFns := ["broadcast_signal(sig::Integer)"]
    statement := "An oversized signal raises a conversion error before acquiring the background lock."
    source := "base/precompilation.jl:1491", status := .proven
    prop := ``NativeSignalRejectsOversizedInteger, thm := some ``nativeSignalWidth_proven
    rprop := some ``NativeSignalRejectsOversizedIntegerReasonable, rweaken := some ``nativeSignalWidth_weaken
    rstatus := .proven, rthm := some ``nativeSignalWidth_reasonable_proven },
  { id := "precompilation-signal-allocation-failure-skips-registration", juliaFile := "base/precompilation.jl"
    juliaFns := ["make_signal_channel"]
    statement := "A channel allocation error leaves no new background signal registration."
    source := "base/precompilation.jl:2196-2199", status := .proven
    prop := ``SignalAllocationFailureSkipsRegistration, thm := some ``signalAllocationFailure_proven },
  { id := "precompilation-stop-requires-background-lock", juliaFile := "base/precompilation.jl"
    juliaFns := ["stop_background_precompile"]
    statement := "A background lock error prevents both cancellation and closure of the work channel."
    source := "base/precompilation.jl:1503-1517", status := .proven
    prop := ``StopRequiresBackgroundLock, thm := some ``stopRequiresLock_proven },
  { id := "precompilation-background-lock-before-signal", juliaFile := "base/precompilation.jl"
    juliaFns := ["broadcast_signal(sig::Int32)"]
    statement := "A lock acquisition error skips every process signal channel."
    source := "base/precompilation.jl:1484-1490", status := .proven
    prop := ``SignalBroadcastRequiresLock, thm := some ``signalBroadcastLock_proven
    rprop := some ``SignalBroadcastRequiresLockReasonable, rweaken := some ``signalBroadcastLock_weaken
    rstatus := .proven, rthm := some ``signalBroadcastLock_reasonable_proven },
  { id := "precompilation-background-lock-before-task-query", juliaFile := "base/precompilation.jl"
    juliaFns := ["is_precompiling_in_background"]
    statement := "Failure to lock background state skips the task-completion check."
    source := "base/precompilation.jl:1459-1461", status := .proven
    prop := ``BackgroundTaskQueryLockFailure, thm := some ``backgroundTaskQueryLock_proven },
  { id := "precompilation-background-lock-before-pending-query", juliaFile := "base/precompilation.jl"
    juliaFns := ["is_package_pending"]
    statement := "Failure to lock background state skips both the task and the package counter checks."
    source := "base/precompilation.jl:1466-1472", status := .proven
    prop := ``PendingQueryRequiresLock, thm := some ``pendingQueryLock_proven
    rprop := some ``PendingQueryRequiresLockReasonable, rweaken := some ``pendingQueryLock_weaken
    rstatus := .proven, rthm := some ``pendingQueryLock_reasonable_proven }
]

end JuliaLean.Proofs.base.precompilation.BackgroundContracts
