import JuliaLean.base.precompilation
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.precompilation.DriverContracts

open JuliaLean JuliaLean.base JuliaLean.base.precompilation JuliaLean.Reasonable JuliaLean.Registry
open JuliaLean.base.pkgid (PkgId)

/-- An unsupported OS reports no process statistics and requires no reader. -/
def UnsupportedProcessStats : Prop :=
  ∀ (T : Rt) (o : Ops (Except PError) T) (pid : JInt .i32),
    o.islinux = false → o.isapple = false →
    process_stats o pid = .ok zeroStats

def UnsupportedProcessStatsReasonable : Prop :=
  ∀ (T : Rt) (o : Ops (Except PError) T) (pid : JInt .i32), ReasonableJInt pid →
    o.islinux = false → o.isapple = false →
    process_stats o pid = .ok zeroStats

theorem unsupportedStats_weaken : UnsupportedProcessStats → UnsupportedProcessStatsReasonable :=
  fun h T o pid _ => h T o pid

theorem unsupportedStats_proven : UnsupportedProcessStats := by
  intro T o pid linux apple
  simp [process_stats, linux, apple, pure, Except.pure]

theorem unsupportedStats_reasonable_proven : UnsupportedProcessStatsReasonable :=
  unsupportedStats_weaken unsupportedStats_proven

/-- A missing source does not start a directory walk. -/
def MissingSourceUsesUnitCost : Prop :=
  ∀ (T : Rt) (m : Type → Type) [Monad m] [MonadExceptOf PError m] [MonadFinally m]
    [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m] (o : Ops m T),
    precompile_cost_estimate o none = pure (fl 0x3FF0000000000000)

theorem missingSourceCost_proven : MissingSourceUsesUnitCost := by
  intro T m instMonad instExcept instFinally instCCPO instMonoBind o
  rfl

def NativeMissingSourceUsesUnitCost : Prop :=
  ∀ (W Handle CString StatMemory IOBuf User Group Req StrBuf SizeRef Dirent Stream WString Chan
      Cmd Pipe IterObj DirPtr DiskBuf DiskStatRaw PathVal E Cnd Lock Task Waiter Token : Type)
    (fs : file.FileOps W Handle CString StatMemory IOBuf User Group Req StrBuf SizeRef Dirent Stream
      WString Chan Cmd Pipe IterObj DirPtr DiskBuf DiskStatRaw PathVal)
    (reader : channels.Runtime E W Chan Cnd Lock Task Waiter Token CostWalkRow)
    (liftChannel : {A : Type} → channels.M E Task W A → io.M W A) world,
    precompile_cost_estimate_native fs reader liftChannel none world =
      some (.ok (fl 0x3FF0000000000000, world))

theorem nativeMissingSourceCost_proven : NativeMissingSourceUsesUnitCost := by
  intro W H S M B U G R SB SR D St WS C Cmd P Iter DP DB Ds PV E Cnd L T Wt Tok
    fs reader liftChannel world
  rfl

/-- On an unsupported OS only the two per-sample tables are cleared. -/
def UnsupportedPollingPreservesHistory : Prop :=
  ∀ (T : Rt) (o : Ops (Except PError) T) cpu rss previous jobs dt,
    o.islinux = false → o.isapple = false →
    poll_process_stats o cpu rss previous jobs dt = .ok (o.D.empty, o.D.empty, previous, jobs)

def UnsupportedPollingPreservesHistoryReasonable : Prop :=
  ∀ (T : Rt) (o : Ops (Except PError) T) cpu rss previous jobs dt, ReasonableFl dt →
    o.islinux = false → o.isapple = false →
    poll_process_stats o cpu rss previous jobs dt = .ok (o.D.empty, o.D.empty, previous, jobs)

theorem unsupportedPolling_weaken :
    UnsupportedPollingPreservesHistory → UnsupportedPollingPreservesHistoryReasonable :=
  fun h T o cpu rss previous jobs dt _ => h T o cpu rss previous jobs dt

theorem unsupportedPolling_proven : UnsupportedPollingPreservesHistory := by
  intro T o cpu rss previous jobs dt linux apple
  simp [poll_process_stats, linux, apple, pure, Except.pure]

theorem unsupportedPolling_reasonable_proven : UnsupportedPollingPreservesHistoryReasonable :=
  unsupportedPolling_weaken unsupportedPolling_proven

def UnsupportedPeakSamplingPreservesJobs : Prop :=
  ∀ (T : Rt) (o : Ops (Except PError) T) jobs,
    o.islinux = false → o.isapple = false → sample_peak_rss o jobs = .ok jobs

theorem unsupportedPeakSampling_proven : UnsupportedPeakSamplingPreservesJobs := by
  intro T o jobs linux apple
  simp [sample_peak_rss, linux, apple, pure, Except.pure]

def NativeUnsupportedPeakPreservesJobs : Prop :=
  ∀ K B W (r : ProcessReader (ProcessJobTable K B × W)) onError pidOps
    (liftDict : {A : Type} → dict.DictResult A → locks_mt.M PError (ProcessJobTable K B × W) A)
    (liftSet : {A : Type} → JuliaLean.base.set.Result A → locks_mt.M PError (ProcessJobTable K B × W) A)
    before, sample_peak_rss_native false false r onError pidOps liftDict liftSet before =
      some (.ok ((), before))

theorem nativeUnsupportedPeak_proven : NativeUnsupportedPeakPreservesJobs := by
  intro K B W r onError pidOps ld ls before
  rfl

private def UnsupportedNativePoll (K B W : Type) (dt : F64) : Prop :=
  ∀ (r : ProcessReader (ProcessSamples K B × W)) onError pidOps
    (liftDict : {A : Type} → dict.DictResult A → locks_mt.M PError (ProcessSamples K B × W) A)
    (liftSet : {A : Type} → JuliaLean.base.set.Result A → locks_mt.M PError (ProcessSamples K B × W) A)
    rss history before, poll_process_stats_native false false r onError pidOps liftDict liftSet rss history dt before =
      some (.ok ((), (clearProcessSamples pidOps rss before.1, before.2)))

def NativeUnsupportedPollOnlyClearsSamples : Prop := ∀ K B W dt, UnsupportedNativePoll K B W dt

def NativeUnsupportedPollOnlyClearsSamplesReasonable : Prop :=
  ∀ K B W dt, ReasonableFl dt → UnsupportedNativePoll K B W dt

theorem nativeUnsupportedPoll_weaken :
    NativeUnsupportedPollOnlyClearsSamples → NativeUnsupportedPollOnlyClearsSamplesReasonable :=
  fun h K B W dt _ => h K B W dt

theorem nativeUnsupportedPoll_proven : NativeUnsupportedPollOnlyClearsSamples := by
  intro K B W dt r onError pidOps ld ls rss history before
  rfl

theorem nativeUnsupportedPoll_reasonable_proven : NativeUnsupportedPollOnlyClearsSamplesReasonable :=
  nativeUnsupportedPoll_weaken nativeUnsupportedPoll_proven

/-- The keyboard tip does not query the clock or print controls with no monitor. -/
def InactiveMonitorShowsNoTip : Prop :=
  ∀ (T : Rt) (o : Ops (Except PError) T) s,
    s.monitoring = false → keyboard_tip o s = .ok ([], .symbol "default")

def InactiveMonitorShowsNoTipReasonable : Prop :=
  ∀ (T : Rt) (o : Ops (Except PError) T) s, ReasonableFl s.confirm_deadline →
    s.monitoring = false → keyboard_tip o s = .ok ([], .symbol "default")

theorem inactiveTip_weaken : InactiveMonitorShowsNoTip → InactiveMonitorShowsNoTipReasonable :=
  fun h T o s _ => h T o s

theorem inactiveTip_proven : InactiveMonitorShowsNoTip := by
  intro T o s inactive
  simp [keyboard_tip, inactive, pure, Except.pure]

theorem inactiveTip_reasonable_proven : InactiveMonitorShowsNoTipReasonable :=
  inactiveTip_weaken inactiveTip_proven

def NativeInactiveMonitorShowsNoTip : Prop :=
  ∀ (W Io Ptr CStr WStr WChar RefU64 : Type) (T : Rt)
    (lib : libc.LibcOps W Io Ptr CStr WStr WChar RefU64) color (s : BackgroundPrecompileState T) world,
    s.monitoring = false →
    keyboard_tip_native lib color s world = some (.ok (([], .symbol "default"), world))

def NativeInactiveMonitorShowsNoTipReasonable : Prop :=
  ∀ (W Io Ptr CStr WStr WChar RefU64 : Type) (T : Rt)
    (lib : libc.LibcOps W Io Ptr CStr WStr WChar RefU64) color (s : BackgroundPrecompileState T) world,
    ReasonableFl s.confirm_deadline → s.monitoring = false →
    keyboard_tip_native lib color s world = some (.ok (([], .symbol "default"), world))

theorem nativeInactiveTip_weaken :
    NativeInactiveMonitorShowsNoTip → NativeInactiveMonitorShowsNoTipReasonable :=
  fun h W Io Ptr CStr WStr WChar RefU64 T lib color s world _ =>
    h W Io Ptr CStr WStr WChar RefU64 T lib color s world

theorem nativeInactiveTip_proven : NativeInactiveMonitorShowsNoTip := by
  intro W Io Ptr CStr WStr WChar RefU64 T lib color s world inactive
  simp [keyboard_tip_native, inactive, Pure.pure, io.instMonadM]

theorem nativeInactiveTip_reasonable_proven : NativeInactiveMonitorShowsNoTipReasonable :=
  nativeInactiveTip_weaken nativeInactiveTip_proven

def WidthCheckedBeforeSignal : Prop :=
  ∀ (T : Rt) (o : Ops (Except PError) T) sig, IntTy.max .i32 < sig →
    broadcast_signal_Integer o sig = .error .inexactError

def WidthCheckedBeforeSignalReasonable : Prop :=
  ∀ (T : Rt) (o : Ops (Except PError) T) sig, ReasonableInt sig → IntTy.max .i32 < sig →
    broadcast_signal_Integer o sig = .error .inexactError

theorem signalWidth_weaken : WidthCheckedBeforeSignal → WidthCheckedBeforeSignalReasonable :=
  fun h T o sig _ => h T o sig

theorem signalWidth_proven : WidthCheckedBeforeSignal := by
  intro T o sig wide
  simp [broadcast_signal_Integer, wide, throwP] <;> rfl

theorem signalWidth_reasonable_proven : WidthCheckedBeforeSignalReasonable :=
  signalWidth_weaken signalWidth_proven

def NativeStatsUnsupported : Prop :=
  ∀ (W : Type) read getpagesize proc timebase (pid : JInt .i32) (world : W),
    process_stats_native false false read getpagesize proc timebase pid world =
      some (.ok (zeroStats, world))

def NativeStatsUnsupportedReasonable : Prop :=
  ∀ (W : Type) read getpagesize proc timebase (pid : JInt .i32) (world : W),
    ReasonableJInt pid →
    process_stats_native false false read getpagesize proc timebase pid world =
      some (.ok (zeroStats, world))

theorem nativeStats_weaken : NativeStatsUnsupported → NativeStatsUnsupportedReasonable :=
  fun h W read size proc timebase pid world _ => h W read size proc timebase pid world

theorem nativeStats_proven : NativeStatsUnsupported := by
  intro W read size proc timebase pid world
  rfl

theorem nativeStats_reasonable_proven : NativeStatsUnsupportedReasonable :=
  nativeStats_weaken nativeStats_proven

def DisabledLookAhead : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf PError m] [MonadFinally m]
    [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m]
    (T : Rt) (o : Ops m T) (into : T.Mod) (names : List Bytes) (flag : JInt .i8),
    o.use_compiled_modules = pure flag → flag.val ≠ 1 →
    precompile_for_loading o into names = pure ()

theorem disabledLookAhead_proven : DisabledLookAhead := by
  intro m instM instLaw instE instF instC instB T o into names flag read disabled
  simp [precompile_for_loading, read, disabled]

def DisabledLookAheadReasonable : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf PError m] [MonadFinally m]
    [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m]
    (T : Rt) (o : Ops m T) (into : T.Mod) (names : List Bytes) (flag : JInt .i8),
    ReasonableShape [(names.length : Int)] →
    o.use_compiled_modules = pure flag → flag.val ≠ 1 →
    precompile_for_loading o into names = pure ()

theorem disabledLookAhead_weaken : DisabledLookAhead → DisabledLookAheadReasonable := by
  intro h m instM instLaw instE instF instC instB T o into names flag _ read disabled
  exact h m T o into names flag read disabled

theorem disabledLookAhead_reasonable_proven : DisabledLookAheadReasonable :=
  disabledLookAhead_weaken disabledLookAhead_proven

def PidfileHooksAbsent : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf PError m] [MonadFinally m]
    [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m]
    (T : Rt) (o : Ops m T) (f : m CompileResult)
    (s : T.Sess) (pkg : PkgConfig T) (name : Bytes),
    o.pidlockHooksDefined = pure false →
    precompile_pkgs_maybe_cachefile_lock o f s pkg name = f

theorem pidfileHooksAbsent_proven : PidfileHooksAbsent := by
  intro m instM instLaw instE instF instC instB T o f s pkg name disabled
  simp [precompile_pkgs_maybe_cachefile_lock, disabled]

def DisabledRuntimeOptionsSkipLookAhead : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf PError m] [MonadFinally m]
    [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m]
    (T : Rt) (W Ptr PtrPtr : Type) (o : Ops m T) (flags : options.JLOptions Ptr PtrPtr)
    (liftIO : {A : Type} → io.M W A → m A) generating into names,
    flags.use_compiled_modules.val ≠ 1 →
    precompile_for_loading_bound o (pure flags) liftIO generating into names = pure ()

theorem disabledRuntimeOptions_proven : DisabledRuntimeOptionsSkipLookAhead := by
  intro m _ _ _ _ _ _ T W Ptr PtrPtr o flags liftIO generating into names disabled
  simp [precompile_for_loading_bound, precompile_for_loading, options.JLOptions_new, disabled]

def entries : List Entry := [
  { id := "precompilation-native-options-disable-look-ahead", juliaFile := "base/precompilation.jl"
    juliaFns := ["precompile_for_loading"]
    statement := "The runtime options disable import look-ahead unless compiled modules are enabled."
    source := "base/precompilation.jl:1384-1395", status := .proven
    prop := ``DisabledRuntimeOptionsSkipLookAhead, thm := some ``disabledRuntimeOptions_proven },
  { id := "precompilation-unsupported-process-stats", juliaFile := "base/precompilation.jl"
    juliaFns := ["process_stats"]
    statement := "Unsupported platforms report zero CPU usage and memory without reading process data."
    source := "base/precompilation.jl:2079-2122", status := .proven
    prop := ``NativeStatsUnsupported, thm := some ``nativeStats_proven
    rprop := some ``NativeStatsUnsupportedReasonable, rweaken := some ``nativeStats_weaken
    rstatus := .proven, rthm := some ``nativeStats_reasonable_proven },
  { id := "precompilation-cost-missing-source", juliaFile := "base/precompilation.jl"
    juliaFns := ["precompile_cost_estimate"]
    statement := "Without a source specification, the scheduler assigns unit cost without reading the filesystem."
    source := "base/precompilation.jl:2601-2613", status := .proven
    prop := ``NativeMissingSourceUsesUnitCost, thm := some ``nativeMissingSourceCost_proven },
  { id := "precompilation-unsupported-poll-preserves-history", juliaFile := "base/precompilation.jl"
    juliaFns := ["poll_process_stats!"]
    statement := "Unsupported platforms clear only the current CPU and RSS sample dictionaries."
    source := "base/precompilation.jl:2126-2154", status := .proven
    prop := ``NativeUnsupportedPollOnlyClearsSamples, thm := some ``nativeUnsupportedPoll_proven
    rprop := some ``NativeUnsupportedPollOnlyClearsSamplesReasonable, rweaken := some ``nativeUnsupportedPoll_weaken
    rstatus := .proven, rthm := some ``nativeUnsupportedPoll_reasonable_proven },
  { id := "precompilation-unsupported-peak-sampling", juliaFile := "base/precompilation.jl"
    juliaFns := ["sample_peak_rss!"]
    statement := "Unsupported platforms leave peak memory measurements untouched."
    source := "base/precompilation.jl:2159-2175", status := .proven
    prop := ``NativeUnsupportedPeakPreservesJobs, thm := some ``nativeUnsupportedPeak_proven },
  { id := "precompilation-inactive-monitor-no-keyboard-tip", juliaFile := "base/precompilation.jl"
    juliaFns := ["keyboard_tip"]
    statement := "An inactive monitor returns an empty keyboard tip and uses the default color."
    source := "base/precompilation.jl:1535-1548", status := .proven
    prop := ``NativeInactiveMonitorShowsNoTip, thm := some ``nativeInactiveTip_proven
    rprop := some ``NativeInactiveMonitorShowsNoTipReasonable, rweaken := some ``nativeInactiveTip_weaken
    rstatus := .proven, rthm := some ``nativeInactiveTip_reasonable_proven },
  { id := "precompilation-compiled-modules-disabled-skips-look-ahead", juliaFile := "base/precompilation.jl"
    juliaFns := ["precompile_for_loading"]
    statement := "Disabled compiled modules skip look-ahead without reading package names."
    source := "base/precompilation.jl:1384-1395", status := .proven
    prop := ``DisabledLookAhead, thm := some ``disabledLookAhead_proven
    rprop := some ``DisabledLookAheadReasonable, rweaken := some ``disabledLookAhead_weaken
    rstatus := .proven, rthm := some ``disabledLookAhead_reasonable_proven },
  { id := "precompilation-no-pidfile-hooks-runs-action-directly", juliaFile := "base/precompilation.jl"
    juliaFns := ["precompile_pkgs_maybe_cachefile_lock"]
    statement := "With the pidfile hooks unavailable, precompilation runs the action without acquiring a cache lock."
    source := "base/precompilation.jl:2560-2597", status := .proven
    prop := ``PidfileHooksAbsent, thm := some ``pidfileHooksAbsent_proven },
  { id := "precompilation-signal-width-check", juliaFile := "base/precompilation.jl"
    juliaFns := ["broadcast_signal(sig::Integer)"]
    statement := "An oversized integer signal fails conversion before the channel broadcast."
    source := "base/precompilation.jl:1491", status := .proven
    prop := ``WidthCheckedBeforeSignal, thm := some ``signalWidth_proven
    rprop := some ``WidthCheckedBeforeSignalReasonable, rweaken := some ``signalWidth_weaken
    rstatus := .proven, rthm := some ``signalWidth_reasonable_proven }
]

end JuliaLean.Proofs.base.precompilation.DriverContracts
