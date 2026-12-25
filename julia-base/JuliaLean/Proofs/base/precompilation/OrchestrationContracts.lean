import JuliaLean.base.precompilation
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.precompilation.OrchestrationContracts

open JuliaLean JuliaLean.base.precompilation JuliaLean.Reasonable JuliaLean.Registry

abbrev OrderedDriver (m : Type → Type) := ∀ A, Lean.Order.CCPO (m A)

def EmptyLookAheadSkipsEnvironment : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf PError m] [MonadFinally m]
    [OrderedDriver m] [Lean.Order.MonoBind m] (T : Rt) (o : Ops m T) (into : T.Mod),
    _precompile_for_loading o into [] = pure ()

theorem emptyLookAhead_proven : EmptyLookAheadSkipsEnvironment := by
  intro m _ _ _ _ _ _ T o into
  simp [_precompile_for_loading, List.forIn_nil]

def UnknownLoadingRequestReturnsEarly : Prop :=
  ∀ X Y E D CI CF V W (loader : JuliaLean.base.loading.LOps X Y E D CI CF V)
    (liftLoading : {A : Type} → JuliaLean.base.loading.LM loader A → JuliaLean.base.locks_mt.M PError W A)
    name before after,
    liftLoading (JuliaLean.base.loading.identify_package_String loader name) before = some (.ok (none, after)) →
    resolve_precompile_request_native loader liftLoading (.names [name]) true before = some (.ok (none, after))

theorem unknownLoadingRequest_proven : UnknownLoadingRequestReturnsEarly := by
  intro X Y E D CI CF V W loader liftLoading name before after unknown
  simp [resolve_precompile_request_native, List.forIn_cons, Bind.bind, Pure.pure, unknown]

def ClosedChannelDrainerDoesNotTake : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf PError m] [MonadFinally m]
    [OrderedDriver m] [Lean.Order.MonoBind m] (T : Rt) (o : Ops m T) (s : T.Sess) ch,
    o.reqIsopen ch = pure false → drain_work_channel o s ch = o.spawn (pure ())

theorem closedChannelDrainer_proven : ClosedChannelDrainerDoesNotTake := by
  intro m _ _ _ _ _ _ T o s ch closed
  unfold drain_work_channel
  rw [drain_loop.eq_def]
  simp [drain_iter, closed]

def EofPipeMonitorSkipsRead : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf PError m] [MonadFinally m]
    [OrderedDriver m] [Lean.Order.MonoBind m] (T : Rt) (o : Ops m T) (s : T.Sess) cfg pipe single,
    o.eofPipe pipe = pure true → precompilepkgs_monitor_std o s cfg pipe single = pure ()

theorem eofPipeMonitor_proven : EofPipeMonitorSkipsRead := by
  intro m _ _ _ _ _ _ T o s cfg pipe single eof
  unfold precompilepkgs_monitor_std
  rw [monitor_std_loop.eq_def]
  simp [eof]

def EmptyGraphSpawnsNoCompileTasks : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf PError m] [MonadFinally m]
    [OrderedDriver m] [Lean.Order.MonoBind m] (T : Rt) (o : Ops m T) (s : T.Sess) direct processed
    configs circular requested names pkgNames fromLoading,
    o.D.keys direct = [] →
    spawn_precompile_tasks o s direct processed configs circular requested names pkgNames fromLoading =
      (SchedulePriorities_new o direct (o.D.empty : T.Dict _ (Option T.Spec)) >>= fun _ => pure [])

theorem emptyGraphSpawnsNoCompileTasks_proven : EmptyGraphSpawnsNoCompileTasks := by
  intro m _ _ _ _ _ _ T o s direct processed configs circular requested names pkgNames fromLoading empty
  simp [spawn_precompile_tasks, empty, List.forIn_nil]

def AbsentBackgroundMonitorPrintsInfo : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf PError m] [MonadFinally m]
    [OrderedDriver m] [Lean.Order.MonoBind m]
    (T : Rt) (o : Ops m T) io detachable pkg keyControls foreground,
    o.isForegroundTask = pure foreground →
    lock_BG o ((fun bg => (bg.completed_at, bg.task)) <$> o.bgget) = pure (none, none) →
    _monitor_background_precompile o io detachable pkg keyControls =
      (do
        let color ← o.info_color
        pps o (o.ctx io) "Info" (lit "No background precompilation is running or has been run in this session") color)

theorem absentBackgroundMonitor_proven : AbsentBackgroundMonitorPrintsInfo := by
  intro m _ _ _ _ _ _ T o io detachable pkg controls foreground isForeground absent
  simp [_monitor_background_precompile, isForeground, absent]

def EmptyQueueSkipsProgressTimer : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf PError m] [MonadFinally m]
    [OrderedDriver m] [Lean.Order.MonoBind m]
    (T : Rt) (o : Ops m T) (s : T.Sess),
    catchE (m := m) (α := Option T.Tmr) (do
      o.waitEv (← o.sget s).first_started
      let ss ← o.sget s
      if ss.pkg_queue.isEmpty || ss.interrupted_or_done then return none
      o.withLock ss.print_lock do
        if (← o.bgget).monitoring then print_header o s
      some <$> o.newTimer (fl 0) (JuliaLean.base.float.div_float (fl 0x3FF0000000000000)
        (fl 0x4024000000000000))) = pure (.ok none) →
    spawn_print_loop o s = o.spawn (pure ())

theorem emptyQueueSkipsProgressTimer_proven : EmptyQueueSkipsProgressTimer := by
  intro m _ _ _ _ _ _ T o s noTimer
  unfold spawn_print_loop
  rw [noTimer]
  simp only [pure_bind]

def ExplicitFancyKeepsNormalizedOptions : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf PError m] [MonadFinally m]
    [OrderedDriver m] [Lean.Order.MonoBind m] (T : Rt) (o : Ops m T) pkgs internal strict warn
    fromLoading reasons configs io fancy manifest ignore detachable skip,
    precompilepkgs o pkgs internal strict warn false true fromLoading reasons configs io (some fancy)
      manifest ignore detachable skip false true =
    precompilepkgs o pkgs internal strict warn true true fromLoading reasons configs io (some fancy)
      manifest ignore detachable skip true true

theorem explicitFancyNormalization_proven : ExplicitFancyKeepsNormalizedOptions := by
  intro m _ _ _ _ _ _ T o pkgs internal strict warn fromLoading reasons configs io fancy manifest
    ignore detachable skip
  simp [precompilepkgs]

def ReportClearsLoadingCacheFirst : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf PError m]
    [OrderedDriver m] [Lean.Order.MonoBind m] (T : Rt) (o : Ops m T) (s : T.Sess)
    (session : PrecompileSession T) err,
    o.sget s = pure session → session._from_loading = false →
    o.withLock o.require_lock o.clearLoadingCache = throwThe PError err →
    (∀ (k : Unit → m (List Bytes)), (throwThe PError err >>= k) = throwThe PError err) →
    report_precompile_results o s = throwThe PError err

theorem reportClearsLoadingCacheFirst_proven : ReportClearsLoadingCacheFirst := by
  intro m _ _ _ _ _ T o s session err read loading clear aborts
  simp only [report_precompile_results, read, pure_bind, loading, Bool.not_false, ite_true, clear, aborts]

def LaunchDoesNotResetAfterLockFailure : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf PError m] [MonadFinally m]
    [OrderedDriver m] [Lean.Order.MonoBind m] (T : Rt) (o : Ops m T) pkgs internal strict warn timing verbose
    fromLoading reasons configs io fancy manifest ignore detachable skip force forceStdlibs err,
    (∀ (action : m Unit), lock_BG o action = throwThe PError err) →
    (∀ (k : Unit → m Unit), (throwThe PError err >>= k) = throwThe PError err) →
    launch_background_precompile o pkgs internal strict warn timing verbose fromLoading reasons
      configs io fancy manifest ignore detachable skip force forceStdlibs = throwThe PError err

theorem launchLockFailure_proven : LaunchDoesNotResetAfterLockFailure := by
  intro m _ _ _ _ _ _ T o pkgs internal strict warn timing verbose fromLoading reasons configs io fancy
    manifest ignore detachable skip force forceStdlibs err failed aborts
  unfold launch_background_precompile
  rw [failed, aborts]

def DispatchDoesNotMonitorAfterLaunchLockFailure : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf PError m] [MonadFinally m]
    [OrderedDriver m] [Lean.Order.MonoBind m] (T : Rt) (o : Ops m T) pkgs internal strict warn timing verbose
    fromLoading reasons configs io fancy manifest ignore detachable skip force forceStdlibs err,
    (∀ (action : m (Bool × Option (PrecompileRequest T) × Bool)),
      o.withLock o.launch_lock action = throwThe PError err) →
    (∀ (k : (Bool × Option (PrecompileRequest T) × Bool) → m (Option (List Bytes))),
      (throwThe PError err >>= k) = throwThe PError err) →
    _precompilepkgs o pkgs internal strict warn timing verbose fromLoading reasons
      configs io fancy manifest ignore detachable skip force forceStdlibs = throwThe PError err

theorem dispatchLockFailure_proven : DispatchDoesNotMonitorAfterLaunchLockFailure := by
  intro m _ _ _ _ _ _ T o pkgs internal strict warn timing verbose fromLoading reasons configs io fancy
    manifest ignore detachable skip force forceStdlibs err failed aborts
  unfold _precompilepkgs
  rw [failed, aborts]

theorem distinctSessionsKeepTheirState {T : Rt} {W : Type}
    (o : Ops (JuliaLean.base.locks_mt.M PError (PrecompileHeap T W)) T)
    (index : T.Sess → Nat) (handle : Nat → T.Sess)
    (a b : T.Sess) (before : PrecompileHeap T W) (sa sb : PrecompileSession T)
    (update : PrecompileSession T → PrecompileSession T)
    (distinct : index a ≠ index b)
    (presentA : before.sessions (index a) = some sa)
    (presentB : before.sessions (index b) = some sb) :
    ∃ after,
      (precompile_state_ops o index handle).smodify a update before = some (.ok ((), after)) ∧
      (precompile_state_ops o index handle).sget b after = some (.ok (sb, after)) := by
  let after := { before with sessions := fun i => if i = index a then some (update sa) else before.sessions i }
  refine ⟨after, ?_, ?_⟩
  · simp [precompile_state_ops, presentA, after]
  · simp [precompile_state_ops, after, Ne.symm distinct, presentB]

def ExhaustedPipeSkipsLiveJob : Prop :=
  ∀ (T : Rt) (W Q P E I R K S A : Type)
    (locks : JuliaLean.base.lock.Runtime PError (StdMonitorState T W) T.Lock T.Tsk Q P E I R K S A)
    eof readLine onBufferError onStringError parents hash onDictError colorHash colors warningColor
    print pkg single before after,
    eof before = some (.ok (true, after)) →
    precompilepkgs_monitor_std_native locks eof readLine onBufferError onStringError parents hash onDictError
      colorHash colors warningColor print pkg single before = some (.ok ((), after))

theorem exhaustedPipeSkipsLiveJob_proven : ExhaustedPipeSkipsLiveJob := by
  intro T W Q P E I R K S A locks eof readLine onBufferError onStringError parents hash onDictError
    colorHash colors warningColor print pkg single before after exhausted
  unfold precompilepkgs_monitor_std_native
  rw [JuliaLean.base.locks_mt.loop.eq_def]
  simp [Bind.bind, Pure.pure, JuliaLean.base.locks_mt.instMonadM, exhausted]

def NativeDispatchLockFailure : Prop :=
  ∀ (T : Rt) (W Q P E I R K S A CE CQ CL CT CW CK : Type)
    (locks : JuliaLean.base.lock.Runtime PError (PrecompileHeap T W) T.Lock T.Tsk Q P E I R K S A)
    (tasks : JuliaLean.base.task.Runtime PError (PrecompileHeap T W) T.Tsk Q T.Lock E I R K S A)
    (requests : JuliaLean.base.channels.Runtime CE (PrecompileHeap T W) T.ReqChan CQ CL CT CW CK (PrecompileRequest T))
    (results : JuliaLean.base.channels.Runtime CE (PrecompileHeap T W) T.ResChan CQ CL CT CW CK RequestResult)
    raiseChannel launchLock launch identify canFancy announce monitor config io detachable verbose
    before after err,
    JuliaLean.base.lock.lock locks launchLock .default before = some (.error (err, after)) →
    dispatch_precompile_native locks tasks requests results raiseChannel launchLock launch identify canFancy announce
      monitor config io detachable verbose before = some (.error (err, after))

theorem nativeDispatchLockFailure_proven : NativeDispatchLockFailure := by
  intro T W Q P E I R K S A CE CQ CL CT CW CK locks tasks requests
    results raiseChannel launchLock launch identify canFancy announce monitor config io detachable verbose before after err failed
  simp [dispatch_precompile_native, JuliaLean.base.lock.lockReentrantBody, Bind.bind,
    JuliaLean.base.locks_mt.instMonadM, failed]

def DriverWithNoSessionDoesNotStartWorkers : Prop :=
  ∀ (T : Rt) (W : Type) prepare run (before after : PrecompileHeap T W),
    prepare before = some (.ok (none, after)) →
    do_precompile_native prepare run before = some (.ok (none, after))

theorem driverWithNoSession_proven : DriverWithNoSessionDoesNotStartWorkers := by
  intro T W prepare run before after empty
  simp [do_precompile_native, Bind.bind, Pure.pure, JuliaLean.base.locks_mt.instMonadM, empty]

def entries : List Entry := [
  { id := "precompilation-no-session-starts-no-workers", juliaFile := "base/precompilation.jl"
    juliaFns := ["do_precompile"]
    statement := "When preparation finds no work, the driver returns without starting any worker or monitor."
    source := "base/precompilation.jl:3276-3481", status := .proven
    prop := ``DriverWithNoSessionDoesNotStartWorkers, thm := some ``driverWithNoSession_proven },
  { id := "precompilation-native-dispatch-requires-launch-lock", juliaFile := "base/precompilation.jl"
    juliaFns := ["_precompilepkgs"]
    statement := "A launch lock error prevents enqueueing, launching, and monitoring a precompilation request."
    source := "base/precompilation.jl:1973-2063", status := .proven
    prop := ``NativeDispatchLockFailure, thm := some ``nativeDispatchLockFailure_proven },
  { id := "precompilation-native-eof-skips-live-job", juliaFile := "base/precompilation.jl"
    juliaFns := ["precompilepkgs_monitor_std"]
    statement := "On EOF the monitor preserves the supplied job and output buffer and skips the line read."
    source := "base/precompilation.jl:2515-2552", status := .proven
    prop := ``ExhaustedPipeSkipsLiveJob, thm := some ``exhaustedPipeSkipsLiveJob_proven },
  { id := "precompilation-launch-lock-failure-skips-reset", juliaFile := "base/precompilation.jl"
    juliaFns := ["launch_background_precompile"]
    statement := "Failure to acquire the first background lock prevents resetting state or registering a new worker."
    source := "base/precompilation.jl:1860-1963", status := .proven
    prop := ``LaunchDoesNotResetAfterLockFailure, thm := some ``launchLockFailure_proven },
  { id := "precompilation-dispatch-lock-failure-skips-monitor", juliaFile := "base/precompilation.jl"
    juliaFns := ["_precompilepkgs"]
    statement := "Failure to acquire the launch lock propagates before monitoring or reading a result."
    source := "base/precompilation.jl:1973-2063", status := .proven
    prop := ``DispatchDoesNotMonitorAfterLaunchLockFailure, thm := some ``dispatchLockFailure_proven },
  { id := "precompilation-fancy-override-normalizes-verbose-force", juliaFile := "base/precompilation.jl"
    juliaFns := ["precompilepkgs"]
    statement := "With explicit display mode, verbose implies timing and forcing stdlibs implies force."
    source := "base/precompilation.jl:1337-1368", status := .proven
    prop := ``ExplicitFancyKeepsNormalizedOptions, thm := some ``explicitFancyNormalization_proven },
  { id := "precompilation-report-clears-loading-cache-first", juliaFile := "base/precompilation.jl"
    juliaFns := ["report_precompile_results!"]
    statement := "Outside package loading, failure to clear the loading cache aborts before notifications and reporting."
    source := "base/precompilation.jl:3050-3273", status := .proven
    prop := ``ReportClearsLoadingCacheFirst, thm := some ``reportClearsLoadingCacheFirst_proven },
  { id := "precompilation-absent-background-monitor-prints-info", juliaFile := "base/precompilation.jl"
    juliaFns := ["_monitor_background_precompile"]
    statement := "With neither a background task nor a completion timestamp, the monitor prints the idle message."
    source := "base/precompilation.jl:1555-1847", status := .proven
    prop := ``AbsentBackgroundMonitorPrintsInfo, thm := some ``absentBackgroundMonitor_proven },
  { id := "precompilation-idle-print-task-skips-loop", juliaFile := "base/precompilation.jl"
    juliaFns := ["spawn_print_loop!"]
    statement := "If print-task initialization produces no timer, the spawned task returns without entering the progress loop."
    source := "base/precompilation.jl:2366-2513", status := .proven
    prop := ``EmptyQueueSkipsProgressTimer, thm := some ``emptyQueueSkipsProgressTimer_proven },
  { id := "precompilation-unknown-loading-request-returns-early", juliaFile := "base/precompilation.jl"
    juliaFns := ["do_precompile"]
    statement := "Resolving a loading request for an unidentified package selects the early-return branch."
    source := "base/precompilation.jl:3276-3481", status := .proven
    prop := ``UnknownLoadingRequestReturnsEarly, thm := some ``unknownLoadingRequest_proven },
  { id := "precompilation-empty-look-ahead-skips-environment", juliaFile := "base/precompilation.jl"
    juliaFns := ["_precompile_for_loading"]
    statement := "An empty import list ends look-ahead before reading the environment or probing caches."
    source := "base/precompilation.jl:1397-1455", status := .proven
    prop := ``EmptyLookAheadSkipsEnvironment, thm := some ``emptyLookAhead_proven },
  { id := "precompilation-closed-channel-drainer-does-not-take", juliaFile := "base/precompilation.jl"
    juliaFns := ["drain_work_channel!"]
    statement := "The drainer exits when the work channel is closed, before polling cancellation or taking a request."
    source := "base/precompilation.jl:2927-3048", status := .proven
    prop := ``ClosedChannelDrainerDoesNotTake, thm := some ``closedChannelDrainer_proven },
  { id := "precompilation-eof-monitor-does-not-read", juliaFile := "base/precompilation.jl"
    juliaFns := ["precompilepkgs_monitor_std"]
    statement := "An exhausted pipe causes the output monitor to return without reading a line or touching the job."
    source := "base/precompilation.jl:2515-2552", status := .proven
    prop := ``EofPipeMonitorSkipsRead, thm := some ``eofPipeMonitor_proven },
  { id := "precompilation-empty-graph-spawns-no-compile-tasks", juliaFile := "base/precompilation.jl"
    juliaFns := ["spawn_precompile_tasks!"]
    statement := "An empty graph still constructs scheduler priorities and starts no package tasks."
    source := "base/precompilation.jl:2678-2925", status := .proven
    prop := ``EmptyGraphSpawnsNoCompileTasks, thm := some ``emptyGraphSpawnsNoCompileTasks_proven }
]

end JuliaLean.Proofs.base.precompilation.OrchestrationContracts
