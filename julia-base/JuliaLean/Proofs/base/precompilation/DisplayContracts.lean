import JuliaLean.base.precompilation
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.precompilation.DisplayContracts

open JuliaLean JuliaLean.base.precompilation JuliaLean.Reasonable

open JuliaLean.Registry
open JuliaLean.base.env (WindowsEnvOps PosixEnvOps)
open JuliaLean.base.path (FileSystemOps)
private abbrev Run := Except PError

def NameListJoins (names : List Bytes) : Prop :=
  names.length ≤ 5 →
    format_names_list (m := Run) names = .ok (joinLast (lit ", ") (lit " and ") names)

def NamesDisplay : Prop :=
  (∀ names, NameListJoins names) ∧
  format_names_list (m := Run) (List.replicate 7 (lit "A")) =
    .ok (joinB (lit ", ") (List.replicate 5 (lit "A")) ++ lit ", and " ++ istr (ji 2) ++ lit " more") ∧
  (∀ names, format_names_list (m := Run) names (ji (-1)) = .error .argumentError)

def NamesDisplayReasonable : Prop :=
  (∀ names, ReasonableShape [(names.length : Int)] → NameListJoins names) ∧
  format_names_list (m := Run) (List.replicate 7 (lit "A")) =
    .ok (joinB (lit ", ") (List.replicate 5 (lit "A")) ++ lit ", and " ++ istr (ji 2) ++ lit " more") ∧
  (∀ names, ReasonableShape [(names.length : Int)] →
    format_names_list (m := Run) names (ji (-1)) = .error .argumentError)

theorem namesDisplay_weaken : NamesDisplay → NamesDisplayReasonable :=
  fun h => ⟨fun names _ => h.1 names, h.2.1, fun names _ => h.2.2 names⟩

theorem namesDisplay_proven : NamesDisplay := by
  refine ⟨?_, ?_, ?_⟩
  · intro names h
    have hl : ¬ (names.length : Int) > (ji 5).val := by
      have hv : (ji 5).val = 5 := rfl
      omega
    simp [format_names_list, hl, pure, Except.pure]
  · rfl
  · intro names
    have hv : (ji (-1)).val = -1 := rfl
    have hl : (names.length : Int) > (ji (-1)).val := by omega
    simp [format_names_list, hl, hv, throwP] <;> rfl

theorem namesDisplay_reasonable_proven : NamesDisplayReasonable :=
  namesDisplay_weaken namesDisplay_proven

open JuliaLean.base

def ColorDisabledIsIdentity : Prop :=
  ∀ hash tables cstr col, color_string_native hash tables cstr col false = .ok cstr

theorem colorDisabled_proven : ColorDisabledIsIdentity := by
  intro hash tables cstr col
  rfl

def DimBypassesColors : Prop :=
  ∀ hash tables text hascolor,
    formatVerboseTimingDim_native hash tables text false hascolor = .ok text

theorem dimBypassesColors_proven : DimBypassesColors := by
  intro hash tables text hascolor
  rfl

def FancyForceOverridesTerminal : Prop :=
  ∀ (World Io V Cache WideKey WideBuffer Ptr : Type) windows
    (win : WindowsEnvOps World Cache String WideKey WideBuffer)
    (posix : PosixEnvOps World String Ptr) getPlain isNothing isTTY io (value : V),
    getPlain io = some value → isNothing value = false →
    can_fancyprint_native windows win posix getPlain isNothing isTTY
      (show.JIO.plain (V := V) (io : Io)) = pure (.inl value)

theorem fancyForce_proven : FancyForceOverridesTerminal := by
  intro world io value cache key buf ptr windows win posix getPlain isNothing isTTY
    stream forced hget hnothing
  simp [can_fancyprint_native, hget, hnothing]

def DepotEnvironmentUsesAtName : Prop :=
  ∀ (ops : path.StringOps) (fs : FileSystemOps) (depot envdir envs : path.Path) depots,
    path.joinpathStrings .unix ops [depot, ⟨lit "environments"⟩] = .ok envs →
    (path.normpath .unix ops (path.dirname .unix ops envdir)).bytes =
      (path.normpath .unix ops envs).bytes →
    env_display_name_native .unix ops fs (depot :: depots) envdir =
      .ok (lit "@" ++ (path.basename .unix ops envdir).bytes)

theorem depotEnvironment_proven : DepotEnvironmentUsesAtName := by
  intro ops fs depot envdir envs depots joined same
  simp [env_display_name_native, List.forIn_cons, joined, same, bind, Except.bind, pure, Except.pure]


private theorem dim_without_color hash tables s isz :
    formatVerboseTimingDim_native hash tables s isz false = .ok s := by
  cases isz <;> rfl

def TimingColumnIgnoresDisabledColors : Prop :=
  ∀ cw hash tables other x,
    formatVerboseTimingCol_native cw hash tables x false =
      formatVerboseTimingCol_native cw hash other x false

def TimingColumnIgnoresDisabledColorsReasonable : Prop :=
  ∀ cw hash tables other x, ReasonableFl x →
    formatVerboseTimingCol_native cw hash tables x false =
      formatVerboseTimingCol_native cw hash other x false

theorem timingColumn_weaken :
    TimingColumnIgnoresDisabledColors → TimingColumnIgnoresDisabledColorsReasonable :=
  fun h cw hash tables other x _ => h cw hash tables other x

theorem timingColumn_proven : TimingColumnIgnoresDisabledColors := by
  intro cw hash tables other x
  simp only [formatVerboseTimingCol_native, dim_without_color]

theorem timingColumn_reasonable_proven : TimingColumnIgnoresDisabledColorsReasonable :=
  timingColumn_weaken timingColumn_proven

def ColorDisabledIsIdentityReasonable : Prop :=
  ∀ hash tables cstr col, ReasonableShape [(cstr.length : Int)] →
    color_string_native hash tables cstr col false = .ok cstr

theorem colorDisabled_weaken : ColorDisabledIsIdentity → ColorDisabledIsIdentityReasonable :=
  fun h hash tables cstr col _ => h hash tables cstr col

theorem colorDisabled_reasonable_proven : ColorDisabledIsIdentityReasonable :=
  colorDisabled_weaken colorDisabled_proven

def DimBypassesColorsReasonable : Prop :=
  ∀ hash tables text hascolor, ReasonableShape [(text.length : Int)] →
    formatVerboseTimingDim_native hash tables text false hascolor = .ok text

theorem dimBypassesColors_weaken : DimBypassesColors → DimBypassesColorsReasonable :=
  fun h hash tables text hascolor _ => h hash tables text hascolor

theorem dimBypassesColors_reasonable_proven : DimBypassesColorsReasonable :=
  dimBypassesColors_weaken dimBypassesColors_proven

def EmptyTimingDoesNotRender : Prop :=
  ∀ lib ns methods cw hash tables (input : Strings.JStr) total cache peak color world,
    input.bytes = [] →
    format_verbose_timing_native lib ns methods cw hash tables input total cache peak color world =
      .ok [] world

def EmptyTimingDoesNotRenderReasonable : Prop :=
  ∀ lib ns methods cw hash tables (input : Strings.JStr) total cache peak color world,
    ReasonableFl total → ReasonableJInt cache → ReasonableJInt peak → input.bytes = [] →
    format_verbose_timing_native lib ns methods cw hash tables input total cache peak color world =
      .ok [] world

theorem emptyTiming_weaken : EmptyTimingDoesNotRender → EmptyTimingDoesNotRenderReasonable :=
  fun h lib ns methods cw hash tables input total cache peak color world _ _ _ =>
    h lib ns methods cw hash tables input total cache peak color world

theorem emptyTiming_proven : EmptyTimingDoesNotRender := by
  intro lib ns methods cw hash tables input total cache peak color world empty
  simp [format_verbose_timing_native, scanVerboseTiming_native, empty] <;> rfl

theorem emptyTiming_reasonable_proven : EmptyTimingDoesNotRenderReasonable :=
  emptyTiming_weaken emptyTiming_proven

def ContextMonitorForwardsInputs : Prop :=
  ∀ (Io V Ty Result : Type) p a monitor stderr (ctx : show.IOContext Io V)
    detachable waitForPkg controls,
    monitor_background_precompile_native (m := Except show.ShowError) (Ty := Ty)
      (Result := Result) p a monitor stderr (some (.context ctx)) detachable waitForPkg controls =
      monitor (unstable_iocontext_context ctx) detachable waitForPkg controls

theorem contextMonitor_proven : ContextMonitorForwardsInputs := by
  intro Io V Ty Result p a monitor stderr ctx detachable waitForPkg controls
  rfl

def DefaultEnvironmentOverrideSkipsLookup : Prop :=
  ∀ (W Path Vector Callback : Type) [BEq Path]
    (paths : JuliaLean.base.initdefs.PathOps W Path)
    (vec : JuliaLean.base.initdefs.VectorOps W Vector Path)
    (proj : JuliaLean.base.initdefs.ProjectOps W Path Vector Callback)
    hash colors warn liftText names hascolor ongoing cancelable value world,
    loaded_conflicts_message_native paths vec proj hash colors warn liftText names hascolor ongoing cancelable
      (some value) world =
    liftText (loaded_conflicts_message_text hash colors warn names hascolor ongoing cancelable value) world

theorem defaultEnvironmentOverride_proven : DefaultEnvironmentOverrideSkipsLookup := by
  intro W Path Vector Callback _ paths vec proj hash colors warn liftText names hascolor ongoing cancelable value world
  rfl

def StackedWarningUsesNamedDepot : Prop :=
  ∀ (ops : JuliaLean.base.path.StringOps) fs hash colors warn,
    JuliaLean.base.path.joinpathStrings .unix ops [⟨lit "/depot"⟩, ⟨lit "environments"⟩] =
      .ok ⟨lit "/depot/environments"⟩ →
    (JuliaLean.base.path.normpath .unix ops
      (JuliaLean.base.path.dirname .unix ops ⟨lit "/depot/environments/dev"⟩)).bytes =
      (JuliaLean.base.path.normpath .unix ops ⟨lit "/depot/environments"⟩).bytes →
    (JuliaLean.base.path.basename .unix ops ⟨lit "/depot/environments/dev"⟩).bytes = lit "dev" →
    stacked_conflicts_message_native .unix ops fs [⟨lit "/depot"⟩] hash colors warn
      [lit "A"] [lit "B"] ⟨lit "/depot/environments/dev"⟩ false =
      .ok (lit "  A is from @dev, where B has a different version than in the active environment,\n" ++
        lit "  so it is being precompiled against the active environment's version.\n" ++
        lit "  Mixing versions may violate compat requirements and cause unexpected errors.\n" ++
        lit "  To avoid this, give B the same version in both environments.")

theorem stackedWarningUsesNamedDepot_proven : StackedWarningUsesNamedDepot := by
  intro ops fs hash colors warn joined same basename
  have hen := depotEnvironment_proven ops fs ⟨lit "/depot"⟩ ⟨lit "/depot/environments/dev"⟩
    ⟨lit "/depot/environments"⟩ [] joined same
  have hA := namesDisplay_proven.1 [lit "A"] (by decide)
  have hB := namesDisplay_proven.1 [lit "B"] (by decide)
  simp [stacked_conflicts_message_native, conflictNames, hA, hB, joinLast, hen, basename,
    color_string_native, Bind.bind, Except.bind, Except.mapError, pure, Except.pure]
  decide +kernel

private def ProgressBelowThreshold {W Io V Ty E Buffer CI Ptr CStr WStr WChar RefU64 : Type}
    (lib : libc.LibcOps (ProgressWorld W) CI Ptr CStr WStr WChar RefU64)
    (liftClock : {A : Type} → io.M (ProgressWorld W) A → locks_mt.M PError (ProgressWorld W) A)
    (before : ProgressWorld W) (gran : F64) : Prop :=
  ∀ (p : show.IOPrims (locks_mt.M PError (ProgressWorld W)) Io V)
    (liftDisplay : {A : Type} → Except show.ShowError A → locks_mt.M PError (ProgressWorld W) A)
    (display : show.IOPrims (Except show.ShowError) Io V)
    (parent : show.IOPrims (JuliaLean.base.strings.io.BufferShowM E) Io V)
    (any : show.AnyOps V Ty) stream size
    (styles : util.ColorOutputOps (JuliaLean.base.strings.io.BufferShowM E) Unit V Buffer)
    (boundsError : E) liftText liftBuffer timeGran pctGran cw termwidth carriageReturn after,
    before.1.always_reprint = false → before.1.has_shown = true →
    pctGran before = some (.ok (gran, after)) →
    float.lt_float gran (float.sub_float
      (progressPercentage before.1.current before.1.max) (progressPercentage before.1.prev before.1.max)) = false →
    show_progress_native lib liftClock p liftDisplay display parent any stream size styles boundsError
      liftText liftBuffer timeGran pctGran cw termwidth carriageReturn before = some (.ok ((), after))

def ProgressThrottleSkipsClockAndOutput : Prop :=
  ∀ (W Io V Ty E Buffer CI Ptr CStr WStr WChar RefU64 : Type)
    (lib : libc.LibcOps (ProgressWorld W) CI Ptr CStr WStr WChar RefU64) liftClock before gran,
    ProgressBelowThreshold (Io := Io) (V := V) (Ty := Ty) (E := E) (Buffer := Buffer) lib liftClock before gran

def ProgressThrottleSkipsClockAndOutputReasonable : Prop :=
  ∀ (W Io V Ty E Buffer CI Ptr CStr WStr WChar RefU64 : Type)
    (lib : libc.LibcOps (ProgressWorld W) CI Ptr CStr WStr WChar RefU64) liftClock before gran,
    ReasonableJInt before.1.max → ReasonableJInt before.1.current → ReasonableJInt before.1.prev →
    ReasonableFl gran →
    ProgressBelowThreshold (Io := Io) (V := V) (Ty := Ty) (E := E) (Buffer := Buffer) lib liftClock before gran

theorem progressThrottle_weaken :
    ProgressThrottleSkipsClockAndOutput → ProgressThrottleSkipsClockAndOutputReasonable :=
  fun h W Io V Ty E Buffer CI Ptr CStr WStr WChar RefU64 lib clock before gran _ _ _ _ =>
    h W Io V Ty E Buffer CI Ptr CStr WStr WChar RefU64 lib clock before gran

theorem progressThrottle_proven : ProgressThrottleSkipsClockAndOutput := by
  intro W Io V Ty E Buffer CI Ptr CStr WStr WChar RefU64 lib liftClock before gran
    p ld display parent any stream size styles boundsError lt lb timeGran pctGran cw width cr after
    noForce shown loaded tooSmall
  simp [show_progress_native, Bind.bind, Pure.pure, locks_mt.instMonadM, noForce, shown, loaded, tooSmall]

theorem progressThrottle_reasonable_proven : ProgressThrottleSkipsClockAndOutputReasonable :=
  progressThrottle_weaken progressThrottle_proven

def FailedHeadingSkipsSessionMutation : Prop :=
  ∀ (T : Rt) (W Styled Printed : Type)
    (lockIO : {A : Type} → T.IOC → locks_mt.M PError (ExplanationWorld T W) A →
      locks_mt.M PError (ExplanationWorld T W) A)
    (styled : T.IOC → Bytes → util.Color → locks_mt.M PError (ExplanationWorld T W) Styled)
    (line : T.IOC → Bytes → Bytes → locks_mt.M PError (ExplanationWorld T W) Printed)
    println explain (before after : ExplanationWorld T W) err,
    printpkgstyle_selected (m := locks_mt.M PError (ExplanationWorld T W)) lockIO styled line before.1.logio
      (lit "Precompiling") before.1.target (.symbol "green") before = some (.error (err, after)) →
    print_header_native lockIO styled line println explain before = some (.error (err, after))

theorem failedHeading_proven : FailedHeadingSkipsSessionMutation := by
  intro T W Styled Printed lockIO styled line println explain before after err failed
  simp [print_header_native, Bind.bind, locks_mt.instMonadM, failed]

def NonLoadingSessionSkipsExplanations : Prop :=
  ∀ (T : Rt) (W : Type) sets hash readSet writeSet readReasons
    (liftDict : {A : Type} → dict.DictResult A → locks_mt.M PError (ExplanationWorld T W) A)
    (liftSet : {A : Type} → JuliaLean.base.set.Result A → locks_mt.M PError (ExplanationWorld T W) A)
    loaded stacked loadedMessage stackedMessage warning println reasons before,
    before.1._from_loading = false →
    explain_reasons_native sets hash readSet writeSet readReasons liftDict liftSet loaded stacked
      loadedMessage stackedMessage warning println reasons before = some (.ok ((), before))

theorem nonLoadingExplanations_proven : NonLoadingSessionSkipsExplanations := by
  intro T W sets hash readSet writeSet readReasons ld ls loaded stacked lm sm warning println reasons before disabled
  simp [explain_reasons_native, Bind.bind, Pure.pure, locks_mt.instMonadM, disabled]

def NonDenseTimingRejectsFirstToken : Prop :=
  ∀ (S Tok : Type) isempty split firstindex (input : S) (tok : Tok) tokens start next indexed idx,
    isempty input start = .ok false next →
    split input next = .ok (tok :: tokens) next →
    firstindex tok next = .ok idx indexed →
    format_verbose_timing_nondense isempty split firstindex input start =
      .error (.str (.jl (.argumentError
        "regex matching is only available for some dense (memory backed strings); use String(s) to convert s to String"))) indexed

theorem nonDenseTiming_proven : NonDenseTimingRejectsFirstToken := by
  intro S Tok isempty split firstindex input tok tokens start next indexed idx nonempty pieces first
  simp [format_verbose_timing_nondense, Bind.bind, EStateM.bind, nonempty, pieces, first] <;> rfl

def entries : List Entry := [
  { id := "precompilation-timing-rejects-nondense-tokens", juliaFile := "base/precompilation.jl"
    juliaFns := ["format_verbose_timing"]
    statement := "A token that selects the AbstractString regex fallback raises its dense-string error."
    source := "base/precompilation.jl:390-438", status := .proven
    prop := ``NonDenseTimingRejectsFirstToken, thm := some ``nonDenseTiming_proven },
  { id := "precompilation-failed-heading-skips-session-mutation", juliaFile := "base/precompilation.jl"
    juliaFns := ["print_header"]
    statement := "If writing the heading fails, the session does not mark the heading printed or explain the reasons."
    source := "base/precompilation.jl:2227-2232", status := .proven
    prop := ``FailedHeadingSkipsSessionMutation, thm := some ``failedHeading_proven },
  { id := "precompilation-non-loading-skips-reasons", juliaFile := "base/precompilation.jl"
    juliaFns := ["explain_reasons!"]
    statement := "A session outside package loading leaves explanation state untouched and prints no reasons."
    source := "base/precompilation.jl:2239-2257", status := .proven
    prop := ``NonLoadingSessionSkipsExplanations, thm := some ``nonLoadingExplanations_proven },
  { id := "precompilation-progress-throttle-skips-clock-and-output", juliaFile := "base/precompilation.jl"
    juliaFns := ["show_progress"]
    statement := "Without forced repaint, a shown bar below the percentage threshold skips the clock and all output."
    source := "base/precompilation.jl:488-536", status := .proven
    prop := ``ProgressThrottleSkipsClockAndOutput, thm := some ``progressThrottle_proven
    rprop := some ``ProgressThrottleSkipsClockAndOutputReasonable, rweaken := some ``progressThrottle_weaken
    rstatus := .proven, rthm := some ``progressThrottle_reasonable_proven },
  { id := "precompilation-conflict-explicit-default-environment", juliaFile := "base/precompilation.jl"
    juliaFns := ["loaded_conflicts_message"]
    statement := "An explicit default-environment flag skips both active-project and load-path lookups."
    source := "base/precompilation.jl:2353-2364", status := .proven
    prop := ``DefaultEnvironmentOverrideSkipsLookup, thm := some ``defaultEnvironmentOverride_proven },
  { id := "precompilation-stacked-warning-named-depot", juliaFile := "base/precompilation.jl"
    juliaFns := ["stacked_conflicts_message"]
    statement := "The uncolored single-package warning uses singular wording and the depot environment's @name."
    source := "base/precompilation.jl:2332-2342", status := .proven
    prop := ``StackedWarningUsesNamedDepot, thm := some ``stackedWarningUsesNamedDepot_proven },
  { id := "precompilation-names-display", juliaFile := "base/precompilation.jl"
    juliaFns := ["format_names_list"]
    statement := "The name list uses a conjunction below the limit, summarizes a hidden suffix above it, and rejects a negative limit."
    source := "base/precompilation.jl:2220-2225", status := .proven
    prop := ``NamesDisplay, thm := some ``namesDisplay_proven
    rprop := some ``NamesDisplayReasonable, rweaken := some ``namesDisplay_weaken
    rstatus := .proven, rthm := some ``namesDisplay_reasonable_proven },
  { id := "precompilation-color-disabled-identity", juliaFile := "base/precompilation.jl"
    juliaFns := ["color_string"]
    statement := "Disabling color returns the original text without reading the color dictionaries."
    source := "base/precompilation.jl:458-466", status := .proven
    prop := ``ColorDisabledIsIdentity, thm := some ``colorDisabled_proven
    rprop := some ``ColorDisabledIsIdentityReasonable, rweaken := some ``colorDisabled_weaken
    rstatus := .proven, rthm := some ``colorDisabled_reasonable_proven },
  { id := "precompilation-verbose-dim-bypass", juliaFile := "base/precompilation.jl"
    juliaFns := ["dim"]
    statement := "A timing field outside the dim branch is left unchanged whether color is enabled or disabled."
    source := "base/precompilation.jl:417", status := .proven
    prop := ``DimBypassesColors, thm := some ``dimBypassesColors_proven
    rprop := some ``DimBypassesColorsReasonable, rweaken := some ``dimBypassesColors_weaken
    rstatus := .proven, rthm := some ``dimBypassesColors_reasonable_proven },
  { id := "precompilation-verbose-column-without-colors", juliaFile := "base/precompilation.jl"
    juliaFns := ["col"]
    statement := "With colors disabled, the timing column is independent of the color dictionaries."
    source := "base/precompilation.jl:418-427", status := .proven
    prop := ``TimingColumnIgnoresDisabledColors, thm := some ``timingColumn_proven
    rprop := some ``TimingColumnIgnoresDisabledColorsReasonable, rweaken := some ``timingColumn_weaken
    rstatus := .proven, rthm := some ``timingColumn_reasonable_proven },
  { id := "precompilation-verbose-timing-empty-payload", juliaFile := "base/precompilation.jl"
    juliaFns := ["format_verbose_timing"]
    statement := "An empty payload emits no text, bypasses formatting and leaves the regex runtime unchanged."
    source := "base/precompilation.jl:390-438", status := .proven
    prop := ``EmptyTimingDoesNotRender, thm := some ``emptyTiming_proven
    rprop := some ``EmptyTimingDoesNotRenderReasonable, rweaken := some ``emptyTiming_weaken
    rstatus := .proven, rthm := some ``emptyTiming_reasonable_proven },
  { id := "precompilation-monitor-forwards-context-and-controls", juliaFile := "base/precompilation.jl"
    juliaFns := ["monitor_background_precompile"]
    statement := "The monitoring entry point preserves a context's stream and properties and passes through the requested controls and wake target."
    source := "base/precompilation.jl:1550-1553", status := .proven
    prop := ``ContextMonitorForwardsInputs, thm := some ``contextMonitor_proven },
  { id := "precompilation-fancy-force-override", juliaFile := "base/precompilation.jl"
    juliaFns := ["can_fancyprint"]
    statement := "An explicit non-nothing stream property takes precedence over terminal detection and CI environment lookup."
    source := "base/precompilation.jl:365", status := .proven
    prop := ``FancyForceOverridesTerminal, thm := some ``fancyForce_proven },
  { id := "precompilation-depot-environment-at-name", juliaFile := "base/precompilation.jl"
    juliaFns := ["env_display_name"]
    statement := "A named depot environment is printed with its @name spelling without looking up the home directory."
    source := "base/precompilation.jl:2325-2330", status := .proven
    prop := ``DepotEnvironmentUsesAtName, thm := some ``depotEnvironment_proven }
]

end JuliaLean.Proofs.base.precompilation.DisplayContracts
