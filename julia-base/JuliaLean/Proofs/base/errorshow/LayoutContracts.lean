import JuliaLean.Proofs.base.errorshow.TraceContracts
import JuliaLean.Reasonable
import JuliaLean.Registry.Types

namespace JuliaLean.ErrorShow.LayoutContracts

open JuliaLean JuliaLean.base.errorshow JuliaLean.base.show JuliaLean.Reasonable JuliaLean.Registry
open JuliaLean.base.stacktraces (StackFrame parentmodule_StackFrame StError)

private abbrev Ops (m : Type → Type) := BacktraceOps m Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit
private abbrev Frame := StackFrame Unit Unit Unit Unit Unit
private abbrev Stream := JIO Unit Unit
private abbrev Counted := JuliaLean.base.errorshow.Entry Unit Unit Unit Unit Unit
private abbrev Cycle := JInt64 × JInt64 × JInt64
private abbrev Closing := JInt64 × JInt64 × JInt64 × JInt64

private def alignments (restrict : JInt64 → Prop) : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf ShowError m]
    [MonadExceptOf StError m] [MonadExceptOf JuliaLean.base.path.PathError m]
    [∀ a, Lean.Order.CCPO (m a)] [Lean.Order.MonoBind m]
    (o : Ops m) (colors : ColorStore m Unit) (io : Stream) (frame : Frame)
    (i digits nested active starts : JInt64) (pfx : Option Unit),
    restrict i → restrict digits → restrict nested → restrict active → restrict starts →
    parentmodule_StackFrame o.r frame = none →
    print_stackframe_colors o io i frame digits nested active starts colors pfx =
    print_stackframe o io i frame digits nested active starts "default" pfx

def NoModuleColor : Prop := alignments (fun _ => True)
def NoModuleColorReasonable : Prop := alignments ReasonableJInt

private theorem alignments_proven (restrict : JInt64 → Prop) : alignments restrict := by
  intro m _ _ _ _ _ _ _ o colors io frame i d n a s pfx _ _ _ _ _ h
  simp [print_stackframe_colors, h]

theorem noColor_proven : NoModuleColor := alignments_proven _
theorem noColor_reasonable : NoModuleColorReasonable := alignments_proven _
theorem noColor_weaken (h : NoModuleColor) : NoModuleColorReasonable := by
  intro m _ _ _ _ _ _ _ o colors io f i d n a s pfx _ _ _ _ _ hframe
  exact h m o colors io f i d n a s pfx trivial trivial trivial trivial trivial hframe

private def modulePath (restrict : JInt64 → Prop) : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf ShowError m]
    [MonadExceptOf JuliaLean.base.path.PathError m] [∀ a, Lean.Order.CCPO (m a)] [Lean.Order.MonoBind m]
    (o : PathPrinter m Unit Unit Unit) (io : Stream) (md : Unit) (file : Bytes) (line col pad : JInt64),
    restrict line → restrict col → restrict pad →
    print_module_path_file o io (some md) file line col none pad =
    print_module_path_file o io none file line col none pad

def HiddenPathModule : Prop := modulePath (fun _ => True)
def HiddenPathModuleReasonable : Prop := modulePath ReasonableJInt

private theorem modulePath_proven (restrict : JInt64 → Prop) : modulePath restrict := by
  intro m _ _ _ _ _ _ o io md file line col pad _ _ _
  rfl

theorem hiddenPath_proven : HiddenPathModule := modulePath_proven _
theorem hiddenPath_reasonable : HiddenPathModuleReasonable := modulePath_proven _
theorem hiddenPath_weaken (h : HiddenPathModule) : HiddenPathModuleReasonable := by
  intro m _ _ _ _ _ _ o io md file line col pad _ _ _
  exact h m o io md file line col pad trivial trivial trivial

private def cycleLayout (restrict : JInt64 → Prop) : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf ShowError m]
    [MonadExceptOf StError m] [MonadExceptOf JuliaLean.base.path.PathError m]
    [∀ a, Lean.Order.CCPO (m a)] [Lean.Order.MonoBind m]
    (o : Ops m) (colors : ColorStore m Unit) (io : Stream) (pfx : Option Unit)
    (i counter nested active digits : JInt64) (cycles : List Cycle) (linebreaks : Bool),
    restrict i → restrict counter → restrict nested → restrict active → restrict digits →
    _backtrace_print_repetition_closings o io i [] counter nested active digits pfx =
      pure (([] : List Closing), counter, active) ∧
    show_processed_backtrace o colors io [] counter cycles nested linebreaks pfx = (do
      printStr o.p io "\n"
      printPrefixOpt o io pfx
      printAll o.p io [printStr o.p io "Stacktrace:", printStr o.p io "\n"])

def NoFramesLayout : Prop := cycleLayout (fun _ => True)
def NoFramesLayoutReasonable : Prop := cycleLayout ReasonableJInt

private theorem cycleLayout_proven (restrict : JInt64 → Prop) : cycleLayout restrict := by
  intro m _ _ _ _ _ _ _ o colors io pfx i counter nested active digits cycles linebreaks _ _ _ _ _
  constructor
  · rw [_backtrace_print_repetition_closings.eq_def]
    rfl
  · simp [show_processed_backtrace]

theorem noFramesLayout_proven : NoFramesLayout := cycleLayout_proven _
theorem noFramesLayout_reasonable : NoFramesLayoutReasonable := cycleLayout_proven _
theorem noFramesLayout_weaken (h : NoFramesLayout) : NoFramesLayoutReasonable := by
  intro m _ _ _ _ _ _ _ o colors io pfx i c n a d cycles b _ _ _ _ _
  exact h m o colors io pfx i c n a d cycles b trivial trivial trivial trivial trivial

/-- Both parent-module methods stop on the child of Main, including when passed an ordinary object. -/
def ChildOfMain : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf ShowError m]
    [MonadExceptOf StError m] [MonadExceptOf JuliaLean.base.path.PathError m]
    [∀ a, Lean.Order.CCPO (m a)] [Lean.Order.MonoBind m]
    (o : Ops m) (X : Type) (parentOf : X → Unit) (x : X),
    let md := parentOf x
    o.isMain (o.parentmodule md) = true →
    parentmodule_before_main (m := m) o.r.egalMod o.parentmodule o.isMain md = pure md ∧
    parentmodule_before_main_Any o parentOf x = pure md

theorem childOfMain_proven : ChildOfMain := by
  intro m _ _ _ _ _ _ _ o X parentOf x md h
  have hc : parentmodule_before_main (m := m) o.r.egalMod o.parentmodule o.isMain (parentOf x) = pure (parentOf x) := by
    rw [parentmodule_before_main.eq_def]
    cases he : o.r.egalMod (o.parentmodule (parentOf x)) (parentOf x) <;> simp [he, md, h]
  exact ⟨hc, hc⟩

private def processedEmpty (restrict : Nat → Prop) : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf ShowError m]
    [MonadExceptOf StError m] [MonadExceptOf JuliaLean.base.path.PathError m]
    [∀ a, Lean.Order.CCPO (m a)] [Lean.Order.MonoBind m] (o : Ops m),
    restrict 0 → o.getBoolEnv "JULIA_STACKTRACE_FULL_LOADING" false = pure (some true) →
    process_backtrace_Any o [] = pure [] ∧ process_backtrace_StackFrame o [] = pure []

def ProcessedEmpty : Prop := processedEmpty (fun _ => True)
def ProcessedEmptyReasonable : Prop := processedEmpty (fun n => ReasonableInt (n : Int))

private theorem processedEmpty_proven (restrict : Nat → Prop) : processedEmpty restrict := by
  intro m _ _ _ _ _ _ _ o _ h
  obtain ⟨hc, hr, hi, hl, _, _⟩ := TraceContracts.emptyTraces_proven m o
    ⟨pure ⟨[], 0⟩, fun _ => pure (), pure (), pure ()⟩ none
  have hf := TraceContracts.preserveFullLoading_proven m o [] h
  have hp : process_backtrace_Any o [] = pure [] := by simp [process_backtrace_Any, hr, hi, hf, hl]
  exact ⟨hp, by simp [process_backtrace_StackFrame, hc, hp]⟩

theorem empty_proven : ProcessedEmpty := processedEmpty_proven _
theorem empty_reasonable : ProcessedEmptyReasonable := processedEmpty_proven _
theorem empty_weaken (h : ProcessedEmpty) : ProcessedEmptyReasonable := by
  intro m _ _ _ _ _ _ _ o _ he
  exact h m o trivial he

/-- Loading anchors are exactly the three entry-point symbols, regardless of file. -/
def LoadingAnchors : Prop := ∀ f : Frame, _is_loading_anchor f = true ↔
  f.func = "require" ∨ f.func = "require_stdlib" ∨ f.func = "include_package_for_output"

theorem loadingAnchors_proven : LoadingAnchors := by
  intro f
  simp [_is_loading_anchor, _LOADING_ANCHOR_FUNCS]

def entries : List Entry := [
  { id := "errorshow-extended-unknown-module-color", juliaFile := "base/errorshow.jl"
    juliaFns := ["print_stackframe(color lookup)", "print_stackframe(layout)"]
    statement := "A frame whose module is unknown uses the default-color layout without accessing the color store."
    source := "base/errorshow.jl:1036-1045,1059-1100", status := .proven
    prop := ``NoModuleColor, thm := some ``noColor_proven
    rprop := some ``NoModuleColorReasonable, rweaken := some ``noColor_weaken
    rstatus := .proven, rthm := some ``noColor_reasonable },
  { id := "errorshow-extended-hidden-path-module", juliaFile := "base/errorshow.jl"
    juliaFns := ["print_module_path_file"]
    statement := "An explicitly disabled module color makes path display independent of whether a module was supplied."
    source := "base/errorshow.jl:1102-1124", status := .proven
    prop := ``HiddenPathModule, thm := some ``hiddenPath_proven
    rprop := some ``HiddenPathModuleReasonable, rweaken := some ``hiddenPath_weaken
    rstatus := .proven, rthm := some ``hiddenPath_reasonable },
  { id := "errorshow-extended-cycle-layout-empty", juliaFile := "base/errorshow.jl"
    juliaFns := ["_backtrace_print_repetition_closings!", "show_processed_backtrace"]
    statement := "No active cycles leave the counters untouched; an empty processed trace emits only the header and optional prefix."
    source := "base/errorshow.jl:958-1031", status := .proven
    prop := ``NoFramesLayout, thm := some ``noFramesLayout_proven
    rprop := some ``NoFramesLayoutReasonable, rweaken := some ``noFramesLayout_weaken
    rstatus := .proven, rthm := some ``noFramesLayout_reasonable },
  { id := "errorshow-extended-child-of-main", juliaFile := "base/errorshow.jl"
    juliaFns := ["parentmodule_before_main(::Module)", "parentmodule_before_main(::Any)"]
    statement := "Walking parents of a module or object stops at the child of Main."
    source := "base/errorshow.jl:1048-1056", status := .proven
    prop := ``ChildOfMain, thm := some ``childOfMain_proven },
  { id := "errorshow-extended-process-empty", juliaFile := "base/errorshow.jl"
    juliaFns := ["process_backtrace(::Vector{StackFrame})", "process_backtrace(::Vector{Any})"]
    statement := "Both backtrace preprocessing overloads preserve empty input when full loading frames are enabled."
    source := "base/errorshow.jl:1410-1421", status := .proven
    prop := ``ProcessedEmpty, thm := some ``empty_proven
    rprop := some ``ProcessedEmptyReasonable, rweaken := some ``empty_weaken
    rstatus := .proven, rthm := some ``empty_reasonable },
  { id := "errorshow-extended-loading-anchors", juliaFile := "base/errorshow.jl"
    juliaFns := ["_is_loading_anchor"]
    statement := "Only require, require_stdlib and include_package_for_output are loading anchors."
    source := "base/errorshow.jl:1281,1303", status := .proven
    prop := ``LoadingAnchors, thm := some ``loadingAnchors_proven }
]

end JuliaLean.ErrorShow.LayoutContracts
