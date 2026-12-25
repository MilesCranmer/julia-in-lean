import JuliaLean.base.errorshow
import JuliaLean.Registry.Types
import JuliaLean.Reasonable

namespace JuliaLean.ErrorShow.TraceContracts

open JuliaLean JuliaLean.base.errorshow JuliaLean.base.show JuliaLean.Reasonable
open JuliaLean.base.stacktraces (StackFrame parentmodule_StackFrame StError)

section

variable {m : Type → Type} [Monad m] [LawfulMonad m] [MonadExceptOf ShowError m]
  [MonadExceptOf StError m] [MonadExceptOf JuliaLean.base.path.PathError m]
  [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m]

private abbrev Ops (m : Type → Type) := BacktraceOps m Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit
private abbrev Frame := StackFrame Unit Unit Unit Unit Unit
private abbrev Counted := JuliaLean.base.errorshow.Entry Unit Unit Unit Unit Unit

/-- Empty traces cannot invent frames, repetitions, or a stacktrace header. -/
def EmptyTraces : Prop := ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf ShowError m]
  [MonadExceptOf StError m] [MonadExceptOf JuliaLean.base.path.PathError m]
  [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m]
  (o : Ops m) (colors : ColorStore m Unit) (pfx : Option Unit),
  _backtrace_collapse_and_count_repeated_frames o [] = pure [] ∧
  _backtrace_remove_kwcall_frames o [] = pure [] ∧
  _backtrace_simplify_include_frames o [] = pure [] ∧
  _backtrace_collapse_repeated_locations o [] = pure [] ∧
  _backtrace_find_and_remove_cycles o [] = pure ([], [], i64 0) ∧
  show_backtrace o colors (.plain ()) (.processed []) pfx = pure ()

theorem emptyTraces_proven : EmptyTraces := by
  intro m _ _ _ _ _ _ _ o colors pfx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [_backtrace_collapse_and_count_repeated_frames, i64, JInt.wrap, wrapInt, IntTy.bits, IntTy.signed]
  · simp [_backtrace_remove_kwcall_frames, List.filterM]
  · simp [_backtrace_simplify_include_frames, keepat]
  · simp [_backtrace_collapse_repeated_locations, keepat]
  · rw [_backtrace_find_and_remove_cycles, cycles_loop.eq_def]
    simp [i64, JInt.wrap, wrapInt, IntTy.bits, IntTy.signed]
  · simp [show_backtrace, haskey, haskey_IO]

/-- The full-loading setting preserves the input frames and counts, with no filtering. -/
private def fullLoading (o : Ops m) : Prop :=
  o.getBoolEnv "JULIA_STACKTRACE_FULL_LOADING" false = pure (some true)

def PreserveFullLoading : Prop := ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf ShowError m]
  [MonadExceptOf StError m] [MonadExceptOf JuliaLean.base.path.PathError m]
  [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m] (o : Ops m) (frames : List Counted),
  fullLoading o → _backtrace_simplify_loading_frames o frames = pure frames

def PreserveFullLoadingReasonable : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf ShowError m]
  [MonadExceptOf StError m] [MonadExceptOf JuliaLean.base.path.PathError m]
  [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m] (o : Ops m) (frames : List Counted),
  ReasonableInt (frames.length : Int) → (∀ item ∈ frames, ReasonableJInt item.2) →
  fullLoading o → _backtrace_simplify_loading_frames o frames = pure frames

theorem preserveFullLoading_proven : PreserveFullLoading := by
  intro m _ _ _ _ _ _ _ o frames h
  unfold fullLoading at h
  simp [_backtrace_simplify_loading_frames, stacktraceFullLoading, h]

theorem preserveFullLoading_weaken (h : PreserveFullLoading) : PreserveFullLoadingReasonable :=
  fun m _ _ _ _ _ _ _ o frames _ _ => h m o frames

theorem preserveFullLoading_reasonable : PreserveFullLoadingReasonable := preserveFullLoading_weaken preserveFullLoading_proven

/-- A non-Base Julia module's frames cannot be classified as loading machinery. -/
def UserFrameKept : Prop := ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf ShowError m]
  [MonadExceptOf StError m] [MonadExceptOf JuliaLean.base.path.PathError m]
  [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m] (o : Ops m) (frame : Frame) (md : Unit),
  parentmodule_StackFrame o.r frame = some md → o.isBase md = false → _is_loading_frame o frame = false

def UserFrameKeptReasonable : Prop :=
  ∀ (m : Type → Type) [Monad m] [LawfulMonad m] [MonadExceptOf ShowError m]
  [MonadExceptOf StError m] [MonadExceptOf JuliaLean.base.path.PathError m]
  [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m] (o : Ops m) (frame : Frame) (md : Unit),
  ReasonableJInt frame.line → ReasonableInt (frame.file.utf8ByteSize : Int) →
  parentmodule_StackFrame o.r frame = some md → o.isBase md = false → _is_loading_frame o frame = false

theorem userFrameKept_proven : UserFrameKept := by
  intro m _ _ _ _ _ _ _ o frame md h hm
  simp [_is_loading_frame, h, hm]

theorem userFrameKept_weaken (h : UserFrameKept) : UserFrameKeptReasonable :=
  fun m _ _ _ _ _ _ _ o frame md _ _ => h m o frame md

theorem userFrameKept_reasonable : UserFrameKeptReasonable := userFrameKept_weaken userFrameKept_proven

end

open JuliaLean.Registry

def entries : List Entry := [
  { id := "errorshow-extended-empty-traces", juliaFile := "base/errorshow.jl"
    juliaFns := ["_backtrace_collapse_and_count_repeated_frames", "_backtrace_remove_kwcall_frames!",
      "_backtrace_simplify_include_frames!", "_backtrace_collapse_repeated_locations!",
      "_backtrace_find_and_remove_cycles", "show_backtrace"]
    statement := "Empty backtraces have no invented frames, cycles or display header."
    source := "base/errorshow.jl:893-956,1145-1229,1233-1267,1347-1408"
    status := .proven, prop := ``EmptyTraces, thm := some ``emptyTraces_proven },
  { id := "errorshow-extended-full-loading", juliaFile := "base/errorshow.jl"
    juliaFns := ["_backtrace_simplify_loading_frames!"]
    statement := "Enabling full loading frames preserves every original frame and count."
    source := "base/errorshow.jl:1309-1310", status := .proven
    prop := ``PreserveFullLoading, thm := some ``preserveFullLoading_proven
    rprop := some ``PreserveFullLoadingReasonable, rweaken := some ``preserveFullLoading_weaken
    rstatus := .proven, rthm := some ``preserveFullLoading_reasonable },
  { id := "errorshow-extended-user-loading-frame", juliaFile := "base/errorshow.jl"
    juliaFns := ["_is_loading_frame"]
    statement := "Frames with known modules other than Base are never classified as loading machinery."
    source := "base/errorshow.jl:1283-1287", status := .proven
    prop := ``UserFrameKept, thm := some ``userFrameKept_proven
    rprop := some ``UserFrameKeptReasonable, rweaken := some ``userFrameKept_weaken
    rstatus := .proven, rthm := some ``userFrameKept_reasonable }
]

end JuliaLean.ErrorShow.TraceContracts
