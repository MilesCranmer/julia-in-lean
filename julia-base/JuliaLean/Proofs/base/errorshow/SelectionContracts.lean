import JuliaLean.base.errorshow
import JuliaLean.Reasonable
import JuliaLean.Registry.Types

namespace JuliaLean.ErrorShow.SelectionContracts

open JuliaLean JuliaLean.base.errorshow JuliaLean.base.show JuliaLean.Reasonable JuliaLean.Registry

private abbrev M := EStateM ShowError (List Bytes)
private abbrev Stream := JIO Unit Unit
private def io : Stream := .plain ()
private def p : IOPrims M Unit Unit where
  write := fun _ bytes => modify (· ++ [bytes])
  lock := fun _ => pure ()
  unlock := fun _ => pure ()
  get := fun _ _ => none
  displaysize := fun _ => pure (i64 24, i64 80)

private abbrev Hints := ErrorHintOps (m := M) (Io := Unit) (V := Unit) (Ty := Unit)
  Unit Unit Unit Unit Unit Unit Unit Unit

private def noArgumentHints (guard : Int → Prop) : Prop :=
  ∀ (o : Hints) (ex : MethodError Unit Unit) (kw : List (String × Unit)), guard ex.world.val →
  stringConcatenationHintHandler p o io ex [] kw = pure () ∧
  stringReplaceHintHandler p o io ex [] kw = pure () ∧
  methodsOnIterable p o io ex [] kw = pure ()

def NoArgumentHints : Prop := noArgumentHints (fun _ => True)
def NoArgumentHintsReasonable : Prop := noArgumentHints ReasonableInt

private theorem noArgumentHints_proven (g : Int → Prop) : noArgumentHints g := by
  intro o ex kw _
  refine ⟨?_, ?_, ?_⟩
  · simp [stringConcatenationHintHandler]
  · cases h : o.equal ex.function o.replace <;> simp [stringReplaceHintHandler, h, List.anyM]
  · simp [methodsOnIterable]

theorem noArgs_proven : NoArgumentHints := noArgumentHints_proven _
theorem noArgs_reasonable : NoArgumentHintsReasonable := noArgumentHints_proven _
theorem noArgs_weaken (h : NoArgumentHints) : NoArgumentHintsReasonable := fun o e k _ => h o e k trivial

private def convertBranch (guard : Nat → Prop) : Prop :=
  ∀ (bad : Bytes) (args : List Bytes) (params : List Unit) (prior : List Bytes), guard bad.length →
    (showConvertError (Name := Unit) p (fun _ _ _ _ => throwShow .typeError)
      (fun _ => none) (fun _ => none) (fun _ _ => true)
      (printBytes p) (fun _ _ _ _ => throwShow .typeError)
      io ⟨[], .inl (bad :: args), JInt.wrap .u64 0⟩ params).run prior =
      .ok () ((prior ++ [lit "First argument to `convert` must be a Type, got "]) ++ [bad])

def ConvertBranch : Prop := convertBranch (fun _ => True)
def ConvertBranchReasonable : Prop := convertBranch (fun n => ReasonableInt (n : Int))

private theorem convertBranch_proven (g : Nat → Prop) : convertBranch g := by
  intro bad args params prior _
  rfl

theorem convert_proven : ConvertBranch := convertBranch_proven _
theorem convert_reasonable : ConvertBranchReasonable := convertBranch_proven _
theorem convert_weaken (h : ConvertBranch) : ConvertBranchReasonable := fun b a p s _ => h b a p s trivial

private abbrev Comparison := TypeDiffOps (m := M) (Io := Unit) (V := Unit) (Ty := Unit)
  Unit Unit Unit Unit Unit Unit

/-- Plain mismatches use distinct outer and nested markers and retain the exact printer action for the value. -/
def MismatchPlain : Prop := ∀ (o : Comparison) (ty : Unit) (topLevel : Bool),
  showTypeMismatch p o io ty false topLevel =
    if topLevel then do
      printStr p io "!Matched::"
      o.printType io ty
    else do
      printStr p io "!Matched{"
      o.printType io ty
      printStr p io "}"

theorem mismatchPlain_proven : MismatchPlain := by
  intro o ty top
  cases top <;> rfl

def entries : List Entry := [
  { id := "errorshow-extended-empty-call-hints", juliaFile := "base/errorshow.jl"
    juliaFns := ["string_concatenation_hint_handler", "string_replace_hint_handler", "methods_on_iterable"]
    statement := "On a zero-argument call, string-operation and iterable hints do not look up any argument type and leave the output unchanged."
    source := "base/errorshow.jl:1489-1532", status := .proven, prop := ``NoArgumentHints, thm := some ``noArgs_proven
    rprop := some ``NoArgumentHintsReasonable, rweaken := some ``noArgs_weaken
    rstatus := .proven, rthm := some ``noArgs_reasonable },
  { id := "errorshow-extended-convert-invalid-target", juliaFile := "base/errorshow.jl"
    juliaFns := ["show_convert_error"]
    statement := "A non-type first argument is shown directly without accessing the source type or invoking the type comparison printer."
    source := "base/errorshow.jl:243-258", status := .proven, prop := ``ConvertBranch, thm := some ``convert_proven
    rprop := some ``ConvertBranchReasonable, rweaken := some ``convert_weaken
    rstatus := .proven, rthm := some ``convert_reasonable },
  { id := "errorshow-extended-plain-mismatch", juliaFile := "base/errorshow.jl"
    juliaFns := ["show_type_mismatch"]
    statement := "Uncolored type mismatches retain their printer and use different top-level and nested markers."
    source := "base/errorshow.jl:576-590", status := .proven, prop := ``MismatchPlain, thm := some ``mismatchPlain_proven }
]

end JuliaLean.ErrorShow.SelectionContracts
