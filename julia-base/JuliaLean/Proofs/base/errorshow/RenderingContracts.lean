import JuliaLean.base.errorshow
import JuliaLean.Reasonable
import JuliaLean.Registry.Types

namespace JuliaLean.ErrorShow.RenderingContracts

open JuliaLean JuliaLean.base.errorshow JuliaLean.base.show JuliaLean.Reasonable JuliaLean.Registry

private abbrev M := EStateM ShowError (List Bytes)
private abbrev IO := JIO Unit Unit
private def io : IO := .plain ()
private def p : IOPrims M Unit Unit where
  write := fun _ bytes => modify (· ++ [bytes])
  lock := fun _ => pure ()
  unlock := fun _ => pure ()
  get := fun _ _ => none
  displaysize := fun _ => pure (i64 24, i64 80)

private def styled : PrintStyled M Unit Unit := fun stream xs _ _ => xs.forM fun f => f stream
private abbrev small (n : Nat) : Prop := ReasonableInt (n : Int)

private def diagnosticBranches (keep : Nat → Prop) (keepInt : Int → Prop) : Prop :=
  (∀ (label message : Bytes) (errno : Clong), keep label.length → keepInt errno.val →
    (showSystemError (A := Unit) p true (fun _ => none)
      (fun _ => throwShow (.errorException "unexpected Windows formatting"))
      (fun code => if code = errno then pure message else throwShow .typeError)
      (fun _ => throwShow (.errorException "unexpected extra information")) io label errno none).run [] =
      .ok () [lit "SystemError: " ++ label ++ lit ": ", message]) ∧
  (∀ (value suffix : Bytes), keep value.length →
    (showDomainError (Ty := Unit) p
      { ofBool := fun _ => (), asBool := fun _ => none, ofType := fun _ => (),
        asType := fun _ => none, asDims := fun _ => none, egal := fun _ _ => true }
      (fun (_ : Unit) => pure false) (fun stream _ => printBytes p stream value)
      (fun stream _ _ => printBytes p stream suffix) io () none).run [] =
      .ok () [lit "DomainError with ", value, suffix]) ∧
  (∀ (name : String) (prior : List Bytes), keep name.utf8ByteSize →
    (showUndefVarError (Mod := Unit) p (fun _ => throwShow .typeError) (fun _ _ => pure ())
      io ⟨name, some .staticParameter, JInt.wrap .u64 0⟩).run prior =
      .ok () ((prior ++ [lit "UndefVarError: `" ++ lit name ++ lit "` not defined"]) ++
        [lit " in static parameter matching"])) ∧
  (∀ (fn shown : Bytes), keep fn.length →
    (showInexactError p (fun (_ : Bool) => pure fn)
      (fun _ _ => throwShow .typeError) (fun stream x => if x then printBytes p stream shown else throwShow .typeError)
      (fun _ _ => pure ()) io ⟨fn, [false, true]⟩).run [] =
      .ok () [lit "InexactError: ", fn, lit "(", shown, lit ")"])

def DiagnosticBranches : Prop := diagnosticBranches (fun _ => True) (fun _ => True)
def DiagnosticBranchesReasonable : Prop := diagnosticBranches small ReasonableInt

private theorem diagnosticBranches_proven (keep : Nat → Prop) (keepInt : Int → Prop) :
    diagnosticBranches keep keepInt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro label message errno _ _
    simp [showSystemError, printAll, lockIO, unlockIO, printBytes, write, p, io, EStateM.run,
      bind, pure, EStateM.bind, EStateM.pure] <;> rfl
  · intro value suffix _
    rfl
  · intro name prior _
    rfl
  · intro fn shown _
    simp [showInexactError, printAll, lockIO, unlockIO, printBytes, printStr, write, p, io, EStateM.run,
      bind, pure, EStateM.bind, EStateM.pure] <;> rfl

theorem diagnostic_proven : DiagnosticBranches := diagnosticBranches_proven _ _
theorem diagnostic_reasonable : DiagnosticBranchesReasonable := diagnosticBranches_proven _ _

theorem diagnostic_weaken (h : DiagnosticBranches) : DiagnosticBranchesReasonable := by
  exact ⟨fun a b c _ _ => h.1 a b c trivial trivial, fun a b _ => h.2.1 a b trivial,
    fun a b _ => h.2.2.1 a b trivial, fun a b _ => h.2.2.2 a b trivial⟩

private def stackRender (keep : Nat → Prop) : Prop :=
  ∀ (value : Bytes) (prior : List Bytes) (encodeCount : Clong → Bytes), keep value.length →
    (showExceptionStackDefault (showExceptionStackPlain p styled
      (fun stream n => printBytes p stream (encodeCount n))
      (fun stream stack => stack.forM (printBytes p stream))) io [value]).run prior =
      .ok () (prior ++ [encodeCount (i64 1), lit "-element ExceptionStack", lit ":\n", value])

def StackRender : Prop := stackRender (fun _ => True)
def StackRenderReasonable : Prop := stackRender small

private theorem stackRender_proven (keep : Nat → Prop) : stackRender keep := by
  intro value prior encodeCount _
  change EStateM.Result.ok ()
    ((((prior ++ [encodeCount (i64 1)]) ++ [lit "-element ExceptionStack"]) ++
      [lit (if (i64 1).val = 0 then "" else ":\n")]) ++ [value]) = _
  have hn : (i64 1).val ≠ 0 := by decide
  simp only [ite_eq_right hn, List.append_assoc, List.cons_append, List.nil_append]

theorem stack_proven : StackRender := stackRender_proven _
theorem stack_reasonable : StackRenderReasonable := stackRender_proven _
theorem stack_weaken (h : StackRender) : StackRenderReasonable := fun s p f _ => h s p f trivial

def entries : List JuliaLean.Registry.Entry := [
  { id := "errorshow-extended-diagnostic-branches", juliaFile := "base/errorshow.jl",
    juliaFns := ["showerror(::IO, ::SystemError)", "showerror(::IO, ::DomainError)",
      "showerror(::IO, ::UndefVarError)", "showerror(::IO, ::InexactError)"]
    statement := "The plain system error, scalar domain error, static-parameter lookup error and same-name conversion error preserve the selected payloads and omit their inapplicable branches."
    source := "base/errorshow.jl:129-158,177-205", status := .proven, prop := ``DiagnosticBranches
    thm := some ``diagnostic_proven, rprop := some ``DiagnosticBranchesReasonable
    rweaken := some ``diagnostic_weaken, rstatus := .proven, rthm := some ``diagnostic_reasonable },
  { id := "errorshow-extended-stack-display", juliaFile := "base/errorshow.jl",
    juliaFns := ["show(::IO, ::MIME\"text/plain\", ::ExceptionStack)", "show(::IO, ::ExceptionStack)"]
    statement := "An ordinary single-entry ExceptionStack display prints the count, header and nested diagnostic in order."
    source := "base/errorshow.jl:1704-1709", status := .proven, prop := ``StackRender
    thm := some ``stack_proven, rprop := some ``StackRenderReasonable
    rweaken := some ``stack_weaken, rstatus := .proven, rthm := some ``stack_reasonable }
]

end JuliaLean.ErrorShow.RenderingContracts
