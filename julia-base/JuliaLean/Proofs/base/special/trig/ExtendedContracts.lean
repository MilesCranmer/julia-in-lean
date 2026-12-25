import JuliaLean.base.special.trig
import JuliaLean.Registry.Types
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.special.trig.ExtendedContracts

open JuliaLean JuliaLean.base.special.trig JuliaLean.Registry
open JuliaLean.Promotion (FV)
open JuliaLean.MathCov.FP (conv)
open JuliaLean.Reasonable (ReasonableFl)

private def FirstErrorAt {A B C : Type} (f : A → Jl B) (g : B → Jl C) (x : A) : Prop :=
  (∀ e, f x = .error e →
    recipOf f g x = .error e ∧ invArgOf g f x = .error e ∧
    viaDeg2rad g f x = .error e ∧ viaRad2deg f g x = .error e) ∧
  (∀ y e, f x = .ok y → g y = .error e →
    recipOf f g x = .error e ∧ invArgOf g f x = .error e ∧
    viaDeg2rad g f x = .error e ∧ viaRad2deg f g x = .error e)

def TrigCompositionErrors : Prop := ∀ {A B C : Type} (f : A → Jl B) (g : B → Jl C) x,
  FirstErrorAt f g x

def TrigCompositionErrorsReasonable : Prop := ∀ {F : Promotion.Fmt} {B C : Type}
    (f : Promotion.Fl F → Jl B) (g : B → Jl C) x,
  ReasonableFl x → FirstErrorAt f g x

theorem trigCompositionErrors_proven : TrigCompositionErrors := by
  intro A B C f g x
  constructor
  · intro e h; simp [recipOf, invArgOf, viaDeg2rad, viaRad2deg, bind, Except.bind, h]
  · intro y e h k; simp [recipOf, invArgOf, viaDeg2rad, viaRad2deg, bind, Except.bind, h, k]

theorem trigCompositionErrors_weaken : TrigCompositionErrors → TrigCompositionErrorsReasonable := by
  intro h F B C f g x _
  exact h f g x

theorem trigCompositionErrors_reasonable : TrigCompositionErrorsReasonable :=
  trigCompositionErrors_weaken trigCompositionErrors_proven

private def HalfAt (f : FV .f32 → Jl (FV .f32)) (name : String) (x : FV .f16) : Prop :=
  (x.isinf = true → degF16 f name x = finiteDomainError name) ∧
  (∀ e, f (conv x) = .error e →
    invDegF16 f x = .error e ∧ (x.isinf = false → degF16 f name x = .error e)) ∧
  (∀ y, f (conv x) = .ok y → x.isinf = false → degF16 f name x = invDegF16 f x)

def HalfDegreeDispatch : Prop := ∀ f name x, HalfAt f name x
def HalfDegreeDispatchReasonable : Prop := ∀ f name (x : FV .f16), ReasonableFl x → HalfAt f name x

theorem halfDegreeDispatch_proven : HalfDegreeDispatch := by
  intro f name x
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [degF16, h]
  · intro e he
    refine ⟨?_, ?_⟩
    · simp [invDegF16, he, bind, Except.bind]
    · intro hf; simp [degF16, hf, he, bind, Except.bind]
  · intro y he hf; simp [degF16, invDegF16, hf]

theorem halfDegreeDispatch_weaken : HalfDegreeDispatch → HalfDegreeDispatchReasonable :=
  fun h f name x _ => h f name x

theorem halfDegreeDispatch_reasonable : HalfDegreeDispatchReasonable :=
  halfDegreeDispatch_weaken halfDegreeDispatch_proven

def entries : List Entry := [
  { id := "trig-generated-composition-error-order", juliaFile := "base/special/trig.jl",
    juliaFns := ["sec", "csc", "cot", "sech", "csch", "coth", "secd", "cscd", "cotd",
      "asec", "acsc", "acot", "asech", "acsch", "acoth", "sind", "cosd", "tand", "asind", "acosd"],
    source := "base/special/trig.jl:1417,1424,1431,1445,1450,1563,1582",
    statement := "Generated reciprocal and degree compositions preserve the first failing operation, including failure in conversion before the outer operation.",
    status := .proven, prop := ``TrigCompositionErrors, thm := some ``trigCompositionErrors_proven,
    rprop := some ``TrigCompositionErrorsReasonable, rstatus := .proven,
    rweaken := some ``trigCompositionErrors_weaken, rthm := some ``trigCompositionErrors_reasonable },
  { id := "trig-float16-degree-infinity-and-errors", juliaFile := "base/special/trig.jl",
    juliaFns := ["sind(::Float16)", "cosd(::Float16)", "tand(::Float16)", "asind(::Float16)",
      "acosd(::Float16)", "asecd(::Float16)", "acscd(::Float16)", "acotd(::Float16)", "atand(::Float16)"],
    source := "base/special/trig.jl:1604-1609",
    statement := "Forward half-precision degree methods reject infinity before widening. Both forward and inverse methods preserve Float32 computation errors and narrow successful finite-input results.",
    status := .proven, prop := ``HalfDegreeDispatch, thm := some ``halfDegreeDispatch_proven,
    rprop := some ``HalfDegreeDispatchReasonable, rstatus := .proven,
    rweaken := some ``halfDegreeDispatch_weaken, rthm := some ``halfDegreeDispatch_reasonable }
]

end JuliaLean.Proofs.base.special.trig.ExtendedContracts
