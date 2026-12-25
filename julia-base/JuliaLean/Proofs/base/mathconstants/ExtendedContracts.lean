import JuliaLean.base.mathconstants
import JuliaLean.base.special.exp
import JuliaLean.Registry.Types
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.mathconstants.ExtendedContracts

open JuliaLean JuliaLean.Registry
open JuliaLean.Reasonable (ReasonableFl)
open JuliaLean.base.mathconstants (powE ℯ)
open JuliaLean.Promotion (FV)

private def Exp64 (x : FV .f64) : Jl (FV .f64) := .ok (JuliaLean.base.special.exp.exp x)

private def EPowerAt (x : FV .f64) : Prop :=
  (∀ sign : Bool, powE Exp64 ℯ (Promotion.Fl.zero sign) = .ok (Promotion.Fl.roundRat 1 1 false)) ∧
  (∀ e : JlError, powE (fun _ : FV .f64 => (Except.error e : Jl Unit)) ℯ x = .error e)

def EulerPower : Prop := ∀ x, EPowerAt x
def EulerPowerReasonable : Prop := ∀ (x : FV .f64), ReasonableFl x → EPowerAt x

theorem eulerPower_proven : EulerPower := by
  intro x
  constructor
  · intro sign
    cases sign <;> decide +kernel
  · intro e; rfl

theorem eulerPower_weaken : EulerPower → EulerPowerReasonable := fun h x _ => h x

theorem eulerPower_reasonable : EulerPowerReasonable := eulerPower_weaken eulerPower_proven

def entries : List Entry := [
  { id := "mathconstants-euler-power-zero-and-errors", juliaFile := "base/mathconstants.jl",
    juliaFns := ["Base.:^(::Irrational{:ℯ}, x::T)"], source := "base/mathconstants.jl:138-140",
    statement := "Either binary64 zero sign gives one; a dispatch error from the selected exponential is preserved.",
    status := .proven, prop := ``EulerPower, thm := some ``eulerPower_proven,
    rprop := some ``EulerPowerReasonable, rstatus := .proven,
    rweaken := some ``eulerPower_weaken, rthm := some ``eulerPower_reasonable }
]

end JuliaLean.Proofs.base.mathconstants.ExtendedContracts
