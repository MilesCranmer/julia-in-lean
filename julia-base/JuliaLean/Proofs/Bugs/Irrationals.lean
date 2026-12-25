import JuliaLean.Core
import JuliaLean.Reasonable

/-!
# Refuted contracts: Regex, I/O, show, Unicode, GMP, and Rational APIs

The current model captures the cross-type `cmp` paths for an irrational constant and `NaN`
in Julia commit `f755f49a9e41380d7da126b3c1db9fe7f83dd027`.
-/

namespace JuliaLean.Proofs.Bugs.Irrationals

open JuliaLean JuliaLean.Reasonable

namespace IrrationalCmpNanAsymmetry

/-- Inputs in the source fragment: one irrational constant and one floating-point NaN. -/
inductive Input where
  | irrational
  | nan
  deriving DecidableEq

/-- Julia source: base/irrationals.jl @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
cmp(x::AbstractIrrational, y::Real) = x < y ? -1 : 1
cmp(x::Real, y::AbstractIrrational) = x < y ? -1 : 1
```
For `π` and `NaN`, IEEE `<` is false in both directions. -/
def sourceLess (_x _y : Input) : Bool := false

def sourceCmp (x y : Input) : Int :=
  if x == y then 0 else if sourceLess x y then -1 else 1

/-- The documented total-order comparison must reverse sign for distinct inputs. -/
def CmpAntisymmetric : Prop :=
  ∀ x y : Input, x ≠ y → sourceCmp x y = -(sourceCmp y x)

def CmpAntisymmetricReasonable : Prop :=
  ∀ x y : Input, ReasonableInt (if x == Input.irrational then 0 else 1) →
    ReasonableInt (if y == Input.irrational then 0 else 1) →
    x ≠ y → sourceCmp x y = -(sourceCmp y x)

theorem witness_values :
    sourceCmp Input.irrational Input.nan = 1 ∧
    sourceCmp Input.nan Input.irrational = 1 := by
  decide +kernel

theorem CmpAntisymmetric_refuted : ¬ CmpAntisymmetric := by
  intro h
  have hcmp := h Input.irrational Input.nan (by decide)
  have hvalues := witness_values
  omega

theorem CmpAntisymmetricReasonable_refuted : ¬ CmpAntisymmetricReasonable := by
  intro h
  have hcmp := h Input.irrational Input.nan (by decide) (by decide) (by decide)
  have hvalues := witness_values
  omega

end IrrationalCmpNanAsymmetry

end JuliaLean.Proofs.Bugs.Irrationals
