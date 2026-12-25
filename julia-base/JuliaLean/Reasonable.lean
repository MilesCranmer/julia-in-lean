import JuliaLean.Runtime.Float

/-!
Input restrictions for the reasonable-input tier of registry properties.

A tier statement is its entry's `prop` with these hypotheses added on the inputs
and nothing else changed, so `prop` implies it. Outputs are unrestricted: the
statement still describes whatever Julia returns, including `NaN` and `Inf`.

* Integers have absolute value at most `2^31`, so a sum or product of two of them
  fits in `Int64`.
* Floats are `NaN`, `±Inf`, `±0`, or normal with unbiased exponent `e` satisfying
  `2 * |e| + 2 ≤ bias`: `|e| ≤ 510` for `Float64`, `62` for `Float32`, `6` for
  `Float16`. A product of two finite nonzero such values is normal, and no sum of
  two overflows.
-/

namespace JuliaLean.Reasonable

open JuliaLean.Float JuliaLean.Promotion

/-- An integer value of absolute value at most `2^31`. -/
def ReasonableInt (x : Int) : Prop := x.natAbs ≤ 2 ^ 31

instance (x : Int) : Decidable (ReasonableInt x) := inferInstanceAs (Decidable (_ ≤ _))

/-- A `BitInteger` value of absolute value at most `2^31`. -/
abbrev ReasonableJInt {t : IntTy} (x : JInt t) : Prop := ReasonableInt x.val

/-- Unbiased exponent bound for a raw exponent field and bias. -/
def ReasonableExp (field bias : Nat) : Prop := 2 * ((field : Int) - bias).natAbs + 2 ≤ bias

instance (field bias : Nat) : Decidable (ReasonableExp field bias) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- A `Float16`, `Float32` or `Float64` value of the generic format model. -/
def ReasonableFl {f : Fmt} (x : Fl f) : Prop :=
  x.isfinite = false ∨ x.iszero = true ∨ ReasonableExp x.expField f.bias

instance {f : Fmt} (x : Fl f) : Decidable (ReasonableFl x) :=
  inferInstanceAs (Decidable (x.isfinite = false ∨ x.iszero = true ∨
    ReasonableExp x.expField f.bias))

/-- A value of the shared binary64 model `JuliaLean.Float.F64`. -/
def ReasonableF64 (x : F64) : Prop :=
  F64.isfinite x = false ∨ F64.iszero x = true ∨ ReasonableExp (F64.exponentField x) 1023

instance (x : F64) : Decidable (ReasonableF64 x) :=
  inferInstanceAs (Decidable (F64.isfinite x = false ∨ F64.iszero x = true ∨
    ReasonableExp (F64.exponentField x) 1023))

end JuliaLean.Reasonable
