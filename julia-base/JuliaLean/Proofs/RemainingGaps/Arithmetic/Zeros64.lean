import JuliaLean.Proofs.RemainingGaps.Arithmetic.Binary64
import JuliaLean.base.floatfuncs

namespace JuliaLean.Proofs.RemainingGaps.Binary64Zeros

open JuliaLean JuliaLean.Float

set_option maxRecDepth 4096
set_option exponentiation.threshold 2048

theorem finite_not_nan (x : F64) (h : F64.isfinite x = true) :
    F64.isnan x = false := by
  have he : F64.exponentField x ≠ 2047 := by simpa [F64.isfinite] using h
  simp [F64.isnan, he]

theorem finite_not_inf (x : F64) (h : F64.isfinite x = true) :
    F64.isinf x = false := by
  have hb := x.isLt
  simp [F64.isfinite, F64.exponentField, F64.isinf, F64.abs, F64.ofBits,
    F64.toBits] at *
  omega

theorem finite_denominator (x : F64) (h : F64.isfinite x = true) :
    0 < (F64.toRat x).2 := by
  simp only [F64.toRat, h, Bool.not_true, Bool.false_eq_true, ite_false]
  split <;> split <;> dsimp
  all_goals first | exact Nat.zero_lt_succ _ | exact Nat.pow_pos (by decide)

theorem zero_toRat (s : Bool) : F64.toRat (F64.zero s) = (0, 2 ^ 1074) := by
  cases s <;> decide

theorem zero_sign (s : Bool) : F64.signbit (F64.zero s) = s := by
  cases s <;> decide

theorem zero_nan (s : Bool) : F64.isnan (F64.zero s) = false := by
  cases s <;> decide

theorem zero_inf (s : Bool) : F64.isinf (F64.zero s) = false := by
  cases s <;> decide

theorem round_zero (d : Nat) (s : Bool) (hd : 0 < d) :
    F64.roundRat 0 d s = F64.zero s := by
  simp only [F64.roundRat, beq_iff_eq, show d ≠ 0 by omega, ite_false, ite_true]

/-- Multiplying any signed zero by a finite value follows the IEEE sign rule. -/
theorem zero_mul (s : Bool) (y : F64) (hy : F64.isfinite y = true) :
    F64.mul (F64.zero s) y = F64.zero (s != F64.signbit y) := by
  have hd : 0 < 2 ^ 1074 * (F64.toRat y).2 :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (finite_denominator y hy)
  simp only [F64.mul, zero_nan, finite_not_nan y hy, zero_inf, finite_not_inf y hy,
    Bool.false_eq_true, ite_false, Bool.false_and, Bool.and_false, Bool.false_or,
    zero_toRat, Int.zero_mul, zero_sign]
  exact round_zero _ _ hd

/-- The exact sum of a zero product and a signed zero is again a signed zero. -/
theorem fma_zero_zero (s t : Bool) (y : F64) (hy : F64.isfinite y = true) :
    F64.fma (F64.zero s) y (F64.zero t) =
      F64.zero ((s != F64.signbit y) && t) := by
  have hd : 0 < 2 ^ 1074 * (F64.toRat y).2 * 2 ^ 1074 :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (finite_denominator y hy))
      (Nat.pow_pos (by decide))
  simp only [F64.fma, zero_nan, finite_not_nan y hy, zero_inf, finite_not_inf y hy,
    Bool.false_eq_true, ite_false, Bool.false_and, Bool.and_false, Bool.false_or,
    zero_toRat, Int.zero_mul, Int.add_zero, zero_sign]
  exact round_zero _ _ hd

theorem neg_zero (s : Bool) : F64.neg (F64.zero s) = F64.zero (!s) := by
  cases s <;> decide

theorem add_zero_zero (s t : Bool) :
    F64.add (F64.zero s) (F64.zero t) = F64.zero (s && t) := by
  cases s <;> cases t <;> decide

theorem sub_zero_zero (s t : Bool) :
    F64.sub (F64.zero s) (F64.zero t) = F64.zero (s && !t) := by
  cases s <;> cases t <;> decide

/-- Compensated multiplication of a zero by a finite value has an exact
zero residual, independently of either operand's sign. -/
theorem twoMul_zero (s : Bool) (y : F64) (hy : F64.isfinite y = true) :
    MathFuncs.twoMul (F64.zero s) y =
      (F64.zero (s != F64.signbit y), F64.zero false) := by
  simp only [MathFuncs.twoMul, zero_mul s y hy, neg_zero,
    fma_zero_zero s _ y hy, Bool.and_not_self]

end JuliaLean.Proofs.RemainingGaps.Binary64Zeros
