import JuliaLean.Proofs.RemainingGaps.Division.SignedValue
import JuliaLean.Proofs.RemainingGaps.Division.Bounds
import JuliaLean.Proofs.RemainingGaps.Arithmetic.RatFinite

namespace JuliaLean.Proofs.RemainingGaps

open JuliaLean JuliaLean.base.float
open JuliaLean.Promotion (Fl)

namespace RemainderLoop

/-- Exact largest finite magnitude in minimum-subnormal units. -/
theorem finite_units_maximum (T : FTy) (x : FV T) (hf : x.isfinite = true) :
    dyadicUnits x ≤ (2 ^ (T.fmt.sb + 1) - 1) * 2 ^ (T.fmt.emax - 2) := by
  have hraw : x.expField < 2 ^ T.fmt.eb := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hne : x.expField ≠ T.fmt.emax := by simpa only [Fl.isfinite, bne_iff_ne] using hf
  have hfinite : x.expField < T.fmt.emax := by
    have hp := Nat.two_pow_pos T.fmt.eb
    unfold JuliaLean.Promotion.Fmt.emax at hne ⊢
    omega
  have hfrac : x.frac < 2 ^ T.fmt.sb := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hmaxsig : 2 ^ T.fmt.sb ≤ 2 ^ (T.fmt.sb + 1) - 1 := by
    have hp := Nat.two_pow_pos T.fmt.sb
    rw [Nat.pow_succ]
    omega
  unfold dyadicUnits
  by_cases he : x.expField = 0
  · simp only [he, ite_true, Nat.add_zero, Nat.zero_sub, Nat.pow_zero, Nat.mul_one]
    exact Nat.le_trans (by omega)
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  · rw [ite_eq_right he]
    apply Nat.mul_le_mul
    · rw [Nat.pow_succ]
      omega
    · exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The exact rational numerator of a finite float is bounded by the format's
largest finite value times its denominator, including the top finite binade. -/
theorem finite_numerator_maximum (T : FTy) (x : FV T) (hf : x.isfinite = true) :
    x.toRat.1.natAbs ≤ x.toRat.2 *
      ((2 ^ (T.fmt.sb + 1) - 1) * 2 ^ ((T.fmt.emax : Int) - T.fmt.bias - T.fmt.sb - 1).toNat) := by
  have hm := Nat.mul_le_mul_right x.toRat.2 (finite_units_maximum T x hf)
  rw [← dyadicUnits_abs_value T x hf] at hm
  have he : ((T.fmt.emax : Int) - T.fmt.bias - T.fmt.sb - 1).toNat +
      (T.fmt.bias + T.fmt.sb - 1) = T.fmt.emax - 2 := by cases T <;> decide
  rw [← he] at hm
  have hh : x.toRat.1.natAbs * 2 ^ (T.fmt.bias + T.fmt.sb - 1) ≤
      (x.toRat.2 * ((2 ^ (T.fmt.sb + 1) - 1) *
        2 ^ ((T.fmt.emax : Int) - T.fmt.bias - T.fmt.sb - 1).toNat)) *
      2 ^ (T.fmt.bias + T.fmt.sb - 1) := by
    simpa only [Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hm
  exact Nat.le_of_mul_le_mul_right hh (Nat.two_pow_pos _)

/-- Unit order is exact rational magnitude order after clearing the two
positive denominators. -/
theorem units_strict_cross (T : FTy) (x y : FV T)
    (hxf : x.isfinite = true) (hyf : y.isfinite = true) (hu : dyadicUnits x < dyadicUnits y) :
    x.toRat.1.natAbs * y.toRat.2 < y.toRat.1.natAbs * x.toRat.2 := by
  have hd := Nat.mul_pos (finite_denominator_positive x hxf) (finite_denominator_positive y hyf)
  have hh := Nat.mul_lt_mul_of_pos_right hu hd
  have hx := dyadicUnits_abs_value T x hxf
  have hy := dyadicUnits_abs_value T y hyf
  have heqx : (x.toRat.1.natAbs * y.toRat.2) * 2 ^ (T.fmt.bias + T.fmt.sb - 1) =
      dyadicUnits x * (x.toRat.2 * y.toRat.2) := by
    calc
      _ = (x.toRat.1.natAbs * 2 ^ (T.fmt.bias + T.fmt.sb - 1)) * y.toRat.2 := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = _ := by rw [hx, Nat.mul_assoc]
  have heqy : (y.toRat.1.natAbs * x.toRat.2) * 2 ^ (T.fmt.bias + T.fmt.sb - 1) =
      dyadicUnits y * (x.toRat.2 * y.toRat.2) := by
    calc
      _ = (y.toRat.1.natAbs * 2 ^ (T.fmt.bias + T.fmt.sb - 1)) * x.toRat.2 := by
        simp only [Nat.mul_assoc, Nat.mul_comm]
      _ = _ := by rw [hy]; simp only [Nat.mul_assoc, Nat.mul_comm]
  rw [← heqx, ← heqy] at hh
  exact Nat.lt_of_mul_lt_mul_right hh

end RemainderLoop
end JuliaLean.Proofs.RemainingGaps
