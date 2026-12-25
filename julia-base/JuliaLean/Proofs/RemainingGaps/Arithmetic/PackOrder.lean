import JuliaLean.Proofs.RemainingGaps.Arithmetic.Ordering

namespace JuliaLean.Proofs.RemainingGaps.FloatOrdering

open JuliaLean JuliaLean.Promotion
open FloatPacking

theorem normal_magnitude_ge_one (T : FTy) (m : Nat) (e : Int)
    (hm : 2 ^ T.fmt.sb ≤ m) (he : T.fmt.bias ≤ e) :
    T.fmt.bias * 2 ^ T.fmt.sb ≤
      (if m < 2 ^ T.fmt.sb then m
        else e.toNat * 2 ^ T.fmt.sb + (m - 2 ^ T.fmt.sb)) := by
  rw [ite_eq_right (show ¬ m < 2 ^ T.fmt.sb by omega)]
  cases T <;> simp [FTy.fmt, Fmt.bias, half, single, double] at * <;> omega

theorem lower_exponent_magnitude_le_one (T : FTy) (m : Nat) (e : Int)
    (hm : m < 2 ^ (T.fmt.sb + 1)) (he0 : 0 ≤ e) (he : e < T.fmt.bias) :
    (if m < 2 ^ T.fmt.sb then m
      else e.toNat * 2 ^ T.fmt.sb + (m - 2 ^ T.fmt.sb)) ≤ T.fmt.bias * 2 ^ T.fmt.sb := by
  by_cases hs : m < 2 ^ T.fmt.sb
  · rw [ite_eq_left hs]
    cases T <;> simp [FTy.fmt, Fmt.bias, half, single, double] at * <;> omega
  · rw [ite_eq_right hs]
    cases T <;> simp [FTy.fmt, Fmt.bias, half, single, double] at * <;> omega

theorem carry_magnitude_le_one (T : FTy) (e : Int) (he0 : 0 ≤ e)
    (he : e ≤ T.fmt.bias) :
    (if 2 ^ T.fmt.sb < 2 ^ T.fmt.sb then 2 ^ T.fmt.sb
      else e.toNat * 2 ^ T.fmt.sb + (2 ^ T.fmt.sb - 2 ^ T.fmt.sb)) ≤
        T.fmt.bias * 2 ^ T.fmt.sb := by
  simp only [Nat.lt_irrefl, ite_false, Nat.sub_self, Nat.add_zero]
  cases T <;> simp [FTy.fmt, Fmt.bias, half, single, double] at * <;> omega

theorem zero_le_one (T : FTy) : Fl.le (Fl.zero false) (Promotion.one T) = true := by
  cases T <;> decide

theorem one_le_inf (T : FTy) : Fl.le (Promotion.one T) (Fl.inf false) = true := by
  cases T <;> decide

/-- A normalized significand at a nonnegative binary exponent cannot round
below one, including when packing overflows to infinity. -/
theorem packRounded_at_least_one (T : FTy) (q : Nat) (k : Int)
    (hqlo : 2 ^ T.fmt.sb ≤ q) (hq : q ≤ 2 ^ (T.fmt.sb + 1))
    (hk : -(T.fmt.sb : Int) ≤ k) :
    Fl.le (Promotion.one T) (Fl.packRounded false q k) = true := by
  have hz : q ≠ 0 := by have := Nat.pow_pos (n := T.fmt.sb) (by decide : 0 < (2 : Nat)); omega
  have hbias : (0 : Int) ≤ T.fmt.bias := Int.natCast_nonneg _
  by_cases hc : q ≥ 2 ^ (T.fmt.sb + 1)
  · have hqeq : q = 2 ^ (T.fmt.sb + 1) := by omega
    have hm : q / 2 = 2 ^ T.fmt.sb := by
      rw [hqeq, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
    have hmhi : q / 2 < 2 ^ (T.fmt.sb + 1) := by
      cases T <;> simp [FTy.fmt, half, single, double] at * <;> omega
    by_cases he : k + 1 + T.fmt.bias + T.fmt.sb ≥ T.fmt.emax
    · simpa only [Fl.packRounded, beq_iff_eq, hz, ite_false, hc, ite_true, he]
        using one_le_inf T
    · simp only [Fl.packRounded, beq_iff_eq, hz, ite_false, hc, ite_true, he,
        Bool.false_eq_true, Nat.zero_add]
      apply (magnitude_at_least_one T _
        (finite_magnitude_bound T _ _ hmhi (by omega) (by omega))).mpr
      exact normal_magnitude_ge_one T (q / 2) _ (by omega) (by omega)
  · have hmhi : q < 2 ^ (T.fmt.sb + 1) := by omega
    by_cases he : k + T.fmt.bias + T.fmt.sb ≥ T.fmt.emax
    · simpa only [Fl.packRounded, beq_iff_eq, hz, ite_false, hc, he, ite_true]
        using one_le_inf T
    · simp only [Fl.packRounded, beq_iff_eq, hz, ite_false, hc, he,
        Bool.false_eq_true, Nat.zero_add]
      apply (magnitude_at_least_one T _
        (finite_magnitude_bound T _ _ hmhi (by omega) (by omega))).mpr
      exact normal_magnitude_ge_one T q _ hqlo (by omega)

/-- At a negative binary exponent, even a carry from significand rounding
cannot take a nonnegative result above one. -/
theorem packRounded_at_most_one (T : FTy) (q : Nat) (k : Int)
    (hq : q ≤ 2 ^ (T.fmt.sb + 1))
    (hklo : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ k)
    (hkhi : k ≤ -(T.fmt.sb : Int) - 1) :
    Fl.le (Fl.packRounded false q k) (Promotion.one T) = true := by
  have hbias : T.fmt.bias < T.fmt.emax := by cases T <;> decide
  by_cases hz : q = 0
  · subst q
    exact zero_le_one T
  · by_cases hc : q ≥ 2 ^ (T.fmt.sb + 1)
    · have hqeq : q = 2 ^ (T.fmt.sb + 1) := by omega
      have hm : q / 2 = 2 ^ T.fmt.sb := by
        rw [hqeq, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
      have hmhi : q / 2 < 2 ^ (T.fmt.sb + 1) := by
        cases T <;> simp [FTy.fmt, half, single, double] at * <;> omega
      have he : ¬ k + 1 + T.fmt.bias + T.fmt.sb ≥ T.fmt.emax := by omega
      simp only [Fl.packRounded, beq_iff_eq, hz, ite_false, hc, ite_true, he,
        Bool.false_eq_true, Nat.zero_add]
      apply (magnitude_at_most_one T _
        (finite_magnitude_bound T _ _ hmhi (by omega) (by omega))).mpr
      rw [hm]
      exact carry_magnitude_le_one T _ (by omega) (by omega)
    · have hmhi : q < 2 ^ (T.fmt.sb + 1) := by omega
      have he : ¬ k + T.fmt.bias + T.fmt.sb ≥ T.fmt.emax := by omega
      simp only [Fl.packRounded, beq_iff_eq, hz, ite_false, hc, he,
        Bool.false_eq_true, Nat.zero_add]
      apply (magnitude_at_most_one T _
        (finite_magnitude_bound T _ _ hmhi (by omega) (by omega))).mpr
      exact lower_exponent_magnitude_le_one T q _ hmhi (by omega) (by omega)

end JuliaLean.Proofs.RemainingGaps.FloatOrdering
