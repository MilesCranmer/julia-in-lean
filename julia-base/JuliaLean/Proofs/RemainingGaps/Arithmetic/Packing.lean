import JuliaLean.Proofs.RemainingGaps.NaN.Encoding
import JuliaLean.Proofs.RemainingGaps.Arithmetic.Rounding

namespace JuliaLean.Proofs.RemainingGaps.FloatPacking

open JuliaLean JuliaLean.Promotion

set_option maxRecDepth 4096

/-- A valid unsigned magnitude, including infinity, has the requested sign and
is never a NaN in any supported format. -/
theorem magnitude_class (T : FTy) (negative : Bool) (m : Nat)
    (hm : m ≤ T.fmt.emax * 2 ^ T.fmt.sb) :
    (Fl.ofBits ((if negative then 2 ^ (T.fmt.eb + T.fmt.sb) else 0) + m) : FV T).isnan = false ∧
      (Fl.ofBits ((if negative then 2 ^ (T.fmt.eb + T.fmt.sb) else 0) + m) : FV T).signbit = negative := by
  cases T <;> cases negative <;>
    simp [Fl.isnan, Fl.signbit, Fl.expField, Fl.frac, Fl.ofBits, Fl.toBits,
      FTy.fmt, Fmt.width, Fmt.emax, half, single, double] at * <;> omega

theorem finite_magnitude_bound (T : FTy) (m : Nat) (e : Int)
    (hm : m < 2 ^ (T.fmt.sb + 1)) (he0 : 0 ≤ e) (he : e < T.fmt.emax) :
    (if m < 2 ^ T.fmt.sb then m
      else e.toNat * 2 ^ T.fmt.sb + (m - 2 ^ T.fmt.sb)) ≤ T.fmt.emax * 2 ^ T.fmt.sb := by
  by_cases hs : m < 2 ^ T.fmt.sb
  · rw [ite_eq_left hs]
    cases T <;> simp_all [FTy.fmt, Fmt.emax, half, single, double] <;> omega
  · rw [ite_eq_right hs]
    cases T <;> simp_all [FTy.fmt, Fmt.emax, half, single, double] <;> omega

theorem zero_class (T : FTy) (s : Bool) :
    (Fl.zero s : FV T).isnan = false ∧ (Fl.zero s : FV T).signbit = s := by
  exact magnitude_class T s 0 (Nat.zero_le _)

theorem inf_class (T : FTy) (s : Bool) :
    (Fl.inf s : FV T).isnan = false ∧ (Fl.inf s : FV T).signbit = s := by
  exact magnitude_class T s _ (Nat.le_refl _)

/-- Packing a rounded significand of the expected size cannot create a NaN or
change its requested sign. This includes subnormal values, zero and overflow. -/
theorem packRounded_class (T : FTy) (negative : Bool) (q : Nat) (k : Int)
    (hq : q ≤ 2 ^ (T.fmt.sb + 1))
    (hk : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ k) :
    (Fl.packRounded negative q k : FV T).isnan = false ∧
      (Fl.packRounded negative q k : FV T).signbit = negative := by
  by_cases hz : q = 0
  · subst q
    exact zero_class T negative
  · by_cases hc : q ≥ 2 ^ (T.fmt.sb + 1)
    · have hqeq : q = 2 ^ (T.fmt.sb + 1) := by omega
      have hm : q / 2 < 2 ^ (T.fmt.sb + 1) := by
        cases T <;> simp [FTy.fmt, half, single, double] at * <;> omega
      by_cases he : k + 1 + T.fmt.bias + T.fmt.sb ≥ T.fmt.emax
      · simpa only [Fl.packRounded, beq_iff_eq, hz, ite_false, hc, ite_true, he]
          using inf_class T negative
      · simp only [Fl.packRounded, beq_iff_eq, hz, ite_false, hc, ite_true, he]
        exact magnitude_class T negative _
          (finite_magnitude_bound T (q / 2) (k + 1 + T.fmt.bias + T.fmt.sb) hm (by omega) (by omega))
    · have hm : q < 2 ^ (T.fmt.sb + 1) := by omega
      by_cases he : k + T.fmt.bias + T.fmt.sb ≥ T.fmt.emax
      · simpa only [Fl.packRounded, beq_iff_eq, hz, ite_false, hc, he, ite_true]
          using inf_class T negative
      · simp only [Fl.packRounded, beq_iff_eq, hz, ite_false, hc, he]
        exact magnitude_class T negative _
          (finite_magnitude_bound T q (k + T.fmt.bias + T.fmt.sb) hm (by omega) (by omega))

/-- Magnitudes below the infinity encoding are finite. -/
theorem magnitude_finite (T : FTy) (negative : Bool) (m : Nat)
    (hm : m < T.fmt.emax * 2 ^ T.fmt.sb) :
    (Fl.ofBits ((if negative then 2 ^ (T.fmt.eb + T.fmt.sb) else 0) + m) : FV T).isfinite = true := by
  cases T <;> cases negative <;>
    simp [Fl.isfinite, Fl.expField, Fl.ofBits, Fl.toBits,
      FTy.fmt, Fmt.width, Fmt.emax, half, single, double] at * <;> omega

theorem finite_magnitude_strict (T : FTy) (m : Nat) (e : Int)
    (hm : m < 2 ^ (T.fmt.sb + 1)) (he0 : 0 ≤ e) (he : e < T.fmt.emax) :
    (if m < 2 ^ T.fmt.sb then m
      else e.toNat * 2 ^ T.fmt.sb + (m - 2 ^ T.fmt.sb)) < T.fmt.emax * 2 ^ T.fmt.sb := by
  by_cases hs : m < 2 ^ T.fmt.sb
  · rw [ite_eq_left hs]
    cases T <;> simp_all [FTy.fmt, Fmt.emax, half, single, double] <;> omega
  · rw [ite_eq_right hs]
    cases T <;> simp_all [FTy.fmt, Fmt.emax, half, single, double] <;> omega

/-- A packed result is finite when even its possible carry exponent remains
below the infinity exponent. -/
theorem packRounded_finite (T : FTy) (negative : Bool) (q : Nat) (k : Int)
    (hq : q ≤ 2 ^ (T.fmt.sb + 1))
    (hk : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ k)
    (hi : k + 1 + T.fmt.bias + T.fmt.sb < T.fmt.emax) :
    (Fl.packRounded negative q k : FV T).isfinite = true := by
  by_cases hz : q = 0
  · subst q
    change (Fl.zero negative : FV T).isfinite = true
    exact magnitude_finite T negative 0 (by cases T <;> decide)
  · by_cases hc : q ≥ 2 ^ (T.fmt.sb + 1)
    · have hqeq : q = 2 ^ (T.fmt.sb + 1) := by omega
      have hm : q / 2 < 2 ^ (T.fmt.sb + 1) := by
        cases T <;> simp [FTy.fmt, half, single, double] at * <;> omega
      have he : ¬ k + 1 + T.fmt.bias + T.fmt.sb ≥ T.fmt.emax := by omega
      simp only [Fl.packRounded, beq_iff_eq, hz, ite_false, hc, ite_true, he]
      exact magnitude_finite T negative _
        (finite_magnitude_strict T (q / 2) (k + 1 + T.fmt.bias + T.fmt.sb) hm (by omega) hi)
    · have hm : q < 2 ^ (T.fmt.sb + 1) := by omega
      have he : ¬ k + T.fmt.bias + T.fmt.sb ≥ T.fmt.emax := by omega
      simp only [Fl.packRounded, beq_iff_eq, hz, ite_false, hc, he]
      exact magnitude_finite T negative _
        (finite_magnitude_strict T q (k + T.fmt.bias + T.fmt.sb) hm (by omega) (by omega))

end JuliaLean.Proofs.RemainingGaps.FloatPacking
