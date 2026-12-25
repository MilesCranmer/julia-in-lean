import JuliaLean.Proofs.RemainingGaps.Arithmetic.Packing
import JuliaLean.Proofs.RemainingGaps.Arithmetic.Scale

namespace JuliaLean.Proofs.RemainingGaps.RationalRounding

open JuliaLean JuliaLean.Promotion
open FloatPacking RationalScale

/-- Rounding a rational with a positive denominator cannot create a NaN and
preserves the exact numerator's sign, including underflow and overflow.
An exact zero uses precisely the caller's requested zero sign. -/
theorem roundRat_class (T : FTy) (n : Int) (d : Nat) (zeroSign : Bool)
    (hd : 0 < d) :
    (Fl.roundRat n d zeroSign : FV T).isnan = false ∧
      (Fl.roundRat n d zeroSign : FV T).signbit =
        (if n = 0 then zeroSign else decide (n < 0)) := by
  have hd0 : d ≠ 0 := by omega
  simp only [Fl.roundRat, beq_iff_eq, hd0, ite_false]
  by_cases hn : n = 0
  · subst n
    exact zero_class T zeroSign
  · simp only [hn, ite_false]
    split
    · exact inf_class T _
    · split
      · exact zero_class T _
      · apply packRounded_class
        · apply scaled_roundQuotient_bound
          · exact hd
          · have hk := Int.le_max_left (Fl.floorLog2Rat n.natAbs d - T.fmt.sb)
              (1 - (T.fmt.bias : Int) - T.fmt.sb)
            omega
        · exact Int.le_max_right _ _

theorem roundRat_not_nan (T : FTy) (n : Int) (d : Nat) (zeroSign : Bool)
    (hd : 0 < d) : (Fl.roundRat n d zeroSign : FV T).isnan = false :=
  (roundRat_class T n d zeroSign hd).1

theorem roundRat_sign (T : FTy) (n : Int) (d : Nat) (zeroSign : Bool)
    (hd : 0 < d) :
    (Fl.roundRat n d zeroSign : FV T).signbit =
      (if n = 0 then zeroSign else decide (n < 0)) :=
  (roundRat_class T n d zeroSign hd).2

theorem roundRat_positive_sign (T : FTy) (n : Int) (d : Nat) (zeroSign : Bool)
    (hn : 0 < n) (hd : 0 < d) :
    (Fl.roundRat n d zeroSign : FV T).isnan = false ∧
      (Fl.roundRat n d zeroSign : FV T).signbit = false := by
  simpa [show n ≠ 0 by omega, show ¬ n < 0 by omega] using roundRat_class T n d zeroSign hd

theorem roundRat_negative_sign (T : FTy) (n : Int) (d : Nat) (zeroSign : Bool)
    (hn : n < 0) (hd : 0 < d) :
    (Fl.roundRat n d zeroSign : FV T).isnan = false ∧
      (Fl.roundRat n d zeroSign : FV T).signbit = true := by
  simpa [show n ≠ 0 by omega, hn] using roundRat_class T n d zeroSign hd

theorem finite_of_not_nan_not_inf {f : Fmt} (x : Fl f)
    (hn : x.isnan = false) (hi : x.isinf = false) : x.isfinite = true := by
  by_cases he : x.expField = f.emax
  · simp [Fl.isnan, Fl.isinf, he] at hn hi
    exact False.elim (hi hn)
  · simp [Fl.isfinite, he]

/-- Every conversion of a non-NaN input remains non-NaN and keeps its sign.
The result may underflow to a signed zero or overflow to a signed infinity. -/
theorem convert_class (S T : FTy) (x : FV S) (h : x.isnan = false) :
    (Fl.convert x : FV T).isnan = false ∧
      (Fl.convert x : FV T).signbit = x.signbit := by
  by_cases heq : T = S
  · subst T
    simpa only [Fl.convert, BEq.rfl, ite_true, NaNEncoding.ofBits_toBits] using
      (show x.isnan = false ∧ x.signbit = x.signbit from ⟨h, rfl⟩)
  · have hfmt : T.fmt ≠ S.fmt := by
      cases S <;> cases T <;> simp_all [FTy.fmt, half, single, double]
    simp only [Fl.convert, beq_iff_eq, hfmt, ite_false, h, Bool.false_eq_true]
    cases hi : x.isinf with
    | true =>
      simp only [ite_true]
      exact inf_class T x.signbit
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hf := finite_of_not_nan_not_inf x h hi
      have hc := roundRat_class T x.toRat.1 x.toRat.2 x.signbit
        (finite_denominator_positive x hf)
      have hs : (if x.toRat.1 = 0 then x.signbit else decide (x.toRat.1 < 0)) =
          x.signbit := by
        by_cases hz : x.toRat.1 = 0
        · simp [hz]
        · obtain ⟨hp, hn⟩ := finite_numerator_sign x hf
          cases hsign : x.signbit with
          | false =>
            have hb := hp hsign
            simp [hz, show ¬ x.toRat.1 < 0 by omega]
          | true =>
            have hb := hn hsign
            simp [hz, show x.toRat.1 < 0 by omega]
      exact ⟨hc.1, hc.2.trans hs⟩

theorem convert_not_nan (S T : FTy) (x : FV S) (h : x.isnan = false) :
    (Fl.convert x : FV T).isnan = false := (convert_class S T x h).1

theorem convert_sign (S T : FTy) (x : FV S) (h : x.isnan = false) :
    (Fl.convert x : FV T).signbit = x.signbit := (convert_class S T x h).2

theorem zero_finite (T : FTy) (s : Bool) : (Fl.zero s : FV T).isfinite = true :=
  magnitude_finite T s 0 (by cases T <;> decide)

/-- A margin of one binade below overflow suffices for finite rounding,
including every possible significand carry. -/
theorem roundRat_finite_of_exponent (T : FTy) (n : Int) (d : Nat) (zeroSign : Bool)
    (hd : 0 < d)
    (he : Fl.floorLog2Rat n.natAbs d + 1 < (T.fmt.emax : Int) - T.fmt.bias) :
    (Fl.roundRat n d zeroSign : FV T).isfinite = true := by
  have hd0 : d ≠ 0 := by omega
  simp only [Fl.roundRat, beq_iff_eq, hd0, ite_false]
  by_cases hn : n = 0
  · subst n
    exact zero_finite T zeroSign
  · simp only [hn, ite_false]
    have hover : ¬ Fl.floorLog2Rat n.natAbs d ≥ (T.fmt.emax : Int) - T.fmt.bias := by omega
    simp only [hover, ite_false]
    split
    · exact zero_finite T _
    · apply packRounded_finite
      · apply scaled_roundQuotient_bound
        · exact hd
        · have hk := Int.le_max_left (Fl.floorLog2Rat n.natAbs d - T.fmt.sb)
            (1 - (T.fmt.bias : Int) - T.fmt.sb)
          omega
      · exact Int.le_max_right _ _
      · have hformat : (2 : Int) < T.fmt.emax := by cases T <;> decide
        omega

/-- Every integer below a binary magnitude bound safely below the overflow
exponent has a finite floating representation. -/
theorem ofInt_finite_of_abs_lt_pow (T : FTy) (n : Int) (b : Nat)
    (hn : n.natAbs < 2 ^ b) (hb : (b : Int) < (T.fmt.emax : Int) - T.fmt.bias) :
    (Fl.ofInt n : FV T).isfinite = true := by
  by_cases hz : n = 0
  · subst n
    exact zero_finite T false
  · apply roundRat_finite_of_exponent
    · decide
    · have ha : n.natAbs ≠ 0 := by omega
      have hl : n.natAbs.log2 < b := (Nat.log2_lt ha).mpr hn
      have he := floorLog2Rat_le n.natAbs 1
      simp only [show Nat.log2 1 = 0 by decide, Int.natCast_zero, Int.sub_zero] at he
      omega

theorem ofInt64_finite (n : Int) (hn : n.natAbs < 2 ^ 64) :
    (Fl.ofInt n : FV .f64).isfinite = true :=
  ofInt_finite_of_abs_lt_pow .f64 n 64 hn (by decide)

end JuliaLean.Proofs.RemainingGaps.RationalRounding
