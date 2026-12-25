import JuliaLean.Proofs.RemainingGaps.Arithmetic.Rat

namespace JuliaLean.Proofs.RemainingGaps.Binary64Rounding

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov
open FloatPacking RationalScale RationalRounding

theorem ofF64_ofBits (n : Nat) :
    Fl.ofF64 (Float.F64.ofBits n) = (Fl.ofBits n : FV .f64) := by
  simp [Fl.ofF64, Float.F64.ofBits, Float.F64.toBits, Fl.ofBits,
    FTy.fmt, double, Fmt.width]

theorem ofF64_isnan (x : Float.F64) :
    (Fl.ofF64 x).isnan = Float.F64.isnan x := by
  simp [Fl.ofF64, Fl.isnan, Fl.expField, Fl.frac, Fl.ofBits, Fl.toBits,
    Float.F64.isnan, Float.F64.exponentField, Float.F64.fraction, Float.F64.toBits,
    double, Fmt.width, Fmt.emax, Nat.mod_eq_of_lt x.isLt]

theorem ofF64_signbit (x : Float.F64) :
    (Fl.ofF64 x).signbit = Float.F64.signbit x := by
  simp [Fl.ofF64, Fl.signbit, Fl.ofBits, Fl.toBits, Float.F64.signbit,
    Float.F64.toBits, double, Fmt.width, Nat.mod_eq_of_lt x.isLt]

theorem ofF64_isfinite (x : Float.F64) :
    (Fl.ofF64 x).isfinite = Float.F64.isfinite x := by
  simp [Fl.ofF64, Fl.isfinite, Fl.expField, Fl.ofBits, Fl.toBits,
    Float.F64.isfinite, Float.F64.exponentField, Float.F64.toBits,
    double, Fmt.width, Fmt.emax, Nat.mod_eq_of_lt x.isLt]

theorem ofF64_toF64 (x : FV .f64) : Fl.ofF64 (Fl.toF64 x) = x := by
  change Fl.ofF64 (Float.F64.ofBits x.toBits) = x
  exact (ofF64_ofBits x.toBits).trans (NaNEncoding.ofBits_toBits x)

theorem toF64_isnan (x : FV .f64) : Float.F64.isnan (Fl.toF64 x) = x.isnan := by
  rw [← ofF64_isnan, ofF64_toF64]
  rfl

theorem toF64_signbit (x : FV .f64) : Float.F64.signbit (Fl.toF64 x) = x.signbit := by
  rw [← ofF64_signbit, ofF64_toF64]
  rfl

theorem toF64_isfinite (x : FV .f64) : Float.F64.isfinite (Fl.toF64 x) = x.isfinite := by
  rw [← ofF64_isfinite, ofF64_toF64]
  rfl

theorem ofF64_zero (s : Bool) :
    Fl.ofF64 (Float.F64.zero s) = (Fl.zero s : FV .f64) := by
  cases s <;> rfl

theorem ofF64_inf (s : Bool) :
    Fl.ofF64 (Float.F64.inf s) = (Fl.inf s : FV .f64) := by
  cases s <;> rfl

/-- Both representations pack the same rounded binary64 significand. -/
theorem ofF64_packRounded (s : Bool) (q : Nat) (k : Int) :
    Fl.ofF64 (Float.F64.packRounded s q k) = (Fl.packRounded s q k : FV .f64) := by
  by_cases hz : q = 0
  · simp [Float.F64.packRounded, Fl.packRounded, hz, ofF64_zero]
    rfl
  · by_cases hc : q ≥ 2 ^ 53
    · by_cases he : k + 1076 ≥ 2047
      · simp [Float.F64.packRounded, Fl.packRounded, hz, hc, he, ofF64_inf,
          FTy.fmt, double, Fmt.bias, Fmt.emax, Int.add_assoc]
      · simp [Float.F64.packRounded, Fl.packRounded, hz, hc, he,
          FTy.fmt, double, Fmt.bias, Fmt.emax, Int.add_assoc]
        split <;> exact ofF64_ofBits _
    · by_cases he : k + 1075 ≥ 2047
      · simp [Float.F64.packRounded, Fl.packRounded, hz, hc, he, ofF64_inf,
          FTy.fmt, double, Fmt.bias, Fmt.emax, Int.add_assoc]
      · simp [Float.F64.packRounded, Fl.packRounded, hz, hc, he,
          FTy.fmt, double, Fmt.bias, Fmt.emax, Int.add_assoc]
        split <;> exact ofF64_ofBits _

theorem zero_class (s : Bool) :
    Float.F64.isnan (Float.F64.zero s) = false ∧
      Float.F64.signbit (Float.F64.zero s) = s := by
  rw [← ofF64_isnan, ← ofF64_signbit, ofF64_zero]
  exact FloatPacking.zero_class .f64 s

theorem inf_class (s : Bool) :
    Float.F64.isnan (Float.F64.inf s) = false ∧
      Float.F64.signbit (Float.F64.inf s) = s := by
  rw [← ofF64_isnan, ← ofF64_signbit, ofF64_inf]
  exact FloatPacking.inf_class .f64 s

theorem packRounded_class (s : Bool) (q : Nat) (k : Int)
    (hq : q ≤ 2 ^ 53) (hk : -1074 ≤ k) :
    Float.F64.isnan (Float.F64.packRounded s q k) = false ∧
      Float.F64.signbit (Float.F64.packRounded s q k) = s := by
  rw [← ofF64_isnan, ← ofF64_signbit, ofF64_packRounded]
  exact FloatPacking.packRounded_class .f64 s q k hq hk

/-- The raw binary64 arithmetic backend preserves rational sign and never
creates a NaN when the exact denominator is positive. -/
theorem roundRat_class (n : Int) (d : Nat) (zeroSign : Bool) (hd : 0 < d) :
    Float.F64.isnan (Float.F64.roundRat n d zeroSign) = false ∧
      Float.F64.signbit (Float.F64.roundRat n d zeroSign) =
        (if n = 0 then zeroSign else decide (n < 0)) := by
  have hd0 : d ≠ 0 := by omega
  simp only [Float.F64.roundRat, beq_iff_eq, hd0, ite_false]
  by_cases hn : n = 0
  · subst n
    exact zero_class zeroSign
  · simp only [hn, ite_false]
    split
    · exact inf_class _
    · split
      · exact zero_class _
      · apply packRounded_class
        · apply scaled_roundQuotient_bound
          · exact hd
          · have hk := Int.le_max_left (Float.F64.floorLog2Rat n.natAbs d - 52) (-1074)
            exact by change Float.F64.floorLog2Rat n.natAbs d ≤ _; omega
        · exact Int.le_max_right _ _

theorem zero_finite (s : Bool) : Float.F64.isfinite (Float.F64.zero s) = true := by
  rw [← ofF64_isfinite, ofF64_zero]
  exact RationalRounding.zero_finite .f64 s

theorem packRounded_finite (s : Bool) (q : Nat) (k : Int)
    (hq : q ≤ 2 ^ 53) (hk : -1074 ≤ k) (hi : k + 1076 < 2047) :
    Float.F64.isfinite (Float.F64.packRounded s q k) = true := by
  rw [← ofF64_isfinite, ofF64_packRounded]
  apply FloatPacking.packRounded_finite .f64 s q k hq hk
  change k + 1 + 1023 + 52 < 2047
  omega

theorem roundRat_finite_of_exponent (n : Int) (d : Nat) (zeroSign : Bool)
    (hd : 0 < d) (he : Float.F64.floorLog2Rat n.natAbs d + 1 < 1024) :
    Float.F64.isfinite (Float.F64.roundRat n d zeroSign) = true := by
  have hd0 : d ≠ 0 := by omega
  simp only [Float.F64.roundRat, beq_iff_eq, hd0, ite_false]
  by_cases hn : n = 0
  · subst n
    exact zero_finite zeroSign
  · simp only [hn, ite_false]
    have hover : ¬ Float.F64.floorLog2Rat n.natAbs d ≥ 1024 := by omega
    simp only [hover, ite_false]
    split
    · exact zero_finite _
    · apply packRounded_finite
      · apply scaled_roundQuotient_bound
        · exact hd
        · have hk := Int.le_max_left (Float.F64.floorLog2Rat n.natAbs d - 52) (-1074)
          change Float.F64.floorLog2Rat n.natAbs d ≤ _
          omega
      · exact Int.le_max_right _ _
      · omega

theorem ofInt_finite_of_abs_lt_pow (n : Int) (b : Nat)
    (hn : n.natAbs < 2 ^ b) (hb : (b : Int) < 1024) :
    Float.F64.isfinite (Float.F64.ofInt n) = true := by
  by_cases hz : n = 0
  · subst n
    exact zero_finite false
  · apply roundRat_finite_of_exponent
    · decide
    · have ha : n.natAbs ≠ 0 := by omega
      have hl : n.natAbs.log2 < b := (Nat.log2_lt ha).mpr hn
      have he := floorLog2Rat_le n.natAbs 1
      simp only [show Nat.log2 1 = 0 by decide, Int.natCast_zero, Int.sub_zero] at he
      change Fl.floorLog2Rat n.natAbs 1 + 1 < 1024
      omega

theorem ofInt64_finite (n : Int) (hn : n.natAbs < 2 ^ 64) :
    Float.F64.isfinite (Float.F64.ofInt n) = true :=
  ofInt_finite_of_abs_lt_pow n 64 hn (by decide)

/-- The arithmetic backend's widening conversion preserves non-NaN class and sign. -/
theorem toD_class (T : FTy) (x : FV T) (h : x.isnan = false) :
    Float.F64.isnan (FP.toD x) = false ∧ Float.F64.signbit (FP.toD x) = x.signbit := by
  have hc := convert_class T .f64 x h
  exact ⟨(toF64_isnan (Fl.convert x)).trans hc.1,
    (toF64_signbit (Fl.convert x)).trans hc.2⟩

/-- Narrowing the backend result may underflow or overflow but cannot turn a
non-NaN into a NaN or change its sign. -/
theorem ofD_class (T : FTy) (x : Float.F64) (h : Float.F64.isnan x = false) :
    (FP.ofD x : FV T).isnan = false ∧
      (FP.ofD x : FV T).signbit = Float.F64.signbit x := by
  have hn : (Fl.ofF64 x).isnan = false := by rw [ofF64_isnan]; exact h
  have hc := convert_class .f64 T (Fl.ofF64 x) hn
  exact ⟨hc.1, hc.2.trans (ofF64_signbit x)⟩

end JuliaLean.Proofs.RemainingGaps.Binary64Rounding
