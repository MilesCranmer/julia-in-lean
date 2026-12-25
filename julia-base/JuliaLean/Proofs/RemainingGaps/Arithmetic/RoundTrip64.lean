import JuliaLean.Proofs.RemainingGaps.Arithmetic.RoundTrip
import JuliaLean.Proofs.RemainingGaps.Arithmetic.Operations

namespace JuliaLean.Proofs.RemainingGaps.RoundTrip64

open JuliaLean JuliaLean.Float JuliaLean.Promotion
open Binary64Rounding FloatOperations

theorem ofF64_injective {x y : F64} (h : Fl.ofF64 x = Fl.ofF64 y) : x = y := by
  apply BitVec.eq_of_toNat_eq
  have hb := congrArg Fl.toBits h
  simpa only [UnitValue.ofF64_bits, F64.toBits] using hb

/-- The raw backend preserves every finite bit pattern when rounding its
exact rational decoding, with any positive common factor. -/
theorem roundRat_toRat_common_factor (x : F64) (c : Nat)
    (hf : F64.isfinite x = true) (hc : 0 < c) :
    F64.roundRat ((F64.toRat x).1 * (c : Int)) ((F64.toRat x).2 * c)
      (F64.signbit x) = x := by
  have hfx : (Fl.ofF64 x).isfinite = true := (ofF64_isfinite x).trans hf
  have hd : 0 < (F64.toRat x).2 := by
    have h := finite_denominator_positive (Fl.ofF64 x) hfx
    simpa only [UnitValue.ofF64_toRat] using h
  have hdc : 0 < (F64.toRat x).2 * c := Nat.mul_pos hd hc
  have hdc0 : (F64.toRat x).2 * c ≠ 0 := by omega
  have hgeneric := RoundTrip.roundRat_toRat_common_factor .f64 (Fl.ofF64 x) c hfx hc
  simp only [FTy.fmt] at hgeneric
  rw [UnitValue.ofF64_toRat, ofF64_signbit] at hgeneric
  apply ofF64_injective
  by_cases hn : (F64.toRat x).1 = 0
  · simp only [hn, Int.zero_mul, Fl.roundRat, beq_iff_eq, hdc0, ite_false, ite_true] at hgeneric
    simpa only [F64.roundRat, hn, Int.zero_mul, beq_iff_eq, hdc0, ite_false, ite_true,
      ofF64_zero, FTy.fmt] using hgeneric
  · have hnx : (Fl.ofF64 x).toRat.1 ≠ 0 := by simpa only [UnitValue.ofF64_toRat] using hn
    have he := RoundTrip.finite_nonzero_exponent_lower .f64 (Fl.ofF64 x) hfx hnx
    simp only [FTy.fmt] at he
    rw [UnitValue.ofF64_toRat] at he
    have hnc : (F64.toRat x).1 * (c : Int) ≠ 0 := Int.mul_ne_zero hn (by omega)
    have hlog := RoundTrip.floorLog2Rat_common_factor (F64.toRat x).1.natAbs
      (F64.toRat x).2 c (by omega) hd hc
    have habs : ((F64.toRat x).1 * (c : Int)).natAbs = (F64.toRat x).1.natAbs * c := by
      simp only [Int.natAbs_mul, Int.natAbs_natCast]
    have helow : -1075 ≤ F64.floorLog2Rat
        ((F64.toRat x).1 * (c : Int)).natAbs ((F64.toRat x).2 * c) := by
      change -1075 ≤ Fl.floorLog2Rat
        ((F64.toRat x).1 * (c : Int)).natAbs ((F64.toRat x).2 * c)
      rw [habs, hlog]
      change -1074 ≤ Fl.floorLog2Rat (F64.toRat x).1.natAbs (F64.toRat x).2 at he
      omega
    rw [ofF64_roundRat_above_underflow _ _ _ hdc hnc helow]
    exact hgeneric

theorem roundRat_toRat (x : F64) (hf : F64.isfinite x = true) :
    F64.roundRat (F64.toRat x).1 (F64.toRat x).2 (F64.signbit x) = x := by
  simpa only [Int.natCast_one, Int.mul_one, Nat.mul_one] using
    roundRat_toRat_common_factor x 1 hf (by decide)

/-- Multiplication by one preserves every finite binary64 bit pattern. -/
theorem mul_one (x : F64) (hf : F64.isfinite x = true) : F64.mul x F64.one = x := by
  simp only [F64.mul, Binary64Zeros.finite_not_nan x hf, raw_one_nan,
    Binary64Zeros.finite_not_inf x hf, raw_one_inf, raw_one_zero, raw_one_sign,
    Bool.false_eq_true, ite_false, Bool.and_false, Bool.false_or,
    Bool.bne_false, raw_one_rat]
  exact roundRat_toRat_common_factor x (2 ^ 52) hf (Nat.pow_pos (by decide))

theorem one_mul (x : F64) (hf : F64.isfinite x = true) : F64.mul F64.one x = x := by
  simp only [F64.mul, Binary64Zeros.finite_not_nan x hf, raw_one_nan,
    Binary64Zeros.finite_not_inf x hf, raw_one_inf, raw_one_zero, raw_one_sign,
    Bool.false_eq_true, ite_false, Bool.false_and, Bool.and_false, Bool.false_or,
    Bool.false_bne, raw_one_rat]
  have h := roundRat_toRat_common_factor x 4503599627370496 hf (by decide)
  rw [Int.mul_comm, Nat.mul_comm] at h
  exact h

theorem div_one (x : F64) (hf : F64.isfinite x = true) : F64.div x F64.one = x := by
  simp only [F64.div, Binary64Zeros.finite_not_nan x hf, raw_one_nan,
    Binary64Zeros.finite_not_inf x hf, raw_one_inf, raw_one_zero, raw_one_sign,
    Bool.false_eq_true, ite_false, Bool.and_false, Bool.false_or,
    Bool.bne_false, raw_one_rat]
  change F64.roundRat ((F64.toRat x).1 * (4503599627370496 : Int))
    ((F64.toRat x).2 * 4503599627370496) (F64.signbit x) = x
  exact roundRat_toRat_common_factor x (2 ^ 52) hf (Nat.pow_pos (by decide))

end JuliaLean.Proofs.RemainingGaps.RoundTrip64
