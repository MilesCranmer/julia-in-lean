import JuliaLean.Proofs.base.special.exp.Expm1Range

namespace JuliaLean.Proofs.base.special.exp.Expm1Scale64

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov JuliaLean.base.special.exp
open JuliaLean.Proofs.RemainingGaps Binary64Rounding
open Expm1Intervals Expm1Range Expm1Arithmetic
open scoped Rat

set_option maxRecDepth 4096
set_option maxHeartbeats 100000
set_option exponentiation.threshold 4096

def scale (k : Int) : F64 :=
  Fl.ofBits (JInt.wrap .u64 ((1023+k)*2^52)).val.toNat

private theorem scale_bits (k : Int) (hl : -1022 ≤ k) (hu : k ≤ 1023) :
    (scale k).toBits = ((1023+k)*4503599627370496).toNat := by
  let b := (1023+k)*4503599627370496
  have hw : (JInt.wrap .u64 b).val = b := wrapInt_of_inRange .u64 _ (by
    change 0 ≤ b ∧ b ≤ 18446744073709551615
    dsimp only [b]
    omega)
  change ((JInt.wrap .u64 b).val.toNat % 18446744073709551616) = b.toNat
  rw [hw, Nat.mod_eq_of_lt (by dsimp only [b]; omega)]

theorem scale_finite (k : Int) (hl : -1022 ≤ k) (hu : k ≤ 1023) :
    (scale k).isfinite = true ∧ 0 < value (scale k) := by
  let t := scale k
  have hb := scale_bits k hl hu
  have hw : 0 < t.toBits ∧ t.toBits < 9218868437227405312 := by
    change 0 < (scale k).toBits ∧ (scale k).toBits < 9218868437227405312
    rw [hb]
    omega
  have hf : t.isfinite = true := by
    change (t.toBits / 4503599627370496 % 2048 != 2047) = true
    simp [show t.toBits / 4503599627370496 % 2048 ≠ 2047 by omega]
  have hs : t.signbit = false := decide_eq_false (by
    change ¬ 9223372036854775808 ≤ t.toBits
    omega)
  have hz : t.iszero = false := by
    rw [FloatOrdering.nonnegative_zero t hs]
    exact beq_eq_false_iff_ne.mpr (by omega)
  have hn := finite_nonzero_numerator t hf hz
  have hnn := (finite_numerator_sign t hf).1 hs
  have hd := Int.natCast_pos.mpr (finite_denominator_positive t hf)
  refine ⟨hf, ?_⟩
  apply (Rat.not_le).mp
  intro h
  change value t ≤ (0 : Int) /. 1 at h
  have h' := (div_le hd (show (0 : Int) < 1 by decide)).mp h
  omega

theorem scale_le (k j : Int) (hl : -1022 ≤ k) (hkj : k ≤ j) (hu : j ≤ 1023) :
    value (scale k) ≤ value (scale j) := by
  have hk := scale_finite k hl (by omega)
  have hj := scale_finite j (by omega) hu
  have hbits (a : Int) (ha : -1022 ≤ a) (hb : a ≤ 1023) :
      (scale a).magnitude = ((1023+a)*4503599627370496).toNat := by
    change (scale a).toBits % 9223372036854775808 = _
    rw [scale_bits a ha hb, Nat.mod_eq_of_lt (by omega)]
  have hmag : (scale k).magnitude ≤ (scale j).magnitude := by
    rw [hbits k hl (by omega), hbits j (by omega) hu]
    omega
  have h := magnitude_value_le _ _ hk.1 hj.1
    (RoundBound.magnitude_rat_le .f64 _ _ hk.1 hj.1 hmag)
  simpa only [Rat.abs_of_nonneg (Rat.le_of_lt hk.2), Rat.abs_of_nonneg (Rat.le_of_lt hj.2)] using h

private theorem num_nonnegative (x : F64) (hf : x.isfinite = true) (h : 0 ≤ value x) :
    0 ≤ x.toRat.1 := by
  change (0 : Int) /. 1 ≤ value x at h
  have hh := (div_le (show (0 : Int) < 1 by decide)
    (Int.natCast_pos.mpr (finite_denominator_positive x hf))).mp h
  omega

theorem mul_class (x y : F64) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hxv : 0 < value x) (hyv : 0 < value y) :
    (FP.mul x y).isnan = false ∧ (FP.mul x y).signbit = false := by
  have pos (z : F64) (hf : z.isfinite = true) (hv : 0 < value z) : 0 < z.toRat.1 := by
    have hd := Int.natCast_pos.mpr (finite_denominator_positive z hf)
    have hn := num_nonnegative z hf (Rat.le_of_lt hv)
    by_cases hz : z.toRat.1 = 0
    · have h := (div_le hd (show (0 : Int) < 1 by decide)).mpr
        (show z.toRat.1*1 ≤ 0*(z.toRat.2 : Int) by omega)
      exact absurd h (Rat.not_le.mpr hv)
    · omega
  rw [mul64_eq_roundRat x y hx hy]
  exact RationalRounding.roundRat_positive_sign .f64 _ _ _ (Int.mul_pos (pos x hx hxv) (pos y hy hyv))
    (Nat.mul_pos (finite_denominator_positive x hx) (finite_denominator_positive y hy))

theorem double_class (x : F64) (hn : x.isnan = false) (hs : x.signbit = false) :
    let r := FP.mul x (FP.ofInt .f64 2)
    r.isnan = false ∧ r.signbit = false := by
  let y := FP.ofInt .f64 2
  have hy : y.isfinite = true ∧ y.signbit = false := by decide
  change (FP.mul x y).isnan = false ∧ (FP.mul x y).signbit = false
  cases hi : x.isinf
  · have hf := RationalRounding.finite_of_not_nan_not_inf x hn hi
    rw [mul64_eq_roundRat x y hf hy.1, hs, hy.2]
    have h := RationalRounding.roundRat_class .f64 (x.toRat.1*y.toRat.1) (x.toRat.2*y.toRat.2) false
      (Nat.mul_pos (finite_denominator_positive x hf) (finite_denominator_positive y hy.1))
    have hp := Int.mul_nonneg ((finite_numerator_sign x hf).1 hs) ((finite_numerator_sign y hy.1).1 hy.2)
    exact ⟨h.1, h.2.trans (by simp [show ¬ x.toRat.1*y.toRat.1 < 0 by omega])⟩
  · have ht : FP.toD x = Fl.toF64 x := by
      change Fl.toF64 (Fl.ofBits x.toBits : F64) = _
      rw [NaNEncoding.ofBits_toBits]
    have hi' : (Fl.toF64 x).isinf = true :=
      (UnitValue.ofF64_isinf _).symm.trans ((congrArg Fl.isinf (ofF64_toF64 x)).trans hi)
    have hn' : (Fl.toF64 x).isnan = false := (toF64_isnan x).trans hn
    have hs' : (Fl.toF64 x).signbit = false := (toF64_signbit x).trans hs
    have he : Float.F64.mul (FP.toD x) (FP.toD y) = Float.F64.inf false := by
      rw [ht]
      simp only [Float.F64.mul, hn', hi', hs', show (FP.toD y).isnan = false by decide,
        show (FP.toD y).iszero = false by decide, show (FP.toD y).isinf = false by decide,
        show (FP.toD y).signbit = false by decide, Bool.false_eq_true, Bool.and_false,
        Bool.false_or, Bool.true_or, bne_self_eq_false, ite_true, ite_false]
    let r : F64 := FP.ofD (Float.F64.mul (FP.toD x) (FP.toD y))
    change r.isnan = false ∧ r.signbit = false
    dsimp only [r]
    rw [he]
    decide

private theorem round_value_range (n : Int) (d : Nat) (s : Bool) (hd : 0 < d)
    (h : (-1 : Rat) ≤ n /. (d : Int)) :
    (Fl.roundRat n d s : F64).isnan = false ∧ FP.le (FP.ofInt .f64 (-1)) (Fl.roundRat n d s) = true := by
  have he : ((-1 : Int) /. 1) = (-1 : Rat) := by decide
  rw [← he] at h
  have h' := (div_le (show (0 : Int) < 1 by decide) (Int.natCast_pos.mpr hd)).mp h
  exact round_range .f64 n d s hd (by omega)

theorem mul_range (x y : F64) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (h : (-1 : Rat) ≤ value x*value y) :
    (FP.mul x y).isnan = false ∧ FP.le (FP.ofInt .f64 (-1)) (FP.mul x y) = true := by
  rw [mul_ideal] at h
  rw [mul64_eq_roundRat x y hx hy]
  exact round_value_range _ _ _ (Nat.mul_pos (finite_denominator_positive x hx)
    (finite_denominator_positive y hy)) h

theorem sub_one_range (x : F64) (hf : x.isfinite = true) (h : 0 ≤ value x) :
    let r := FP.sub x (FP.ofInt .f64 1)
    r.isnan = false ∧ FP.le (FP.ofInt .f64 (-1)) r = true := by
  let y := FP.ofInt .f64 1
  have hy : y.isfinite = true := by decide
  have hn : (FP.neg y).isfinite = true := (neg_value .f64 y hy).1
  have hh : (-1 : Rat) ≤ value x + value (FP.neg y) := by
    rw [show value (FP.neg y) = -1 by decide]
    interval
  rw [add_ideal x (FP.neg y) hf hn] at hh
  change (FP.sub x y).isnan = false ∧ FP.le (FP.ofInt .f64 (-1)) (FP.sub x y) = true
  rw [sub64_eq_add_neg x y hf hy, add64_eq_roundRat x (FP.neg y) hf hn]
  exact round_value_range _ _ _ (Nat.mul_pos (finite_denominator_positive x hf)
    (finite_denominator_positive (FP.neg y) hn)) hh

end JuliaLean.Proofs.base.special.exp.Expm1Scale64
