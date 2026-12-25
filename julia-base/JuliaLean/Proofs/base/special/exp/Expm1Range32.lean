import JuliaLean.Proofs.base.special.exp.Expm1Range

namespace JuliaLean.Proofs.base.special.exp.Expm1Range32

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov JuliaLean.base.special.exp
open JuliaLean.Proofs.RemainingGaps DecodedPacking RationalError
open Expm1Intervals Expm1Range Float64Reduction
open scoped Rat

set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option exponentiation.threshold 4096

private theorem integer_round (x : F64) (hx : x.isfinite = true)
    (hb : x.toRat.1.natAbs ≤ x.toRat.2*132) :
    let n := FP.roundI x
    ∃ j : Int, n.isfinite = true ∧ (FP.unsafeTrunc .i64 n).val = j ∧
      value n = j /. 1 ∧ -(1 /. 2) ≤ value n-value x ∧ value n-value x ≤ 1 /. 2 := by
  let a := Fl.toF64 x
  let u := x.toRat.1
  let d := x.toRat.2
  let q := Fl.roundQuotient u.natAbs d
  let j := signedMantissa x.signbit q
  have hd := finite_denominator_positive x hx
  have ha := (Binary64Rounding.toF64_isfinite x).trans hx
  have hrat : a.toRat = x.toRat :=
    (UnitValue.ofF64_toRat a).symm.trans (congrArg Fl.toRat (Binary64Rounding.ofF64_toF64 x))
  have hs : a.signbit = x.signbit := Binary64Rounding.toF64_signbit x
  have hq : q ≤ 132 := RationalFinite.roundQuotient_le_of_le _ _ _ hd hb
  have hjq : j.natAbs = q := by
    change (signedMantissa x.signbit q).natAbs = q
    cases x.signbit <;> simp [signedMantissa]
  have hsign : signedMantissa x.signbit u.natAbs = u := by
    have h := finite_numerator_sign x hx
    cases hsx : x.signbit
    · simpa only [signedMantissa, Bool.false_eq_true, ite_false] using
        Int.ofNat_natAbs_of_nonneg (h.1 hsx)
    · have h' : (u.natAbs : Int) = -u := Int.ofNat_natAbs_of_nonpos (h.2 hsx)
      simp only [signedMantissa, ite_true, h', Int.neg_neg]
  have hhalf := signed_half_error x.signbit u.natAbs d q
    (RationalRounding.roundQuotient_half_error u.natAbs d hd)
  rw [hsign] at hhalf
  change 2*(j*(d : Int)-u) ≤ d ∧ 2*(u-j*(d : Int)) ≤ d at hhalf
  have hr : Float.F64.round a .RoundNearest = Float.F64.roundRat j 1 x.signbit := by
    change (if a.isnan then _ else if a.isinf then a else _) = _
    simp only [Binary64Zeros.finite_not_nan a ha, Binary64Zeros.finite_not_inf a ha,
      Bool.false_eq_true, ite_false, hrat, hs]
    have hq' : (u.natAbs / d + if (2*(u.natAbs%d) > d ||
        (2*(u.natAbs%d) == d && u.natAbs/d%2 == 1)) then 1 else 0) = q := by
      by_cases hh : (2*(u.natAbs%d) > d || (2*(u.natAbs%d) == d && u.natAbs/d%2 == 1)) = true <;>
        simp only [q, Fl.roundQuotient, hh, Bool.false_eq_true, ite_true, ite_false, Nat.add_zero]
    let m := u.natAbs / d + if (2*(u.natAbs%d) > d ||
      (2*(u.natAbs%d) == d && u.natAbs/d%2 == 1)) then 1 else 0
    change (if m == 0 then Float.F64.zero x.signbit
      else Float.F64.ofInt (signedMantissa x.signbit m)) = _
    change m = q at hq'
    rw [hq']
    by_cases hz : q = 0
    · have hj : j = 0 := by omega
      simp only [hz, beq_self_eq_true, ite_true, hj]
      rfl
    · have hj : j ≠ 0 := by omega
      simp only [beq_iff_eq, hz, ite_false]
      change Float.F64.roundRat j 1 false = _
      simp only [Float.F64.roundRat, beq_iff_eq, hj, ite_false]
  have ha' : FP.toD x = a := by
    change Fl.toF64 (Fl.ofBits x.toBits : F64) = _
    rw [NaNEncoding.ofBits_toBits]
  let n : F64 := FP.roundI x
  have hn : n = Fl.roundRat j 1 x.signbit := by
    change FP.ofD (Float.F64.round (FP.toD x) .RoundNearest) = _
    rw [ha', hr]
    change (Fl.ofBits (Fl.ofF64 (Float.F64.roundRat j 1 x.signbit)).toBits : F64) = _
    exact (NaNEncoding.ofBits_toBits (_ : F64)).trans
      (Expm1Arithmetic.raw_round_eq j 1 x.signbit (by decide))
  have h := IntegerRounding.roundRat_integer .f64 j x.signbit
    (Nat.le_trans (hjq ▸ hq : j.natAbs ≤ 132) (by decide))
  rw [← hn] at h
  have hden := finite_denominator_positive n h.1
  have hv : value n = j /. 1 := by
    apply (Rat.divInt_eq_divInt_iff (by omega) (by decide)).mpr
    simpa only [Int.mul_one] using h.2
  have ht : (FP.unsafeTrunc .i64 n).val = j := by
    change wrapInt .i64 (n.toRat.1.tdiv (n.toRat.2 : Int)) = j
    rw [h.2, Int.tdiv_eq_ediv_of_dvd (show (n.toRat.2 : Int) ∣ j*(n.toRat.2 : Int) from
      ⟨j, Int.mul_comm _ _⟩), Int.mul_ediv_cancel _ (by omega)]
    apply wrapInt_of_inRange
    change -9223372036854775808 ≤ j ∧ j ≤ 9223372036854775807
    omega
  refine ⟨j, h.1, ht, hv, ?_, ?_⟩
  · rw [hv, Rat.neg_divInt]
    change (-1 : Int) /. 2 ≤ j /. 1 - u /. (d : Int)
    rw [Rat.divInt_sub_divInt _ _ (by decide) (by omega), div_le (by decide)]
    · omega
    · omega
  · rw [hv]
    change j /. 1 - u /. (d : Int) ≤ 1 /. 2
    rw [Rat.divInt_sub_divInt _ _ (by decide) (by omega), div_le _ (by decide)] <;> omega

private theorem frac_bounds (x : F32) (hn : x.isnan = false)
    (hl : FP.lt x expm1Limits.min32 = false) (hu : FP.lt expm1Limits.max32 x = false) :
    x.isfinite = true ∧ (-18 : Rat) ≤ value x ∧ value x ≤ 90 := by
  have h := Expm1Bounds.cutoff_magnitude .f32 x expm1Limits.min32 expm1Limits.max32
    (FP.ofInt .f32 90) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) hn hl hu (by decide) (by decide) (by decide) 1 90 (by decide)
  have hd := Int.natCast_pos.mpr (finite_denominator_positive x h.1)
  have hupper : value x ≤ (90 : Int) /. 1 := by
    apply (div_le hd (show (0 : Int) < 1 by decide)).mpr
    change x.toRat.1 * 1 ≤ 90 * (x.toRat.2 : Int)
    omega
  refine ⟨h.1, ?_, (show ((90 : Int) /. 1) = (90 : Rat) by decide) ▸ hupper⟩
  have hneg : ((-18 : Int) /. 1) = (-18 : Rat) := by decide
  rw [← hneg]
  apply (div_le (by decide) hd).mpr
  cases hs : x.signbit
  · have := (finite_numerator_sign x h.1).1 hs
    omega
  · let b := FP.ofInt .f32 18
    have hc : b.isnan = false ∧ b.signbit = false ∧ b.iszero = false := by decide
    have hlt : FP.lt b x = false := by simp [FP.lt, Fl.lt, hn, hs, hc.1, hc.2.1, hc.2.2]
    have h' := Expm1Bounds.cutoff_magnitude .f32 x expm1Limits.min32 b
      b (by decide) hc.2.1 (by decide) hc.2.2 (by decide) hc.1 hn hl hlt
      (by decide) (by decide) (by decide) 1 18 (by decide)
    omega

private theorem polynomial (r : F64) (h : Box64 (-1621295865853379) 1621295865853379 r) :
    Box64 (-5420950545373140) 5420950545373140 (Exp.horner r C.expm1Poly64For32) := by
  have step := fma_box64 1621295865853379
  have h₀ : Box64 0 902538055315 (FP.lit .f64 0x3f2a446eb9d24154) := by decide
  have h₁ := step 902538055315 6289943041261 6289943041262 0 6614856741177 r _
    (FP.lit .f64 0x3f56e1f74853b4b7) (by decide) h h₀ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₂ := step 6614856741177 37528484352593 37528484352594 0 39909832779419 r _
    (FP.lit .f64 0x3f8110e3fd4928ed) (by decide) h h₁ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₃ := step 39909832779419 187647806320512 187647806320513 0 202015346121105 r _
    (FP.lit .f64 0x3fa555451ad5f015) (by decide) h h₂ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₄ := step 202015346121105 750599977525665 750599977525666 0 823325502129265 r _
    (FP.lit .f64 0x3fc55555683b0d0f) (by decide) h h₃ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₅ := step 823325502129265 2251799813685248 2251799813685248 0 2548196994451785 r _
    (FP.lit .f64 0x3fe0000000000000) (by decide) h h₄ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₆ := step 2548196994451785 4503599627370496 4503599627370496 0 5420950545373140 r _
    (FP.lit .f64 0x3ff0000000000000) (by decide) h h₅ (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h₆.weaken (by decide) (by decide)

private def scale (j : Int) : F64 :=
  Fl.ofBits (JInt.wrap .u64 ((j+1023)*2^52)).val.toNat

private def scaleCheck (i : Nat) : Bool :=
  let t := scale ((i : Int)-28)
  let z := FP.sub t (FP.ofInt .f64 1)
  decide (t.isfinite = true ∧ z.isfinite = true ∧ 0 ≤ value t ∧ value t*(1 /. 2)-1 ≤ value z)

private theorem scale_check : (List.range 161).all scaleCheck = true := by decide +kernel

private theorem scale_cert (j : Int) (hl : -28 ≤ j) (hu : j ≤ 132) :
    let t := scale j
    let z := FP.sub t (FP.ofInt .f64 1)
    t.isfinite = true ∧ z.isfinite = true ∧ 0 ≤ value t ∧ value t*(1 /. 2)-1 ≤ value z := by
  let i := (j+28).toNat
  have hi : i < 161 := by dsimp only [i]; omega
  have he : (i : Int)-28 = j := by dsimp only [i]; omega
  have hc := (List.all_eq_true.mp scale_check) i (List.mem_range.mpr hi)
  unfold scaleCheck at hc
  rw [he] at hc
  exact of_decide_eq_true hc

theorem reduced_range (x : F32) (hn : x.isnan = false)
    (hlo : FP.lt x expm1Limits.min32 = false) (hhi : FP.lt expm1Limits.max32 x = false) :
    let xd : F64 := FP.conv x
    let n := FP.roundI (FP.mul xd ln2Values.inv64)
    let r := FP.muladd n ln2Values.neg64 xd
    let y := FP.mul r (Exp.horner r C.expm1Poly64For32)
    let t := scale (FP.unsafeTrunc .i64 n).val
    let v : F32 := FP.conv (FP.muladd t y (FP.sub t (FP.ofInt .f64 1)))
    v.isnan = false ∧ FP.le (FP.ofInt .f32 (-1)) v = true := by
  let xd : F64 := FP.conv x
  let c := ln2Values.inv64
  let l := ln2Values.neg64
  let p := FP.mul xd c
  let n := FP.roundI p
  let r := FP.muladd n l xd
  have hx := frac_bounds x hn hlo hhi
  obtain ⟨hdf, hdv⟩ := widen32_value x hx.1
  change xd.isfinite = true at hdf
  change value xd = value x at hdv
  have hc : c.isfinite = true ∧ 0 ≤ value c ∧ value c ≤ 29 /. 20 := by decide +kernel
  have hl : l.isfinite = true ∧ -(7 /. 10) ≤ value l ∧ value l ≤ 7 /. 10 := by decide +kernel
  have he : -(1 /. 100000) ≤ value c*value l+1 ∧ value c*value l+1 ≤ 1 /. 100000 := by
    decide +kernel
  have hpl := Rat.mul_le_mul_of_nonneg_right
    (show (-18 : Rat) ≤ value xd by rw [hdv]; exact hx.2.1) hc.2.1
  have hpu := Rat.mul_le_mul_of_nonneg_right
    (show value xd ≤ 90 by rw [hdv]; exact hx.2.2) hc.2.1
  obtain ⟨hpf, hpL, hpU⟩ := mul64_near_256 xd c hdf hc.1 (by interval) (by interval)
  have hp : (-27 : Rat) ≤ value p ∧ value p ≤ 131 := by
    change -(1 /. 70368744177664) ≤ value p - value xd * value c at hpL
    change value p - value xd * value c ≤ 1 /. 70368744177664 at hpU
    exact ⟨by interval, by interval⟩
  have hd := Int.natCast_pos.mpr (finite_denominator_positive p hpf)
  have hneg : ((-27 : Int) /. 1) = (-27 : Rat) := by decide
  have hpL' := (div_le (show (0 : Int) < 1 by decide) hd).mp (hneg ▸ hp.1)
  have hpU' := (div_le hd (show (0 : Int) < 1 by decide)).mp
    (show value p ≤ (131 : Int) /. 1 from hp.2)
  obtain ⟨j, hnf, hj, hnv, hjL, hjU⟩ := integer_round p hpf (by omega)
  change (FP.unsafeTrunc .i64 n).val = j at hj
  change value n = j /. 1 at hnv
  change -(1 /. 2) ≤ value n - value p at hjL
  change value n - value p ≤ 1 /. 2 at hjU
  have hJL : (-28 : Rat) ≤ value n := by interval
  have hJU : value n ≤ (132 : Rat) := by interval
  rw [hnv] at hJL hJU
  have hn28 : ((-28 : Int) /. 1) = (-28 : Rat) := by decide
  have hjlo := (div_le (by decide : (0 : Int) < 1) (by decide : (0 : Int) < 1)).mp (hn28 ▸ hJL)
  have hjhi := (div_le (by decide : (0 : Int) < 1) (by decide : (0 : Int) < 1)).mp
    (show j /. 1 ≤ (132 : Int) /. 1 from hJU)
  have hs := scale_cert j (by omega) (by omega)
  have ha := mul_bound (value n-value xd*value c) (value l) (51 /. 100) (7 /. 10)
    (by interval) (by interval) hl.2.1 hl.2.2
  have hb := mul_bound (value xd) (value c*value l+1) 90 (1 /. 100000)
    (by interval) (by interval) he.1 he.2
  have hr : value n*value l+value xd =
      (value n-value xd*value c)*value l + value xd*(value c*value l+1) := by interval
  obtain ⟨hrf, hrL, hrU⟩ := fma64_near n l xd hnf hl.1 hdf
    (by rw [hr]; interval) (by rw [hr]; interval)
  change -eps64 ≤ value r - (value n*value l+value xd) at hrL
  change value r - (value n*value l+value xd) ≤ eps64 at hrU
  rw [hr] at hrL hrU
  have hS : (0 : Int) < 4503599627370496 := by decide
  have hD := Int.natCast_pos.mpr (finite_denominator_positive r hrf)
  have hRv : Box64 (-1621295865853379) 1621295865853379 r := by
    refine ⟨hrf, ?_, ?_⟩
    · simpa only [Int.mul_comm] using
        (div_le hS hD).mp (show (-1621295865853379 : Int) /. 4503599627370496 ≤ value r by interval)
    · simpa only [Int.mul_comm] using
        (div_le hD hS).mp (show value r ≤ (1621295865853379 : Int) /. 4503599627370496 by interval)
  let k := Exp.horner r C.expm1Poly64For32
  let y := FP.mul r k
  have hk := polynomial r hRv
  have hb := box64_value hk
  have hprod := mul_bound (value r) (value k) (9 /. 25) (5 /. 4)
    (by interval) (by interval) (by interval) (by interval)
  obtain ⟨hyf, hyL, hyU⟩ := mul64_near r k hrf hk.1 (by interval) (by interval)
  have hy : -(1 /. 2) ≤ value y := by
    change -eps64 ≤ value y - value r*value k at hyL
    interval
  let t := scale j
  let z := FP.sub t (FP.ofInt .f64 1)
  change t.isfinite = true ∧ z.isfinite = true ∧ 0 ≤ value t ∧ value t*(1 /. 2)-1 ≤ value z at hs
  have hm := Rat.mul_le_mul_of_nonneg_left hy hs.2.2.1
  have hF := fma64_range t y z hs.1 hyf hs.2.1 (by interval)
  change (FP.conv (FP.muladd (scale (FP.unsafeTrunc .i64 n).val) y
    (FP.sub (scale (FP.unsafeTrunc .i64 n).val) (FP.ofInt .f64 1))) : F32).isnan = false ∧ _
  rw [hj]
  exact narrow_range .f64 .f32 _ hF.1 hF.2

end JuliaLean.Proofs.base.special.exp.Expm1Range32
