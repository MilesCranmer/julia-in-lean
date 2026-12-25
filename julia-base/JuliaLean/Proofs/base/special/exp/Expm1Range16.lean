import JuliaLean.Proofs.base.special.exp.Expm1Range
import Lean

namespace JuliaLean.Proofs.base.special.exp.Expm1Range16

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov
open JuliaLean.base.special.exp
open JuliaLean.Proofs.RemainingGaps
open RoundBound Expm1Intervals Expm1Range
open scoped Rat

private theorem small_poly (x : F32) (hx : Box32 (-2516583) 2516583 x) :
    Box32 0 9782764 (Exp.horner x C.expm1SmallPoly16) := by
  have step := horner_box32 2516583
  have h₁ := step 11473 70060 70061 0 73504 x (FP.lit .f32 0x3ab3400f)
    (FP.lit .f32 0x3c08d631) (by decide) hx (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h₂ := step 73504 349535 349536 0 371589 x _ (FP.lit .f32 0x3d2aabe8)
    (by decide) hx h₁ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₃ := step 371589 1398098 1398099 0 1509577 x _ (FP.lit .f32 0x3e2aaa91)
    (by decide) hx h₂ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₄ := step 1509577 4194304 4194304 0 4647179 x _ (FP.lit .f32 0x3f000000)
    (by decide) hx h₃ (by decide) (by decide) (by decide) (by decide) (by decide)
  exact step 4647179 8388608 8388608 0 9782764 x _ (FP.lit .f32 0x3f800000)
    (by decide) hx h₄ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem reduced_poly (x : F32) (hx : Box32 (-2919236) 2919236 x) :
    Box32 0 10033362 (Exp.horner x C.expm1Poly16) := by
  have step := horner_box32 2919236
  have h₁ := step 1677 11728 11729 0 12314 x (FP.lit .f32 0x39518be2)
    (FP.lit .f32 0x3ab74220) (by decide) hx (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h₂ := step 12314 69903 69904 0 74191 x _ (FP.lit .f32 0x3c08879a)
    (by decide) hx h₁ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₃ := step 74191 349518 349519 0 375339 x _ (FP.lit .f32 0x3d2aa9d3)
    (by decide) hx h₂ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₄ := step 375339 1398101 1398102 0 1528721 x _ (FP.lit .f32 0x3e2aaaab)
    (by decide) hx h₃ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₅ := step 1528721 4194304 4194304 0 4726300 x _ (FP.lit .f32 0x3f000000)
    (by decide) hx h₄ (by decide) (by decide) (by decide) (by decide) (by decide)
  exact step 4726300 8388608 8388608 0 10033362 x _ (FP.lit .f32 0x3f800000)
    (by decide) hx h₅ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem input (a : FV .f16) (hn : a.isnan = false)
    (hl : FP.lt a expm1Limits.min16 = false) (hu : FP.lt expm1Limits.max16 a = false) :
    let x : F32 := FP.conv a
    x.isfinite = true ∧ x.toRat.1.natAbs ≤ 12*x.toRat.2 := by
  have h := Expm1Bounds.cutoff_magnitude .f16 a expm1Limits.min16 expm1Limits.max16
    (FP.ofInt .f16 12) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) hn hl hu (by decide) (by decide) (by decide) 1 12 (by decide)
  let x : F32 := FP.conv a
  have hx := widen16_value a h.1
  have da := Int.natCast_pos.mpr (finite_denominator_positive a h.1)
  have dx := Int.natCast_pos.mpr (finite_denominator_positive x hx.1)
  have hl' : (-12 : Int) /. 1 ≤ value a := by
    apply (div_le (show (0 : Int) < 1 by decide) da).mpr
    omega
  have hu' : value a ≤ (12 : Int) /. 1 := by
    apply (div_le da (show (0 : Int) < 1 by decide)).mpr
    omega
  rw [← hx.2] at hl' hu'
  have hl' := (div_le (show (0 : Int) < 1 by decide) dx).mp hl'
  have hu' := (div_le dx (show (0 : Int) < 1 by decide)).mp hu'
  change (-12)*(x.toRat.2 : Int) ≤ x.toRat.1*1 at hl'
  change x.toRat.1*1 ≤ 12*(x.toRat.2 : Int) at hu'
  refine ⟨hx.1, ?_⟩
  change x.toRat.1.natAbs ≤ 12*x.toRat.2
  omega

theorem index (x : F32) (hx : x.isfinite = true) (h : x.toRat.1.natAbs ≤ 12*x.toRat.2) :
    let n := (FP.unsafeTrunc .i32 (FP.roundI (FP.mul x ln2Values.inv32))).val
    (-18 ≤ n ∧ n ≤ 18) := by
  let c := ln2Values.inv32
  let u := x.toRat.1*c.toRat.1
  let d := x.toRat.2*c.toRat.2
  let n := FP.roundI (FP.mul x c)
  have hc : c.isfinite = true ∧ 12*c.toRat.1.natAbs ≤ 18*c.toRat.2 := by decide
  have hd : 0 < d := Nat.mul_pos (finite_denominator_positive x hx)
    (finite_denominator_positive c hc.1)
  have hb : u.natAbs ≤ 18*d := by
    change (x.toRat.1*c.toRat.1).natAbs ≤ _
    rw [Int.natAbs_mul]
    calc
      _ ≤ (12*x.toRat.2)*c.toRat.1.natAbs := Nat.mul_le_mul_right _ h
      _ = x.toRat.2*(12*c.toRat.1.natAbs) := by ac_rfl
      _ ≤ x.toRat.2*(18*c.toRat.2) := Nat.mul_le_mul_left _ hc.2
      _ = 18*d := by dsimp only [d]; ac_rfl
  have hprod : u.natAbs ≤ d*152 := by rw [Nat.mul_comm d]; omega
  have hr := roundThenInt32 u d (x.signbit != c.signbit) hd hprod
  dsimp only at hr
  rw [← mul32_eq_roundRat x c hx hc.1] at hr
  obtain ⟨j, hj, hf, hnum, hL, hU⟩ := hr
  change n.toRat.1 = j*(n.toRat.2 : Int) at hnum
  have hnd := finite_denominator_positive n hf
  have hv : (FP.unsafeTrunc .i32 n).val = j := by
    change wrapInt .i32 (n.toRat.1.tdiv (n.toRat.2 : Int)) = j
    rw [hnum, Int.tdiv_eq_ediv_of_dvd (show (n.toRat.2 : Int) ∣ j*(n.toRat.2 : Int) from
      ⟨j, Int.mul_comm _ _⟩), Int.mul_ediv_cancel _ (by omega)]
    apply wrapInt_of_inRange
    change -2147483648 ≤ j ∧ j ≤ 2147483647
    omega
  change -18 ≤ (FP.unsafeTrunc .i32 n).val ∧ (FP.unsafeTrunc .i32 n).val ≤ 18
  rw [hv]
  constructor
  · by_cases hj' : -18 ≤ j
    · exact hj'
    · have h := Int.mul_le_mul_of_nonneg_right (show j ≤ -19 by omega) (Int.natCast_nonneg d)
      omega
  · by_cases hj' : j ≤ 18
    · exact hj'
    · have h := Int.mul_le_mul_of_nonneg_right (show 19 ≤ j by omega) (Int.natCast_nonneg d)
      omega

private def scale (n : Int) : F32 :=
  JuliaLean.base.float.bitcast_to_float .f32
    (JInt.wrap .u32 ((JInt.wrap .i32 (n+127)).val * 2^23))

private def scaleCheck (i : Nat) : Bool :=
  let t := scale ((i : Int)-18)
  let z := FP.sub t (FP.ofInt .f32 1)
  decide (t.isfinite = true ∧ z.isfinite = true ∧ 0 ≤ value t ∧ value z = value t-1)

private theorem scale_check : (List.range 37).all scaleCheck = true := by decide +kernel

private theorem scale_cert (n : Int) (hl : -18 ≤ n) (hu : n ≤ 18) :
    let t := scale n
    let z := FP.sub t (FP.ofInt .f32 1)
    t.isfinite = true ∧ z.isfinite = true ∧ 0 ≤ value t ∧ value z = value t-1 := by
  let i := (n+18).toNat
  have hi : i < 37 := by dsimp only [i]; omega
  have hj : (i : Int)-18 = n := by dsimp only [i]; omega
  have hc := (List.all_eq_true.mp scale_check) i (List.mem_range.mpr hi)
  unfold scaleCheck at hc
  rw [hj] at hc
  exact of_decide_eq_true hc

theorem small_range (x : F32)
    (hl : FP.le (Fl.ofBits 0xbe934b11) x = true) (hu : FP.le x (Fl.ofBits 0x3e647fbe) = true) :
    let r : FV .f16 := FP.conv (FP.mul x (Exp.horner x C.expm1SmallPoly16))
    r.isnan = false ∧ FP.le (FP.ofInt .f16 (-1)) r = true := by
  let p := Exp.horner x C.expm1SmallPoly16
  have hx := Expm1Bounds.input32 x hl hu
  have hp := small_poly x hx
  have hxv := box32_value hx
  have hpv := box32_value hp
  have hm := mul_bound (value x) (value p) (1 /. 3) (3 /. 2)
    (by interval) (by interval) (by interval) (by interval)
  obtain ⟨hf, hvL, hvU⟩ := mul32_near x p hx.1 hp.1 (by interval) (by interval)
  exact convert_range .f32 .f16 _ hf (by interval)

theorem reduced_range (n : Int) (r : F32) (hl : -18 ≤ n) (hu : n ≤ 18)
    (hr : Box32 (-2919236) 2919236 r) :
    let t := scale n
    let v : FV .f16 := FP.conv (FP.muladd t (FP.mul r (Exp.horner r C.expm1Poly16))
      (FP.sub t (FP.ofInt .f32 1)))
    v.isnan = false ∧ FP.le (FP.ofInt .f16 (-1)) v = true := by
  let t := scale n
  let z := FP.sub t (FP.ofInt .f32 1)
  let p := Exp.horner r C.expm1Poly16
  have ht := scale_cert n hl hu
  change t.isfinite = true ∧ z.isfinite = true ∧ 0 ≤ value t ∧ value z = value t-1 at ht
  have hp := reduced_poly r hr
  have hrv := box32_value hr
  have hpv := box32_value hp
  have hm := mul_bound (value r) (value p) (1 /. 2) (3 /. 2)
    (by interval) (by interval) (by interval) (by interval)
  let y := FP.mul r p
  obtain ⟨hf, hvL, hvU⟩ := mul32_near r p hr.1 hp.1 (by interval) (by interval)
  have hy : -1 ≤ value y := by interval
  have hm := Rat.mul_le_mul_of_nonneg_left hy ht.2.2.1
  have h : (-1 : Rat) ≤ value t * value y + value z := by rw [ht.2.2.2]; interval
  have hF := fma32_range t y z ht.1 hf ht.2.1 h
  exact narrow_range .f32 .f16 _ hF.1 hF.2

end JuliaLean.Proofs.base.special.exp.Expm1Range16
