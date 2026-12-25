import JuliaLean.base.special.rem2pi
import JuliaLean.Proofs.base.special.exp.RoundBound
import JuliaLean.Proofs.RemainingGaps.Division.ModulusBounds
import JuliaLean.Proofs.base.float

/-!
# Binary64 (`FV .f64`) floating-point arithmetic, Sterbenz, FastTwoSum, and `add22condh`

Exact rational bridges, signed-exponent rounding error bounds, dyadic exactness,
Sterbenz's exact subtraction lemma, Dekker's `FastTwoSum`, general `twoSub` relative
error, and Dekker's `add22condh` specification over the source `base.float` operations.
-/

namespace JuliaLean.Proofs.base.special.rem2pi.FloatArith

open JuliaLean JuliaLean.base.float JuliaLean.C
open JuliaLean.Promotion (Fl Fmt double)
open JuliaLean.Proofs.RemainingGaps
open RationalError RationalFinite RationalRounding RationalScale RationalOrder
open DecodedPacking FloatOrdering RoundTrip
open JuliaLean.Proofs.base.special.exp.RoundBound

set_option maxRecDepth 262144
set_option maxHeartbeats 800000

open JuliaLean.base.special.rem_pio2 (F64)

private theorem f64_ext {x y : F64} (h : x.toBits = y.toBits) : x = y := by
  cases x with
  | mk bx =>
    cases y with
    | mk by_ =>
      cases bx; cases by_; dsimp only [Fl.toBits] at h; subst h; rfl

/-! ## Basic field & rational helpers on `F64` -/

theorem den_pos (x : F64) (hx : x.isfinite = true) : 0 < x.toRat.2 :=
  finite_denominator_positive x hx

theorem neg_float_eq (x : F64) : neg_float x = Fl.neg x := by
  unfold neg_float jlNegFloat unaryFloat
  have h1 : (double == JuliaLean.Promotion.half) = false := by decide
  have h2 : (double == bfloat) = false := by decide
  simp [FTy.fmt, h1, h2, finishFloat]
  rfl

theorem abs_float_eq (x : F64) : abs_float x = Fl.ofBits x.magnitude := by
  unfold abs_float jlAbsFloat unaryFloat
  have h1 : (double == JuliaLean.Promotion.half) = false := by decide
  have h2 : (double == bfloat) = false := by decide
  simp [FTy.fmt, h1, h2, finishFloat]
  rfl

theorem add_float_eq (x y : F64) (hx : x.isfinite = true) (hy : y.isfinite = true) :
    add_float x y = Fl.roundRat
      (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int))
      (x.toRat.2 * y.toRat.2) (x.signbit && y.signbit) :=
  RemainderLoop.add_float_rat .f64 x y hx hy

theorem sub_float_eq (x y : F64) (hx : x.isfinite = true) (hy : y.isfinite = true) :
    sub_float x y = Fl.roundRat
      (x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int))
      (x.toRat.2 * y.toRat.2) (x.signbit && !y.signbit) := by
  have hnf : y.neg.isfinite = true := by rw [DivisionZero.neg_finite .f64 y]; exact hy
  have hnr := RemainderSigned.neg_toRat .f64 y hy
  have hns := RemainderSigned.neg_signbit y
  unfold sub_float jlSubFloat floatSub
  simp only [DivisionZero.finite_not_nan x hx, DivisionZero.finite_not_nan y hy,
    Bool.false_eq_true, ite_false]
  change finishFloat (floatAdd x y.neg) = _
  have ha := RemainderLoop.add_float_rat .f64 x y.neg hx hnf
  unfold add_float jlAddFloat at ha
  rw [ha, hnr, hns]
  congr 1
  simp only [Int.neg_mul, Int.sub_eq_add_neg]

theorem mul_float_eq (x y : F64) (hx : x.isfinite = true) (hy : y.isfinite = true) :
    mul_float x y = Fl.roundRat (x.toRat.1 * y.toRat.1) (x.toRat.2 * y.toRat.2)
      (x.signbit != y.signbit) := by
  unfold mul_float jlMulFloat floatMul
  simp only [DivisionZero.finite_not_nan x hx, DivisionZero.finite_not_nan y hy,
    DivisionZero.finite_not_inf x hx, DivisionZero.finite_not_inf y hy,
    Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
    DivisionZero.finish_ieee]

theorem muladd_float_eq (x y z : F64)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : z.isfinite = true) :
    muladd_float x y z = Fl.roundRat
      (x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int) +
        z.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int))
      (x.toRat.2 * y.toRat.2 * z.toRat.2) ((x.signbit != y.signbit) && z.signbit) := by
  unfold muladd_float jlMuladdFloat
  have hw : FTy.f64.fmt.width ≥ 32 := by decide
  simp only [hw, ite_true, floatFma,
    DivisionZero.finite_not_nan x hx, DivisionZero.finite_not_nan y hy, DivisionZero.finite_not_nan z hz,
    DivisionZero.finite_not_inf x hx, DivisionZero.finite_not_inf y hy, DivisionZero.finite_not_inf z hz,
    Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
    DivisionZero.finish_ieee]

theorem le_rat_iff (x y : F64) (hx : x.isfinite = true) (hy : y.isfinite = true) :
    le_float x y = true ↔ x.toRat.1 * (y.toRat.2 : Int) ≤ y.toRat.1 * (x.toRat.2 : Int) := by
  change Fl.le x y = true ↔ _
  rw [JuliaLean.Proofs.base.float.FloatRoundDirections.le_key x y
    (DivisionZero.finite_not_nan x hx) (DivisionZero.finite_not_nan y hy), decide_eq_true_eq]
  obtain ⟨hd, hr⟩ := Fl.toRat_key (JuliaLean.Proofs.base.float.good_fty .f64) x hx
  obtain ⟨he, hs⟩ := Fl.toRat_key (JuliaLean.Proofs.base.float.good_fty .f64) y hy
  exact JuliaLean.Proofs.base.float.FloatRoundDirections.rational_order_scale _ _ _ _ _ _ _
    (Int.ofNat_lt.mpr hd) (Int.ofNat_lt.mpr he)
    (Int.ofNat_lt.mpr (Nat.two_pow_pos _)) hr.symm hs.symm

theorem lt_rat_iff (x y : F64) (hx : x.isfinite = true) (hy : y.isfinite = true) :
    lt_float x y = true ↔ x.toRat.1 * (y.toRat.2 : Int) < y.toRat.1 * (x.toRat.2 : Int) := by
  have h1 := le_rat_iff y x hy hx
  have hnot : Fl.lt x y = !Fl.le y x := by
    have hnx := DivisionZero.finite_not_nan x hx
    have hny := DivisionZero.finite_not_nan y hy
    have hle := JuliaLean.Proofs.base.float.FloatRoundDirections.le_key y x hny hnx
    have hlt := Fl.lt_key hnx hny
    rw [hlt, hle]
    by_cases h : x.key < y.key
    · simp [h, show ¬ y.key ≤ x.key by omega]
    · simp [h, show y.key ≤ x.key by omega]
  change Fl.lt x y = true ↔ _
  rw [hnot, Bool.not_eq_true']
  constructor
  · intro h
    have hn : ¬ (y.toRat.1 * (x.toRat.2 : Int) ≤ x.toRat.1 * (y.toRat.2 : Int)) := fun hle => by
      have := h1.mpr hle; change Fl.le y x = true at this; rw [h] at this; exact Bool.false_ne_true this
    omega
  · intro hlt
    cases hb : Fl.le y x
    · rfl
    · have := h1.mp hb; omega

theorem abs_lt_false_of_mag_le (x y : F64)
    (hx : x.isfinite = true) (hy : y.isfinite = true)
    (h : x.magnitude ≤ y.magnitude) :
    lt_float (abs_float y) (abs_float x) = false := by
  have hxy := magnitude_rat_le .f64 x y hx hy h
  have hax := RemainderSigned.abs_finite .f64 x hx
  have hay := RemainderSigned.abs_finite .f64 y hy
  have haxS := (RemainderSigned.abs_fields .f64 x hx).2.2
  have hayS := (RemainderSigned.abs_fields .f64 y hy).2.2
  have hv (z : F64) (hz : z.isfinite = true) :
      (abs_float z).toRat.1 * (z.toRat.2 : Int) = (z.toRat.1.natAbs : Int) * ((abs_float z).toRat.2 : Int) := by
    have h1 := RemainderSigned.signed_units_value .f64 (abs_float z) (RemainderSigned.abs_finite .f64 z hz)
    have h2 := RemainderSigned.signed_units_value .f64 z hz
    rw [(RemainderSigned.abs_fields .f64 z hz).2.2, RemainderSigned.abs_units .f64 z hz] at h1
    simp only [signedMantissa, Bool.false_eq_true, ite_false] at h1
    have h2a := congrArg Int.natAbs h2
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h2a
    have hsm : (signedMantissa z.signbit (RemainderLoop.dyadicUnits z)).natAbs = RemainderLoop.dyadicUnits z := by
      cases z.signbit <;> simp [signedMantissa]
    rw [hsm] at h2a
    have hS : (0 : Int) < ((2 ^ (FTy.f64.fmt.bias + FTy.f64.fmt.sb - 1) : Nat) : Int) :=
      Int.natCast_pos.mpr (Nat.two_pow_pos _)
    apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hS)
    have h2i : (z.toRat.1.natAbs : Int) * ((2 ^ (FTy.f64.fmt.bias + FTy.f64.fmt.sb - 1) : Nat) : Int) =
        (RemainderLoop.dyadicUnits z : Int) * (z.toRat.2 : Int) := by
      rw [← Int.natCast_mul, ← Int.natCast_mul, h2a]
    calc
      (abs_float z).toRat.1 * (z.toRat.2 : Int) * ((2 ^ (FTy.f64.fmt.bias + FTy.f64.fmt.sb - 1) : Nat) : Int) =
          ((abs_float z).toRat.1 * ((2 ^ (FTy.f64.fmt.bias + FTy.f64.fmt.sb - 1) : Nat) : Int)) * (z.toRat.2 : Int) := by ac_rfl
      _ = ((RemainderLoop.dyadicUnits z : Int) * (z.toRat.2 : Int)) * ((abs_float z).toRat.2 : Int) := by rw [h1]; ac_rfl
      _ = ((z.toRat.1.natAbs : Int) * ((2 ^ (FTy.f64.fmt.bias + FTy.f64.fmt.sb - 1) : Nat) : Int)) * ((abs_float z).toRat.2 : Int) := by rw [← h2i]
      _ = (z.toRat.1.natAbs : Int) * ((abs_float z).toRat.2 : Int) * ((2 ^ (FTy.f64.fmt.bias + FTy.f64.fmt.sb - 1) : Nat) : Int) := by ac_rfl
  cases hlt : lt_float (abs_float y) (abs_float x)
  · rfl
  · exfalso
    have hr := (lt_rat_iff (abs_float y) (abs_float x) hay hax).mp hlt
    have hdx := Int.natCast_pos.mpr (den_pos x hx)
    have hdy := Int.natCast_pos.mpr (den_pos y hy)
    have hdax := Int.natCast_pos.mpr (den_pos (abs_float x) hax)
    have hday := Int.natCast_pos.mpr (den_pos (abs_float y) hay)
    have hmul := Int.mul_lt_mul_of_pos_right hr (Int.mul_pos hdx hdy)
    have hL : (abs_float y).toRat.1 * ((abs_float x).toRat.2 : Int) * ((x.toRat.2 : Int) * (y.toRat.2 : Int)) =
        ((abs_float y).toRat.1 * (y.toRat.2 : Int)) * ((x.toRat.2 : Int) * ((abs_float x).toRat.2 : Int)) := by ac_rfl
    have hR : (abs_float x).toRat.1 * ((abs_float y).toRat.2 : Int) * ((x.toRat.2 : Int) * (y.toRat.2 : Int)) =
        ((abs_float x).toRat.1 * (x.toRat.2 : Int)) * ((y.toRat.2 : Int) * ((abs_float y).toRat.2 : Int)) := by ac_rfl
    rw [hL, hR, hv y hy, hv x hx] at hmul
    have hL2 : (y.toRat.1.natAbs : Int) * ((abs_float y).toRat.2 : Int) * ((x.toRat.2 : Int) * ((abs_float x).toRat.2 : Int)) =
        ((y.toRat.1.natAbs * x.toRat.2 : Nat) : Int) * (((abs_float x).toRat.2 : Int) * ((abs_float y).toRat.2 : Int)) := by
      simp only [Int.natCast_mul]; ac_rfl
    have hR2 : (x.toRat.1.natAbs : Int) * ((abs_float x).toRat.2 : Int) * ((y.toRat.2 : Int) * ((abs_float y).toRat.2 : Int)) =
        ((x.toRat.1.natAbs * y.toRat.2 : Nat) : Int) * (((abs_float x).toRat.2 : Int) * ((abs_float y).toRat.2 : Int)) := by
      simp only [Int.natCast_mul]; ac_rfl
    rw [hL2, hR2] at hmul
    have hltN := Int.ofNat_lt.mp (Int.lt_of_mul_lt_mul_right hmul (Int.le_of_lt (Int.mul_pos hdax hday)))
    omega

/-! ## Signed-exponent `floorLog2Rat` and `roundRat` bounds -/

theorem floorLog2Rat_lt_iff (n d : Nat) (k : Int) (hn : 0 < n) (hd : 0 < d) :
    Fl.floorLog2Rat n d < k ↔ n * 2 ^ (-k).toNat < d * 2 ^ k.toNat := by
  let e := Fl.floorLog2Rat n d
  have hlt := RationalScale.scaled_numerator_lt n d 0 e hd (by omega)
  have hge := RationalScale.scaled_numerator_ge n d 0 e hn hd (by omega)
  have hpe := Int.toNat_sub_toNat_neg e
  have hpk := Int.toNat_sub_toNat_neg k
  constructor
  · intro h
    have hexp : e.toNat + 1 + (-k).toNat ≤ (-e).toNat + k.toNat := by omega
    have h1 := Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos (-k).toNat)
    have h2 : ((d * 2 ^ e.toNat) * 2 ^ (0 + 1)) * 2 ^ (-k).toNat ≤ (d * 2 ^ k.toNat) * 2 ^ (-e).toNat := by
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
      have hA : ((d * 2 ^ e.toNat) * 2 ^ (0 + 1)) * 2 ^ (-k).toNat = d * 2 ^ (e.toNat + 1 + (-k).toNat) := by
        rw [Nat.zero_add, Nat.pow_add, Nat.pow_add]; ac_rfl
      have hB : (d * 2 ^ k.toNat) * 2 ^ (-e).toNat = d * 2 ^ ((-e).toNat + k.toNat) := by
        rw [Nat.pow_add]; ac_rfl
      rw [hA, hB]; exact Nat.mul_le_mul_left d hp
    have h3 := Nat.lt_of_lt_of_le h1 h2
    have hL : (n * 2 ^ (-e).toNat) * 2 ^ (-k).toNat = (n * 2 ^ (-k).toNat) * 2 ^ (-e).toNat := by ac_rfl
    rw [hL] at h3
    exact Nat.lt_of_mul_lt_mul_right h3
  · intro h
    by_cases hlt' : e < k
    · exact hlt'
    · exfalso
      have hexp : k.toNat + (-e).toNat ≤ (-k).toNat + e.toNat := by omega
      have h1 := Nat.mul_le_mul_right (2 ^ (-k).toNat) hge
      have h2 : (d * 2 ^ k.toNat) * 2 ^ (-e).toNat ≤ ((d * 2 ^ e.toNat) * 2 ^ 0) * 2 ^ (-k).toNat := by
        have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
        have hA : (d * 2 ^ k.toNat) * 2 ^ (-e).toNat = d * 2 ^ (k.toNat + (-e).toNat) := by
          rw [Nat.pow_add]; ac_rfl
        have hB : ((d * 2 ^ e.toNat) * 2 ^ 0) * 2 ^ (-k).toNat = d * 2 ^ ((-k).toNat + e.toNat) := by
          rw [Nat.pow_zero, Nat.mul_one, Nat.pow_add]; ac_rfl
        rw [hA, hB]; exact Nat.mul_le_mul_left d hp
      have h3 := Nat.le_trans h2 h1
      have hR : (n * 2 ^ (-e).toNat) * 2 ^ (-k).toNat = (n * 2 ^ (-k).toNat) * 2 ^ (-e).toNat := by ac_rfl
      rw [hR] at h3
      have h4 := Nat.le_of_mul_le_mul_right h3 (Nat.two_pow_pos (-e).toNat)
      omega

/-- Uniform Binary64 rounding error bound for ANY signed exponent `e ∈ [-1020, 1020]`:
if `|n/d| < 2^e`, then `r = Fl.roundRat n d s` is finite and `|r - n/d| ≤ 2^(e - 54)`. -/
theorem round64_err_int (n : Int) (d : Nat) (s : Bool) (e : Int)
    (hd : 0 < d) (heL : -1020 ≤ e) (heU : e ≤ 1020)
    (hb : n.natAbs * 2 ^ (-e).toNat < d * 2 ^ e.toNat) :
    let r : F64 := Fl.roundRat n d s
    r.isfinite = true ∧
      (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs * 2 ^ (54 - e).toNat ≤
        d * r.toRat.2 * 2 ^ (e - 54).toNat := by
  let r : F64 := Fl.roundRat n d s
  change r.isfinite = true ∧
    (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs * 2 ^ (54 - e).toNat ≤
      d * r.toRat.2 * 2 ^ (e - 54).toNat
  by_cases hn0 : n = 0
  · have hr : r = Fl.zero s := by simp [r, Fl.roundRat, hn0, Nat.ne_of_gt hd]
    rw [hr, hn0, DecodedPacking.zero_numerator]
    exact ⟨RationalRounding.zero_finite .f64 s, by simp⟩
  · have hlog : Fl.floorLog2Rat n.natAbs d < e :=
      (floorLog2Rat_lt_iff n.natAbs d e (by omega) hd).mpr hb
    have hfin : r.isfinite = true :=
      RationalRounding.roundRat_finite_of_exponent .f64 n d s hd
        (by change Fl.floorLog2Rat n.natAbs d + 1 < 2047 - 1023; omega)
    refine ⟨hfin, ?_⟩
    let k := RationalError.roundingScale FTy.f64.fmt n d
    have hk : k ≤ e - 53 := by
      dsimp only [k, RationalError.roundingScale]
      change max (Fl.floorLog2Rat n.natAbs d - 52) (1 - 1023 - 52) ≤ e - 53
      exact Int.max_le.mpr ⟨by omega, by omega⟩
    have herr := RationalError.roundRat_half_spacing_abs .f64 n d s hd hfin
    change 2 * (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs * 2 ^ (-k).toNat ≤
      d * r.toRat.2 * 2 ^ k.toNat at herr
    have hpk := Int.toNat_sub_toNat_neg k
    have hpe : ((e - 54).toNat : Int) - ((54 - e).toNat : Int) = e - 54 := by omega
    have hexp : k.toNat + (54 - e).toNat ≤ (-k).toNat + 1 + (e - 54).toNat := by omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
    have h1 := Nat.mul_le_mul_right (2 ^ (54 - e).toNat) herr
    have hL : 2 * (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs * 2 ^ (-k).toNat * 2 ^ (54 - e).toNat =
        ((r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs * 2 ^ (54 - e).toNat) * 2 ^ ((-k).toNat + 1) := by
      rw [Nat.pow_succ]; ac_rfl
    have hR : d * r.toRat.2 * 2 ^ k.toNat * 2 ^ (54 - e).toNat ≤
        (d * r.toRat.2 * 2 ^ (e - 54).toNat) * 2 ^ ((-k).toNat + 1) := by
      have hA : d * r.toRat.2 * 2 ^ k.toNat * 2 ^ (54 - e).toNat =
          d * r.toRat.2 * 2 ^ (k.toNat + (54 - e).toNat) := by rw [Nat.pow_add]; ac_rfl
      have hB : (d * r.toRat.2 * 2 ^ (e - 54).toNat) * 2 ^ ((-k).toNat + 1) =
          d * r.toRat.2 * 2 ^ ((-k).toNat + 1 + (e - 54).toNat) := by
        rw [Nat.pow_add 2 ((-k).toNat + 1) (e - 54).toNat]; ac_rfl
      rw [hA, hB]; exact Nat.mul_le_mul_left _ hpow
    rw [hL] at h1
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1 hR) (Nat.two_pow_pos _)

private theorem roundRat_eq_packRounded_gen (n : Int) (d : Nat) (s : Bool)
    (hd : d ≠ 0) (hn : n ≠ 0)
    (hhi : ¬ Fl.floorLog2Rat n.natAbs d ≥ (FTy.f64.fmt.emax : Int) - FTy.f64.fmt.bias)
    (hlo : ¬ Fl.floorLog2Rat n.natAbs d < -((FTy.f64.fmt.bias : Int) + FTy.f64.fmt.sb) - 1) :
    (Fl.roundRat n d s : F64) =
      Fl.packRounded (decide (n < 0)) (roundedPayload n.natAbs d (roundingScale FTy.f64.fmt n d))
        (roundingScale FTy.f64.fmt n d) := by
  unfold Fl.roundRat roundingScale roundedPayload
  simp only [beq_iff_eq, hd, hn, ite_false, hhi, hlo]

private theorem inf_isfinite_false (s : Bool) : (Fl.inf s : F64).isfinite = false := by
  cases s <;> decide

private theorem ofBits_2046_finite (neg : Bool) (m : Nat) (hmL : 2 ^ 52 ≤ m) (hmU : m < 2 ^ 53) :
    (Fl.ofBits ((if neg then 2 ^ (FTy.f64.fmt.eb + FTy.f64.fmt.sb) else 0) +
      (2046 * 2 ^ FTy.f64.fmt.sb + (m - 2 ^ FTy.f64.fmt.sb))) : F64).isfinite = true := by
  rw [← Nat.add_assoc]
  exact (DecodedPacking.normal_bits_decode (f := FTy.f64.fmt) neg m 2046
    (by change 2 ^ 52 ≤ m; exact hmL) (by change m < 2 ^ 53; exact hmU)
    (by decide) (by decide)).1

private theorem twoSub_rel_combine (y1n y1d y2n y2d D err p1 p2 p3 p4 : Nat)
    (hD : 0 < D)
    (hy2_abs : y2n * (D * y1d) = err * y2d)
    (herr : 2 * err * p1 ≤ D * y1d * p2)
    (hy1_ge : y1d * p3 ≤ y1n * p4)
    (hpow : 2 ^ 48 * p2 * p4 ≤ 2 * p1 * p3)
    (hpos_p : 0 < 2 * p1 * p3) :
    y2n * 2 ^ 48 * y1d ≤ y1n * y2d := by
  have h1 : y2n * 2 ^ 48 * y1d * (D * (2 * p1 * p3)) ≤ y1n * y2d * (D * (2 * p1 * p3)) := by
    calc
      y2n * 2 ^ 48 * y1d * (D * (2 * p1 * p3)) =
          (y2n * (D * y1d)) * (2 * p1 * 2 ^ 48 * p3) := by ac_rfl
      _ = (2 * err * p1) * (y2d * 2 ^ 48 * p3) := by rw [hy2_abs]; ac_rfl
      _ ≤ (D * y1d * p2) * (y2d * 2 ^ 48 * p3) := Nat.mul_le_mul_right _ herr
      _ = (D * y2d * (2 ^ 48 * p2)) * (y1d * p3) := by ac_rfl
      _ ≤ (D * y2d * (2 ^ 48 * p2)) * (y1n * p4) := Nat.mul_le_mul_left _ hy1_ge
      _ = y1n * y2d * D * (2 ^ 48 * p2 * p4) := by ac_rfl
      _ ≤ y1n * y2d * D * (2 * p1 * p3) := Nat.mul_le_mul_left _ hpow
      _ = y1n * y2d * (D * (2 * p1 * p3)) := by ac_rfl
  exact Nat.le_of_mul_le_mul_right h1 (Nat.mul_pos hD hpos_p)

/-- Exact dyadic representation in `F64`: if `n / d = ±m * 2^k` with `m < 2^53` and
-1074 ≤ k ≤ 971`, then `Fl.roundRat n d s` is finite and equals `n / d` identically. -/
theorem round64_dyadic_exact (n : Int) (d : Nat) (s sn : Bool) (m : Nat) (k : Int)
    (hd : 0 < d) (hm : m < 2 ^ 53) (hkL : -1074 ≤ k) (hkU : k ≤ 971)
    (heq : n * (2 ^ (-k).toNat : Nat) = signedMantissa sn m * (2 ^ k.toNat : Nat) * (d : Int)) :
    let r : F64 := Fl.roundRat n d s
    r.isfinite = true ∧ r.toRat.1 * (d : Int) = n * (r.toRat.2 : Int) := by
  let a := dyadicPair sn m k
  have ha_parts := dyadicPair_parts sn m k
  have ha_num : a.1 = signedMantissa sn m * (2 ^ k.toNat : Nat) := by
    dsimp only [a, dyadicPair]
    split
    · rfl
    · rename_i hnk; simp [show k.toNat = 0 by omega]
  have ha_den : a.2 = 2 ^ (-k).toNat := ha_parts.2
  have had : 0 < a.2 := by rw [ha_den]; exact Nat.two_pow_pos _
  have hcross : n * (a.2 : Int) = a.1 * (d : Int) := by rw [ha_num, ha_den]; exact heq
  have hrat : (Fl.roundRat n d s : F64) = Fl.roundRat a.1 a.2 s :=
    ratios_round_equal s hd had hcross
  by_cases hm0 : m = 0
  · have ha0 : a.1 = 0 := by rw [ha_num, hm0]; cases sn <;> simp [signedMantissa]
    have hn0 : n = 0 := by
      rw [ha0, Int.zero_mul] at hcross
      exact (Int.mul_eq_zero.mp hcross).resolve_right (by omega)
    have hr : (Fl.roundRat n d s : F64) = Fl.zero s := by
      simp [Fl.roundRat, hn0, Nat.ne_of_gt hd]
    change (Fl.roundRat n d s : F64).isfinite = true ∧ _
    rw [hr, hn0, DecodedPacking.zero_numerator, Int.zero_mul, Int.zero_mul]
    exact ⟨RationalRounding.zero_finite .f64 s, rfl⟩
  · have ha_ne : a.1 ≠ 0 := by
      intro h0
      have : a.1.natAbs = 0 := by omega
      rw [ha_parts.1] at this
      have := Nat.mul_pos (by omega : 0 < m) (Nat.two_pow_pos k.toNat)
      omega
    have hsign_eq : (Fl.roundRat a.1 a.2 s : F64) = Fl.roundRat a.1 a.2 sn := by
      simp only [Fl.roundRat, beq_iff_eq, Nat.ne_of_gt had, ha_ne, ite_false]
    have hex : (Fl.roundRat a.1 a.2 sn : F64).isfinite = true ∧
        (Fl.roundRat a.1 a.2 sn : F64).toRat.1 * (a.2 : Int) =
          a.1 * ((Fl.roundRat a.1 a.2 sn : F64).toRat.2 : Int) := by
      by_cases hk_lt : k < 971
      · exact round_dyadic_exact .f64 sn m k (by change m < 2 ^ 53; omega)
          (by change -1074 ≤ k; omega) (by change k + 52 + 1 < 1024; omega)
      · have hk971 : k = 971 := by omega
        by_cases hm_lo : m < 2 ^ 52
        · -- Represent `(m, k)` as `(2 * m, k - 1)` symbolically (no concrete `2^971` kernel reduction!)
          let a' := dyadicPair sn (2 * m) (k - 1)
          have ha'_parts := dyadicPair_parts sn (2 * m) (k - 1)
          have ha_eq : a = a' := by
            have h1 : a.1 = a'.1 := by
              rw [ha_num]
              dsimp only [a', dyadicPair]
              simp only [show k - 1 ≥ 0 by omega, ite_true]
              rw [Nat.mul_comm 2 m, signedMantissa_mul]
              have hk_nat : k.toNat = (k - 1).toNat + 1 := by omega
              have h2p : ((2 ^ k.toNat : Nat) : Int) = ((2 : Nat) : Int) * ((2 ^ (k - 1).toNat : Nat) : Int) := by
                rw [← Int.natCast_mul]
                refine congrArg (fun n : Nat => (n : Int)) ?_
                rw [hk_nat, Nat.pow_succ, Nat.mul_comm]
              rw [h2p]; ac_rfl
            have h2 : a.2 = a'.2 := by
              rw [ha_den, ha'_parts.2, show (-k).toNat = 0 by omega, show (-(k - 1)).toNat = 0 by omega]
            exact Prod.ext h1 h2
          rw [ha_eq]
          exact round_dyadic_exact .f64 sn (2 * m) (k - 1) (by change 2 * m < 2 ^ 53; omega)
            (by change -1074 ≤ k - 1; omega) (by change (k - 1) + 52 + 1 < 1024; omega)
        · -- `k = 971` and `2^52 ≤ m < 2^53`: keep `k` symbolic so kernel never reduces `2^971`!
          have hm_ge : 2 ^ 52 ≤ m := by omega
          have h0 : (-k).toNat = 0 := by omega
          have ha2_eq : a.2 = 1 := by rw [ha_den, h0, Nat.pow_zero]
          have hE_eq : Fl.floorLog2Rat a.1.natAbs a.2 = k + 52 := by
            have hlo : k + 52 ≤ Fl.floorLog2Rat a.1.natAbs a.2 := by
              rw [ha_parts.1, ha_parts.2]
              exact dyadic_exponent_ge m 52 k hm_ge
            have hhi : Fl.floorLog2Rat a.1.natAbs a.2 < k + 53 := by
              rw [ha_parts.1, ha_parts.2]
              exact dyadic_exponent_lt m 53 k (by omega) hm
            omega
          have hK_eq : roundingScale FTy.f64.fmt a.1 a.2 = k := by
            unfold roundingScale; rw [hE_eq]; change max (k + 52 - 52) (1 - 1023 - 52) = k; omega
          have hq_eq : roundedPayload a.1.natAbs a.2 k = m := by
            rw [ha_parts.1, ha_parts.2]
            have h := roundedPayload_dyadic m k k (Int.le_refl _)
            simpa only [Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.mul_one] using h
          have hpack_eq : (Fl.roundRat a.1 a.2 sn : F64) = Fl.packRounded (decide (a.1 < 0)) m k := by
            rw [roundRat_eq_packRounded_gen a.1 a.2 sn (Nat.ne_of_gt had) ha_ne
              (by rw [hE_eq]; change ¬ k + 52 ≥ 2047 - 1023; omega)
              (by rw [hE_eq]; change ¬ k + 52 < -(1023 + 52) - 1; omega), hK_eq, hq_eq]
          have hfin : (Fl.packRounded (decide (a.1 < 0)) m k : F64).isfinite = true := by
            unfold Fl.packRounded
            have hm_lt_53 : ¬ m ≥ 2 ^ (FTy.f64.fmt.sb + 1) := by change ¬ m ≥ 2 ^ 53; omega
            have hm_ge_52 : ¬ m < 2 ^ FTy.f64.fmt.sb := by change ¬ m < 2 ^ 52; omega
            have hnot_ov : ¬ k + FTy.f64.fmt.bias + FTy.f64.fmt.sb ≥ FTy.f64.fmt.emax := by
              change ¬ k + 1023 + 52 ≥ 2047; omega
            simp only [beq_iff_eq, hm0, ite_false, hm_lt_53, hm_ge_52, hnot_ov]
            have hexp_eq : (k + (FTy.f64.fmt.bias : Int) + (FTy.f64.fmt.sb : Int)).toNat = 2046 := by
              change (k + 1023 + 52).toNat = 2046; omega
            rw [hexp_eq]
            exact ofBits_2046_finite (decide (a.1 < 0)) m hm_ge hm
          have hval := packRounded_value_of_finite (decide (a.1 < 0)) m k
            (by change m ≤ 2 ^ 53; omega) (by change -1074 ≤ k; omega) (Or.inl (by change 2 ^ 52 ≤ m; omega)) hfin
          dsimp only at hval
          rw [← hpack_eq] at hfin hval
          refine ⟨hfin, ?_⟩
          have ha_sign : signedMantissa (decide (a.1 < 0)) m * (2 ^ k.toNat : Nat) = a.1 := by
            have h1 := signedMantissa_natAbs a.1
            rw [ha_parts.1, signedMantissa_mul] at h1
            exact h1
          rw [h0, Nat.pow_zero, Int.natCast_one, Int.mul_one, ha_sign] at hval
          rw [ha2_eq] at hval ⊢
          rw [Int.natCast_one, Int.mul_one]; exact hval
    change (Fl.roundRat n d s : F64).isfinite = true ∧ _
    rw [hrat, hsign_eq]
    refine ⟨hex.1, ?_⟩
    have h2 : (Fl.roundRat a.1 a.2 sn : F64).toRat.1 * (a.2 : Int) =
        a.1 * ((Fl.roundRat a.1 a.2 sn : F64).toRat.2 : Int) := hex.2
    apply Int.eq_of_mul_eq_mul_right (by omega : (a.2 : Int) ≠ 0)
    calc
      (Fl.roundRat a.1 a.2 sn : F64).toRat.1 * (d : Int) * (a.2 : Int) =
          ((Fl.roundRat a.1 a.2 sn : F64).toRat.1 * (a.2 : Int)) * (d : Int) := by ac_rfl
      _ = (a.1 * (d : Int)) * ((Fl.roundRat a.1 a.2 sn : F64).toRat.2 : Int) := by rw [h2]; ac_rfl
      _ = (n * (a.2 : Int)) * ((Fl.roundRat a.1 a.2 sn : F64).toRat.2 : Int) := by rw [← hcross]
      _ = n * ((Fl.roundRat a.1 a.2 sn : F64).toRat.2 : Int) * (a.2 : Int) := by ac_rfl

/-! ## Dyadic helpers for finite `F64` values -/

theorem toRat_scaled (x : F64) (hx : x.isfinite = true) :
    x.toRat.1 * (2 ^ (-decodedScale x).toNat : Nat) =
      signedMantissa x.signbit (decodedSignificand x) * (2 ^ (decodedScale x).toNat : Nat) * (x.toRat.2 : Int) := by
  have hdy := toRat_dyadic x hx
  have hp := dyadicPair_parts x.signbit (decodedSignificand x) (decodedScale x)
  have hnum : (dyadicPair x.signbit (decodedSignificand x) (decodedScale x)).1 =
      signedMantissa x.signbit (decodedSignificand x) * (2 ^ (decodedScale x).toNat : Nat) := by
    unfold dyadicPair; split
    · rfl
    · rename_i h; simp [show (decodedScale x).toNat = 0 by omega]
  rw [hdy, hnum, hp.2]

theorem toRat_on_coarser_scale (x : F64) (k : Int) (hx : x.isfinite = true)
    (hk : k ≤ decodedScale x) :
    x.toRat.1 * (2 ^ (-k).toNat : Nat) =
      signedMantissa x.signbit (decodedSignificand x * 2 ^ (decodedScale x - k).toNat) *
        (2 ^ k.toNat : Nat) * (x.toRat.2 : Int) := by
  have hbase := toRat_scaled x hx
  have h1 := Int.toNat_sub_toNat_neg (decodedScale x)
  have h2 := Int.toNat_sub_toNat_neg k
  have hexp : (decodedScale x).toNat + (-k).toNat =
      (decodedScale x - k).toNat + ((-decodedScale x).toNat + k.toNat) := by omega
  have hpow : (2 ^ (decodedScale x).toNat) * (2 ^ (-k).toNat) =
      (2 ^ (decodedScale x - k).toNat) * ((2 ^ (-decodedScale x).toNat) * (2 ^ k.toNat)) := by
    simp only [← Nat.pow_add, hexp]
  have hpowI : ((2 ^ (decodedScale x).toNat : Nat) : Int) * ((2 ^ (-k).toNat : Nat) : Int) =
      ((2 ^ (decodedScale x - k).toNat : Nat) : Int) *
        (((2 ^ (-decodedScale x).toNat : Nat) : Int) * ((2 ^ k.toNat : Nat) : Int)) := by
    simp only [← Int.natCast_mul, hpow]
  have hpos : (0 : Int) < ((2 ^ (-decodedScale x).toNat : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.two_pow_pos _)
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hpos)
  rw [signedMantissa_mul]
  calc
    x.toRat.1 * (2 ^ (-k).toNat : Nat) * (2 ^ (-decodedScale x).toNat : Nat) =
        (x.toRat.1 * (2 ^ (-decodedScale x).toNat : Nat)) * (2 ^ (-k).toNat : Nat) := by ac_rfl
    _ = signedMantissa x.signbit (decodedSignificand x) *
          (((2 ^ (decodedScale x).toNat : Nat) : Int) * ((2 ^ (-k).toNat : Nat) : Int)) * (x.toRat.2 : Int) := by
        rw [hbase]; ac_rfl
    _ = signedMantissa x.signbit (decodedSignificand x) *
          (((2 ^ (decodedScale x - k).toNat : Nat) : Int) *
            (((2 ^ (-decodedScale x).toNat : Nat) : Int) * ((2 ^ k.toNat : Nat) : Int))) * (x.toRat.2 : Int) := by
        rw [hpowI]
    _ = signedMantissa x.signbit (decodedSignificand x) * (2 ^ (decodedScale x - k).toNat : Nat) *
          (2 ^ k.toNat : Nat) * (x.toRat.2 : Int) * (2 ^ (-decodedScale x).toNat : Nat) := by ac_rfl

/-- If `x` and `y` both lie on grid `2^k` (`-1074 ≤ k ≤ 971`) and `|x + y| < 2^53 * 2^k`,
then `add_float x y` is finite and 100% exact. -/
theorem add_exact_on_grid (x y : F64) (k : Int)
    (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hkL : -1074 ≤ k) (hkU : k ≤ 971)
    (hkx : k ≤ decodedScale x) (hky : k ≤ decodedScale y)
    (hbound : (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int)).natAbs * 2 ^ (-k).toNat <
      (x.toRat.2 * y.toRat.2) * (2 ^ 53 * 2 ^ k.toNat)) :
    let r := add_float x y
    r.isfinite = true ∧
      r.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int) =
        (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int)) * (r.toRat.2 : Int) := by
  rw [add_float_eq x y hx hy]
  let mx := signedMantissa x.signbit (decodedSignificand x * 2 ^ (decodedScale x - k).toNat)
  let my := signedMantissa y.signbit (decodedSignificand y * 2 ^ (decodedScale y - k).toNat)
  let M := mx + my
  have hrx := toRat_on_coarser_scale x k hx hkx
  have hry := toRat_on_coarser_scale y k hy hky
  have hsum : (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int)) * (2 ^ (-k).toNat : Nat) =
      M * (2 ^ k.toNat : Nat) * ((x.toRat.2 * y.toRat.2 : Nat) : Int) := by
    simp only [M, Int.add_mul, Int.natCast_mul]
    calc
      x.toRat.1 * (y.toRat.2 : Int) * (2 ^ (-k).toNat : Nat) +
          y.toRat.1 * (x.toRat.2 : Int) * (2 ^ (-k).toNat : Nat) =
          (x.toRat.1 * (2 ^ (-k).toNat : Nat)) * (y.toRat.2 : Int) +
          (y.toRat.1 * (2 ^ (-k).toNat : Nat)) * (x.toRat.2 : Int) := by congr 1 <;> ac_rfl
      _ = mx * (2 ^ k.toNat : Nat) * ((x.toRat.2 : Int) * (y.toRat.2 : Int)) +
          my * (2 ^ k.toNat : Nat) * ((x.toRat.2 : Int) * (y.toRat.2 : Int)) := by
          rw [hrx, hry]; congr 1 <;> ac_rfl
  have hMlt : M.natAbs < 2 ^ 53 := by
    have ha := congrArg Int.natAbs hsum
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha
    rw [ha] at hbound
    have hL : M.natAbs * 2 ^ k.toNat * (x.toRat.2 * y.toRat.2) =
        M.natAbs * ((x.toRat.2 * y.toRat.2) * 2 ^ k.toNat) := by ac_rfl
    have hR : (x.toRat.2 * y.toRat.2) * (2 ^ 53 * 2 ^ k.toNat) =
        2 ^ 53 * ((x.toRat.2 * y.toRat.2) * 2 ^ k.toNat) := by ac_rfl
    rw [hL, hR] at hbound
    exact Nat.lt_of_mul_lt_mul_right hbound
  have hsm := RationalError.signedMantissa_natAbs M
  rw [← hsm] at hsum
  exact round64_dyadic_exact _ (x.toRat.2 * y.toRat.2) _ (decide (M < 0)) M.natAbs k
    (Nat.mul_pos (den_pos x hx) (den_pos y hy)) hMlt hkL hkU hsum

/-- Subtraction version of `add_exact_on_grid`. -/
theorem sub_exact_on_grid (x y : F64) (k : Int)
    (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hkL : -1074 ≤ k) (hkU : k ≤ 971)
    (hkx : k ≤ decodedScale x) (hky : k ≤ decodedScale y)
    (hbound : (x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int)).natAbs * 2 ^ (-k).toNat <
      (x.toRat.2 * y.toRat.2) * (2 ^ 53 * 2 ^ k.toNat)) :
    let r := sub_float x y
    r.isfinite = true ∧
      r.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int) =
        (x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int)) * (r.toRat.2 : Int) := by
  have hnf : y.neg.isfinite = true := by rw [DivisionZero.neg_finite .f64 y]; exact hy
  have hnr := RemainderSigned.neg_toRat .f64 y hy
  have hnd : decodedScale y.neg = decodedScale y := by
    unfold decodedScale; rw [(DivisionZero.neg_fields .f64 y).1]
  have hsub : sub_float x y = add_float x y.neg := by
    unfold sub_float jlSubFloat floatSub add_float jlAddFloat
    simp only [DivisionZero.finite_not_nan x hx, DivisionZero.finite_not_nan y hy,
      Bool.false_eq_true, ite_false]
  rw [hsub]
  have h := add_exact_on_grid x y.neg k hx hnf hkL hkU hkx (by rw [hnd]; exact hky) (by
    rw [hnr]; simpa only [Int.neg_mul, ← Int.sub_eq_add_neg] using hbound)
  rw [hnr] at h
  simpa only [Int.neg_mul, ← Int.sub_eq_add_neg] using h

/-- `x` bounded in magnitude by its binade: `2^52 * 2^k ≤ |x| < 2^53 * 2^k` for normal `x`. -/
theorem normal_bounds (x : F64) (hx : x.isfinite = true) (he : 0 < x.expField) :
    let k := decodedScale x
    x.toRat.2 * (2 ^ 52 * 2 ^ k.toNat) ≤ x.toRat.1.natAbs * 2 ^ (-k).toNat ∧
      x.toRat.1.natAbs * 2 ^ (-k).toNat < x.toRat.2 * (2 ^ 53 * 2 ^ k.toNat) := by
  have h := congrArg Int.natAbs (toRat_scaled x hx)
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
  have hsm : (signedMantissa x.signbit (decodedSignificand x)).natAbs = decodedSignificand x := by
    cases x.signbit <;> simp [signedMantissa]
  rw [hsm] at h
  have hlo : 2 ^ 52 ≤ decodedSignificand x := by
    unfold decodedSignificand; rw [ite_eq_right (by omega : x.expField ≠ 0)]
    change 2 ^ 52 ≤ x.frac + 2 ^ 52; omega
  have hhi : decodedSignificand x < 2 ^ 53 := (decodedSignificand_bounds x).1
  dsimp only
  rw [h]
  constructor
  · have := Nat.mul_le_mul_right (2 ^ (decodedScale x).toNat * x.toRat.2) hlo
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
  · have := Nat.mul_lt_mul_of_pos_right hhi (Nat.mul_pos (Nat.two_pow_pos (decodedScale x).toNat) (den_pos x hx))
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this

/-- Upper bound for any finite `x` (normal or subnormal): `|x| < 2^53 * 2^(decodedScale x)`. -/
theorem finite_scale_upper (x : F64) (hx : x.isfinite = true) :
    let k := decodedScale x
    x.toRat.1.natAbs * 2 ^ (-k).toNat < x.toRat.2 * (2 ^ 53 * 2 ^ k.toNat) := by
  have h := congrArg Int.natAbs (toRat_scaled x hx)
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
  have hsm : (signedMantissa x.signbit (decodedSignificand x)).natAbs = decodedSignificand x := by
    cases x.signbit <;> simp [signedMantissa]
  rw [hsm] at h
  have hhi : decodedSignificand x < 2 ^ 53 := (decodedSignificand_bounds x).1
  dsimp only
  rw [h]
  have := Nat.mul_lt_mul_of_pos_right hhi (Nat.mul_pos (Nat.two_pow_pos (decodedScale x).toNat) (den_pos x hx))
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this

/-- Scale monotonicity from `expField`: `x.expField ≤ y.expField → decodedScale x ≤ decodedScale y`. -/
theorem decodedScale_le_of_expField_le (x y : F64) (h : x.expField ≤ y.expField) :
    decodedScale x ≤ decodedScale y := by
  unfold decodedScale
  split <;> split <;> omega

theorem expField_le_of_mag_le (x y : F64) (h : x.magnitude ≤ y.magnitude) :
    x.expField ≤ y.expField := by
  have hx : x.expField = x.magnitude / 2 ^ 52 := by
    unfold Fl.expField Fl.magnitude; change (x.toBits / 2 ^ 52) % 2048 = (x.toBits % 2 ^ 63) / 2 ^ 52
    rw [show (2 : Nat) ^ 63 = 2 ^ 52 * 2048 by decide, Nat.mod_mul_right_div_self]
  have hy : y.expField = y.magnitude / 2 ^ 52 := by
    unfold Fl.expField Fl.magnitude; change (y.toBits / 2 ^ 52) % 2048 = (y.toBits % 2 ^ 63) / 2 ^ 52
    rw [show (2 : Nat) ^ 63 = 2 ^ 52 * 2048 by decide, Nat.mod_mul_right_div_self]
  rw [hx, hy]; exact Nat.div_le_div_right h

/-- Sterbenz's Lemma for `F64`: if `x` and `y` have the same sign and `|y|/2 ≤ |x| ≤ 2|y|`,
then `sub_float x y` is finite and 100% exact. -/
theorem sterbenz_sub_exact (x y : F64)
    (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hsign : (0 ≤ x.toRat.1 ∧ 0 ≤ y.toRat.1) ∨ (x.toRat.1 ≤ 0 ∧ y.toRat.1 ≤ 0))
    (hlo : y.toRat.1.natAbs * x.toRat.2 ≤ 2 * x.toRat.1.natAbs * y.toRat.2)
    (hhi : x.toRat.1.natAbs * y.toRat.2 ≤ 2 * y.toRat.1.natAbs * x.toRat.2) :
    let r := sub_float x y
    r.isfinite = true ∧
      r.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int) =
        (x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int)) * (r.toRat.2 : Int) := by
  let k := min (decodedScale x) (decodedScale y)
  have hkx : k ≤ decodedScale x := Int.min_le_left _ _
  have hky : k ≤ decodedScale y := Int.min_le_right _ _
  have hbx := decodedScale_bounds .f64 x hx
  have hby := decodedScale_bounds .f64 y hy
  have hkL : -1074 ≤ k := by
    change -1074 ≤ decodedScale x ∧ decodedScale x + 1023 + 52 < 2047 at hbx
    change -1074 ≤ decodedScale y ∧ decodedScale y + 1023 + 52 < 2047 at hby
    dsimp [k]; omega
  have hkU : k ≤ 971 := by
    change -1074 ≤ decodedScale x ∧ decodedScale x + 1023 + 52 < 2047 at hbx
    change -1074 ≤ decodedScale y ∧ decodedScale y + 1023 + 52 < 2047 at hby
    dsimp [k]; omega
  have hdiff : (x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int)).natAbs ≤
      min (x.toRat.1.natAbs * y.toRat.2) (y.toRat.1.natAbs * x.toRat.2) := by
    have hxy_sub : (x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int)).natAbs =
        if x.toRat.1.natAbs * y.toRat.2 ≥ y.toRat.1.natAbs * x.toRat.2 then
          x.toRat.1.natAbs * y.toRat.2 - y.toRat.1.natAbs * x.toRat.2
        else
          y.toRat.1.natAbs * x.toRat.2 - x.toRat.1.natAbs * y.toRat.2 := by
      rcases hsign with ⟨hx0, hy0⟩ | ⟨hx0, hy0⟩
      · have h1 : x.toRat.1 * (y.toRat.2 : Int) = ((x.toRat.1.natAbs * y.toRat.2 : Nat) : Int) := by
          rw [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg hx0]
        have h2 : y.toRat.1 * (x.toRat.2 : Int) = ((y.toRat.1.natAbs * x.toRat.2 : Nat) : Int) := by
          rw [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg hy0]
        rw [h1, h2]; split <;> omega
      · have h1 : x.toRat.1 * (y.toRat.2 : Int) = -((x.toRat.1.natAbs * y.toRat.2 : Nat) : Int) := by
          rw [Int.natCast_mul, Int.ofNat_natAbs_of_nonpos hx0, Int.neg_mul, Int.neg_neg]
        have h2 : y.toRat.1 * (x.toRat.2 : Int) = -((y.toRat.1.natAbs * x.toRat.2 : Nat) : Int) := by
          rw [Int.natCast_mul, Int.ofNat_natAbs_of_nonpos hy0, Int.neg_mul, Int.neg_neg]
        rw [h1, h2]; split <;> omega
    rw [Nat.mul_assoc] at hlo hhi
    rw [hxy_sub]; split <;> omega
  have hbound : (x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int)).natAbs * 2 ^ (-k).toNat <
      (x.toRat.2 * y.toRat.2) * (2 ^ 53 * 2 ^ k.toNat) := by
    by_cases hle : decodedScale x ≤ decodedScale y
    · have hk_eq : k = decodedScale x := by dsimp [k]; omega
      rw [hk_eq]
      have hux := finite_scale_upper x hx
      have h1 := Nat.mul_le_mul_right (2 ^ (-decodedScale x).toNat)
        (Nat.le_trans hdiff (Nat.min_le_left _ _))
      have h2 := Nat.mul_lt_mul_of_pos_right hux (den_pos y hy)
      have hL : x.toRat.1.natAbs * y.toRat.2 * 2 ^ (-decodedScale x).toNat =
          x.toRat.1.natAbs * 2 ^ (-decodedScale x).toNat * y.toRat.2 := by ac_rfl
      have hR : x.toRat.2 * (2 ^ 53 * 2 ^ (decodedScale x).toNat) * y.toRat.2 =
          (x.toRat.2 * y.toRat.2) * (2 ^ 53 * 2 ^ (decodedScale x).toNat) := by ac_rfl
      rw [hL] at h1; rw [hR] at h2
      exact Nat.lt_of_le_of_lt h1 h2
    · have hk_eq : k = decodedScale y := by dsimp [k]; omega
      rw [hk_eq]
      have huy := finite_scale_upper y hy
      have h1 := Nat.mul_le_mul_right (2 ^ (-decodedScale y).toNat)
        (Nat.le_trans hdiff (Nat.min_le_right _ _))
      have h2 := Nat.mul_lt_mul_of_pos_right huy (den_pos x hx)
      have hL : y.toRat.1.natAbs * x.toRat.2 * 2 ^ (-decodedScale y).toNat =
          y.toRat.1.natAbs * 2 ^ (-decodedScale y).toNat * x.toRat.2 := by ac_rfl
      have hR : y.toRat.2 * (2 ^ 53 * 2 ^ (decodedScale y).toNat) * x.toRat.2 =
          (x.toRat.2 * y.toRat.2) * (2 ^ 53 * 2 ^ (decodedScale y).toNat) := by ac_rfl
      rw [hL] at h1; rw [hR] at h2
      exact Nat.lt_of_le_of_lt h1 h2
  exact sub_exact_on_grid x y k hx hy hkL hkU hkx hky hbound

/-! ## Rounding monotonicity against a representable bound -/

/-- For finite `b` with `b.signbit = false` and `10 ≤ b.expField ≤ 2000`, if `|n/d| < 2^(kb + 53)`
and `n/d < b + 2^(kb - 1)`, then `Fl.roundRat n d s` is finite and `≤ b`. -/
theorem round64_le_of_lt_mid (n : Int) (d : Nat) (s : Bool) (b : F64)
    (hd : 0 < d) (hb : b.isfinite = true) (hbs : b.signbit = false)
    (hbeL : 10 ≤ b.expField) (hbeU : b.expField ≤ 2000)
    (hcap : n.natAbs * 2 ^ (-(decodedScale b + 53)).toNat < d * 2 ^ (decodedScale b + 53).toNat)
    (hlt : n * (b.toRat.2 : Int) * (2 ^ (1 - decodedScale b).toNat : Nat) <
      (b.toRat.1 * (2 ^ (1 - decodedScale b).toNat : Nat) +
        (b.toRat.2 : Int) * (2 ^ (decodedScale b - 1).toNat : Nat)) * (d : Int)) :
    let r : F64 := Fl.roundRat n d s
    r.isfinite = true ∧ r.toRat.1 * (b.toRat.2 : Int) ≤ b.toRat.1 * (r.toRat.2 : Int) := by
  let kb := decodedScale b
  have hkb_eq : kb = (b.expField : Int) - 1075 := by
    unfold kb decodedScale; rw [ite_eq_right (by omega : b.expField ≠ 0)]
    change (b.expField : Int) - 1023 - 52 = _; omega
  have herr := round64_err_int n d s (kb + 53) hd (by omega) (by omega) hcap
  let r : F64 := Fl.roundRat n d s
  change r.isfinite = true ∧ r.toRat.1 * (b.toRat.2 : Int) ≤ b.toRat.1 * (r.toRat.2 : Int)
  refine ⟨herr.1, ?_⟩
  by_cases hle : r.toRat.1 * (b.toRat.2 : Int) ≤ b.toRat.1 * (r.toRat.2 : Int)
  · exact hle
  · exfalso
    have hgt : b.toRat.1 * (r.toRat.2 : Int) < r.toRat.1 * (b.toRat.2 : Int) := by omega
    have hbn : 0 ≤ b.toRat.1 := (finite_numerator_sign b hb).1 hbs
    have hdn : (0 : Int) < d := Int.natCast_pos.mpr hd
    have hdb : (0 : Int) < b.toRat.2 := Int.natCast_pos.mpr (den_pos b hb)
    have hdr : (0 : Int) < r.toRat.2 := Int.natCast_pos.mpr (den_pos r herr.1)
    have hrn : 0 < r.toRat.1 := by
      have h1 : 0 ≤ b.toRat.1 * (r.toRat.2 : Int) := Int.mul_nonneg hbn (Int.le_of_lt hdr)
      have h2 : 0 < r.toRat.1 * (b.toRat.2 : Int) := by omega
      by_cases hp : 0 < r.toRat.1
      · exact hp
      · exfalso; have := Int.mul_nonpos_of_nonpos_of_nonneg (show r.toRat.1 ≤ 0 by omega) (Int.le_of_lt hdb); omega
    have hrs : r.signbit = false := by
      cases hs : r.signbit
      · rfl
      · exfalso; have := (finite_numerator_sign r herr.1).2 hs; omega
    have hbm_lt : b.magnitude < r.magnitude := by
      by_cases hle_m : r.magnitude ≤ b.magnitude
      · exfalso
        have hm := magnitude_rat_le .f64 r b herr.1 hb hle_m
        have hmI := Int.ofNat_le.mpr hm
        simp only [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hrn),
          Int.ofNat_natAbs_of_nonneg hbn] at hmI
        omega
      · omega
    have hkr : kb ≤ decodedScale r :=
      decodedScale_le_of_expField_le b r (expField_le_of_mag_le b r (Nat.le_of_lt hbm_lt))
    -- Both `r` and `b` are integer multiples of `2^kb`, so `r - b ≥ 2^kb`!
    have hrb_scale := toRat_on_coarser_scale r kb herr.1 hkr
    have hbb_scale := toRat_scaled b hb
    let mr := signedMantissa r.signbit (decodedSignificand r * 2 ^ (decodedScale r - kb).toNat)
    let mb := signedMantissa b.signbit (decodedSignificand b)
    have hdiff_grid : (r.toRat.1 * (b.toRat.2 : Int) - b.toRat.1 * (r.toRat.2 : Int)) * (2 ^ (-kb).toNat : Nat) =
        (mr - mb) * (2 ^ kb.toNat : Nat) * ((r.toRat.2 * b.toRat.2 : Nat) : Int) := by
      simp only [Int.sub_mul, Int.natCast_mul]
      calc
        r.toRat.1 * (b.toRat.2 : Int) * (2 ^ (-kb).toNat : Nat) -
            b.toRat.1 * (r.toRat.2 : Int) * (2 ^ (-kb).toNat : Nat) =
            (r.toRat.1 * (2 ^ (-kb).toNat : Nat)) * (b.toRat.2 : Int) -
            (b.toRat.1 * (2 ^ (-kb).toNat : Nat)) * (r.toRat.2 : Int) := by congr 1 <;> ac_rfl
        _ = mr * (2 ^ kb.toNat : Nat) * ((r.toRat.2 : Int) * (b.toRat.2 : Int)) -
            mb * (2 ^ kb.toNat : Nat) * ((r.toRat.2 : Int) * (b.toRat.2 : Int)) := by
            rw [hrb_scale, hbb_scale]; congr 1 <;> ac_rfl
    have hmr_gt : 1 ≤ mr - mb := by
      have hp1 : 0 < (r.toRat.1 * (b.toRat.2 : Int) - b.toRat.1 * (r.toRat.2 : Int)) * (2 ^ (-kb).toNat : Nat) :=
        Int.mul_pos (by omega) (Int.natCast_pos.mpr (Nat.two_pow_pos _))
      rw [hdiff_grid] at hp1
      have hp2 : (0 : Int) < (2 ^ kb.toNat : Nat) * ((r.toRat.2 * b.toRat.2 : Nat) : Int) :=
        Int.mul_pos (Int.natCast_pos.mpr (Nat.two_pow_pos _)) (Int.natCast_pos.mpr (Nat.mul_pos (den_pos r herr.1) (den_pos b hb)))
      rw [Int.mul_assoc] at hp1
      by_cases hge : 1 ≤ mr - mb
      · exact hge
      · exfalso; have := Int.mul_nonpos_of_nonpos_of_nonneg (show mr - mb ≤ 0 by omega) (Int.le_of_lt hp2); omega
    -- Hence `r - b ≥ 2^kb`, while `n/d - b < 2^(kb-1)`, so `r - n/d > 2^(kb-1)`, contradicting `herr.2`!
    have hrb_ge : ((r.toRat.2 * b.toRat.2 : Nat) : Int) * (2 ^ kb.toNat : Nat) ≤
        (r.toRat.1 * (b.toRat.2 : Int) - b.toRat.1 * (r.toRat.2 : Int)) * (2 ^ (-kb).toNat : Nat) := by
      rw [hdiff_grid]
      have h1 := Int.mul_le_mul_of_nonneg_right hmr_gt
        (Int.mul_nonneg (Int.natCast_nonneg (2 ^ kb.toNat)) (Int.natCast_nonneg (r.toRat.2 * b.toRat.2)))
      rw [Int.one_mul, ← Int.mul_assoc] at h1
      simpa only [Int.mul_comm ((2 ^ kb.toNat : Nat) : Int) ((r.toRat.2 * b.toRat.2 : Nat) : Int)] using h1
    -- From `herr.2`: `|r - n/d| * 2^(1 - kb).toNat ≤ d * r.2 * 2^(kb - 1).toNat`
    have he2 : (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)) * (2 ^ (1 - kb).toNat : Nat) ≤
        (d : Int) * (r.toRat.2 : Int) * (2 ^ (kb - 1).toNat : Nat) := by
      have h := Int.ofNat_le.mpr herr.2
      have heq1 : (54 - (kb + 53)).toNat = (1 - kb).toNat := by congr 1; omega
      have heq2 : (kb + 53 - 54).toNat = (kb - 1).toNat := by congr 1; omega
      rw [heq1, heq2] at h
      simp only [Int.natCast_mul] at h
      have habs : r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int) ≤
          ((r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs : Int) := by omega
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_right habs (Int.natCast_nonneg _)) h
    -- Multiply `hrb_ge` by `d`, scale `kb` vs `kb - 1`, and contradict `hlt` + `he2`!
    have hpk1 : ((kb - 1).toNat : Int) - ((1 - kb).toNat : Int) = kb - 1 := by omega
    have hpk0 : (kb.toNat : Int) - ((-kb).toNat : Int) = kb := Int.toNat_sub_toNat_neg kb
    have hexp_eq : (1 - kb).toNat + kb.toNat = (kb - 1).toNat + 1 + (-kb).toNat := by omega
    have hpow_eq : ((2 ^ (1 - kb).toNat : Nat) : Int) * ((2 ^ kb.toNat : Nat) : Int) =
        2 * ((2 ^ (kb - 1).toNat : Nat) : Int) * ((2 ^ (-kb).toNat : Nat) : Int) := by
      simp only [← Int.natCast_mul]
      have hN : 2 ^ (1 - kb).toNat * 2 ^ kb.toNat = 2 * 2 ^ (kb - 1).toNat * 2 ^ (-kb).toNat := by
        rw [← Nat.pow_add, hexp_eq, Nat.pow_add, Nat.pow_succ]; ac_rfl
      rw [hN]; simp only [Int.natCast_mul]; rfl
    -- Clear `2^(-kb).toNat` on `hlt` and `he2`, and `2^(1-kb).toNat` on `hrb_ge`!
    have h1 := Int.mul_lt_mul_of_pos_right hlt (Int.mul_pos hdr (Int.natCast_pos.mpr (Nat.two_pow_pos (-kb).toNat)))
    have h2 := Int.mul_le_mul_of_nonneg_right he2 (Int.mul_nonneg (Int.le_of_lt hdb) (Int.natCast_nonneg (2 ^ (-kb).toNat)))
    have h3 := Int.mul_le_mul_of_nonneg_right hrb_ge (Int.mul_nonneg (Int.le_of_lt hdn) (Int.natCast_nonneg (2 ^ (1 - kb).toNat)))
    have hA : (r.toRat.1 * (b.toRat.2 : Int) - b.toRat.1 * (r.toRat.2 : Int)) * (2 ^ (-kb).toNat : Nat) *
        ((d : Int) * (2 ^ (1 - kb).toNat : Nat)) =
        (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)) * (2 ^ (1 - kb).toNat : Nat) * ((b.toRat.2 : Int) * (2 ^ (-kb).toNat : Nat)) +
        (n * (b.toRat.2 : Int) * (2 ^ (1 - kb).toNat : Nat) - b.toRat.1 * (2 ^ (1 - kb).toNat : Nat) * (d : Int)) *
          ((r.toRat.2 : Int) * (2 ^ (-kb).toNat : Nat)) := by
      simp only [Int.sub_mul, Int.mul_sub]
      have t1 : r.toRat.1 * (b.toRat.2 : Int) * (2 ^ (-kb).toNat : Nat) * ((d : Int) * (2 ^ (1 - kb).toNat : Nat)) =
          r.toRat.1 * (d : Int) * (2 ^ (1 - kb).toNat : Nat) * ((b.toRat.2 : Int) * (2 ^ (-kb).toNat : Nat)) := by ac_rfl
      have t2 : n * (r.toRat.2 : Int) * (2 ^ (1 - kb).toNat : Nat) * ((b.toRat.2 : Int) * (2 ^ (-kb).toNat : Nat)) =
          n * (b.toRat.2 : Int) * (2 ^ (1 - kb).toNat : Nat) * ((r.toRat.2 : Int) * (2 ^ (-kb).toNat : Nat)) := by ac_rfl
      have t3 : b.toRat.1 * (r.toRat.2 : Int) * (2 ^ (-kb).toNat : Nat) * ((d : Int) * (2 ^ (1 - kb).toNat : Nat)) =
          b.toRat.1 * (2 ^ (1 - kb).toNat : Nat) * (d : Int) * ((r.toRat.2 : Int) * (2 ^ (-kb).toNat : Nat)) := by ac_rfl
      rw [t1, t2, t3]; omega
    have hB : ((r.toRat.2 * b.toRat.2 : Nat) : Int) * (2 ^ kb.toNat : Nat) * ((d : Int) * (2 ^ (1 - kb).toNat : Nat)) =
        2 * ((d : Int) * (r.toRat.2 : Int) * (2 ^ (kb - 1).toNat : Nat) * ((b.toRat.2 : Int) * (2 ^ (-kb).toNat : Nat))) := by
      simp only [Int.natCast_mul]
      calc
        _ = (d : Int) * (r.toRat.2 : Int) * (b.toRat.2 : Int) *
              (((2 ^ (1 - kb).toNat : Nat) : Int) * ((2 ^ kb.toNat : Nat) : Int)) := by ac_rfl
        _ = (d : Int) * (r.toRat.2 : Int) * (b.toRat.2 : Int) *
              (2 * ((2 ^ (kb - 1).toNat : Nat) : Int) * ((2 ^ (-kb).toNat : Nat) : Int)) := by rw [hpow_eq]
        _ = _ := by ac_rfl
    have hC : (b.toRat.2 : Int) * (2 ^ (kb - 1).toNat : Nat) * (d : Int) * ((r.toRat.2 : Int) * (2 ^ (-kb).toNat : Nat)) =
        (d : Int) * (r.toRat.2 : Int) * (2 ^ (kb - 1).toNat : Nat) * ((b.toRat.2 : Int) * (2 ^ (-kb).toNat : Nat)) := by ac_rfl
    rw [Int.add_mul, Int.add_mul] at h1
    rw [show decodedScale b = kb from rfl] at h1
    rw [hC] at h1
    rw [hA, hB] at h3
    rw [Int.sub_mul (n * (b.toRat.2 : Int) * (2 ^ (1 - kb).toNat : Nat))
      (b.toRat.1 * (2 ^ (1 - kb).toNat : Nat) * (d : Int))
      ((r.toRat.2 : Int) * (2 ^ (-kb).toNat : Nat))] at h3
    omega

/-- Negated mirror of `round64_le_of_lt_mid`: for negative `b` (`b.signbit = true`,
`10 ≤ b.expField ≤ 2000`), if `|n/d| < 2^(kb + 53)` and `b - 2^(kb - 1) < n/d`, then `b ≤ Fl.roundRat n d s`. -/
theorem round64_ge_of_gt_mid (n : Int) (d : Nat) (s : Bool) (b : F64)
    (hd : 0 < d) (hb : b.isfinite = true) (hbs : b.signbit = true)
    (hbeL : 10 ≤ b.expField) (hbeU : b.expField ≤ 2000)
    (hcap : n.natAbs * 2 ^ (-(decodedScale b + 53)).toNat < d * 2 ^ (decodedScale b + 53).toNat)
    (hgt : (b.toRat.1 * (2 ^ (1 - decodedScale b).toNat : Nat) -
        (b.toRat.2 : Int) * (2 ^ (decodedScale b - 1).toNat : Nat)) * (d : Int) <
      n * (b.toRat.2 : Int) * (2 ^ (1 - decodedScale b).toNat : Nat)) :
    let r : F64 := Fl.roundRat n d s
    r.isfinite = true ∧ b.toRat.1 * (r.toRat.2 : Int) ≤ r.toRat.1 * (b.toRat.2 : Int) := by
  have hnb_fin : b.neg.isfinite = true := by rw [DivisionZero.neg_finite .f64 b]; exact hb
  have hnb_s : b.neg.signbit = false := by rw [RemainderSigned.neg_signbit, hbs]; rfl
  have hnb_e : b.neg.expField = b.expField := (DivisionZero.neg_fields .f64 b).1
  have hnb_sc : decodedScale b.neg = decodedScale b := by unfold decodedScale; rw [hnb_e]
  have hnb_r := RemainderSigned.neg_toRat .f64 b hb
  have hres := round64_le_of_lt_mid (-n) d (!s) b.neg hd hnb_fin hnb_s
    (by rw [hnb_e]; exact hbeL) (by rw [hnb_e]; exact hbeU)
    (by rw [Int.natAbs_neg, hnb_sc]; exact hcap)
    (by
      rw [hnb_r, hnb_sc]; dsimp only
      simp only [Int.neg_mul, Int.sub_mul, Int.add_mul] at hgt ⊢
      omega)
  have hneg_rr : (Fl.roundRat (-n) d (!s) : F64) = (Fl.roundRat n d s : F64).neg := by
    by_cases hn0 : n = 0
    · subst n; simp only [Int.neg_zero, Fl.roundRat, beq_iff_eq, Nat.ne_of_gt hd, ite_false, ite_true]
      cases s <;> decide
    · have hne : -n ≠ 0 := by omega
      have hne_lt : decide (-n < 0) = !decide (n < 0) := by
        by_cases h : n < 0 <;> simp [h, show ¬ (-n < 0) ↔ 0 ≤ -n by omega] <;> omega
      have hfl : Fl.floorLog2Rat (-n).natAbs d = Fl.floorLog2Rat n.natAbs d := by rw [Int.natAbs_neg]
      simp only [Fl.roundRat, beq_iff_eq, Nat.ne_of_gt hd, hn0, hne, ite_false, Int.natAbs_neg, hne_lt]
      split
      · cases decide (n < 0) <;> decide
      · split
        · cases decide (n < 0) <;> decide
        · let q := roundedPayload n.natAbs d (roundingScale double n d)
          let k := roundingScale double n d
          change Fl.packRounded (!decide (n < 0)) q k = (Fl.packRounded (decide (n < 0)) q k : F64).neg
          by_cases hq0 : q = 0
          · simp only [Fl.packRounded, beq_iff_eq, hq0, ite_true]
            cases decide (n < 0) <;> decide
          · unfold Fl.packRounded
            simp only [beq_iff_eq, hq0, ite_false]
            let m0 := if q ≥ 2 ^ (double.sb + 1) then q / 2 else q
            let p := if q ≥ 2 ^ (double.sb + 1) then k + 1 else k
            change (if p + double.bias + double.sb ≥ double.emax then Fl.inf (!decide (n < 0))
              else Fl.ofBits ((if (!decide (n < 0)) = true then 2 ^ (double.eb + double.sb) else 0) +
                if m0 < 2 ^ double.sb then m0 else (p + double.bias + double.sb).toNat * 2 ^ double.sb + (m0 - 2 ^ double.sb))) =
              (if p + double.bias + double.sb ≥ double.emax then Fl.inf (decide (n < 0))
              else Fl.ofBits ((if decide (n < 0) = true then 2 ^ (double.eb + double.sb) else 0) +
                if m0 < 2 ^ double.sb then m0 else (p + double.bias + double.sb).toNat * 2 ^ double.sb + (m0 - 2 ^ double.sb))).neg
            by_cases hov : p + double.bias + double.sb ≥ double.emax
            · simp only [hov, ite_true]; cases decide (n < 0) <;> decide
            · simp only [hov, ite_false]
              have hpay_lt : (if m0 < 2 ^ double.sb then m0
                  else (p + double.bias + double.sb).toNat * 2 ^ double.sb + (m0 - 2 ^ double.sb)) < 2 ^ (double.eb + double.sb) := by
                have hq_le : q ≤ 2 ^ (double.sb + 1) :=
                  scaled_roundQuotient_bound n.natAbs d double.sb k hd (by unfold k roundingScale; omega)
                have hm0_lt : m0 < 2 ^ (double.sb + 1) := by
                  dsimp [m0]; split
                  · have : q = 2 ^ (double.sb + 1) := by omega
                    rw [this]; decide
                  · omega
                split
                · exact Nat.lt_trans (by assumption) (by decide)
                · have hexp_le : (p + double.bias + double.sb).toNat ≤ 2046 := by
                    change (p + 1023 + 52).toNat ≤ 2046
                    have : p + 1023 + 52 < 2047 := by
                      change ¬ p + 1023 + 52 ≥ 2047 at hov; omega
                    omega
                  have h1 : (p + double.bias + double.sb).toNat * 2 ^ 52 + (m0 - 2 ^ 52) < 2047 * 2 ^ 52 := by
                    have h2 : m0 - 2 ^ 52 < 2 ^ 52 := by change m0 < 2 ^ 53 at hm0_lt; omega
                    have h3 := Nat.mul_le_mul_right (2 ^ 52) hexp_le
                    omega
                  exact Nat.lt_trans h1 (by decide)
              generalize (if m0 < 2 ^ double.sb then m0
                else (p + double.bias + double.sb).toNat * 2 ^ double.sb + (m0 - 2 ^ double.sb)) = pay at hpay_lt ⊢
              apply f64_ext
              unfold Fl.neg Fl.signbit Fl.ofBits Fl.toBits
              have hW : 2 ^ double.width = 2 * 2 ^ (double.eb + double.sb) := by decide
              cases decide (n < 0)
              · simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Nat.zero_add, FTy.fmt]
                have hlt : ¬ pay % 2 ^ double.width ≥ 2 ^ (double.eb + double.sb) := by
                  rw [Nat.mod_eq_of_lt (by omega : pay < 2 ^ double.width)]; omega
                simp only [decide_eq_false hlt, Bool.false_eq_true, ite_false]
                change (2 ^ (double.eb + double.sb) + pay) % 2 ^ double.width =
                  (pay % 2 ^ double.width + 2 ^ (double.eb + double.sb)) % 2 ^ double.width
                rw [Nat.mod_eq_of_lt (by omega : pay < 2 ^ double.width), Nat.add_comm]
              · simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.zero_add, FTy.fmt]
                have hge : (2 ^ (double.eb + double.sb) + pay) % 2 ^ double.width ≥ 2 ^ (double.eb + double.sb) := by
                  rw [Nat.mod_eq_of_lt (by omega : 2 ^ (double.eb + double.sb) + pay < 2 ^ double.width)]; omega
                simp only [decide_eq_true hge, ite_true]
                change pay % 2 ^ double.width =
                  ((2 ^ (double.eb + double.sb) + pay) % 2 ^ double.width - 2 ^ (double.eb + double.sb)) % 2 ^ double.width
                rw [Nat.mod_eq_of_lt (by omega : 2 ^ (double.eb + double.sb) + pay < 2 ^ double.width), Nat.add_sub_cancel_left]
  have hfin : (Fl.roundRat n d s : F64).isfinite = true := by
    have h1 := hres.1; rw [hneg_rr, DivisionZero.neg_finite .f64] at h1; exact h1
  refine ⟨hfin, ?_⟩
  have h2 := hres.2
  rw [hneg_rr, RemainderSigned.neg_toRat .f64 _ hfin, hnb_r] at h2
  dsimp only at h2
  rw [Int.neg_mul, Int.neg_mul] at h2
  omega

/-- Exact monotonicity of rounding against a nonnegative representable float `b`:
if `n/d ≤ b`, then `Fl.roundRat n d s ≤ b`. -/
theorem round64_le_of_rat_le (n : Int) (d : Nat) (s : Bool) (b : F64)
    (hd : 0 < d) (hb : b.isfinite = true) (hbs : b.signbit = false)
    (hbeL : 10 ≤ b.expField) (hbeU : b.expField ≤ 2000)
    (hcap : n.natAbs * 2 ^ (-(decodedScale b + 53)).toNat < d * 2 ^ (decodedScale b + 53).toNat)
    (hle : n * (b.toRat.2 : Int) ≤ b.toRat.1 * (d : Int)) :
    let r : F64 := Fl.roundRat n d s
    r.isfinite = true ∧ r.toRat.1 * (b.toRat.2 : Int) ≤ b.toRat.1 * (r.toRat.2 : Int) := by
  apply round64_le_of_lt_mid n d s b hd hb hbs hbeL hbeU hcap
  have h1 := Int.mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg (2 ^ (1 - decodedScale b).toNat))
  rw [Int.mul_right_comm b.toRat.1 (d : Int)] at h1
  have hpos : (0 : Int) < (b.toRat.2 : Int) * (2 ^ (decodedScale b - 1).toNat : Nat) * (d : Int) :=
    Int.mul_pos (Int.mul_pos (Int.natCast_pos.mpr (den_pos b hb)) (Int.natCast_pos.mpr (Nat.two_pow_pos _)))
      (Int.natCast_pos.mpr hd)
  rw [Int.add_mul]; omega

/-- Exact monotonicity of rounding against a nonpositive representable float `b`:
if `b ≤ n/d`, then `b ≤ Fl.roundRat n d s`. -/
theorem round64_ge_of_rat_ge (n : Int) (d : Nat) (s : Bool) (b : F64)
    (hd : 0 < d) (hb : b.isfinite = true) (hbs : b.signbit = true)
    (hbeL : 10 ≤ b.expField) (hbeU : b.expField ≤ 2000)
    (hcap : n.natAbs * 2 ^ (-(decodedScale b + 53)).toNat < d * 2 ^ (decodedScale b + 53).toNat)
    (hge : b.toRat.1 * (d : Int) ≤ n * (b.toRat.2 : Int)) :
    let r : F64 := Fl.roundRat n d s
    r.isfinite = true ∧ b.toRat.1 * (r.toRat.2 : Int) ≤ r.toRat.1 * (b.toRat.2 : Int) := by
  apply round64_ge_of_gt_mid n d s b hd hb hbs hbeL hbeU hcap
  have h1 := Int.mul_le_mul_of_nonneg_right hge (Int.natCast_nonneg (2 ^ (1 - decodedScale b).toNat))
  rw [Int.mul_right_comm b.toRat.1 (d : Int)] at h1
  have hpos : (0 : Int) < (b.toRat.2 : Int) * (2 ^ (decodedScale b - 1).toNat : Nat) * (d : Int) :=
    Int.mul_pos (Int.mul_pos (Int.natCast_pos.mpr (den_pos b hb)) (Int.natCast_pos.mpr (Nat.two_pow_pos _)))
      (Int.natCast_pos.mpr hd)
  rw [Int.sub_mul]; omega

/-! ## Dekker's `FastTwoSum` (exact error-free transformation) -/

/-- For normal `a` (`100 ≤ a.expField ≤ 2000`) and finite `b` with `b.magnitude ≤ a.magnitude`:
`r = fl(a + b)` is finite, `t = fl(a - r) = a - r` is exact, and `e = fl(t + b) = (a + b) - r` is exact. -/
theorem fastTwoSum_exact (a b : F64)
    (ha : a.isfinite = true) (hb : b.isfinite = true)
    (haeL : 100 ≤ a.expField) (haeU : a.expField ≤ 2000)
    (hmag : b.magnitude ≤ a.magnitude) :
    let r := add_float a b
    let t := sub_float a r
    let e := add_float t b
    r.isfinite = true ∧ t.isfinite = true ∧ e.isfinite = true ∧
      t.toRat.1 * ((a.toRat.2 * r.toRat.2 : Nat) : Int) =
        (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)) * (t.toRat.2 : Int) ∧
      (r.toRat.1 * (e.toRat.2 : Int) + e.toRat.1 * (r.toRat.2 : Int)) * ((a.toRat.2 * b.toRat.2 : Nat) : Int) =
        (a.toRat.1 * (b.toRat.2 : Int) + b.toRat.1 * (a.toRat.2 : Int)) * ((r.toRat.2 * e.toRat.2 : Nat) : Int) := by
  let r := add_float a b
  let t := sub_float a r
  let e := add_float t b
  let ka := decodedScale a
  have hka_eq : ka = (a.expField : Int) - 1075 := by
    unfold ka decodedScale; rw [ite_eq_right (by omega : a.expField ≠ 0)]
    change (a.expField : Int) - 1023 - 52 = _; omega
  have hda := den_pos a ha
  have hdb := den_pos b hb
  have hdab := Nat.mul_pos hda hdb
  have hab_rat := magnitude_rat_le .f64 b a hb ha hmag
  have hanb := normal_bounds a ha (by omega)
  -- `|a + b| ≤ 2 * |a| < 2^54 * 2^ka`
  let S := a.toRat.1 * (b.toRat.2 : Int) + b.toRat.1 * (a.toRat.2 : Int)
  let D := a.toRat.2 * b.toRat.2
  have hS_le_2a : S.natAbs ≤ 2 * a.toRat.1.natAbs * b.toRat.2 := by
    have htri := Int.natAbs_add_le (a.toRat.1 * (b.toRat.2 : Int)) (b.toRat.1 * (a.toRat.2 : Int))
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
    rw [Nat.mul_assoc]; omega
  have hS_lt_54 : S.natAbs * 2 ^ (-(ka + 54)).toNat < D * 2 ^ (ka + 54).toNat := by
    have h1 := Nat.mul_le_mul_right (2 ^ (-ka).toNat) hS_le_2a
    have h2 : (2 * a.toRat.1.natAbs * b.toRat.2) * 2 ^ (-ka).toNat <
        D * (2 ^ 54 * 2 ^ ka.toNat) := by
      have hA : (2 * a.toRat.1.natAbs * b.toRat.2) * 2 ^ (-ka).toNat =
          (a.toRat.1.natAbs * 2 ^ (-ka).toNat) * (2 * b.toRat.2) := by ac_rfl
      have hB : D * (2 ^ 54 * 2 ^ ka.toNat) =
          (a.toRat.2 * (2 ^ 53 * 2 ^ ka.toNat)) * (2 * b.toRat.2) := by
        dsimp only [D]; rw [Nat.pow_succ]; ac_rfl
      rw [hA, hB]; exact Nat.mul_lt_mul_of_pos_right hanb.2 (Nat.mul_pos (by decide) hdb)
    have hlt := Nat.lt_of_le_of_lt h1 h2
    have hp1 := Int.toNat_sub_toNat_neg ka
    have hp2 := Int.toNat_sub_toNat_neg (ka + 54)
    have hexp : (-(ka + 54)).toNat + ka.toNat + 54 = (-ka).toNat + (ka + 54).toNat := by omega
    have hmul := Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos (-(ka + 54)).toNat)
    have hL : S.natAbs * 2 ^ (-ka).toNat * 2 ^ (-(ka + 54)).toNat =
        (S.natAbs * 2 ^ (-(ka + 54)).toNat) * 2 ^ (-ka).toNat := by ac_rfl
    have hR : D * (2 ^ 54 * 2 ^ ka.toNat) * 2 ^ (-(ka + 54)).toNat =
        (D * 2 ^ (ka + 54).toNat) * 2 ^ (-ka).toNat := by
      have : 2 ^ 54 * 2 ^ ka.toNat * 2 ^ (-(ka + 54)).toNat = 2 ^ ((ka + 54).toNat) * 2 ^ (-ka).toNat := by
        rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      calc
        D * (2 ^ 54 * 2 ^ ka.toNat) * 2 ^ (-(ka + 54)).toNat = D * (2 ^ 54 * 2 ^ ka.toNat * 2 ^ (-(ka + 54)).toNat) := by ac_rfl
        _ = D * (2 ^ (ka + 54).toNat * 2 ^ (-ka).toNat) := by rw [this]
        _ = _ := by ac_rfl
    rw [hL, hR] at hmul
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hr_eq : r = Fl.roundRat S D (a.signbit && b.signbit) := add_float_eq a b ha hb
  have hr_err54 := round64_err_int S D (a.signbit && b.signbit) (ka + 54) hdab (by omega) (by omega) hS_lt_54
  have hr_fin : r.isfinite = true := by rw [hr_eq]; exact hr_err54.1
  have hdr := den_pos r hr_fin
  -- Helper: once we have `ht_ex` (exactness of `t = a - r`) and `he_ex` (exactness of `e = t + b`),
  -- combine them to get `(r + e) = (a + b)`!
  have combine :
      t.isfinite = true → e.isfinite = true →
      t.toRat.1 * ((a.toRat.2 * r.toRat.2 : Nat) : Int) =
        (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)) * (t.toRat.2 : Int) →
      e.toRat.1 * ((t.toRat.2 * b.toRat.2 : Nat) : Int) =
        (t.toRat.1 * (b.toRat.2 : Int) + b.toRat.1 * (t.toRat.2 : Int)) * (e.toRat.2 : Int) →
      (r.toRat.1 * (e.toRat.2 : Int) + e.toRat.1 * (r.toRat.2 : Int)) * ((a.toRat.2 * b.toRat.2 : Nat) : Int) =
        (a.toRat.1 * (b.toRat.2 : Int) + b.toRat.1 * (a.toRat.2 : Int)) * ((r.toRat.2 * e.toRat.2 : Nat) : Int) := by
    intro ht_f _ ht_ex he_ex
    have hdt := Int.natCast_pos.mpr (den_pos t ht_f)
    apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hdt)
    simp only [Int.natCast_mul] at ht_ex he_ex ⊢
    calc
      (r.toRat.1 * (e.toRat.2 : Int) + e.toRat.1 * (r.toRat.2 : Int)) * ((a.toRat.2 : Int) * (b.toRat.2 : Int)) * (t.toRat.2 : Int) =
          r.toRat.1 * (e.toRat.2 : Int) * (a.toRat.2 : Int) * (b.toRat.2 : Int) * (t.toRat.2 : Int) +
          (e.toRat.1 * ((t.toRat.2 : Int) * (b.toRat.2 : Int))) * ((r.toRat.2 : Int) * (a.toRat.2 : Int)) := by
            rw [Int.add_mul, Int.add_mul]; congr 1 <;> ac_rfl
      _ = r.toRat.1 * (e.toRat.2 : Int) * (a.toRat.2 : Int) * (b.toRat.2 : Int) * (t.toRat.2 : Int) +
          ((t.toRat.1 * (b.toRat.2 : Int) + b.toRat.1 * (t.toRat.2 : Int)) * (e.toRat.2 : Int)) * ((r.toRat.2 : Int) * (a.toRat.2 : Int)) := by
            rw [he_ex]
      _ = r.toRat.1 * (e.toRat.2 : Int) * (a.toRat.2 : Int) * (b.toRat.2 : Int) * (t.toRat.2 : Int) +
          (t.toRat.1 * ((a.toRat.2 : Int) * (r.toRat.2 : Int))) * ((b.toRat.2 : Int) * (e.toRat.2 : Int)) +
          b.toRat.1 * (a.toRat.2 : Int) * ((r.toRat.2 : Int) * (e.toRat.2 : Int)) * (t.toRat.2 : Int) := by
            rw [Int.add_mul, Int.add_mul]; have h1 : t.toRat.1 * (b.toRat.2 : Int) * (e.toRat.2 : Int) * ((r.toRat.2 : Int) * (a.toRat.2 : Int)) =
              t.toRat.1 * ((a.toRat.2 : Int) * (r.toRat.2 : Int)) * ((b.toRat.2 : Int) * (e.toRat.2 : Int)) := by ac_rfl
            have h2 : b.toRat.1 * (t.toRat.2 : Int) * (e.toRat.2 : Int) * ((r.toRat.2 : Int) * (a.toRat.2 : Int)) =
              b.toRat.1 * (a.toRat.2 : Int) * ((r.toRat.2 : Int) * (e.toRat.2 : Int)) * (t.toRat.2 : Int) := by ac_rfl
            rw [h1, h2, Int.add_assoc]
      _ = r.toRat.1 * (e.toRat.2 : Int) * (a.toRat.2 : Int) * (b.toRat.2 : Int) * (t.toRat.2 : Int) +
          ((a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)) * (t.toRat.2 : Int)) * ((b.toRat.2 : Int) * (e.toRat.2 : Int)) +
          b.toRat.1 * (a.toRat.2 : Int) * ((r.toRat.2 : Int) * (e.toRat.2 : Int)) * (t.toRat.2 : Int) := by
            rw [ht_ex]
      _ = (a.toRat.1 * (b.toRat.2 : Int) + b.toRat.1 * (a.toRat.2 : Int)) * ((r.toRat.2 : Int) * (e.toRat.2 : Int)) * (t.toRat.2 : Int) := by
            rw [Int.sub_mul, Int.sub_mul, Int.add_mul, Int.add_mul]
            have t1 : r.toRat.1 * (a.toRat.2 : Int) * (t.toRat.2 : Int) * ((b.toRat.2 : Int) * (e.toRat.2 : Int)) =
              r.toRat.1 * (e.toRat.2 : Int) * (a.toRat.2 : Int) * (b.toRat.2 : Int) * (t.toRat.2 : Int) := by ac_rfl
            have t2 : a.toRat.1 * (r.toRat.2 : Int) * (t.toRat.2 : Int) * ((b.toRat.2 : Int) * (e.toRat.2 : Int)) =
              a.toRat.1 * (b.toRat.2 : Int) * ((r.toRat.2 : Int) * (e.toRat.2 : Int)) * (t.toRat.2 : Int) := by ac_rfl
            rw [t1, t2]; omega
  -- Helper to deduce `e = t + b` is exact when `t = a - r` is exact, `a, r` are on grid `kg ≤ ka`,
  -- and `|(a + b) - r| < 2^53 * 2^(min kg (decodedScale b))`!
  have exact_e_of_grid :
      ∀ (kg : Int), -1074 ≤ kg → kg ≤ ka → kg ≤ decodedScale r →
        t.isfinite = true →
        t.toRat.1 * ((a.toRat.2 * r.toRat.2 : Nat) : Int) =
          (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)) * (t.toRat.2 : Int) →
        (let k := min kg (decodedScale b)
         (S * (r.toRat.2 : Int) - r.toRat.1 * (D : Int)).natAbs * 2 ^ (-k).toNat <
           (D * r.toRat.2) * (2 ^ 53 * 2 ^ k.toNat)) →
        e.isfinite = true ∧
          e.toRat.1 * ((t.toRat.2 * b.toRat.2 : Nat) : Int) =
            (t.toRat.1 * (b.toRat.2 : Int) + b.toRat.1 * (t.toRat.2 : Int)) * (e.toRat.2 : Int) := by
    intro kg hkgL hkg_a hkg_r ht_f ht_ex hdiff_lt
    let k := min kg (decodedScale b)
    have hbb := decodedScale_bounds .f64 b hb
    have hkL : -1074 ≤ k := by
      change -1074 ≤ decodedScale b ∧ decodedScale b + 1023 + 52 < 2047 at hbb
      dsimp [k]; omega
    have hkU : k < 971 := by dsimp [k]; omega
    have hka' : k ≤ decodedScale a := Int.le_trans (Int.min_le_left _ _) hkg_a
    have hkr' : k ≤ decodedScale r := Int.le_trans (Int.min_le_left _ _) hkg_r
    have hkb' : k ≤ decodedScale b := Int.min_le_right _ _
    have hra := toRat_on_coarser_scale a k ha hka'
    have hrr := toRat_on_coarser_scale r k hr_fin hkr'
    have hrb := toRat_on_coarser_scale b k hb hkb'
    let ma := signedMantissa a.signbit (decodedSignificand a * 2 ^ (decodedScale a - k).toNat)
    let mr := signedMantissa r.signbit (decodedSignificand r * 2 ^ (decodedScale r - k).toNat)
    let mb := signedMantissa b.signbit (decodedSignificand b * 2 ^ (decodedScale b - k).toNat)
    let M := ma - mr + mb
    have hdt := den_pos t ht_f
    -- Relate `(t.1 * b.2 + b.1 * t.2) / (t.2 * b.2)` to `(S * r.2 - r.1 * D) / (D * r.2) = M * 2^k`!
    have htb_eq_Sr : (t.toRat.1 * (b.toRat.2 : Int) + b.toRat.1 * (t.toRat.2 : Int)) * ((a.toRat.2 * r.toRat.2 : Nat) : Int) =
        (S * (r.toRat.2 : Int) - r.toRat.1 * (D : Int)) * (t.toRat.2 : Int) := by
      simp only [S, D, Int.natCast_mul] at ht_ex ⊢
      calc
        (t.toRat.1 * (b.toRat.2 : Int) + b.toRat.1 * (t.toRat.2 : Int)) * ((a.toRat.2 : Int) * (r.toRat.2 : Int)) =
            (t.toRat.1 * ((a.toRat.2 : Int) * (r.toRat.2 : Int))) * (b.toRat.2 : Int) +
            b.toRat.1 * (a.toRat.2 : Int) * (r.toRat.2 : Int) * (t.toRat.2 : Int) := by rw [Int.add_mul]; congr 1 <;> ac_rfl
        _ = ((a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)) * (t.toRat.2 : Int)) * (b.toRat.2 : Int) +
            b.toRat.1 * (a.toRat.2 : Int) * (r.toRat.2 : Int) * (t.toRat.2 : Int) := by rw [ht_ex]
        _ = _ := by
            rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.add_mul, Int.add_mul]
            have t1 : a.toRat.1 * (r.toRat.2 : Int) * (t.toRat.2 : Int) * (b.toRat.2 : Int) =
                a.toRat.1 * (b.toRat.2 : Int) * (r.toRat.2 : Int) * (t.toRat.2 : Int) := by ac_rfl
            have t2 : r.toRat.1 * (a.toRat.2 : Int) * (t.toRat.2 : Int) * (b.toRat.2 : Int) =
                r.toRat.1 * ((a.toRat.2 : Int) * (b.toRat.2 : Int)) * (t.toRat.2 : Int) := by ac_rfl
            rw [t1, t2]; omega
    have hSr_grid : (S * (r.toRat.2 : Int) - r.toRat.1 * (D : Int)) * (2 ^ (-k).toNat : Nat) =
        M * (2 ^ k.toNat : Nat) * ((D * r.toRat.2 : Nat) : Int) := by
      simp only [S, D, M, Int.natCast_mul, Int.sub_mul, Int.add_mul]
      calc
        a.toRat.1 * (b.toRat.2 : Int) * (r.toRat.2 : Int) * (2 ^ (-k).toNat : Nat) +
            b.toRat.1 * (a.toRat.2 : Int) * (r.toRat.2 : Int) * (2 ^ (-k).toNat : Nat) -
            r.toRat.1 * ((a.toRat.2 : Int) * (b.toRat.2 : Int)) * (2 ^ (-k).toNat : Nat) =
            (a.toRat.1 * (2 ^ (-k).toNat : Nat)) * ((b.toRat.2 : Int) * (r.toRat.2 : Int)) +
            (b.toRat.1 * (2 ^ (-k).toNat : Nat)) * ((a.toRat.2 : Int) * (r.toRat.2 : Int)) -
            (r.toRat.1 * (2 ^ (-k).toNat : Nat)) * ((a.toRat.2 : Int) * (b.toRat.2 : Int)) := by
              congr 1; · congr 1 <;> ac_rfl
              · ac_rfl
        _ = ma * (2 ^ k.toNat : Nat) * ((a.toRat.2 : Int) * (b.toRat.2 : Int) * (r.toRat.2 : Int)) +
            mb * (2 ^ k.toNat : Nat) * ((a.toRat.2 : Int) * (b.toRat.2 : Int) * (r.toRat.2 : Int)) -
            mr * (2 ^ k.toNat : Nat) * ((a.toRat.2 : Int) * (b.toRat.2 : Int) * (r.toRat.2 : Int)) := by
              rw [hra, hrb, hrr]; congr 1; · congr 1 <;> ac_rfl
              · ac_rfl
        _ = _ := by omega
    have hMlt : M.natAbs < 2 ^ 53 := by
      have ha' := congrArg Int.natAbs hSr_grid
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha'
      dsimp only at hdiff_lt
      rw [ha'] at hdiff_lt
      have hL : M.natAbs * 2 ^ k.toNat * (D * r.toRat.2) = M.natAbs * ((D * r.toRat.2) * 2 ^ k.toNat) := by ac_rfl
      have hR : (D * r.toRat.2) * (2 ^ 53 * 2 ^ k.toNat) = 2 ^ 53 * ((D * r.toRat.2) * 2 ^ k.toNat) := by ac_rfl
      rw [hL, hR] at hdiff_lt
      exact Nat.lt_of_mul_lt_mul_right hdiff_lt
    have htb_grid : (t.toRat.1 * (b.toRat.2 : Int) + b.toRat.1 * (t.toRat.2 : Int)) * (2 ^ (-k).toNat : Nat) =
        M * (2 ^ k.toNat : Nat) * ((t.toRat.2 * b.toRat.2 : Nat) : Int) := by
      have har_pos : (0 : Int) < ((a.toRat.2 * r.toRat.2 : Nat) : Int) :=
        Int.natCast_pos.mpr (Nat.mul_pos hda hdr)
      apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt har_pos)
      calc
        (t.toRat.1 * (b.toRat.2 : Int) + b.toRat.1 * (t.toRat.2 : Int)) * (2 ^ (-k).toNat : Nat) * ((a.toRat.2 * r.toRat.2 : Nat) : Int) =
            ((t.toRat.1 * (b.toRat.2 : Int) + b.toRat.1 * (t.toRat.2 : Int)) * ((a.toRat.2 * r.toRat.2 : Nat) : Int)) * (2 ^ (-k).toNat : Nat) := by ac_rfl
        _ = ((S * (r.toRat.2 : Int) - r.toRat.1 * (D : Int)) * (2 ^ (-k).toNat : Nat)) * (t.toRat.2 : Int) := by rw [htb_eq_Sr]; ac_rfl
        _ = (M * (2 ^ k.toNat : Nat) * ((D * r.toRat.2 : Nat) : Int)) * (t.toRat.2 : Int) := by rw [hSr_grid]
        _ = M * (2 ^ k.toNat : Nat) * ((t.toRat.2 * b.toRat.2 : Nat) : Int) * ((a.toRat.2 * r.toRat.2 : Nat) : Int) := by
              simp only [D, Int.natCast_mul]; ac_rfl
    have hsm := RationalError.signedMantissa_natAbs M
    rw [← hsm] at htb_grid
    dsimp only [e]
    rw [add_float_eq t b ht_f hb]
    exact round64_dyadic_exact _ (t.toRat.2 * b.toRat.2) _ (decide (M < 0)) M.natAbs k
      (Nat.mul_pos hdt hdb) hMlt hkL (by omega) htb_grid
  -- Helper: when `r = a + b` is exact, `t = -b` and `e = 0` are exact!
  have exact_of_r_exact :
      r.toRat.1 * (D : Int) = S * (r.toRat.2 : Int) →
      t.isfinite = true ∧ e.isfinite = true ∧
        t.toRat.1 * ((a.toRat.2 * r.toRat.2 : Nat) : Int) =
          (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)) * (t.toRat.2 : Int) ∧
        (r.toRat.1 * (e.toRat.2 : Int) + e.toRat.1 * (r.toRat.2 : Int)) * ((a.toRat.2 * b.toRat.2 : Nat) : Int) =
          (a.toRat.1 * (b.toRat.2 : Int) + b.toRat.1 * (a.toRat.2 : Int)) * ((r.toRat.2 * e.toRat.2 : Nat) : Int) := by
    intro hr_ex
    -- `a - r = -b`!
    have har_eq_nb : (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)) * (b.toRat.2 : Int) =
        (-b.toRat.1) * ((a.toRat.2 * r.toRat.2 : Nat) : Int) := by
      simp only [S, D, Int.natCast_mul] at hr_ex ⊢
      have h1 : r.toRat.1 * (a.toRat.2 : Int) * (b.toRat.2 : Int) = r.toRat.1 * ((a.toRat.2 : Int) * (b.toRat.2 : Int)) := by ac_rfl
      have h2 : a.toRat.1 * (r.toRat.2 : Int) * (b.toRat.2 : Int) = a.toRat.1 * (b.toRat.2 : Int) * (r.toRat.2 : Int) := by ac_rfl
      have h3 : (-b.toRat.1) * ((a.toRat.2 : Int) * (r.toRat.2 : Int)) = -(b.toRat.1 * (a.toRat.2 : Int) * (r.toRat.2 : Int)) := by
        rw [Int.neg_mul]; congr 1; ac_rfl
      rw [Int.sub_mul, h1, h2, h3, hr_ex, Int.add_mul]; omega
    have ht_ex : t.isfinite = true ∧
        t.toRat.1 * ((a.toRat.2 * r.toRat.2 : Nat) : Int) =
          (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)) * (t.toRat.2 : Int) := by
      have hbb := decodedScale_bounds .f64 b hb
      change -1074 ≤ decodedScale b ∧ decodedScale b + 1023 + 52 < 2047 at hbb
      have hnb_sc := toRat_scaled b.neg (by rw [DivisionZero.neg_finite .f64]; exact hb)
      have hnb_r := RemainderSigned.neg_toRat .f64 b hb
      have hnb_d : decodedScale b.neg = decodedScale b := by unfold decodedScale; rw [(DivisionZero.neg_fields .f64 b).1]
      have hnb_m : decodedSignificand b.neg = decodedSignificand b := by
        unfold decodedSignificand; rw [(DivisionZero.neg_fields .f64 b).1, (DivisionZero.neg_fields .f64 b).2.1]
      rw [hnb_r, hnb_d, hnb_m] at hnb_sc
      have hgrid : (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)) * (2 ^ (-decodedScale b).toNat : Nat) =
          signedMantissa b.neg.signbit (decodedSignificand b) * (2 ^ (decodedScale b).toNat : Nat) * ((a.toRat.2 * r.toRat.2 : Nat) : Int) := by
        apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr hdb))
        calc
          _ = ((a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)) * (b.toRat.2 : Int)) * (2 ^ (-decodedScale b).toNat : Nat) := by ac_rfl
          _ = ((-b.toRat.1) * (2 ^ (-decodedScale b).toNat : Nat)) * ((a.toRat.2 * r.toRat.2 : Nat) : Int) := by rw [har_eq_nb]; ac_rfl
          _ = _ := by rw [hnb_sc]; ac_rfl
      dsimp only [t]; rw [sub_float_eq a r ha hr_fin]
      exact round64_dyadic_exact _ (a.toRat.2 * r.toRat.2) _ b.neg.signbit (decodedSignificand b) (decodedScale b)
        (Nat.mul_pos hda hdr) (decodedSignificand_bounds b).1 hbb.1 (by omega) hgrid
    have he_ex : e.isfinite = true ∧
        e.toRat.1 * ((t.toRat.2 * b.toRat.2 : Nat) : Int) =
          (t.toRat.1 * (b.toRat.2 : Int) + b.toRat.1 * (t.toRat.2 : Int)) * (e.toRat.2 : Int) := by
      have h0 : t.toRat.1 * (b.toRat.2 : Int) + b.toRat.1 * (t.toRat.2 : Int) = 0 := by
        apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.mul_pos hda hdr)))
        rw [Int.zero_mul, Int.add_mul]
        calc
          _ = (t.toRat.1 * ((a.toRat.2 * r.toRat.2 : Nat) : Int)) * (b.toRat.2 : Int) +
              (b.toRat.1 * ((a.toRat.2 * r.toRat.2 : Nat) : Int)) * (t.toRat.2 : Int) := by congr 1 <;> ac_rfl
          _ = ((a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)) * (b.toRat.2 : Int) +
                b.toRat.1 * ((a.toRat.2 * r.toRat.2 : Nat) : Int)) * (t.toRat.2 : Int) := by
              rw [ht_ex.2]; rw [Int.add_mul]; congr 1 <;> ac_rfl
          _ = 0 := by rw [har_eq_nb, Int.neg_mul, Int.add_left_neg, Int.zero_mul]
      dsimp only [e]; rw [add_float_eq t b ht_ex.1 hb, h0]
      have hd0 : t.toRat.2 * b.toRat.2 ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (den_pos t ht_ex.1) hdb)
      simp only [Fl.roundRat, beq_iff_eq, hd0, ite_false, ite_true,
        DecodedPacking.zero_numerator, Int.zero_mul]
      exact ⟨RationalRounding.zero_finite .f64 _, trivial⟩
    exact ⟨ht_ex.1, he_ex.1, ht_ex.2, combine ht_ex.1 he_ex.1 ht_ex.2 he_ex.2⟩
  -- Helper: when `t.toRat.1 = 0`, `r = a`, so `e = fl(0 + b) = b` is exact!
  have exact_of_t_zero :
      t.isfinite = true →
      t.toRat.1 * ((a.toRat.2 * r.toRat.2 : Nat) : Int) =
        (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)) * (t.toRat.2 : Int) →
      t.toRat.1 = 0 →
      e.isfinite = true ∧
        e.toRat.1 * ((t.toRat.2 * b.toRat.2 : Nat) : Int) =
          (t.toRat.1 * (b.toRat.2 : Int) + b.toRat.1 * (t.toRat.2 : Int)) * (e.toRat.2 : Int) := by
    intro ht_f _ ht0
    have hbb := decodedScale_bounds .f64 b hb
    change -1074 ≤ decodedScale b ∧ decodedScale b + 1023 + 52 < 2047 at hbb
    have htb_sc := toRat_scaled b hb
    have hgrid : (t.toRat.1 * (b.toRat.2 : Int) + b.toRat.1 * (t.toRat.2 : Int)) * (2 ^ (-decodedScale b).toNat : Nat) =
        signedMantissa b.signbit (decodedSignificand b) * (2 ^ (decodedScale b).toNat : Nat) * ((t.toRat.2 * b.toRat.2 : Nat) : Int) := by
      rw [ht0, Int.zero_mul, Int.zero_add, Int.natCast_mul]
      calc
        b.toRat.1 * (t.toRat.2 : Int) * (2 ^ (-decodedScale b).toNat : Nat) =
            (b.toRat.1 * (2 ^ (-decodedScale b).toNat : Nat)) * (t.toRat.2 : Int) := by ac_rfl
        _ = _ := by rw [htb_sc]; ac_rfl
    dsimp only [e]; rw [add_float_eq t b ht_f hb]
    exact round64_dyadic_exact _ (t.toRat.2 * b.toRat.2) _ b.signbit (decodedSignificand b) (decodedScale b)
      (Nat.mul_pos (den_pos t ht_f) hdb) (decodedSignificand_bounds b).1 hbb.1 (by omega) hgrid
  -- Helper: lower bound on `decodedScale x` from `2^p ≤ |x|` (i.e., `x.2 * 2^p.toNat ≤ x.1.natAbs * 2^(-p).toNat`):
  have scale_ge_of_abs_ge : ∀ (x : F64) (p : Int), x.isfinite = true → -1020 ≤ p →
      x.toRat.2 * 2 ^ p.toNat ≤ x.toRat.1.natAbs * 2 ^ (-p).toNat →
      p - 52 ≤ decodedScale x := by
    intro x p hxf hpL hge
    have hux := finite_scale_upper x hxf
    have h1 := Nat.mul_le_mul_right (2 ^ (-decodedScale x).toNat) hge
    have h2 := Nat.mul_lt_mul_of_pos_right hux (Nat.two_pow_pos (-p).toNat)
    have hL : x.toRat.1.natAbs * 2 ^ (-p).toNat * 2 ^ (-decodedScale x).toNat =
        x.toRat.1.natAbs * 2 ^ (-decodedScale x).toNat * 2 ^ (-p).toNat := by ac_rfl
    rw [hL] at h1
    have h3 := Nat.lt_of_le_of_lt h1 h2
    have hL' : x.toRat.2 * 2 ^ p.toNat * 2 ^ (-decodedScale x).toNat =
        x.toRat.2 * 2 ^ (p.toNat + (-decodedScale x).toNat) := by rw [Nat.pow_add]; ac_rfl
    have hR' : x.toRat.2 * (2 ^ 53 * 2 ^ (decodedScale x).toNat) * 2 ^ (-p).toNat =
        x.toRat.2 * 2 ^ (53 + (decodedScale x).toNat + (-p).toNat) := by rw [Nat.pow_add, Nat.pow_add]; ac_rfl
    rw [hL', hR'] at h3
    have hpow := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_mul_lt_mul_left h3)
    have hp1 := Int.toNat_sub_toNat_neg p
    have hp2 := Int.toNat_sub_toNat_neg (decodedScale x)
    omega
  -- Helper: `2^p` scaling conversion from `a * 2^(-k).toNat < b * (2^m * 2^k.toNat)` to `a * 2^(-(k+m)).toNat < b * 2^(k+m).toNat`
  have rescale_lt : ∀ (A B : Nat) (k : Int) (m : Nat),
      (A * 2 ^ (-k).toNat < B * (2 ^ m * 2 ^ k.toNat)) ↔
      (A * 2 ^ (-(k + m)).toNat < B * 2 ^ (k + m).toNat) := by
    intro A B k m
    have h1 := Int.toNat_sub_toNat_neg k
    have h2 := Int.toNat_sub_toNat_neg (k + m)
    have hexp : (-k).toNat + (k + m).toNat = (-(k + m)).toNat + (m + k.toNat) := by omega
    have hpow : 2 ^ (-k).toNat * 2 ^ (k + m).toNat = 2 ^ (-(k + m)).toNat * (2 ^ m * 2 ^ k.toNat) := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, hexp]
    constructor <;> intro h
    · have hm := Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos (-(k + m)).toNat)
      have hL : A * 2 ^ (-k).toNat * 2 ^ (-(k + m)).toNat = (A * 2 ^ (-(k + m)).toNat) * 2 ^ (-k).toNat := by ac_rfl
      have hR : B * (2 ^ m * 2 ^ k.toNat) * 2 ^ (-(k + m)).toNat = (B * 2 ^ (k + m).toNat) * 2 ^ (-k).toNat := by
        calc
          _ = B * (2 ^ (-(k + m)).toNat * (2 ^ m * 2 ^ k.toNat)) := by ac_rfl
          _ = B * (2 ^ (-k).toNat * 2 ^ (k + m).toNat) := by rw [← hpow]
          _ = _ := by ac_rfl
      rw [hL, hR] at hm; exact Nat.lt_of_mul_lt_mul_right hm
    · have hm := Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos (-k).toNat)
      have hL : A * 2 ^ (-(k + m)).toNat * 2 ^ (-k).toNat = (A * 2 ^ (-k).toNat) * 2 ^ (-(k + m)).toNat := by ac_rfl
      have hR : B * 2 ^ (k + m).toNat * 2 ^ (-k).toNat = (B * (2 ^ m * 2 ^ k.toNat)) * 2 ^ (-(k + m)).toNat := by
        calc
          _ = B * (2 ^ (-k).toNat * 2 ^ (k + m).toNat) := by ac_rfl
          _ = B * (2 ^ (-(k + m)).toNat * (2 ^ m * 2 ^ k.toNat)) := by rw [hpow]
          _ = _ := by ac_rfl
      rw [hL, hR] at hm; exact Nat.lt_of_mul_lt_mul_right hm
  have rescale_le : ∀ (A B : Nat) (k : Int) (m : Nat),
      (B * (2 ^ m * 2 ^ k.toNat) ≤ A * 2 ^ (-k).toNat) ↔
      (B * 2 ^ (k + m).toNat ≤ A * 2 ^ (-(k + m)).toNat) := by
    intro A B k m
    have h1 := Int.toNat_sub_toNat_neg k
    have h2 := Int.toNat_sub_toNat_neg (k + m)
    have hexp : (-k).toNat + (k + m).toNat = (-(k + m)).toNat + (m + k.toNat) := by omega
    have hpow : 2 ^ (-k).toNat * 2 ^ (k + m).toNat = 2 ^ (-(k + m)).toNat * (2 ^ m * 2 ^ k.toNat) := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, hexp]
    constructor <;> intro h
    · have hm := Nat.mul_le_mul_right (2 ^ (-(k + m)).toNat) h
      have hR : A * 2 ^ (-k).toNat * 2 ^ (-(k + m)).toNat = (A * 2 ^ (-(k + m)).toNat) * 2 ^ (-k).toNat := by ac_rfl
      have hL : B * (2 ^ m * 2 ^ k.toNat) * 2 ^ (-(k + m)).toNat = (B * 2 ^ (k + m).toNat) * 2 ^ (-k).toNat := by
        calc
          _ = B * (2 ^ (-(k + m)).toNat * (2 ^ m * 2 ^ k.toNat)) := by ac_rfl
          _ = B * (2 ^ (-k).toNat * 2 ^ (k + m).toNat) := by rw [← hpow]
          _ = _ := by ac_rfl
      rw [hL, hR] at hm; exact Nat.le_of_mul_le_mul_right hm (Nat.two_pow_pos _)
    · have hm := Nat.mul_le_mul_right (2 ^ (-k).toNat) h
      have hR : A * 2 ^ (-(k + m)).toNat * 2 ^ (-k).toNat = (A * 2 ^ (-k).toNat) * 2 ^ (-(k + m)).toNat := by ac_rfl
      have hL : B * 2 ^ (k + m).toNat * 2 ^ (-k).toNat = (B * (2 ^ m * 2 ^ k.toNat)) * 2 ^ (-(k + m)).toNat := by
        calc
          _ = B * (2 ^ (-k).toNat * 2 ^ (k + m).toNat) := by ac_rfl
          _ = B * (2 ^ (-(k + m)).toNat * (2 ^ m * 2 ^ k.toNat)) := by rw [hpow]
          _ = _ := by ac_rfl
      rw [hL, hR] at hm; exact Nat.le_of_mul_le_mul_right hm (Nat.two_pow_pos _)
  -- Helper: from `|r - S/D| ≤ 2^q` (with `q ∈ [-1000, 1000]`) and `|a - r| ≥ 2^(q+1)` (`t ≠ 0`),
  -- deduce `|b| ≥ 2^q`, hence `decodedScale b ≥ q - 52`!
  have kb_ge_of_err : ∀ (q : Int), -990 ≤ q → q ≤ 950 →
      (r.toRat.1 * (D : Int) - S * (r.toRat.2 : Int)).natAbs * 2 ^ (-q).toNat ≤ D * r.toRat.2 * 2 ^ q.toNat →
      (a.toRat.2 * r.toRat.2) * 2 ^ (q + 1).toNat ≤ (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)).natAbs * 2 ^ (-(q + 1)).toNat →
      q - 52 ≤ decodedScale b := by
    intro q hqL hqU herr_q har_ge
    apply scale_ge_of_abs_ge b q hb (by omega)
    -- `b = (S/D - r) + (r - a)`, so `|a - r| ≤ |b| + |r - S/D|`!
    have hid : (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)) * (b.toRat.2 : Int) =
        (r.toRat.1 * (D : Int) - S * (r.toRat.2 : Int)) * (-1) + (-b.toRat.1) * ((a.toRat.2 * r.toRat.2 : Nat) : Int) := by
      dsimp only [S, D]
      simp only [Int.natCast_mul, Int.mul_neg, Int.neg_mul, Int.mul_one, Int.neg_sub, Int.sub_mul, Int.add_mul]
      have t1 : a.toRat.1 * (r.toRat.2 : Int) * (b.toRat.2 : Int) = a.toRat.1 * (b.toRat.2 : Int) * (r.toRat.2 : Int) := by ac_rfl
      have t2 : r.toRat.1 * (a.toRat.2 : Int) * (b.toRat.2 : Int) = r.toRat.1 * ((a.toRat.2 : Int) * (b.toRat.2 : Int)) := by ac_rfl
      have t3 : b.toRat.1 * ((a.toRat.2 : Int) * (r.toRat.2 : Int)) = b.toRat.1 * (a.toRat.2 : Int) * (r.toRat.2 : Int) := by ac_rfl
      rw [t1, t2, t3]; omega
    have htri : (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)).natAbs * b.toRat.2 ≤
        (r.toRat.1 * (D : Int) - S * (r.toRat.2 : Int)).natAbs + b.toRat.1.natAbs * (a.toRat.2 * r.toRat.2) := by
      have h := Int.natAbs_add_le ((r.toRat.1 * (D : Int) - S * (r.toRat.2 : Int)) * (-1))
        ((-b.toRat.1) * ((a.toRat.2 * r.toRat.2 : Nat) : Int))
      rw [← hid] at h
      simpa only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast, show (-1 : Int).natAbs = 1 by decide,
        show (1 : Int).natAbs = 1 by decide, Nat.mul_one] using h
    have har2 : (a.toRat.2 * r.toRat.2) * (2 * 2 ^ q.toNat) ≤
        (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)).natAbs * 2 ^ (-q).toNat := by
      have h := (rescale_le _ (a.toRat.2 * r.toRat.2) q 1).mpr har_ge
      simpa only [Nat.pow_one] using h
    have h1 := Nat.mul_le_mul_right b.toRat.2 har2
    have h2 := Nat.mul_le_mul_right (2 ^ (-q).toNat) htri
    rw [Nat.add_mul] at h2
    have hL1 : (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)).natAbs * 2 ^ (-q).toNat * b.toRat.2 =
        (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)).natAbs * b.toRat.2 * 2 ^ (-q).toNat := by ac_rfl
    rw [hL1] at h1
    have h3 := Nat.le_trans h1 h2
    have hL2 : (a.toRat.2 * r.toRat.2) * (2 * 2 ^ q.toNat) * b.toRat.2 =
        D * r.toRat.2 * 2 ^ q.toNat + D * r.toRat.2 * 2 ^ q.toNat := by
      dsimp [D]; rw [show 2 * 2 ^ q.toNat = 2 ^ q.toNat + 2 ^ q.toNat by omega, Nat.mul_add, Nat.add_mul]; ac_rfl
    rw [hL2] at h3
    have h4 : D * r.toRat.2 * 2 ^ q.toNat ≤ b.toRat.1.natAbs * (a.toRat.2 * r.toRat.2) * 2 ^ (-q).toNat := by omega
    have hL3 : D * r.toRat.2 * 2 ^ q.toNat = (b.toRat.2 * 2 ^ q.toNat) * (a.toRat.2 * r.toRat.2) := by dsimp [D]; ac_rfl
    have hR3 : b.toRat.1.natAbs * (a.toRat.2 * r.toRat.2) * 2 ^ (-q).toNat =
        (b.toRat.1.natAbs * 2 ^ (-q).toNat) * (a.toRat.2 * r.toRat.2) := by ac_rfl
    rw [hL3, hR3] at h4
    exact Nat.le_of_mul_le_mul_right h4 (Nat.mul_pos hda hdr)
  -- Helper: nonzero difference `a - r` on grid `kg` has `|a - r| ≥ 2^kg`!
  have nonzero_grid_ge : ∀ (kg : Int), kg ≤ decodedScale a → kg ≤ decodedScale r →
      t.isfinite = true →
      t.toRat.1 * ((a.toRat.2 * r.toRat.2 : Nat) : Int) =
        (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)) * (t.toRat.2 : Int) →
      t.toRat.1 ≠ 0 →
      (a.toRat.2 * r.toRat.2) * 2 ^ kg.toNat ≤
        (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)).natAbs * 2 ^ (-kg).toNat := by
    intro kg hka' hkr' ht_f ht_ex ht0
    have hra := toRat_on_coarser_scale a kg ha hka'
    have hrr := toRat_on_coarser_scale r kg hr_fin hkr'
    let ma := signedMantissa a.signbit (decodedSignificand a * 2 ^ (decodedScale a - kg).toNat)
    let mr := signedMantissa r.signbit (decodedSignificand r * 2 ^ (decodedScale r - kg).toNat)
    have hdg : (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)) * (2 ^ (-kg).toNat : Nat) =
        (ma - mr) * (2 ^ kg.toNat : Nat) * ((a.toRat.2 * r.toRat.2 : Nat) : Int) := by
      simp only [Int.sub_mul, Int.natCast_mul]
      calc
        _ = (a.toRat.1 * (2 ^ (-kg).toNat : Nat)) * (r.toRat.2 : Int) -
            (r.toRat.1 * (2 ^ (-kg).toNat : Nat)) * (a.toRat.2 : Int) := by congr 1 <;> ac_rfl
        _ = ma * (2 ^ kg.toNat : Nat) * ((a.toRat.2 : Int) * (r.toRat.2 : Int)) -
            mr * (2 ^ kg.toNat : Nat) * ((a.toRat.2 : Int) * (r.toRat.2 : Int)) := by rw [hra, hrr]; congr 1 <;> ac_rfl
    have hne : a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int) ≠ 0 := by
      intro h0; rw [h0, Int.zero_mul] at ht_ex
      exact ht0 ((Int.mul_eq_zero.mp ht_ex).resolve_right (by have := Nat.mul_pos hda hdr; omega))
    have hmne : ma - mr ≠ 0 := by
      intro h0; rw [h0, Int.zero_mul, Int.zero_mul] at hdg
      exact hne ((Int.mul_eq_zero.mp hdg).resolve_right (by have := Nat.two_pow_pos (-kg).toNat; omega))
    have hge1 : 1 ≤ (ma - mr).natAbs := by omega
    have ha' := congrArg Int.natAbs hdg
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha'
    rw [ha']
    have h1 := Nat.mul_le_mul_right (2 ^ kg.toNat * (a.toRat.2 * r.toRat.2)) hge1
    simpa only [Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h1
  -- Helper: from `|r - S/D| ≤ 2^q` and `q < kg + 53` and `q < kb + 53`, deduce `|S * r.2 - r.1 * D| < D * r.2 * 2^53 * 2^(min kg kb)`!
  have err_lt_grid : ∀ (q kg : Int),
      (r.toRat.1 * (D : Int) - S * (r.toRat.2 : Int)).natAbs * 2 ^ (-q).toNat ≤ D * r.toRat.2 * 2 ^ q.toNat →
      q < min kg (decodedScale b) + 53 →
      let k := min kg (decodedScale b)
      (S * (r.toRat.2 : Int) - r.toRat.1 * (D : Int)).natAbs * 2 ^ (-k).toNat <
        (D * r.toRat.2) * (2 ^ 53 * 2 ^ k.toNat) := by
    intro q kg herr_q hq_lt
    dsimp only
    let k := min kg (decodedScale b)
    have habs_eq : (S * (r.toRat.2 : Int) - r.toRat.1 * (D : Int)).natAbs =
        (r.toRat.1 * (D : Int) - S * (r.toRat.2 : Int)).natAbs := by
      rw [← Int.natAbs_neg, Int.neg_sub]
    rw [habs_eq]
    rw [rescale_lt _ (D * r.toRat.2) k 53]
    have hp1 := Int.toNat_sub_toNat_neg q
    have hp2 := Int.toNat_sub_toNat_neg (k + 53)
    have hexp : q.toNat + (-(k + 53)).toNat < (-q).toNat + (k + 53).toNat := by omega
    have hpow := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hexp
    have h1 := Nat.mul_le_mul_right (2 ^ (-(k + 53)).toNat) herr_q
    have hL : (r.toRat.1 * (D : Int) - S * (r.toRat.2 : Int)).natAbs * 2 ^ (-q).toNat * 2 ^ (-(k + 53)).toNat =
        ((r.toRat.1 * (D : Int) - S * (r.toRat.2 : Int)).natAbs * 2 ^ (-(k + 53)).toNat) * 2 ^ (-q).toNat := by ac_rfl
    have hR : D * r.toRat.2 * 2 ^ q.toNat * 2 ^ (-(k + 53)).toNat <
        (D * r.toRat.2 * 2 ^ (k + 53).toNat) * 2 ^ (-q).toNat := by
      have hA : D * r.toRat.2 * 2 ^ q.toNat * 2 ^ (-(k + 53)).toNat =
          (D * r.toRat.2) * 2 ^ (q.toNat + (-(k + 53)).toNat) := by rw [Nat.pow_add]; ac_rfl
      have hB : (D * r.toRat.2 * 2 ^ (k + 53).toNat) * 2 ^ (-q).toNat =
          (D * r.toRat.2) * 2 ^ ((-q).toNat + (k + 53).toNat) := by rw [Nat.pow_add]; ac_rfl
      rw [hA, hB]; exact Nat.mul_lt_mul_of_pos_left hpow (Nat.mul_pos hdab hdr)
    rw [hL] at h1
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 hR)
  -- Helper: from `|r - S/D| ≤ 2^q` and `|b| < 2^M` deduce `|a - r| < 2^53 * 2^kg`!
  -- Actually even simpler: split into the 3 cases on `|S/D|`!
  refine ⟨hr_fin, ?_⟩
  by_cases hcase1 : S.natAbs * 2 ^ (-(ka + 52)).toNat < D * 2 ^ (ka + 52).toNat
  · -- CASE 1: `|a + b| < 2^52 * 2^ka`
    by_cases hkb : ka - 1 ≤ decodedScale b
    · -- Subcase 1a: `a, b` on grid `ka - 1`, so `r = a + b` exact!
      have hS_grid : S.natAbs * 2 ^ (-(ka - 1)).toNat < D * (2 ^ 53 * 2 ^ (ka - 1).toNat) := by
        rw [rescale_lt S.natAbs D (ka - 1) 53]
        simpa only [show ka - 1 + (53 : Nat) = ka + 52 by omega] using hcase1
      have hrex := add_exact_on_grid a b (ka - 1) ha hb (by omega) (by omega) (by omega) hkb hS_grid
      exact exact_of_r_exact hrex.2
    · -- Subcase 1b: `decodedScale b ≤ ka - 2`, so `|b| < 2^51 * 2^ka`, `|a + b| > 2^51 * 2^ka`
      have hrr52 := round64_err_int S D (a.signbit && b.signbit) (ka + 52) hdab (by omega) (by omega) hcase1
      have herr52 : (r.toRat.1 * (D : Int) - S * (r.toRat.2 : Int)).natAbs * 2 ^ (-(ka - 2)).toNat ≤
          D * r.toRat.2 * 2 ^ (ka - 2).toNat := by
        have h := hrr52.2
        rw [← hr_eq] at h
        have he1 : (54 - (ka + 52)).toNat = (-(ka - 2)).toNat := by congr 1; omega
        have he2 : (ka + 52 - 54).toNat = (ka - 2).toNat := by congr 1; omega
        rw [he1, he2] at h; exact h
      -- Show `|b| < 2^51 * 2^ka`, i.e., `b.1.natAbs * 2^(-ka).toNat < b.2 * (2^51 * 2^ka.toNat)`
      have hb_lt51 : b.toRat.1.natAbs * 2 ^ (-ka).toNat < b.toRat.2 * (2 ^ 51 * 2 ^ ka.toNat) := by
        have hub := finite_scale_upper b hb
        have h1 : b.toRat.1.natAbs * 2 ^ (-(decodedScale b + 53)).toNat < b.toRat.2 * 2 ^ (decodedScale b + 53).toNat :=
          (rescale_lt b.toRat.1.natAbs b.toRat.2 (decodedScale b) 53).mp hub
        rw [rescale_lt b.toRat.1.natAbs b.toRat.2 ka 51]
        change b.toRat.1.natAbs * 2 ^ (-(ka + 51)).toNat < b.toRat.2 * 2 ^ (ka + 51).toNat
        have hp1 := Int.toNat_sub_toNat_neg (decodedScale b + 53)
        have hp2 := Int.toNat_sub_toNat_neg (ka + 51)
        have hexp : (decodedScale b + 53).toNat + (-(ka + 51)).toNat ≤ (-(decodedScale b + 53)).toNat + (ka + 51).toNat := by omega
        have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
        have hm := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos (-(ka + 51)).toNat)
        have hL : b.toRat.1.natAbs * 2 ^ (-(decodedScale b + 53)).toNat * 2 ^ (-(ka + 51)).toNat =
            (b.toRat.1.natAbs * 2 ^ (-(ka + 51)).toNat) * 2 ^ (-(decodedScale b + 53)).toNat := by ac_rfl
        have hR : b.toRat.2 * 2 ^ (decodedScale b + 53).toNat * 2 ^ (-(ka + 51)).toNat ≤
            (b.toRat.2 * 2 ^ (ka + 51).toNat) * 2 ^ (-(decodedScale b + 53)).toNat := by
          have hA : b.toRat.2 * 2 ^ (decodedScale b + 53).toNat * 2 ^ (-(ka + 51)).toNat =
              b.toRat.2 * 2 ^ ((decodedScale b + 53).toNat + (-(ka + 51)).toNat) := by rw [Nat.pow_add]; ac_rfl
          have hB : (b.toRat.2 * 2 ^ (ka + 51).toNat) * 2 ^ (-(decodedScale b + 53)).toNat =
              b.toRat.2 * 2 ^ ((-(decodedScale b + 53)).toNat + (ka + 51).toNat) := by rw [Nat.pow_add]; ac_rfl
          rw [hA, hB]; exact Nat.mul_le_mul_left _ hpow
        rw [hL] at hm
        exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hm hR)
      -- Deduce `2^51 * 2^ka < |S/D|` and therefore `2^51 * 2^ka ≤ |r|`, so `ka - 1 ≤ decodedScale r`!
      have hS_gt51 : D * (2 ^ 51 * 2 ^ ka.toNat) < S.natAbs * 2 ^ (-ka).toNat := by
        have htri := Int.natAbs_add_le S (-(b.toRat.1 * (a.toRat.2 : Int)))
        rw [show S + -(b.toRat.1 * (a.toRat.2 : Int)) = a.toRat.1 * (b.toRat.2 : Int) by dsimp [S]; omega] at htri
        simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] at htri
        have h1 := Nat.mul_le_mul_right (2 ^ (-ka).toNat) htri
        rw [Nat.add_mul] at h1
        have ha_ge : a.toRat.2 * (2 ^ 52 * 2 ^ ka.toNat) * b.toRat.2 ≤ a.toRat.1.natAbs * 2 ^ (-ka).toNat * b.toRat.2 :=
          Nat.mul_le_mul_right b.toRat.2 hanb.1
        have hb_lt := Nat.mul_lt_mul_of_pos_right hb_lt51 hda
        have hA : a.toRat.1.natAbs * b.toRat.2 * 2 ^ (-ka).toNat = a.toRat.1.natAbs * 2 ^ (-ka).toNat * b.toRat.2 := by ac_rfl
        have hB : b.toRat.1.natAbs * a.toRat.2 * 2 ^ (-ka).toNat = b.toRat.1.natAbs * 2 ^ (-ka).toNat * a.toRat.2 := by ac_rfl
        have hC : a.toRat.2 * (2 ^ 52 * 2 ^ ka.toNat) * b.toRat.2 = D * (2 ^ 51 * 2 ^ ka.toNat) + D * (2 ^ 51 * 2 ^ ka.toNat) := by
          dsimp only [D]; rw [Nat.pow_succ, Nat.mul_two, Nat.add_mul, Nat.mul_add, Nat.add_mul]; ac_rfl
        have hD' : b.toRat.2 * (2 ^ 51 * 2 ^ ka.toNat) * a.toRat.2 = D * (2 ^ 51 * 2 ^ ka.toNat) := by dsimp only [D]; ac_rfl
        rw [hA, hB] at h1; rw [hC] at ha_ge; rw [hD'] at hb_lt; omega
      have hkr : ka - 1 ≤ decodedScale r := by
        have hkr_raw : (ka + 51) - 52 ≤ decodedScale r := by
          apply scale_ge_of_abs_ge r (ka + 51) hr_fin (by omega)
          by_cases hge : r.toRat.2 * 2 ^ (ka + 51).toNat ≤ r.toRat.1.natAbs * 2 ^ (-(ka + 51)).toNat
          · exact hge
          · exfalso
            have hlt_r : r.toRat.1.natAbs * 2 ^ (-(ka + 51)).toNat < r.toRat.2 * 2 ^ (ka + 51).toNat := by omega
            have hlog_r : decodedScale r ≤ ka - 2 := by
              by_cases hrz : r.toRat.1 = 0
              · have : r.expField = 0 := by
                  have hdy := toRat_dyadic r hr_fin
                  have hp := dyadicPair_parts r.signbit (decodedSignificand r) (decodedScale r)
                  rw [← hdy, hrz] at hp
                  have hm0 : decodedSignificand r = 0 := by
                    have h1 : 0 = decodedSignificand r * 2 ^ (decodedScale r).toNat := hp.1
                    have := Nat.two_pow_pos (decodedScale r).toNat
                    by_cases hm : decodedSignificand r = 0
                    · exact hm
                    · have := Nat.mul_pos (by omega : 0 < decodedSignificand r) this; omega
                  unfold decodedSignificand at hm0; split at hm0
                  · assumption
                  · change r.frac + 2 ^ 52 = 0 at hm0; omega
                unfold decodedScale; rw [this]; change (1 : Int) - 1023 - 52 ≤ ka - 2; omega
              · have hlog := (floorLog2Rat_lt_iff r.toRat.1.natAbs r.toRat.2 (ka + 51) (by omega) hdr).mpr hlt_r
                have hdy := toRat_dyadic r hr_fin
                have hp := dyadicPair_parts r.signbit (decodedSignificand r) (decodedScale r)
                rw [← hdy] at hp
                have hm_pos : 0 < decodedSignificand r := by
                  by_cases hm : decodedSignificand r = 0
                  · rw [hm, Nat.zero_mul] at hp; omega
                  · omega
                by_cases hex : r.expField = 0
                · unfold decodedScale; rw [hex]; change (1 : Int) - 1023 - 52 ≤ ka - 2; omega
                · have hm_ge : 2 ^ 52 ≤ decodedSignificand r := by
                    unfold decodedSignificand; rw [ite_eq_right hex]
                    change 2 ^ 52 ≤ r.frac + 2 ^ 52; omega
                  have hge_fl := dyadic_exponent_ge (decodedSignificand r) 52 (decodedScale r) hm_ge
                  rw [← hp.1, ← hp.2] at hge_fl; omega
            -- Since `decodedScale r ≤ ka - 2`, `|r| ≤ (2^53 - 1) * 2^(ka - 2)`!
            have hr_max : r.toRat.1.natAbs * 2 ^ (-(ka - 2)).toNat ≤ r.toRat.2 * ((2 ^ 53 - 1) * 2 ^ (ka - 2).toNat) := by
              have hrb := congrArg Int.natAbs (toRat_scaled r hr_fin)
              simp only [Int.natAbs_mul, Int.natAbs_natCast] at hrb
              have hsm : (signedMantissa r.signbit (decodedSignificand r)).natAbs = decodedSignificand r := by
                cases r.signbit <;> simp [signedMantissa]
              rw [hsm] at hrb
              have hm_le : decodedSignificand r ≤ 2 ^ 53 - 1 := by have := (decodedSignificand_bounds r).1; change decodedSignificand r < 2 ^ 53 at this; omega
              have hp1 := Int.toNat_sub_toNat_neg (decodedScale r)
              have hp2 := Int.toNat_sub_toNat_neg (ka - 2)
              have hexp : (decodedScale r).toNat + (-(ka - 2)).toNat ≤ (-decodedScale r).toNat + (ka - 2).toNat := by omega
              have h1 := Nat.mul_le_mul_right (2 ^ (-(ka - 2)).toNat) (Nat.le_of_eq hrb)
              have h2 := Nat.mul_le_mul hm_le (Nat.pow_le_pow_right (by decide : 0 < 2) hexp)
              have h3 := Nat.mul_le_mul_right r.toRat.2 h2
              have hL : r.toRat.1.natAbs * 2 ^ (-decodedScale r).toNat * 2 ^ (-(ka - 2)).toNat =
                  (r.toRat.1.natAbs * 2 ^ (-(ka - 2)).toNat) * 2 ^ (-decodedScale r).toNat := by ac_rfl
              have hM : decodedSignificand r * 2 ^ (decodedScale r).toNat * r.toRat.2 * 2 ^ (-(ka - 2)).toNat =
                  decodedSignificand r * 2 ^ ((decodedScale r).toNat + (-(ka - 2)).toNat) * r.toRat.2 := by rw [Nat.pow_add]; ac_rfl
              have hR : (2 ^ 53 - 1) * 2 ^ ((-decodedScale r).toNat + (ka - 2).toNat) * r.toRat.2 =
                  (r.toRat.2 * ((2 ^ 53 - 1) * 2 ^ (ka - 2).toNat)) * 2 ^ (-decodedScale r).toNat := by rw [Nat.pow_add]; ac_rfl
              rw [hL, hM] at h1; rw [hR] at h3
              exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1 h3) (Nat.two_pow_pos _)
            -- Meanwhile `|S/D| > 2^53 * 2^(ka - 2)` and `|r - S/D| ≤ 2^(ka - 2)` gives `|r| > (2^53 - 1) * 2^(ka - 2)`!
            have hS_gt : D * (2 ^ 53 * 2 ^ (ka - 2).toNat) < S.natAbs * 2 ^ (-(ka - 2)).toNat := by
              have h1 : D * 2 ^ (ka + 51).toNat < S.natAbs * 2 ^ (-(ka + 51)).toNat := by
                have hp1 := Int.toNat_sub_toNat_neg ka
                have hp2 := Int.toNat_sub_toNat_neg (ka + 51)
                have hexp : (-ka).toNat + (ka + 51).toNat = (-(ka + 51)).toNat + (51 + ka.toNat) := by omega
                have hpow : 2 ^ (-ka).toNat * 2 ^ (ka + 51).toNat = 2 ^ (-(ka + 51)).toNat * (2 ^ 51 * 2 ^ ka.toNat) := by
                  rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, hexp]
                have hm := Nat.mul_lt_mul_of_pos_right hS_gt51 (Nat.two_pow_pos (-(ka + 51)).toNat)
                have hL : D * (2 ^ 51 * 2 ^ ka.toNat) * 2 ^ (-(ka + 51)).toNat = (D * 2 ^ (ka + 51).toNat) * 2 ^ (-ka).toNat := by
                  calc _ = D * (2 ^ (-(ka + 51)).toNat * (2 ^ 51 * 2 ^ ka.toNat)) := by ac_rfl
                  _ = D * (2 ^ (-ka).toNat * 2 ^ (ka + 51).toNat) := by rw [← hpow]
                  _ = _ := by ac_rfl
                have hR : S.natAbs * 2 ^ (-ka).toNat * 2 ^ (-(ka + 51)).toNat = (S.natAbs * 2 ^ (-(ka + 51)).toNat) * 2 ^ (-ka).toNat := by ac_rfl
                rw [hL, hR] at hm; exact Nat.lt_of_mul_lt_mul_right hm
              have h2 : D * 2 ^ (ka - 2 + (53 : Nat)).toNat < S.natAbs * 2 ^ (-(ka - 2 + (53 : Nat))).toNat := by
                simpa only [show ka - 2 + (53 : Nat) = ka + 51 by omega] using h1
              have hp1 := Int.toNat_sub_toNat_neg (ka - 2)
              have hp2 := Int.toNat_sub_toNat_neg (ka - 2 + (53 : Nat))
              have hexp : (-(ka - 2)).toNat + (ka - 2 + (53 : Nat)).toNat = (-(ka - 2 + (53 : Nat))).toNat + (53 + (ka - 2).toNat) := by omega
              have hpow : 2 ^ (-(ka - 2)).toNat * 2 ^ (ka - 2 + (53 : Nat)).toNat =
                  2 ^ (-(ka - 2 + (53 : Nat))).toNat * (2 ^ 53 * 2 ^ (ka - 2).toNat) := by
                rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, hexp]
              have hm := Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos (-(ka - 2)).toNat)
              have hL : D * 2 ^ (ka - 2 + (53 : Nat)).toNat * 2 ^ (-(ka - 2)).toNat =
                  (D * (2 ^ 53 * 2 ^ (ka - 2).toNat)) * 2 ^ (-(ka - 2 + (53 : Nat))).toNat := by
                calc _ = D * (2 ^ (-(ka - 2)).toNat * 2 ^ (ka - 2 + (53 : Nat)).toNat) := by ac_rfl
                _ = D * (2 ^ (-(ka - 2 + (53 : Nat))).toNat * (2 ^ 53 * 2 ^ (ka - 2).toNat)) := by rw [hpow]
                _ = _ := by ac_rfl
              have hR : S.natAbs * 2 ^ (-(ka - 2 + (53 : Nat))).toNat * 2 ^ (-(ka - 2)).toNat =
                  (S.natAbs * 2 ^ (-(ka - 2)).toNat) * 2 ^ (-(ka - 2 + (53 : Nat))).toNat := by ac_rfl
              rw [hL, hR] at hm; exact Nat.lt_of_mul_lt_mul_right hm
            have htri := Int.natAbs_add_le (r.toRat.1 * (D : Int)) (-(r.toRat.1 * (D : Int) - S * (r.toRat.2 : Int)))
            rw [show r.toRat.1 * (D : Int) + -(r.toRat.1 * (D : Int) - S * (r.toRat.2 : Int)) = S * (r.toRat.2 : Int) by omega] at htri
            simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] at htri
            have ht1 := Nat.mul_le_mul_right (2 ^ (-(ka - 2)).toNat) htri
            rw [Nat.add_mul] at ht1
            have hm1 := Nat.mul_le_mul_right D hr_max
            have hm2 := Nat.mul_lt_mul_of_pos_right hS_gt hdr
            have hA : S.natAbs * r.toRat.2 * 2 ^ (-(ka - 2)).toNat = S.natAbs * 2 ^ (-(ka - 2)).toNat * r.toRat.2 := by ac_rfl
            have hB : r.toRat.1.natAbs * D * 2 ^ (-(ka - 2)).toNat = r.toRat.1.natAbs * 2 ^ (-(ka - 2)).toNat * D := by ac_rfl
            have hC : D * (2 ^ 53 * 2 ^ (ka - 2).toNat) * r.toRat.2 =
                r.toRat.2 * ((2 ^ 53 - 1) * 2 ^ (ka - 2).toNat) * D + D * r.toRat.2 * 2 ^ (ka - 2).toNat := by
              rw [show (2 : Nat) ^ 53 = (2 ^ 53 - 1) + 1 by decide, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.add_mul]; ac_rfl
            rw [hA, hB] at ht1; rw [hC] at hm2; omega
        omega
      -- Both `a` and `r` on grid `ka - 1`, and `|a - r| ≤ |b| + 2^(ka - 2) < 2^51 * 2^ka + 2^(ka - 2) < 2^53 * 2^(ka - 1)`!
      have har_lt : (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)).natAbs * 2 ^ (-(ka - 1)).toNat <
          (a.toRat.2 * r.toRat.2) * (2 ^ 53 * 2 ^ (ka - 1).toNat) := by
        -- `|a - r| ≤ |b| + |r - S/D|`
        have hid : (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)) * (b.toRat.2 : Int) =
            (r.toRat.1 * (D : Int) - S * (r.toRat.2 : Int)) * (-1) + (-b.toRat.1) * ((a.toRat.2 * r.toRat.2 : Nat) : Int) := by
          dsimp only [S, D]
          simp only [Int.natCast_mul, Int.mul_neg, Int.neg_mul, Int.mul_one, Int.neg_sub, Int.sub_mul, Int.add_mul]
          have t1 : a.toRat.1 * (r.toRat.2 : Int) * (b.toRat.2 : Int) = a.toRat.1 * (b.toRat.2 : Int) * (r.toRat.2 : Int) := by ac_rfl
          have t2 : r.toRat.1 * (a.toRat.2 : Int) * (b.toRat.2 : Int) = r.toRat.1 * ((a.toRat.2 : Int) * (b.toRat.2 : Int)) := by ac_rfl
          have t3 : b.toRat.1 * ((a.toRat.2 : Int) * (r.toRat.2 : Int)) = b.toRat.1 * (a.toRat.2 : Int) * (r.toRat.2 : Int) := by ac_rfl
          rw [t1, t2, t3]; omega
        have htri : (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)).natAbs * b.toRat.2 ≤
            (r.toRat.1 * (D : Int) - S * (r.toRat.2 : Int)).natAbs + b.toRat.1.natAbs * (a.toRat.2 * r.toRat.2) := by
          have h := Int.natAbs_add_le ((r.toRat.1 * (D : Int) - S * (r.toRat.2 : Int)) * (-1))
            ((-b.toRat.1) * ((a.toRat.2 * r.toRat.2 : Nat) : Int))
          rw [← hid] at h
          simpa only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast, show (-1 : Int).natAbs = 1 by decide,
            show (1 : Int).natAbs = 1 by decide, Nat.mul_one] using h
        -- Scale by `2^(-(ka - 2)).toNat`!
        have hb_sc : b.toRat.1.natAbs * 2 ^ (-(ka - 2)).toNat < b.toRat.2 * (2 ^ 53 * 2 ^ (ka - 2).toNat) := by
          rw [rescale_lt _ _ (ka - 2) 53]
          simpa only [show ka - 2 + (53 : Nat) = ka + (51 : Nat) by omega] using (rescale_lt _ _ ka 51).mp hb_lt51
        have h1 := Nat.mul_le_mul_right (2 ^ (-(ka - 2)).toNat) htri
        rw [Nat.add_mul] at h1
        have h2 := Nat.mul_lt_mul_of_pos_right hb_sc (Nat.mul_pos hda hdr)
        have hA : b.toRat.1.natAbs * (a.toRat.2 * r.toRat.2) * 2 ^ (-(ka - 2)).toNat =
            b.toRat.1.natAbs * 2 ^ (-(ka - 2)).toNat * (a.toRat.2 * r.toRat.2) := by ac_rfl
        have hB : b.toRat.2 * (2 ^ 53 * 2 ^ (ka - 2).toNat) * (a.toRat.2 * r.toRat.2) =
            (D * r.toRat.2) * (2 ^ 53 * 2 ^ (ka - 2).toNat) := by dsimp [D]; ac_rfl
        rw [hA] at h1; rw [hB] at h2
        have hsum : (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)).natAbs * b.toRat.2 * 2 ^ (-(ka - 2)).toNat <
            (D * r.toRat.2) * (2 ^ 54 * 2 ^ (ka - 2).toNat) := by
          have : (D * r.toRat.2) * (2 ^ 54 * 2 ^ (ka - 2).toNat) =
              (D * r.toRat.2) * (2 ^ 53 * 2 ^ (ka - 2).toNat) + (D * r.toRat.2) * (2 ^ 53 * 2 ^ (ka - 2).toNat) := by
            rw [show (2 : Nat) ^ 54 = 2 ^ 53 + 2 ^ 53 by decide, Nat.add_mul, Nat.mul_add]
          have hle1 : D * r.toRat.2 * 2 ^ (ka - 2).toNat ≤ (D * r.toRat.2) * (2 ^ 53 * 2 ^ (ka - 2).toNat) := by
            have : D * r.toRat.2 * 2 ^ (ka - 2).toNat = (D * r.toRat.2) * (1 * 2 ^ (ka - 2).toNat) := by rw [Nat.one_mul]
            rw [this]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
          omega
        have hcancel : (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)).natAbs * 2 ^ (-(ka - 2)).toNat <
            (a.toRat.2 * r.toRat.2) * (2 ^ 54 * 2 ^ (ka - 2).toNat) := by
          have hL : (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)).natAbs * b.toRat.2 * 2 ^ (-(ka - 2)).toNat =
              ((a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)).natAbs * 2 ^ (-(ka - 2)).toNat) * b.toRat.2 := by ac_rfl
          have hR : (D * r.toRat.2) * (2 ^ 54 * 2 ^ (ka - 2).toNat) =
              ((a.toRat.2 * r.toRat.2) * (2 ^ 54 * 2 ^ (ka - 2).toNat)) * b.toRat.2 := by dsimp [D]; ac_rfl
          rw [hL, hR] at hsum; exact Nat.lt_of_mul_lt_mul_right hsum
        rw [rescale_lt _ _ (ka - 1) 53]
        simpa only [show ka - 2 + (54 : Nat) = ka - 1 + (53 : Nat) by omega] using (rescale_lt _ _ (ka - 2) 54).mp hcancel
      have ht_ex := sub_exact_on_grid a r (ka - 1) ha hr_fin (by omega) (by omega) (by omega) hkr har_lt
      by_cases ht0 : t.toRat.1 = 0
      · have he_ex := exact_of_t_zero ht_ex.1 ht_ex.2 ht0
        exact ⟨ht_ex.1, he_ex.1, ht_ex.2, combine ht_ex.1 he_ex.1 ht_ex.2 he_ex.2⟩
      · have har_ge := nonzero_grid_ge (ka - 1) (by omega) hkr ht_ex.1 ht_ex.2 ht0
        have hkb_ge := kb_ge_of_err (ka - 2) (by omega) (by omega) herr52 (by simpa only [show ka - 2 + 1 = ka - 1 by omega] using har_ge)
        have he_ex := exact_e_of_grid (ka - 1) (by omega) (by omega) hkr ht_ex.1 ht_ex.2
          (err_lt_grid (ka - 2) (ka - 1) herr52 (by omega))
        exact ⟨ht_ex.1, he_ex.1, ht_ex.2, combine ht_ex.1 he_ex.1 ht_ex.2 he_ex.2⟩
  · -- `|a + b| ≥ 2^52 * 2^ka`
    by_cases hcase2 : S.natAbs * 2 ^ (-(ka + 53)).toNat < D * 2 ^ (ka + 53).toNat
    · -- CASE 2: `2^52 * 2^ka ≤ |a + b| < 2^53 * 2^ka`
      have hrr53 := round64_err_int S D (a.signbit && b.signbit) (ka + 53) hdab (by omega) (by omega) hcase2
      have herr53 : (r.toRat.1 * (D : Int) - S * (r.toRat.2 : Int)).natAbs * 2 ^ (-(ka - 1)).toNat ≤
          D * r.toRat.2 * 2 ^ (ka - 1).toNat := by
        have h := hrr53.2; rw [← hr_eq] at h
        have he1 : (54 - (ka + 53)).toNat = (-(ka - 1)).toNat := by congr 1; omega
        have he2 : (ka + 53 - 54).toNat = (ka - 1).toNat := by congr 1; omega
        rw [he1, he2] at h; exact h
      -- `|r| ≥ 2^52 * 2^ka` (since `|S/D| ≥ 2^(ka+52)`, so `Fl.floorLog2Rat |S| D ≥ ka + 52`!)
      have hkr : ka ≤ decodedScale r := by
        have hkr_raw : (ka + 52) - 52 ≤ decodedScale r := by
          apply scale_ge_of_abs_ge r (ka + 52) hr_fin (by omega)
          have hS0 : S ≠ 0 := by
            intro h0; rw [h0, Int.natAbs_zero, Nat.zero_mul] at hcase1
            exact hcase1 (Nat.mul_pos hdab (Nat.two_pow_pos _))
          have hfl_ge : ka + 52 ≤ Fl.floorLog2Rat S.natAbs D := by
            by_cases h : ka + 52 ≤ Fl.floorLog2Rat S.natAbs D
            · exact h
            · exfalso; have := (floorLog2Rat_lt_iff S.natAbs D (ka + 52) (by omega) hdab).mp (by omega); omega
          have hfl_lt : Fl.floorLog2Rat S.natAbs D < ka + 53 :=
            (floorLog2Rat_lt_iff S.natAbs D (ka + 53) (by omega) hdab).mpr hcase2
          have hfl_eq : Fl.floorLog2Rat S.natAbs D = ka + 52 := by omega
          have hk_eq : roundingScale FTy.f64.fmt S D = ka := by
            unfold roundingScale; rw [hfl_eq]; change max (ka + 52 - 52) (1 - 1023 - 52) = ka; omega
          have hq_lo : 2 ^ 52 ≤ roundedPayload S.natAbs D ka := by
            have hn := roundedPayload_normalized S.natAbs D 52 (-1074) (by omega) hdab
            dsimp only at hn; rw [hfl_eq, show max (ka + 52 - (52 : Nat)) (-1074) = ka by omega] at hn
            rcases hn with h | h
            · exact h
            · omega
          have hq_hi : roundedPayload S.natAbs D ka ≤ 2 ^ 53 :=
            scaled_roundQuotient_bound S.natAbs D 52 ka hdab (by rw [hfl_eq]; omega)
          have hD0 : D ≠ 0 := Nat.ne_of_gt hdab
          have hr_pack : r = Fl.packRounded (decide (S < 0)) (roundedPayload S.natAbs D ka) ka := by
            rw [hr_eq]; unfold Fl.roundRat
            simp only [beq_iff_eq, hD0, hS0, ite_false, hfl_eq,
              show ¬ ka + 52 ≥ (FTy.f64.fmt.emax : Int) - FTy.f64.fmt.bias by change ¬ ka + 52 ≥ 2047 - 1023; omega,
              show ¬ ka + 52 < -((FTy.f64.fmt.bias : Int) + FTy.f64.fmt.sb) - 1 by change ¬ ka + 52 < -(1023 + 52) - 1; omega]
            have hmax : max (ka + 52 - (FTy.f64.fmt.sb : Int)) (1 - (FTy.f64.fmt.bias : Int) - (FTy.f64.fmt.sb : Int)) = ka := by
              change max (ka + 52 - 52) (1 - 1023 - 52) = ka; omega
            rw [hmax]; rfl
          have hv := packRounded_value_of_finite (decide (S < 0)) (roundedPayload S.natAbs D ka) ka
            (by change _ ≤ 2 ^ 53; exact hq_hi) (by change -1074 ≤ ka; omega) (Or.inl hq_lo) (hr_pack ▸ hr_fin)
          rw [← hr_pack] at hv
          have hva := congrArg Int.natAbs hv
          simp only [Int.natAbs_mul, Int.natAbs_natCast] at hva
          have hsm : (signedMantissa (decide (S < 0)) (roundedPayload S.natAbs D ka)).natAbs = roundedPayload S.natAbs D ka := by
            cases decide (S < 0) <;> simp [signedMantissa]
          rw [hsm] at hva
          change r.toRat.2 * 2 ^ (ka + (52 : Nat)).toNat ≤ r.toRat.1.natAbs * 2 ^ (-(ka + (52 : Nat))).toNat
          rw [← rescale_le r.toRat.1.natAbs r.toRat.2 ka 52, hva]
          have := Nat.mul_le_mul_right (2 ^ ka.toNat * r.toRat.2) hq_lo
          simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
        omega
      -- `|a - r| ≤ |b| + 2^(ka - 1) ≤ (2^53 - 1) * 2^ka + 2^(ka - 1) < 2^53 * 2^ka`!
      have har_lt : (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)).natAbs * 2 ^ (-ka).toNat <
          (a.toRat.2 * r.toRat.2) * (2 ^ 53 * 2 ^ ka.toNat) := by
        have hid : (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)) * (b.toRat.2 : Int) =
            (r.toRat.1 * (D : Int) - S * (r.toRat.2 : Int)) * (-1) + (-b.toRat.1) * ((a.toRat.2 * r.toRat.2 : Nat) : Int) := by
          dsimp only [S, D]
          simp only [Int.natCast_mul, Int.mul_neg, Int.neg_mul, Int.mul_one, Int.neg_sub, Int.sub_mul, Int.add_mul]
          have t1 : a.toRat.1 * (r.toRat.2 : Int) * (b.toRat.2 : Int) = a.toRat.1 * (b.toRat.2 : Int) * (r.toRat.2 : Int) := by ac_rfl
          have t2 : r.toRat.1 * (a.toRat.2 : Int) * (b.toRat.2 : Int) = r.toRat.1 * ((a.toRat.2 : Int) * (b.toRat.2 : Int)) := by ac_rfl
          have t3 : b.toRat.1 * ((a.toRat.2 : Int) * (r.toRat.2 : Int)) = b.toRat.1 * (a.toRat.2 : Int) * (r.toRat.2 : Int) := by ac_rfl
          rw [t1, t2, t3]; omega
        have htri : (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)).natAbs * b.toRat.2 ≤
            (r.toRat.1 * (D : Int) - S * (r.toRat.2 : Int)).natAbs + b.toRat.1.natAbs * (a.toRat.2 * r.toRat.2) := by
          have h := Int.natAbs_add_le ((r.toRat.1 * (D : Int) - S * (r.toRat.2 : Int)) * (-1))
            ((-b.toRat.1) * ((a.toRat.2 * r.toRat.2 : Nat) : Int))
          rw [← hid] at h
          simpa only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast, show (-1 : Int).natAbs = 1 by decide,
            show (1 : Int).natAbs = 1 by decide, Nat.mul_one] using h
        -- `|a| ≤ (2^53 - 1) * 2^ka`, so `|b| ≤ (2^53 - 1) * 2^ka = (2^54 - 2) * 2^(ka - 1)`!
        have ha_max : a.toRat.1.natAbs * 2 ^ (-ka).toNat ≤ a.toRat.2 * ((2 ^ 53 - 1) * 2 ^ ka.toNat) := by
          have ha' := congrArg Int.natAbs (toRat_scaled a ha)
          simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha'
          have hsm : (signedMantissa a.signbit (decodedSignificand a)).natAbs = decodedSignificand a := by
            cases a.signbit <;> simp [signedMantissa]
          rw [hsm] at ha'; rw [ha']
          have hm : decodedSignificand a ≤ 2 ^ 53 - 1 := by have := (decodedSignificand_bounds a).1; change decodedSignificand a < 2 ^ 53 at this; omega
          have := Nat.mul_le_mul_right (2 ^ ka.toNat * a.toRat.2) hm
          simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
        have hb_max : b.toRat.1.natAbs * a.toRat.2 * 2 ^ (-(ka - 1)).toNat ≤ D * ((2 ^ 54 - 2) * 2 ^ (ka - 1).toNat) := by
          have h1a := Nat.mul_le_mul_right (2 ^ (-ka).toNat) hab_rat
          have hL0 : a.toRat.1.natAbs * b.toRat.2 * 2 ^ (-ka).toNat = a.toRat.1.natAbs * 2 ^ (-ka).toNat * b.toRat.2 := by ac_rfl
          rw [hL0] at h1a
          have h1 := Nat.le_trans h1a (Nat.mul_le_mul_right b.toRat.2 ha_max)
          have h2 : b.toRat.1.natAbs * a.toRat.2 * 2 ^ (-ka).toNat ≤ D * ((2 ^ 53 - 1) * 2 ^ ka.toNat) := by
            have hR : a.toRat.2 * ((2 ^ 53 - 1) * 2 ^ ka.toNat) * b.toRat.2 = D * ((2 ^ 53 - 1) * 2 ^ ka.toNat) := by dsimp only [D]; ac_rfl
            rw [hR] at h1; exact h1
          have hp1 := Int.toNat_sub_toNat_neg ka
          have hp2 := Int.toNat_sub_toNat_neg (ka - 1)
          have hexp : (-(ka - 1)).toNat + ka.toNat = (-ka).toNat + (1 + (ka - 1).toNat) := by omega
          have hpow : 2 ^ (-(ka - 1)).toNat * 2 ^ ka.toNat = 2 ^ (-ka).toNat * (2 * 2 ^ (ka - 1).toNat) := by
            rw [← Nat.pow_add, hexp, Nat.pow_add, Nat.pow_add, Nat.pow_one]
          have hm := Nat.mul_le_mul_right (2 ^ (-(ka - 1)).toNat) h2
          have hL : b.toRat.1.natAbs * a.toRat.2 * 2 ^ (-ka).toNat * 2 ^ (-(ka - 1)).toNat =
              (b.toRat.1.natAbs * a.toRat.2 * 2 ^ (-(ka - 1)).toNat) * 2 ^ (-ka).toNat := by ac_rfl
          have hR : D * ((2 ^ 53 - 1) * 2 ^ ka.toNat) * 2 ^ (-(ka - 1)).toNat =
              (D * ((2 ^ 54 - 2) * 2 ^ (ka - 1).toNat)) * 2 ^ (-ka).toNat := by
            calc
              _ = D * (2 ^ 53 - 1) * (2 ^ (-(ka - 1)).toNat * 2 ^ ka.toNat) := by ac_rfl
              _ = D * (2 ^ 53 - 1) * (2 ^ (-ka).toNat * (2 * 2 ^ (ka - 1).toNat)) := by rw [hpow]
              _ = D * (((2 ^ 53 - 1) * 2) * 2 ^ (ka - 1).toNat) * 2 ^ (-ka).toNat := by ac_rfl
              _ = _ := by rw [show (2 ^ 53 - 1) * 2 = 2 ^ 54 - 2 by decide]
          rw [hL, hR] at hm; exact Nat.le_of_mul_le_mul_right hm (Nat.two_pow_pos _)
        have h1 := Nat.mul_le_mul_right (2 ^ (-(ka - 1)).toNat) htri
        rw [Nat.add_mul] at h1
        have h2 := Nat.mul_le_mul_right r.toRat.2 hb_max
        have hA : b.toRat.1.natAbs * (a.toRat.2 * r.toRat.2) * 2 ^ (-(ka - 1)).toNat =
            b.toRat.1.natAbs * a.toRat.2 * 2 ^ (-(ka - 1)).toNat * r.toRat.2 := by ac_rfl
        rw [hA] at h1
        have hsum : (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)).natAbs * b.toRat.2 * 2 ^ (-(ka - 1)).toNat <
            (D * r.toRat.2) * (2 ^ 54 * 2 ^ (ka - 1).toNat) := by
          have hB : D * ((2 ^ 54 - 2) * 2 ^ (ka - 1).toNat) * r.toRat.2 = (D * r.toRat.2) * ((2 ^ 54 - 2) * 2 ^ (ka - 1).toNat) := by ac_rfl
          have hC : (D * r.toRat.2) * (2 ^ 54 * 2 ^ (ka - 1).toNat) =
              (D * r.toRat.2) * ((2 ^ 54 - 2) * 2 ^ (ka - 1).toNat) + D * r.toRat.2 * 2 ^ (ka - 1).toNat + D * r.toRat.2 * 2 ^ (ka - 1).toNat := by
            rw [show (2 : Nat) ^ 54 = (2 ^ 54 - 2) + 1 + 1 by decide, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add]
          have hpos : 0 < D * r.toRat.2 * 2 ^ (ka - 1).toNat := Nat.mul_pos (Nat.mul_pos hdab hdr) (Nat.two_pow_pos _)
          rw [hB] at h2; omega
        have hcancel : (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)).natAbs * 2 ^ (-(ka - 1)).toNat <
            (a.toRat.2 * r.toRat.2) * (2 ^ 54 * 2 ^ (ka - 1).toNat) := by
          have hL : (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)).natAbs * b.toRat.2 * 2 ^ (-(ka - 1)).toNat =
              ((a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)).natAbs * 2 ^ (-(ka - 1)).toNat) * b.toRat.2 := by ac_rfl
          have hR : (D * r.toRat.2) * (2 ^ 54 * 2 ^ (ka - 1).toNat) =
              ((a.toRat.2 * r.toRat.2) * (2 ^ 54 * 2 ^ (ka - 1).toNat)) * b.toRat.2 := by dsimp [D]; ac_rfl
          rw [hL, hR] at hsum; exact Nat.lt_of_mul_lt_mul_right hsum
        rw [rescale_lt _ _ ka 53]
        simpa only [show ka - 1 + (54 : Nat) = ka + (53 : Nat) by omega] using (rescale_lt _ _ (ka - 1) 54).mp hcancel
      have ht_ex := sub_exact_on_grid a r ka ha hr_fin (by omega) (by omega) (Int.le_refl _) hkr har_lt
      by_cases ht0 : t.toRat.1 = 0
      · have he_ex := exact_of_t_zero ht_ex.1 ht_ex.2 ht0
        exact ⟨ht_ex.1, he_ex.1, ht_ex.2, combine ht_ex.1 he_ex.1 ht_ex.2 he_ex.2⟩
      · have har_ge := nonzero_grid_ge ka (Int.le_refl _) hkr ht_ex.1 ht_ex.2 ht0
        have hkb_ge := kb_ge_of_err (ka - 1) (by omega) (by omega) herr53 (by simpa only [show ka - 1 + 1 = ka by omega] using har_ge)
        have he_ex := exact_e_of_grid ka (by omega) (Int.le_refl _) hkr ht_ex.1 ht_ex.2
          (err_lt_grid (ka - 1) ka herr53 (by omega))
        exact ⟨ht_ex.1, he_ex.1, ht_ex.2, combine ht_ex.1 he_ex.1 ht_ex.2 he_ex.2⟩
    · -- CASE 3: `2^53 * 2^ka ≤ |a + b| < 2^54 * 2^ka` (same sign, `|r| ≤ 2 * |a|`, `|b| ≥ 2^ka`!)
      have herr54 : (r.toRat.1 * (D : Int) - S * (r.toRat.2 : Int)).natAbs * 2 ^ (-ka).toNat ≤
          D * r.toRat.2 * 2 ^ ka.toNat := by
        have h := hr_err54.2; rw [← hr_eq] at h
        have he1 : (54 - (ka + 54)).toNat = (-ka).toNat := by congr 1; omega
        have he2 : (ka + 54 - 54).toNat = ka.toNat := by congr 1; omega
        rw [he1, he2] at h; exact h
      have hS0 : S ≠ 0 := by
        intro h0; rw [h0, Int.natAbs_zero, Nat.zero_mul] at hcase2
        exact hcase2 (Nat.mul_pos hdab (Nat.two_pow_pos _))
      have hfl_eq : Fl.floorLog2Rat S.natAbs D = ka + 53 := by
        have hge : ka + 53 ≤ Fl.floorLog2Rat S.natAbs D := by
          by_cases h : ka + 53 ≤ Fl.floorLog2Rat S.natAbs D
          · exact h
          · exfalso; have := (floorLog2Rat_lt_iff S.natAbs D (ka + 53) (by omega) hdab).mp (by omega); omega
        have hlt : Fl.floorLog2Rat S.natAbs D < ka + 54 :=
          (floorLog2Rat_lt_iff S.natAbs D (ka + 54) (by omega) hdab).mpr hS_lt_54
        omega
      have hk_eq : roundingScale FTy.f64.fmt S D = ka + 1 := by
        unfold roundingScale; rw [hfl_eq]; change max (ka + 53 - 52) (1 - 1023 - 52) = ka + 1; omega
      have hq_lo : 2 ^ 52 ≤ roundedPayload S.natAbs D (ka + 1) := by
        have hn := roundedPayload_normalized S.natAbs D 52 (-1074) (by omega) hdab
        dsimp only at hn; rw [hfl_eq, show max (ka + 53 - (52 : Nat)) (-1074) = ka + 1 by omega] at hn
        rcases hn with h | h
        · exact h
        · omega
      have hq_hi : roundedPayload S.natAbs D (ka + 1) ≤ decodedSignificand a := by
        -- `|S/D| ≤ 2 * |a| = (decodedSignificand a) * 2^(ka + 1)`!
        have hS_le_a : S.natAbs * 2 ^ (-(ka + 1)).toNat ≤ D * (decodedSignificand a * 2 ^ (ka + 1).toNat) := by
          have ha' := congrArg Int.natAbs (toRat_scaled a ha)
          simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha'
          have hsm : (signedMantissa a.signbit (decodedSignificand a)).natAbs = decodedSignificand a := by
            cases a.signbit <;> simp [signedMantissa]
          rw [hsm] at ha'
          have h1 := Nat.mul_le_mul_right (2 ^ (-ka).toNat) hS_le_2a
          have h2 : (2 * a.toRat.1.natAbs * b.toRat.2) * 2 ^ (-ka).toNat =
              D * (2 * decodedSignificand a * 2 ^ ka.toNat) := by
            calc
              _ = 2 * (a.toRat.1.natAbs * 2 ^ (-ka).toNat) * b.toRat.2 := by ac_rfl
              _ = 2 * (decodedSignificand a * 2 ^ ka.toNat * a.toRat.2) * b.toRat.2 := by rw [ha']
              _ = _ := by dsimp [D]; ac_rfl
          rw [h2] at h1
          have hp1 := Int.toNat_sub_toNat_neg ka
          have hp2 := Int.toNat_sub_toNat_neg (ka + 1)
          have hexp : (-(ka + 1)).toNat + 1 + ka.toNat = (-ka).toNat + (ka + 1).toNat := by omega
          have hpow : 2 ^ (-(ka + 1)).toNat * (2 * 2 ^ ka.toNat) = 2 ^ (-ka).toNat * 2 ^ (ka + 1).toNat := by
            rw [show 2 * 2 ^ ka.toNat = 2 ^ (1 + ka.toNat) by rw [Nat.pow_add, Nat.pow_one],
              ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
          have hm := Nat.mul_le_mul_right (2 ^ (-(ka + 1)).toNat) h1
          have hL : S.natAbs * 2 ^ (-ka).toNat * 2 ^ (-(ka + 1)).toNat = (S.natAbs * 2 ^ (-(ka + 1)).toNat) * 2 ^ (-ka).toNat := by ac_rfl
          have hR : D * (2 * decodedSignificand a * 2 ^ ka.toNat) * 2 ^ (-(ka + 1)).toNat =
              (D * (decodedSignificand a * 2 ^ (ka + 1).toNat)) * 2 ^ (-ka).toNat := by
            calc
              _ = D * decodedSignificand a * (2 ^ (-(ka + 1)).toNat * (2 * 2 ^ ka.toNat)) := by ac_rfl
              _ = D * decodedSignificand a * (2 ^ (-ka).toNat * 2 ^ (ka + 1).toNat) := by rw [hpow]
              _ = _ := by ac_rfl
          rw [hL, hR] at hm; exact Nat.le_of_mul_le_mul_right hm (Nat.two_pow_pos _)
        unfold roundedPayload
        split
        · rename_i hk0
          have hz : (-(ka + 1)).toNat = 0 := by omega
          rw [hz, Nat.pow_zero, Nat.mul_one] at hS_le_a
          exact roundQuotient_le_of_le _ _ _ (Nat.mul_pos hdab (Nat.two_pow_pos _))
            (by simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hS_le_a)
        · rename_i hk0
          have hz : (ka + 1).toNat = 0 := by omega
          rw [hz, Nat.pow_zero, Nat.mul_one] at hS_le_a
          exact roundQuotient_le_of_le _ _ _ hdab hS_le_a
      have hq_lt : roundedPayload S.natAbs D (ka + 1) < 2 ^ 53 :=
        Nat.lt_of_le_of_lt hq_hi (decodedSignificand_bounds a).1
      have hD0 : D ≠ 0 := Nat.ne_of_gt hdab
      have hr_pack : r = Fl.packRounded (decide (S < 0)) (roundedPayload S.natAbs D (ka + 1)) (ka + 1) := by
        rw [hr_eq]; unfold Fl.roundRat
        simp only [beq_iff_eq, hD0, hS0, ite_false, hfl_eq,
          show ¬ ka + 53 ≥ (FTy.f64.fmt.emax : Int) - FTy.f64.fmt.bias by change ¬ ka + 53 ≥ 2047 - 1023; omega,
          show ¬ ka + 53 < -((FTy.f64.fmt.bias : Int) + FTy.f64.fmt.sb) - 1 by change ¬ ka + 53 < -(1023 + 52) - 1; omega]
        have hmax : max (ka + 53 - (FTy.f64.fmt.sb : Int)) (1 - (FTy.f64.fmt.bias : Int) - (FTy.f64.fmt.sb : Int)) = ka + 1 := by
          change max (ka + 53 - 52) (1 - 1023 - 52) = ka + 1; omega
        rw [hmax]; rfl
      have hv := packRounded_value_of_finite (decide (S < 0)) (roundedPayload S.natAbs D (ka + 1)) (ka + 1)
        (by change _ ≤ 2 ^ 53; omega) (by change -1074 ≤ ka + 1; omega) (Or.inl hq_lo) (hr_pack ▸ hr_fin)
      rw [← hr_pack] at hv
      have hkr : ka ≤ decodedScale r := by
        have hkr_raw : (ka + 53) - 52 ≤ decodedScale r := by
          apply scale_ge_of_abs_ge r (ka + 53) hr_fin (by omega)
          have hva := congrArg Int.natAbs hv
          simp only [Int.natAbs_mul, Int.natAbs_natCast] at hva
          have hsm : (signedMantissa (decide (S < 0)) (roundedPayload S.natAbs D (ka + 1))).natAbs = roundedPayload S.natAbs D (ka + 1) := by
            cases decide (S < 0) <;> simp [signedMantissa]
          rw [hsm] at hva
          have h1 := Nat.mul_le_mul_right (2 ^ (ka + 1).toNat * r.toRat.2) hq_lo
          simp only [← Nat.mul_assoc] at h1
          rw [← hva] at h1
          have h2 : r.toRat.2 * (2 ^ 52 * 2 ^ (ka + 1).toNat) ≤ r.toRat.1.natAbs * 2 ^ (-(ka + 1)).toNat := by
            simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h1
          simpa only [show ka + 1 + (52 : Nat) = ka + 53 by omega] using (rescale_le _ _ (ka + 1) 52).mp h2
        omega
      -- Also `a` and `S` have the SAME sign (since `|b| ≤ |a|` and `|a + b| ≥ 2^53 * 2^ka > |a|`)!
      have hsame_sign : decide (S < 0) = a.signbit := by
        have ha_s := finite_numerator_sign a ha
        have hab_I := Int.ofNat_le.mpr hab_rat
        simp only [Int.natCast_mul] at hab_I
        have hbm : -(b.toRat.1.natAbs : Int) ≤ b.toRat.1 ∧ b.toRat.1 ≤ (b.toRat.1.natAbs : Int) := by omega
        have hm1 := Int.mul_le_mul_of_nonneg_right hbm.1 (Int.natCast_nonneg a.toRat.2)
        have hm2 := Int.mul_le_mul_of_nonneg_right hbm.2 (Int.natCast_nonneg a.toRat.2)
        rw [Int.neg_mul] at hm1
        cases hs : a.signbit
        · have han := ha_s.1 hs
          have hSpos : 0 < S := by
            have h1 := Int.ofNat_natAbs_of_nonneg han
            rw [h1] at hab_I
            have hnn : 0 ≤ S := by dsimp [S]; omega
            omega
          exact decide_eq_false (by omega)
        · have han := ha_s.2 hs
          have hSneg : S < 0 := by
            have h1 := Int.ofNat_natAbs_of_nonpos han
            rw [h1, Int.neg_mul] at hab_I
            have hnp : S ≤ 0 := by dsimp [S]; omega
            omega
          exact decide_eq_true hSneg
      -- So `r = ±q * 2^(ka + 1) = ±(2q) * 2^ka` with `2^52 ≤ q ≤ decodedSignificand a`, hence `|a - r| = |2q - decodedSignificand a| * 2^ka ≤ decodedSignificand a * 2^ka < 2^53 * 2^ka`!
      have har_lt : (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)).natAbs * 2 ^ (-ka).toNat <
          (a.toRat.2 * r.toRat.2) * (2 ^ 53 * 2 ^ ka.toNat) := by
        have hra := toRat_scaled a ha
        rw [hsame_sign] at hv
        -- Express `r.1 * 2^(-ka) = signedMantissa a.signbit (2 * q) * 2^ka * r.2`!
        let q := roundedPayload S.natAbs D (ka + 1)
        have hrr_ka : r.toRat.1 * (2 ^ (-ka).toNat : Nat) =
            signedMantissa a.signbit (2 * q) * (2 ^ ka.toNat : Nat) * (r.toRat.2 : Int) := by
          have hp1 := Int.toNat_sub_toNat_neg ka
          have hp2 := Int.toNat_sub_toNat_neg (ka + 1)
          have hexp : (-(ka + 1)).toNat + 1 + ka.toNat = (-ka).toNat + (ka + 1).toNat := by omega
          have hpow : ((2 ^ (-(ka + 1)).toNat : Nat) : Int) * (2 * ((2 ^ ka.toNat : Nat) : Int)) =
              ((2 ^ (-ka).toNat : Nat) : Int) * ((2 ^ (ka + 1).toNat : Nat) : Int) := by
            have hN : 2 ^ (-(ka + 1)).toNat * (2 * 2 ^ ka.toNat) = 2 ^ (-ka).toNat * 2 ^ (ka + 1).toNat := by
              rw [show 2 * 2 ^ ka.toNat = 2 ^ (1 + ka.toNat) by rw [Nat.pow_add, Nat.pow_one],
                ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
            change ((2 ^ (-(ka + 1)).toNat : Nat) : Int) * (((2 : Nat) : Int) * ((2 ^ ka.toNat : Nat) : Int)) = _
            simp only [← Int.natCast_mul]
            exact congrArg (fun n : Nat => (n : Int)) hN
          apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos (-(ka + 1)).toNat)))
          rw [Nat.mul_comm 2 q, signedMantissa_mul]
          calc
            r.toRat.1 * (2 ^ (-ka).toNat : Nat) * (2 ^ (-(ka + 1)).toNat : Nat) =
                (r.toRat.1 * (2 ^ (-(ka + 1)).toNat : Nat)) * (2 ^ (-ka).toNat : Nat) := by ac_rfl
            _ = signedMantissa a.signbit q * (((2 ^ (-ka).toNat : Nat) : Int) * ((2 ^ (ka + 1).toNat : Nat) : Int)) * (r.toRat.2 : Int) := by
                rw [hv]; ac_rfl
            _ = signedMantissa a.signbit q * (((2 ^ (-(ka + 1)).toNat : Nat) : Int) * (2 * ((2 ^ ka.toNat : Nat) : Int))) * (r.toRat.2 : Int) := by
                rw [← hpow]
            _ = _ := by change _ = signedMantissa a.signbit q * 2 * _ * _ * _; ac_rfl
        have hdiff : (a.toRat.1 * (r.toRat.2 : Int) - r.toRat.1 * (a.toRat.2 : Int)) * (2 ^ (-ka).toNat : Nat) =
            (signedMantissa a.signbit (decodedSignificand a) - signedMantissa a.signbit (2 * q)) *
              (2 ^ ka.toNat : Nat) * ((a.toRat.2 * r.toRat.2 : Nat) : Int) := by
          simp only [Int.sub_mul, Int.natCast_mul]
          calc
            _ = (a.toRat.1 * (2 ^ (-ka).toNat : Nat)) * (r.toRat.2 : Int) -
                (r.toRat.1 * (2 ^ (-ka).toNat : Nat)) * (a.toRat.2 : Int) := by congr 1 <;> ac_rfl
            _ = _ := by rw [hra, hrr_ka]; congr 1 <;> ac_rfl
        have hmdiff : (signedMantissa a.signbit (decodedSignificand a) - signedMantissa a.signbit (2 * q)).natAbs < 2 ^ 53 := by
          have hm_hi := (decodedSignificand_bounds a).1
          change decodedSignificand a < 2 ^ 53 at hm_hi
          cases a.signbit <;> simp only [signedMantissa, Bool.false_eq_true, ite_true, ite_false] <;> omega
        have ha' := congrArg Int.natAbs hdiff
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha'
        rw [ha']
        have := Nat.mul_lt_mul_of_pos_right hmdiff (Nat.mul_pos (Nat.two_pow_pos ka.toNat) (Nat.mul_pos hda hdr))
        simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
      have ht_ex := sub_exact_on_grid a r ka ha hr_fin (by omega) (by omega) (Int.le_refl _) hkr har_lt
      -- In Case 3, `|b| ≥ 2^ka` directly (since `|a| ≤ (2^53 - 1) * 2^ka` and `|a| + |b| ≥ 2^53 * 2^ka`)!
      have hkb_ge : ka - 52 ≤ decodedScale b := by
        apply scale_ge_of_abs_ge b ka hb (by omega)
        have hS_ge : D * (2 ^ 53 * 2 ^ ka.toNat) ≤ S.natAbs * 2 ^ (-ka).toNat :=
          (rescale_le S.natAbs D ka 53).mpr (by
            change D * 2 ^ (ka + 53).toNat ≤ S.natAbs * 2 ^ (-(ka + 53)).toNat; omega)
        have ha_max : a.toRat.1.natAbs * 2 ^ (-ka).toNat ≤ a.toRat.2 * ((2 ^ 53 - 1) * 2 ^ ka.toNat) := by
          have ha' := congrArg Int.natAbs (toRat_scaled a ha)
          simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha'
          have hsm : (signedMantissa a.signbit (decodedSignificand a)).natAbs = decodedSignificand a := by
            cases a.signbit <;> simp [signedMantissa]
          rw [hsm] at ha'; rw [ha']
          have hm : decodedSignificand a ≤ 2 ^ 53 - 1 := by have := (decodedSignificand_bounds a).1; change decodedSignificand a < 2 ^ 53 at this; omega
          have := Nat.mul_le_mul_right (2 ^ ka.toNat * a.toRat.2) hm
          simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
        have htri := Int.natAbs_add_le (a.toRat.1 * (b.toRat.2 : Int)) (b.toRat.1 * (a.toRat.2 : Int))
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
        have h1 := Nat.mul_le_mul_right (2 ^ (-ka).toNat) htri
        rw [Nat.add_mul] at h1
        have h2 := Nat.mul_le_mul_right b.toRat.2 ha_max
        have hA : a.toRat.1.natAbs * b.toRat.2 * 2 ^ (-ka).toNat = a.toRat.1.natAbs * 2 ^ (-ka).toNat * b.toRat.2 := by ac_rfl
        have hB : a.toRat.2 * ((2 ^ 53 - 1) * 2 ^ ka.toNat) * b.toRat.2 = D * ((2 ^ 53 - 1) * 2 ^ ka.toNat) := by dsimp only [D]; ac_rfl
        have hC : D * (2 ^ 53 * 2 ^ ka.toNat) = D * ((2 ^ 53 - 1) * 2 ^ ka.toNat) + D * 2 ^ ka.toNat := by
          rw [show (2 : Nat) ^ 53 = (2 ^ 53 - 1) + 1 by decide, Nat.add_mul, Nat.one_mul, Nat.mul_add]
        rw [hA] at h1; rw [hB] at h2; rw [hC] at hS_ge
        dsimp only [S] at hS_ge
        have h3 : D * 2 ^ ka.toNat ≤ b.toRat.1.natAbs * a.toRat.2 * 2 ^ (-ka).toNat := by omega
        have hL : D * 2 ^ ka.toNat = (b.toRat.2 * 2 ^ ka.toNat) * a.toRat.2 := by dsimp [D]; ac_rfl
        have hR : b.toRat.1.natAbs * a.toRat.2 * 2 ^ (-ka).toNat = (b.toRat.1.natAbs * 2 ^ (-ka).toNat) * a.toRat.2 := by ac_rfl
        rw [hL, hR] at h3; exact Nat.le_of_mul_le_mul_right h3 hda
      have he_ex := exact_e_of_grid ka (by omega) (Int.le_refl _) hkr ht_ex.1 ht_ex.2
        (err_lt_grid ka ka herr54 (by omega))
      exact ⟨ht_ex.1, he_ex.1, ht_ex.2, combine ht_ex.1 he_ex.1 ht_ex.2 he_ex.2⟩

/-! ## General `twoSub` specification (`y1 = fl(r - w)`, `y2 = fl(fl(r - y1) - w)`) -/

/-- For finite `r, w` with `r.expField ≤ 2000`, `w.expField ≤ 2000`, and neither being subnormal-tiny
(when `w ≠ 0`, `100 ≤ w.expField`, and when `r ≠ 0`, `100 ≤ r.expField`):
- `y1 = sub_float r w`, `y2 = sub_float (sub_float r y1) w` are finite,
- `y1 = 0 → y2 = 0`,
- `|y2| ≤ |y1| / 2^48`,
- if `w.magnitude ≤ r.magnitude`, then `y1 + y2 = r - w` EXACTLY,
- always, `|y1 + y2 - (r - w)| ≤ 4 * 2^(decodedScale w)`! -/
theorem twoSub_spec (r w : F64)
    (hr : r.isfinite = true) (hw : w.isfinite = true)
    (hre : r.toRat.1 = 0 ∨ (100 ≤ r.expField ∧ r.expField ≤ 2000))
    (hwe : w.toRat.1 = 0 ∨ (100 ≤ w.expField ∧ w.expField ≤ 2000)) :
    let y1 := sub_float r w
    let y2 := sub_float (sub_float r y1) w
    y1.isfinite = true ∧ y2.isfinite = true ∧
      (y1.toRat.1 = 0 → y2.toRat.1 = 0) ∧
      y2.toRat.1.natAbs * 2 ^ 48 * y1.toRat.2 ≤ y1.toRat.1.natAbs * y2.toRat.2 ∧
      (w.magnitude ≤ r.magnitude →
        (y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) * ((r.toRat.2 * w.toRat.2 : Nat) : Int) =
          (r.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int)) * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int)) ∧
      ((y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) * ((r.toRat.2 * w.toRat.2 : Nat) : Int) -
        (r.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int)) * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int)).natAbs *
        2 ^ (-decodedScale w).toNat ≤ (r.toRat.2 * w.toRat.2 * y1.toRat.2 * y2.toRat.2) * (4 * 2 ^ (decodedScale w).toNat) := by
  let y1 := sub_float r w
  let t := sub_float r y1
  let y2 := sub_float t w
  have hdr := den_pos r hr
  have hdw := den_pos w hw
  have hnw_fin : w.neg.isfinite = true := by rw [DivisionZero.neg_finite .f64]; exact hw
  have hnw_rat := RemainderSigned.neg_toRat .f64 w hw
  have hnw_mag : w.neg.magnitude = w.magnitude := by
    rw [NaNEncoding.magnitude_parts, NaNEncoding.magnitude_parts,
      (DivisionZero.neg_fields .f64 w).1, (DivisionZero.neg_fields .f64 w).2.1]
  have hy1_add : y1 = add_float r w.neg := by
    unfold y1 sub_float jlSubFloat floatSub add_float jlAddFloat
    simp only [DivisionZero.finite_not_nan r hr, DivisionZero.finite_not_nan w hw, Bool.false_eq_true, ite_false]
  have hy2_add : t.isfinite = true → y2 = add_float t w.neg := fun ht => by
    unfold y2 sub_float jlSubFloat floatSub add_float jlAddFloat
    simp only [DivisionZero.finite_not_nan t ht, DivisionZero.finite_not_nan w hw, Bool.false_eq_true, ite_false]
  -- Helper when `r.toRat.1 = 0`: `y1 = -w`, `t = w`, `y2 = 0`!
  have zero_r_case : r.toRat.1 = 0 →
      y1.isfinite = true ∧ y2.isfinite = true ∧
      (y1.toRat.1 = 0 → y2.toRat.1 = 0) ∧
      y2.toRat.1.natAbs * 2 ^ 48 * y1.toRat.2 ≤ y1.toRat.1.natAbs * y2.toRat.2 ∧
      (w.magnitude ≤ r.magnitude →
        (y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) * ((r.toRat.2 * w.toRat.2 : Nat) : Int) =
          (r.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int)) * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int)) ∧
      ((y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) * ((r.toRat.2 * w.toRat.2 : Nat) : Int) -
        (r.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int)) * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int)).natAbs *
        2 ^ (-decodedScale w).toNat ≤ (r.toRat.2 * w.toRat.2 * y1.toRat.2 * y2.toRat.2) * (4 * 2 ^ (decodedScale w).toNat) := by
    intro hr0
    have hy1_eq : y1.isfinite = true ∧ y1.toRat.1 * (w.toRat.2 : Int) = (-w.toRat.1) * (y1.toRat.2 : Int) := by
      have hwb := decodedScale_bounds .f64 w hw
      change -1074 ≤ decodedScale w ∧ decodedScale w + 1023 + 52 < 2047 at hwb
      have hsc := toRat_scaled w.neg hnw_fin
      have hnd : decodedScale w.neg = decodedScale w := by unfold decodedScale; rw [(DivisionZero.neg_fields .f64 w).1]
      have hnm : decodedSignificand w.neg = decodedSignificand w := by
        unfold decodedSignificand; rw [(DivisionZero.neg_fields .f64 w).1, (DivisionZero.neg_fields .f64 w).2.1]
      rw [hnw_rat, hnd, hnm] at hsc
      have hgrid : (r.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int)) * (2 ^ (-decodedScale w).toNat : Nat) =
          signedMantissa w.neg.signbit (decodedSignificand w) * (2 ^ (decodedScale w).toNat : Nat) * ((r.toRat.2 * w.toRat.2 : Nat) : Int) := by
        rw [hr0, Int.zero_mul, Int.zero_sub, Int.natCast_mul]
        calc
          -(w.toRat.1 * (r.toRat.2 : Int)) * (2 ^ (-decodedScale w).toNat : Nat) =
              ((-w.toRat.1) * (2 ^ (-decodedScale w).toNat : Nat)) * (r.toRat.2 : Int) := by rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]; congr 1; ac_rfl
          _ = _ := by rw [hsc]; ac_rfl
      have h := round64_dyadic_exact _ (r.toRat.2 * w.toRat.2) (r.signbit && !w.signbit) w.neg.signbit
        (decodedSignificand w) (decodedScale w) (Nat.mul_pos hdr hdw) (decodedSignificand_bounds w).1 hwb.1 (by omega) hgrid
      rw [← sub_float_eq r w hr hw] at h
      refine ⟨h.1, ?_⟩
      have h2 := h.2
      rw [hr0, Int.zero_mul, Int.zero_sub, Int.natCast_mul] at h2
      apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr hdr))
      calc
        y1.toRat.1 * (w.toRat.2 : Int) * (r.toRat.2 : Int) = y1.toRat.1 * ((r.toRat.2 : Int) * (w.toRat.2 : Int)) := by ac_rfl
        _ = -(w.toRat.1 * (r.toRat.2 : Int)) * (y1.toRat.2 : Int) := h2
        _ = (-w.toRat.1) * (y1.toRat.2 : Int) * (r.toRat.2 : Int) := by rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]; congr 1; ac_rfl
    have ht_eq : t.isfinite = true ∧ t.toRat.1 * (w.toRat.2 : Int) = w.toRat.1 * (t.toRat.2 : Int) := by
      have hwb := decodedScale_bounds .f64 w hw
      change -1074 ≤ decodedScale w ∧ decodedScale w + 1023 + 52 < 2047 at hwb
      have hsc := toRat_scaled w hw
      have hdy1 := den_pos y1 hy1_eq.1
      have hgrid : (r.toRat.1 * (y1.toRat.2 : Int) - y1.toRat.1 * (r.toRat.2 : Int)) * (2 ^ (-decodedScale w).toNat : Nat) =
          signedMantissa w.signbit (decodedSignificand w) * (2 ^ (decodedScale w).toNat : Nat) * ((r.toRat.2 * y1.toRat.2 : Nat) : Int) := by
        rw [hr0, Int.zero_mul, Int.zero_sub, Int.natCast_mul]
        apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr hdw))
        calc
          -(y1.toRat.1 * (r.toRat.2 : Int)) * (2 ^ (-decodedScale w).toNat : Nat) * (w.toRat.2 : Int) =
              -(y1.toRat.1 * (w.toRat.2 : Int)) * ((r.toRat.2 : Int) * (2 ^ (-decodedScale w).toNat : Nat)) := by
                rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]; congr 1; ac_rfl
          _ = (w.toRat.1 * (2 ^ (-decodedScale w).toNat : Nat)) * ((r.toRat.2 : Int) * (y1.toRat.2 : Int)) := by
                rw [hy1_eq.2, Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.neg_neg]; ac_rfl
          _ = _ := by rw [hsc]; ac_rfl
      have h := round64_dyadic_exact _ (r.toRat.2 * y1.toRat.2) (r.signbit && !y1.signbit) w.signbit
        (decodedSignificand w) (decodedScale w) (Nat.mul_pos hdr hdy1) (decodedSignificand_bounds w).1 hwb.1 (by omega) hgrid
      rw [← sub_float_eq r y1 hr hy1_eq.1] at h
      refine ⟨h.1, ?_⟩
      have h2 := h.2
      rw [hr0, Int.zero_mul, Int.zero_sub, Int.natCast_mul] at h2
      apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.mul_pos hdr hdy1)))
      calc
        t.toRat.1 * (w.toRat.2 : Int) * ((r.toRat.2 * y1.toRat.2 : Nat) : Int) =
            (t.toRat.1 * ((r.toRat.2 : Int) * (y1.toRat.2 : Int))) * (w.toRat.2 : Int) := by simp only [Int.natCast_mul]; ac_rfl
        _ = (-(y1.toRat.1 * (w.toRat.2 : Int))) * ((r.toRat.2 : Int) * (t.toRat.2 : Int)) := by
            rw [h2, Int.neg_mul, Int.neg_mul, Int.neg_mul]; congr 1; ac_rfl
        _ = w.toRat.1 * (t.toRat.2 : Int) * ((r.toRat.2 * y1.toRat.2 : Nat) : Int) := by
            rw [hy1_eq.2, Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.neg_neg]; simp only [Int.natCast_mul]; ac_rfl
    have hy2_0 : y2.isfinite = true ∧ y2.toRat.1 = 0 := by
      have hd0 : t.toRat.2 * w.toRat.2 ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (den_pos t ht_eq.1) hdw)
      have h0 : t.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (t.toRat.2 : Int) = 0 := by rw [ht_eq.2]; omega
      dsimp only [y2]; rw [sub_float_eq t w ht_eq.1 hw, h0]
      simp only [Fl.roundRat, beq_iff_eq, hd0, ite_false, ite_true, DecodedPacking.zero_numerator]
      exact ⟨RationalRounding.zero_finite .f64 _, trivial⟩
    have hexact : (y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) * ((r.toRat.2 * w.toRat.2 : Nat) : Int) =
        (r.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int)) * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int) := by
      rw [hy2_0.2, hr0, Int.zero_mul, Int.add_zero, Int.zero_mul, Int.zero_sub, Int.natCast_mul, Int.natCast_mul]
      calc
        y1.toRat.1 * (y2.toRat.2 : Int) * ((r.toRat.2 : Int) * (w.toRat.2 : Int)) =
            (y1.toRat.1 * (w.toRat.2 : Int)) * ((r.toRat.2 : Int) * (y2.toRat.2 : Int)) := by ac_rfl
        _ = (-w.toRat.1) * (y1.toRat.2 : Int) * ((r.toRat.2 : Int) * (y2.toRat.2 : Int)) := by rw [hy1_eq.2]
        _ = -(w.toRat.1 * (r.toRat.2 : Int)) * ((y1.toRat.2 : Int) * (y2.toRat.2 : Int)) := by rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]; congr 1; ac_rfl
    refine ⟨hy1_eq.1, hy2_0.1, fun _ => hy2_0.2, ?_, fun _ => hexact, ?_⟩
    · rw [hy2_0.2]; simp
    · rw [hexact, Int.sub_self]; simp
  -- Helper when `w.toRat.1 = 0`: `y1 = r`, `t = 0`, `y2 = 0`!
  have zero_w_case : w.toRat.1 = 0 →
      y1.isfinite = true ∧ y2.isfinite = true ∧
      (y1.toRat.1 = 0 → y2.toRat.1 = 0) ∧
      y2.toRat.1.natAbs * 2 ^ 48 * y1.toRat.2 ≤ y1.toRat.1.natAbs * y2.toRat.2 ∧
      (w.magnitude ≤ r.magnitude →
        (y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) * ((r.toRat.2 * w.toRat.2 : Nat) : Int) =
          (r.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int)) * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int)) ∧
      ((y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) * ((r.toRat.2 * w.toRat.2 : Nat) : Int) -
        (r.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int)) * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int)).natAbs *
        2 ^ (-decodedScale w).toNat ≤ (r.toRat.2 * w.toRat.2 * y1.toRat.2 * y2.toRat.2) * (4 * 2 ^ (decodedScale w).toNat) := by
    intro hw0
    have hy1_eq : y1.isfinite = true ∧ y1.toRat.1 * (r.toRat.2 : Int) = r.toRat.1 * (y1.toRat.2 : Int) := by
      have hrb := decodedScale_bounds .f64 r hr
      change -1074 ≤ decodedScale r ∧ decodedScale r + 1023 + 52 < 2047 at hrb
      have hsc := toRat_scaled r hr
      have hgrid : (r.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int)) * (2 ^ (-decodedScale r).toNat : Nat) =
          signedMantissa r.signbit (decodedSignificand r) * (2 ^ (decodedScale r).toNat : Nat) * ((r.toRat.2 * w.toRat.2 : Nat) : Int) := by
        rw [hw0, Int.zero_mul, Int.sub_zero, Int.natCast_mul]
        calc
          r.toRat.1 * (w.toRat.2 : Int) * (2 ^ (-decodedScale r).toNat : Nat) =
              (r.toRat.1 * (2 ^ (-decodedScale r).toNat : Nat)) * (w.toRat.2 : Int) := by ac_rfl
          _ = _ := by rw [hsc]; ac_rfl
      have h := round64_dyadic_exact _ (r.toRat.2 * w.toRat.2) (r.signbit && !w.signbit) r.signbit
        (decodedSignificand r) (decodedScale r) (Nat.mul_pos hdr hdw) (decodedSignificand_bounds r).1 hrb.1 (by omega) hgrid
      rw [← sub_float_eq r w hr hw] at h
      refine ⟨h.1, ?_⟩
      have h2 := h.2
      rw [hw0, Int.zero_mul, Int.sub_zero, Int.natCast_mul] at h2
      apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr hdw))
      calc
        y1.toRat.1 * (r.toRat.2 : Int) * (w.toRat.2 : Int) = y1.toRat.1 * ((r.toRat.2 : Int) * (w.toRat.2 : Int)) := by ac_rfl
        _ = r.toRat.1 * (w.toRat.2 : Int) * (y1.toRat.2 : Int) := h2
        _ = r.toRat.1 * (y1.toRat.2 : Int) * (w.toRat.2 : Int) := by ac_rfl
    have ht_0 : t.isfinite = true ∧ t.toRat.1 = 0 := by
      have hd0 : r.toRat.2 * y1.toRat.2 ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hdr (den_pos y1 hy1_eq.1))
      have h0 : r.toRat.1 * (y1.toRat.2 : Int) - y1.toRat.1 * (r.toRat.2 : Int) = 0 := by rw [hy1_eq.2]; omega
      dsimp only [t]; rw [sub_float_eq r y1 hr hy1_eq.1, h0]
      simp only [Fl.roundRat, beq_iff_eq, hd0, ite_false, ite_true, DecodedPacking.zero_numerator]
      exact ⟨RationalRounding.zero_finite .f64 _, trivial⟩
    have hy2_0 : y2.isfinite = true ∧ y2.toRat.1 = 0 := by
      have hd0 : t.toRat.2 * w.toRat.2 ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (den_pos t ht_0.1) hdw)
      have h0 : t.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (t.toRat.2 : Int) = 0 := by rw [ht_0.2, hw0]; simp
      dsimp only [y2]; rw [sub_float_eq t w ht_0.1 hw, h0]
      simp only [Fl.roundRat, beq_iff_eq, hd0, ite_false, ite_true, DecodedPacking.zero_numerator]
      exact ⟨RationalRounding.zero_finite .f64 _, trivial⟩
    have hexact : (y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) * ((r.toRat.2 * w.toRat.2 : Nat) : Int) =
        (r.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int)) * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int) := by
      rw [hy2_0.2, hw0, Int.zero_mul, Int.add_zero, Int.zero_mul, Int.sub_zero, Int.natCast_mul, Int.natCast_mul]
      calc
        y1.toRat.1 * (y2.toRat.2 : Int) * ((r.toRat.2 : Int) * (w.toRat.2 : Int)) =
            (y1.toRat.1 * (r.toRat.2 : Int)) * ((w.toRat.2 : Int) * (y2.toRat.2 : Int)) := by ac_rfl
        _ = r.toRat.1 * (y1.toRat.2 : Int) * ((w.toRat.2 : Int) * (y2.toRat.2 : Int)) := by rw [hy1_eq.2]
        _ = _ := by ac_rfl
    refine ⟨hy1_eq.1, hy2_0.1, fun _ => hy2_0.2, ?_, fun _ => hexact, ?_⟩
    · rw [hy2_0.2]; simp
    · rw [hexact, Int.sub_self]; simp
  rcases hre with hr0 | ⟨hreL, hreU⟩
  · exact zero_r_case hr0
  rcases hwe with hw0 | ⟨hweL, hweU⟩
  · exact zero_w_case hw0
  -- Both `r` and `w` are normal with `expField ∈ [100, 2000]`!
  by_cases hmag : w.magnitude ≤ r.magnitude
  · -- `|w| ≤ |r|`: `fastTwoSum_exact r w.neg` gives `y1 + y2 = r - w` EXACTLY!
    have hfts := fastTwoSum_exact r w.neg hr hnw_fin hreL hreU (by rw [hnw_mag]; exact hmag)
    have ht_fin : t.isfinite = true := by dsimp only [t]; rw [hy1_add]; exact hfts.2.1
    have hy1_fin : y1.isfinite = true := by rw [hy1_add]; exact hfts.1
    have hy2_fin : y2.isfinite = true := by rw [hy2_add ht_fin]; dsimp only [t]; rw [hy1_add]; exact hfts.2.2.1
    have hexact : (y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) * ((r.toRat.2 * w.toRat.2 : Nat) : Int) =
        (r.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int)) * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int) := by
      have h := hfts.2.2.2.2
      rw [← hy1_add] at h; rw [← hy2_add ht_fin, hnw_rat] at h
      simpa only [Int.neg_mul, ← Int.sub_eq_add_neg] using h
    have hy2_rel : (y1.toRat.1 = 0 → y2.toRat.1 = 0) ∧
        y2.toRat.1.natAbs * 2 ^ 48 * y1.toRat.2 ≤ y1.toRat.1.natAbs * y2.toRat.2 := by
      -- Since `y2 = (r - w) - y1` is the exact rounding error of `y1 = fl(r - w)`, `|y2| ≤ 0.5 ulp(y1) ≤ |y1| / 2^52`!
      let S := r.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int)
      let D := r.toRat.2 * w.toRat.2
      have hdy1 := den_pos y1 hy1_fin
      have hdy2 := den_pos y2 hy2_fin
      have hy2_eq_err : y2.toRat.1 * ((D * y1.toRat.2 : Nat) : Int) =
          (S * (y1.toRat.2 : Int) - y1.toRat.1 * (D : Int)) * (y2.toRat.2 : Int) := by
        simp only [S, D, Int.natCast_mul] at hexact ⊢
        rw [Int.add_mul] at hexact
        have h1 : y1.toRat.1 * (y2.toRat.2 : Int) * ((r.toRat.2 : Int) * (w.toRat.2 : Int)) =
            y1.toRat.1 * ((r.toRat.2 : Int) * (w.toRat.2 : Int)) * (y2.toRat.2 : Int) := by ac_rfl
        have h2 : y2.toRat.1 * (y1.toRat.2 : Int) * ((r.toRat.2 : Int) * (w.toRat.2 : Int)) =
            y2.toRat.1 * ((r.toRat.2 : Int) * (w.toRat.2 : Int) * (y1.toRat.2 : Int)) := by ac_rfl
        have h3 : (r.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int)) * ((y1.toRat.2 : Int) * (y2.toRat.2 : Int)) =
            (r.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int)) * (y1.toRat.2 : Int) * (y2.toRat.2 : Int) := by ac_rfl
        rw [h1, h2, h3] at hexact; rw [Int.sub_mul]; omega
      have hy1_rr : y1 = Fl.roundRat S D (r.signbit && !w.signbit) := sub_float_eq r w hr hw
      have hD0 : D ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hdr hdw)
      by_cases hS0 : S = 0
      · have hy10 : y1.toRat.1 = 0 := by
          rw [hy1_rr, hS0]; simp [Fl.roundRat, hD0, DecodedPacking.zero_numerator]
        have hy20 : y2.toRat.1 = 0 := by
          rw [hS0, hy10, Int.zero_mul, Int.zero_mul, Int.sub_self, Int.zero_mul] at hy2_eq_err
          have hne : ((D * y1.toRat.2 : Nat) : Int) ≠ 0 :=
            Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos hdr hdw) hdy1))
          exact (Int.mul_eq_zero.mp hy2_eq_err).resolve_right hne
        exact ⟨fun _ => hy20, by rw [hy20]; simp⟩
      · -- `S ≠ 0`: since `r, w` have `expField ≥ 100`, `|S/D| ≥ 2^(min kr kw) ≥ 2^(-975)` (normal!).
        -- Wait: `w` and `r` both have `expField ≥ 100`, so `decodedScale r ≥ -975`, `decodedScale w ≥ -975`!
        -- So `S/D` is a nonzero multiple of `2^(-975)`, hence `Fl.floorLog2Rat S.natAbs D ≥ -975`!
        -- Therefore `y1` is nonzero normal with `|y2| = |y1 - S/D| ≤ 2^(e - 53)` while `|y1| ≥ 2^e`!
        have hkr_lo : -975 ≤ decodedScale r := by
          unfold decodedScale; rw [ite_eq_right (by omega : r.expField ≠ 0)]
          change -975 ≤ (r.expField : Int) - 1023 - 52; omega
        have hkw_lo : -975 ≤ decodedScale w := by
          unfold decodedScale; rw [ite_eq_right (by omega : w.expField ≠ 0)]
          change -975 ≤ (w.expField : Int) - 1023 - 52; omega
        have hS_ge : D ≤ S.natAbs * 2 ^ 975 := by
          have hrr := toRat_on_coarser_scale r (-975) hr hkr_lo
          have hrw := toRat_on_coarser_scale w (-975) hw hkw_lo
          let mr := signedMantissa r.signbit (decodedSignificand r * 2 ^ (decodedScale r - (-975)).toNat)
          let mw := signedMantissa w.signbit (decodedSignificand w * 2 ^ (decodedScale w - (-975)).toNat)
          have hSg : S * (2 ^ 975 : Nat) = (mr - mw) * (D : Int) := by
            simp only [S, D, Int.sub_mul, Int.natCast_mul]
            have h0 : (-975 : Int).toNat = 0 := by decide
            have h1 : (-(-975 : Int)).toNat = 975 := by decide
            rw [h0, h1, Nat.pow_zero, Int.natCast_one, Int.mul_one] at hrr hrw
            calc
              _ = (r.toRat.1 * (2 ^ 975 : Nat)) * (w.toRat.2 : Int) -
                  (w.toRat.1 * (2 ^ 975 : Nat)) * (r.toRat.2 : Int) := by congr 1 <;> ac_rfl
              _ = mr * ((r.toRat.2 : Int) * (w.toRat.2 : Int)) -
                  mw * ((r.toRat.2 : Int) * (w.toRat.2 : Int)) := by rw [hrr, hrw]; congr 1 <;> ac_rfl
          have hmne : mr - mw ≠ 0 := by
            intro h0; rw [h0, Int.zero_mul] at hSg
            exact hS0 ((Int.mul_eq_zero.mp hSg).resolve_right (by have := Nat.two_pow_pos 975; omega))
          have ha := congrArg Int.natAbs hSg
          simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha
          rw [ha]; exact Nat.le_mul_of_pos_left D (by omega)
        let e := Fl.floorLog2Rat S.natAbs D
        have he_lo : -975 ≤ e := by
          by_cases h : -975 ≤ e
          · exact h
          · exfalso
            have hlt := (floorLog2Rat_lt_iff S.natAbs D (-975) (by omega) (Nat.mul_pos hdr hdw)).mp (by omega)
            simp only [show (-975 : Int).toNat = 0 by decide, show (-(-975 : Int)).toNat = 975 by decide,
              Nat.pow_zero, Nat.mul_one] at hlt
            omega
        have hk_eq : roundingScale FTy.f64.fmt S D = e - 52 := by
          unfold roundingScale; change max (e - 52) (1 - 1023 - 52) = e - 52; omega
        have herr0 := RationalError.roundRat_half_spacing_abs .f64 S D (r.signbit && !w.signbit)
          (Nat.mul_pos hdr hdw) (hy1_rr ▸ hy1_fin)
        dsimp only at herr0
        have herr : 2 * (y1.toRat.1 * (D : Int) - S * (y1.toRat.2 : Int)).natAbs * 2 ^ (-(e - 52)).toNat ≤
            D * y1.toRat.2 * 2 ^ (e - 52).toNat := by
          rw [hy1_rr, ← hk_eq]; exact herr0
        -- Also `y1` has `|y1| ≥ 2^e`!
        have hy1_ge : y1.toRat.2 * 2 ^ e.toNat ≤ y1.toRat.1.natAbs * 2 ^ (-e).toNat := by
          have hq_lo : 2 ^ 52 ≤ roundedPayload S.natAbs D (e - 52) := by
            have hn := roundedPayload_normalized S.natAbs D 52 (-1074) (by omega) (Nat.mul_pos hdr hdw)
            dsimp only at hn; rw [show max (e - (52 : Nat)) (-1074) = e - 52 by omega] at hn
            rcases hn with h | h
            · exact h
            · omega
          have hq_hi : roundedPayload S.natAbs D (e - 52) ≤ 2 ^ 53 :=
            scaled_roundQuotient_bound S.natAbs D 52 (e - 52) (Nat.mul_pos hdr hdw) (by change e ≤ e - 52 + (52 : Nat); omega)
          have he_hi : e < 1024 := by
            by_cases h : e < 1024
            · exact h
            · exfalso
              have hinf : y1 = Fl.inf (decide (S < 0)) := by
                rw [hy1_rr]; unfold Fl.roundRat
                have hge : Fl.floorLog2Rat S.natAbs D ≥ (FTy.f64.fmt.emax : Int) - FTy.f64.fmt.bias := by
                  change e ≥ 2047 - 1023; omega
                simp only [beq_iff_eq, hD0, hS0, ite_false, hge, ite_true]
              rw [hinf, inf_isfinite_false] at hy1_fin
              exact Bool.false_ne_true hy1_fin
          have hr_pack : y1 = Fl.packRounded (decide (S < 0)) (roundedPayload S.natAbs D (e - 52)) (e - 52) := by
            rw [hy1_rr, roundRat_eq_packRounded_gen S D (r.signbit && !w.signbit) hD0 hS0
              (by change ¬ e ≥ 2047 - 1023; omega) (by change ¬ e < -(1023 + 52) - 1; omega), hk_eq]
          have hv := packRounded_value_of_finite (decide (S < 0)) (roundedPayload S.natAbs D (e - 52)) (e - 52)
            (by change _ ≤ 2 ^ 53; exact hq_hi) (by change -1074 ≤ e - 52; omega) (Or.inl hq_lo) (hr_pack ▸ hy1_fin)
          rw [← hr_pack] at hv
          have hva := congrArg Int.natAbs hv
          simp only [Int.natAbs_mul, Int.natAbs_natCast] at hva
          have hsm : (signedMantissa (decide (S < 0)) (roundedPayload S.natAbs D (e - 52))).natAbs = roundedPayload S.natAbs D (e - 52) := by
            cases decide (S < 0) <;> simp [signedMantissa]
          rw [hsm] at hva
          have h1 := Nat.mul_le_mul_right (2 ^ (e - 52).toNat * y1.toRat.2) hq_lo
          simp only [← Nat.mul_assoc] at h1
          rw [← hva] at h1
          have h2 : y1.toRat.2 * (2 ^ 52 * 2 ^ (e - 52).toNat) ≤ y1.toRat.1.natAbs * 2 ^ (-(e - 52)).toNat := by
            simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h1
          have hp1 := Int.toNat_sub_toNat_neg (e - 52)
          have hp2 := Int.toNat_sub_toNat_neg e
          have hexp : (-(e - 52)).toNat + e.toNat = (-e).toNat + (52 + (e - 52).toNat) := by omega
          have hpow : 2 ^ (-(e - 52)).toNat * 2 ^ e.toNat = 2 ^ (-e).toNat * (2 ^ 52 * 2 ^ (e - 52).toNat) := by
            rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, hexp]
          have hm := Nat.mul_le_mul_right (2 ^ (-e).toNat) h2
          have hL : y1.toRat.2 * (2 ^ 52 * 2 ^ (e - 52).toNat) * 2 ^ (-e).toNat =
              (y1.toRat.2 * 2 ^ e.toNat) * 2 ^ (-(e - 52)).toNat := by
            calc _ = y1.toRat.2 * (2 ^ (-e).toNat * (2 ^ 52 * 2 ^ (e - 52).toNat)) := by ac_rfl
            _ = y1.toRat.2 * (2 ^ (-(e - 52)).toNat * 2 ^ e.toNat) := by rw [← hpow]
            _ = _ := by ac_rfl
          have hR : y1.toRat.1.natAbs * 2 ^ (-(e - 52)).toNat * 2 ^ (-e).toNat =
              (y1.toRat.1.natAbs * 2 ^ (-e).toNat) * 2 ^ (-(e - 52)).toNat := by ac_rfl
          rw [hL, hR] at hm; exact Nat.le_of_mul_le_mul_right hm (Nat.two_pow_pos _)
        have hy1_ne : y1.toRat.1 ≠ 0 := by
          intro h0; rw [h0, Int.natAbs_zero, Nat.zero_mul] at hy1_ge
          have := Nat.mul_pos hdy1 (Nat.two_pow_pos e.toNat); omega
        refine ⟨fun h0 => absurd h0 hy1_ne, ?_⟩
        -- Combine `|y2| * D * y1.2 = |y1 * D - S * y1.2| * y2.2`, `herr` (`2 * |err| ≤ D * y1.2 * 2^(e-52)`), and `hy1_ge` (`2^e * y1.2 ≤ |y1|`)!
        have hy2_abs : y2.toRat.1.natAbs * (D * y1.toRat.2) =
            (y1.toRat.1 * (D : Int) - S * (y1.toRat.2 : Int)).natAbs * y2.toRat.2 := by
          have ha := congrArg Int.natAbs hy2_eq_err
          simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha
          have hsub : (S * (y1.toRat.2 : Int) - y1.toRat.1 * (D : Int)).natAbs =
              (y1.toRat.1 * (D : Int) - S * (y1.toRat.2 : Int)).natAbs := by
            rw [← Int.natAbs_neg, Int.neg_sub]
          rw [hsub] at ha; exact ha
        have hp1 := Int.toNat_sub_toNat_neg (e - 52)
        have hp2 := Int.toNat_sub_toNat_neg e
        have hexp : 48 + (e - 52).toNat + (-e).toNat ≤ 1 + (-(e - 52)).toNat + e.toNat := by omega
        have hpow : 2 ^ 48 * 2 ^ (e - 52).toNat * 2 ^ (-e).toNat ≤ 2 * 2 ^ (-(e - 52)).toNat * 2 ^ e.toNat := by
          rw [← Nat.pow_add 2 48, ← Nat.pow_add 2 (48 + (e - 52).toNat),
            show (2 : Nat) * 2 ^ (-(e - 52)).toNat = 2 ^ (1 + (-(e - 52)).toNat) by rw [Nat.pow_add, Nat.pow_one],
            ← Nat.pow_add 2 (1 + (-(e - 52)).toNat)]
          exact Nat.pow_le_pow_right (by decide : 0 < 2) hexp
        exact twoSub_rel_combine y1.toRat.1.natAbs y1.toRat.2 y2.toRat.1.natAbs y2.toRat.2 D
          (y1.toRat.1 * (D : Int) - S * (y1.toRat.2 : Int)).natAbs
          (2 ^ (-(e - 52)).toNat) (2 ^ (e - 52).toNat) (2 ^ e.toNat) (2 ^ (-e).toNat)
          (Nat.mul_pos hdr hdw) hy2_abs herr hy1_ge hpow
          (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos _)) (Nat.two_pow_pos _))
    refine ⟨hy1_fin, hy2_fin, hy2_rel.1, hy2_rel.2, fun _ => hexact, ?_⟩
    rw [hexact, Int.sub_self]; simp
  · -- `|r| < |w|`: `kw = decodedScale w`, `2^52 * 2^kw ≤ |w| < 2^53 * 2^kw`, `|r| < |w|`!
    let kw := decodedScale w
    have hkw_eq : kw = (w.expField : Int) - 1075 := by
      unfold kw decodedScale; rw [ite_eq_right (by omega : w.expField ≠ 0)]
      change (w.expField : Int) - 1023 - 52 = _; omega
    have hwnb := normal_bounds w hw (by omega)
    have hrw_rat := magnitude_rat_le .f64 r w hr hw (by omega)
    -- Two subcases: Sterbenz (`r, w` same sign and `|w| ≤ 2 * |r|`) vs non-cancellation (`0.5 * |w| ≤ |r - w| < 2 * |w|`)!
    by_cases hsterb : ((0 ≤ r.toRat.1 ∧ 0 ≤ w.toRat.1) ∨ (r.toRat.1 ≤ 0 ∧ w.toRat.1 ≤ 0)) ∧
        w.toRat.1.natAbs * r.toRat.2 ≤ 2 * r.toRat.1.natAbs * w.toRat.2
    · -- Sterbenz: `y1 = r - w` EXACT, `t = w` EXACT, `y2 = 0`!
      have hy1_ex := sterbenz_sub_exact r w hr hw hsterb.1 hsterb.2 (by rw [Nat.mul_assoc]; omega)
      have hdy1 := den_pos y1 hy1_ex.1
      have ht_ex : t.isfinite = true ∧ t.toRat.1 * (w.toRat.2 : Int) = w.toRat.1 * (t.toRat.2 : Int) := by
        have hsc := toRat_scaled w hw
        have hwb := decodedScale_bounds .f64 w hw
        change -1074 ≤ kw ∧ kw + 1023 + 52 < 2047 at hwb
        have hgrid : (r.toRat.1 * (y1.toRat.2 : Int) - y1.toRat.1 * (r.toRat.2 : Int)) * (2 ^ (-kw).toNat : Nat) =
            signedMantissa w.signbit (decodedSignificand w) * (2 ^ kw.toNat : Nat) * ((r.toRat.2 * y1.toRat.2 : Nat) : Int) := by
          apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr hdw))
          have h1 : y1.toRat.1 * ((r.toRat.2 * w.toRat.2 : Nat) : Int) =
              (r.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int)) * (y1.toRat.2 : Int) := hy1_ex.2
          simp only [Int.natCast_mul] at h1 ⊢
          calc
            (r.toRat.1 * (y1.toRat.2 : Int) - y1.toRat.1 * (r.toRat.2 : Int)) * (2 ^ (-kw).toNat : Nat) * (w.toRat.2 : Int) =
                (r.toRat.1 * (w.toRat.2 : Int) * (y1.toRat.2 : Int) - y1.toRat.1 * ((r.toRat.2 : Int) * (w.toRat.2 : Int))) * (2 ^ (-kw).toNat : Nat) := by
                  rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]; congr 1 <;> ac_rfl
            _ = (w.toRat.1 * (2 ^ (-kw).toNat : Nat)) * ((r.toRat.2 : Int) * (y1.toRat.2 : Int)) := by
                  rw [h1, Int.sub_mul (r.toRat.1 * (w.toRat.2 : Int)) (w.toRat.1 * (r.toRat.2 : Int)) (y1.toRat.2 : Int)]
                  have hsub : r.toRat.1 * (w.toRat.2 : Int) * (y1.toRat.2 : Int) -
                      (r.toRat.1 * (w.toRat.2 : Int) * (y1.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int) * (y1.toRat.2 : Int)) =
                      w.toRat.1 * (r.toRat.2 : Int) * (y1.toRat.2 : Int) := by omega
                  rw [hsub]; ac_rfl
            _ = _ := by rw [hsc]; ac_rfl
        have h := round64_dyadic_exact _ (r.toRat.2 * y1.toRat.2) (r.signbit && !y1.signbit) w.signbit
          (decodedSignificand w) kw (Nat.mul_pos hdr hdy1) (decodedSignificand_bounds w).1 hwb.1 (by omega) hgrid
        rw [← sub_float_eq r y1 hr hy1_ex.1] at h
        refine ⟨h.1, ?_⟩
        have h2 := h.2
        have h1 : y1.toRat.1 * ((r.toRat.2 * w.toRat.2 : Nat) : Int) =
            (r.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int)) * (y1.toRat.2 : Int) := hy1_ex.2
        simp only [Int.natCast_mul] at h1 h2
        apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.mul_pos hdr hdy1)))
        calc
          t.toRat.1 * (w.toRat.2 : Int) * ((r.toRat.2 * y1.toRat.2 : Nat) : Int) =
              (t.toRat.1 * ((r.toRat.2 : Int) * (y1.toRat.2 : Int))) * (w.toRat.2 : Int) := by simp only [Int.natCast_mul]; ac_rfl
          _ = (r.toRat.1 * (w.toRat.2 : Int) * (y1.toRat.2 : Int) - y1.toRat.1 * ((r.toRat.2 : Int) * (w.toRat.2 : Int))) * (t.toRat.2 : Int) := by
              rw [h2, Int.sub_mul, Int.sub_mul, Int.sub_mul]; congr 1 <;> ac_rfl
          _ = w.toRat.1 * (t.toRat.2 : Int) * ((r.toRat.2 * y1.toRat.2 : Nat) : Int) := by
              rw [h1, Int.sub_mul (r.toRat.1 * (w.toRat.2 : Int)) (w.toRat.1 * (r.toRat.2 : Int)) (y1.toRat.2 : Int)]
              have hsub : r.toRat.1 * (w.toRat.2 : Int) * (y1.toRat.2 : Int) -
                  (r.toRat.1 * (w.toRat.2 : Int) * (y1.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int) * (y1.toRat.2 : Int)) =
                  w.toRat.1 * (r.toRat.2 : Int) * (y1.toRat.2 : Int) := by omega
              rw [hsub]; simp only [Int.natCast_mul]; ac_rfl
      have hy2_0 : y2.isfinite = true ∧ y2.toRat.1 = 0 := by
        have hd0 : t.toRat.2 * w.toRat.2 ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (den_pos t ht_ex.1) hdw)
        have h0 : t.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (t.toRat.2 : Int) = 0 := by rw [ht_ex.2]; omega
        dsimp only [y2]; rw [sub_float_eq t w ht_ex.1 hw, h0]
        simp only [Fl.roundRat, beq_iff_eq, hd0, ite_false, ite_true, DecodedPacking.zero_numerator]
        exact ⟨RationalRounding.zero_finite .f64 _, trivial⟩
      have hexact : (y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) * ((r.toRat.2 * w.toRat.2 : Nat) : Int) =
          (r.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int)) * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int) := by
        rw [hy2_0.2, Int.zero_mul, Int.add_zero, Int.natCast_mul, Int.natCast_mul]
        have h1 : y1.toRat.1 * ((r.toRat.2 * w.toRat.2 : Nat) : Int) =
            (r.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int)) * (y1.toRat.2 : Int) := hy1_ex.2
        calc
          y1.toRat.1 * (y2.toRat.2 : Int) * ((r.toRat.2 : Int) * (w.toRat.2 : Int)) =
              (y1.toRat.1 * ((r.toRat.2 : Int) * (w.toRat.2 : Int))) * (y2.toRat.2 : Int) := by ac_rfl
          _ = _ := by rw [← Int.natCast_mul, h1]; ac_rfl
      refine ⟨hy1_ex.1, hy2_0.1, fun _ => hy2_0.2, ?_, fun hle => absurd hle hmag, ?_⟩
      · rw [hy2_0.2]; simp
      · rw [hexact, Int.sub_self]; simp
    · -- Non-Sterbenz with `|r| < |w|`: `0.5 * |w| ≤ |r - w| ≤ 2 * |w|`!
      let S := r.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int)
      let D := r.toRat.2 * w.toRat.2
      have hS_lo : w.toRat.1.natAbs * r.toRat.2 ≤ 2 * S.natAbs := by
        -- Either opposite signs (so `|r - w| = |r| + |w| ≥ |w|`) OR same sign with `2 * |r| < |w|` (so `|r - w| = |w| - |r| > |w|/2`)!
        by_cases hsame : (0 ≤ r.toRat.1 ∧ 0 ≤ w.toRat.1) ∨ (r.toRat.1 ≤ 0 ∧ w.toRat.1 ≤ 0)
        · have hgt : 2 * r.toRat.1.natAbs * w.toRat.2 < w.toRat.1.natAbs * r.toRat.2 := by
            by_cases hle : w.toRat.1.natAbs * r.toRat.2 ≤ 2 * r.toRat.1.natAbs * w.toRat.2
            · exact absurd ⟨hsame, hle⟩ hsterb
            · omega
          rcases hsame with ⟨hr0, hw0⟩ | ⟨hr0, hw0⟩
          · have h1 : r.toRat.1 * (w.toRat.2 : Int) = ((r.toRat.1.natAbs * w.toRat.2 : Nat) : Int) := by
              rw [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg hr0]
            have h2 : w.toRat.1 * (r.toRat.2 : Int) = ((w.toRat.1.natAbs * r.toRat.2 : Nat) : Int) := by
              rw [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg hw0]
            rw [Nat.mul_assoc] at hgt; dsimp [S]; rw [h1, h2]; omega
          · have h1 : r.toRat.1 * (w.toRat.2 : Int) = -((r.toRat.1.natAbs * w.toRat.2 : Nat) : Int) := by
              rw [Int.natCast_mul, Int.ofNat_natAbs_of_nonpos hr0, Int.neg_mul, Int.neg_neg]
            have h2 : w.toRat.1 * (r.toRat.2 : Int) = -((w.toRat.1.natAbs * r.toRat.2 : Nat) : Int) := by
              rw [Int.natCast_mul, Int.ofNat_natAbs_of_nonpos hw0, Int.neg_mul, Int.neg_neg]
            rw [Nat.mul_assoc] at hgt; dsimp [S]; rw [h1, h2]; omega
        · -- Opposite signs!
          have hopp : (0 ≤ r.toRat.1 ∧ w.toRat.1 ≤ 0) ∨ (r.toRat.1 ≤ 0 ∧ 0 ≤ w.toRat.1) := by omega
          rcases hopp with ⟨hr0, hw0⟩ | ⟨hr0, hw0⟩
          · have h1 : r.toRat.1 * (w.toRat.2 : Int) = ((r.toRat.1.natAbs * w.toRat.2 : Nat) : Int) := by
              rw [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg hr0]
            have h2 : w.toRat.1 * (r.toRat.2 : Int) = -((w.toRat.1.natAbs * r.toRat.2 : Nat) : Int) := by
              rw [Int.natCast_mul, Int.ofNat_natAbs_of_nonpos hw0, Int.neg_mul, Int.neg_neg]
            dsimp [S]; rw [h1, h2]; omega
          · have h1 : r.toRat.1 * (w.toRat.2 : Int) = -((r.toRat.1.natAbs * w.toRat.2 : Nat) : Int) := by
              rw [Int.natCast_mul, Int.ofNat_natAbs_of_nonpos hr0, Int.neg_mul, Int.neg_neg]
            have h2 : w.toRat.1 * (r.toRat.2 : Int) = ((w.toRat.1.natAbs * r.toRat.2 : Nat) : Int) := by
              rw [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg hw0]
            dsimp [S]; rw [h1, h2]; omega
      -- `|S/D| < 2 * |w| < 2^(kw + 54)` -> `y1` finite and `|y1 - S/D| ≤ 2^kw`!
      have hS_lt : S.natAbs * 2 ^ (-(kw + 54)).toNat < D * 2 ^ (kw + 54).toNat := by
        have htri := Int.natAbs_add_le (r.toRat.1 * (w.toRat.2 : Int)) (-(w.toRat.1 * (r.toRat.2 : Int)))
        rw [show r.toRat.1 * (w.toRat.2 : Int) + -(w.toRat.1 * (r.toRat.2 : Int)) = S by dsimp [S]; omega] at htri
        simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] at htri
        have hS2 : S.natAbs ≤ 2 * w.toRat.1.natAbs * r.toRat.2 := by rw [Nat.mul_assoc]; omega
        have h1 := Nat.mul_le_mul_right (2 ^ (-kw).toNat) hS2
        have h2 := Nat.mul_lt_mul_of_pos_right hwnb.2 (Nat.mul_pos (by decide : 0 < 2) hdr)
        have hA : (2 * w.toRat.1.natAbs * r.toRat.2) * 2 ^ (-kw).toNat = (w.toRat.1.natAbs * 2 ^ (-kw).toNat) * (2 * r.toRat.2) := by ac_rfl
        have hB : w.toRat.2 * (2 ^ 53 * 2 ^ kw.toNat) * (2 * r.toRat.2) = D * (2 ^ 54 * 2 ^ kw.toNat) := by
          dsimp only [D]; rw [Nat.pow_succ 2 53]; ac_rfl
        rw [hA] at h1; rw [hB] at h2
        have hlt := Nat.lt_of_le_of_lt h1 h2
        -- Rescale from `(kw, 54)` to `kw + 54`
        have hp1 := Int.toNat_sub_toNat_neg kw
        have hp2 := Int.toNat_sub_toNat_neg (kw + 54)
        have hexp : (-(kw + 54)).toNat + 54 + kw.toNat = (-kw).toNat + (kw + 54).toNat := by omega
        have hpow : 2 ^ (-(kw + 54)).toNat * (2 ^ 54 * 2 ^ kw.toNat) = 2 ^ (-kw).toNat * 2 ^ (kw + 54).toNat := by
          rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        have hm := Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos (-(kw + 54)).toNat)
        have hL : S.natAbs * 2 ^ (-kw).toNat * 2 ^ (-(kw + 54)).toNat = (S.natAbs * 2 ^ (-(kw + 54)).toNat) * 2 ^ (-kw).toNat := by ac_rfl
        have hR : D * (2 ^ 54 * 2 ^ kw.toNat) * 2 ^ (-(kw + 54)).toNat = (D * 2 ^ (kw + 54).toNat) * 2 ^ (-kw).toNat := by
          calc _ = D * (2 ^ (-(kw + 54)).toNat * (2 ^ 54 * 2 ^ kw.toNat)) := by ac_rfl
          _ = D * (2 ^ (-kw).toNat * 2 ^ (kw + 54).toNat) := by rw [hpow]
          _ = _ := by ac_rfl
        rw [hL, hR] at hm; exact Nat.lt_of_mul_lt_mul_right hm
      have hy1_rr : y1 = Fl.roundRat S D (r.signbit && !w.signbit) := sub_float_eq r w hr hw
      have hy1_err := round64_err_int S D (r.signbit && !w.signbit) (kw + 54) (Nat.mul_pos hdr hdw) (by omega) (by omega) hS_lt
      rw [← hy1_rr] at hy1_err
      have hy1_fin : y1.isfinite = true := hy1_err.1
      have hdy1 := den_pos y1 hy1_fin
      have herr1 : (y1.toRat.1 * (D : Int) - S * (y1.toRat.2 : Int)).natAbs * 2 ^ (-kw).toNat ≤
          D * y1.toRat.2 * 2 ^ kw.toNat := by
        have h := hy1_err.2
        have h1 : (54 - (kw + 54)).toNat = (-kw).toNat := by congr 1; omega
        have h2 : (kw + 54 - 54).toNat = kw.toNat := by congr 1; omega
        rw [h1, h2] at h; exact h
      -- Lower bound `|y1| ≥ (2^51 - 1) * 2^kw`!
      have hy1_lo : y1.toRat.2 * ((2 ^ 51 - 1) * 2 ^ kw.toNat) ≤ y1.toRat.1.natAbs * 2 ^ (-kw).toNat := by
        have hS_ge51 : D * (2 ^ 51 * 2 ^ kw.toNat) ≤ S.natAbs * 2 ^ (-kw).toNat := by
          have h1 := Nat.mul_le_mul_right (2 ^ (-kw).toNat) hS_lo
          have h2 := Nat.mul_le_mul_right r.toRat.2 hwnb.1
          have hA : w.toRat.1.natAbs * r.toRat.2 * 2 ^ (-kw).toNat = w.toRat.1.natAbs * 2 ^ (-kw).toNat * r.toRat.2 := by ac_rfl
          have hB : w.toRat.2 * (2 ^ 52 * 2 ^ kw.toNat) * r.toRat.2 = 2 * (D * (2 ^ 51 * 2 ^ kw.toNat)) := by
            dsimp only [D]; rw [Nat.pow_succ]; ac_rfl
          rw [hA] at h1; rw [hB] at h2
          have : 2 * (D * (2 ^ 51 * 2 ^ kw.toNat)) ≤ 2 * (S.natAbs * 2 ^ (-kw).toNat) := by
            calc _ ≤ w.toRat.1.natAbs * 2 ^ (-kw).toNat * r.toRat.2 := h2
            _ ≤ 2 * S.natAbs * 2 ^ (-kw).toNat := h1
            _ = _ := by ac_rfl
          omega
        have htri := Int.natAbs_add_le (y1.toRat.1 * (D : Int)) (-(y1.toRat.1 * (D : Int) - S * (y1.toRat.2 : Int)))
        rw [show y1.toRat.1 * (D : Int) + -(y1.toRat.1 * (D : Int) - S * (y1.toRat.2 : Int)) = S * (y1.toRat.2 : Int) by omega] at htri
        simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] at htri
        have h1 := Nat.mul_le_mul_right (2 ^ (-kw).toNat) htri
        rw [Nat.add_mul] at h1
        have h2 := Nat.mul_le_mul_right y1.toRat.2 hS_ge51
        have hA : S.natAbs * y1.toRat.2 * 2 ^ (-kw).toNat = S.natAbs * 2 ^ (-kw).toNat * y1.toRat.2 := by ac_rfl
        have hB : D * (2 ^ 51 * 2 ^ kw.toNat) * y1.toRat.2 =
            D * (y1.toRat.2 * ((2 ^ 51 - 1) * 2 ^ kw.toNat)) + D * y1.toRat.2 * 2 ^ kw.toNat := by
          rw [show (2 : Nat) ^ 51 = (2 ^ 51 - 1) + 1 by decide, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.add_mul]; ac_rfl
        have hC : y1.toRat.1.natAbs * D * 2 ^ (-kw).toNat = D * (y1.toRat.1.natAbs * 2 ^ (-kw).toNat) := by ac_rfl
        rw [hA, hC] at h1; rw [hB] at h2
        exact Nat.le_of_mul_le_mul_left (by omega : D * (y1.toRat.2 * ((2 ^ 51 - 1) * 2 ^ kw.toNat)) ≤ D * (y1.toRat.1.natAbs * 2 ^ (-kw).toNat)) (Nat.mul_pos hdr hdw)
      -- Now bound `t = sub_float r y1`: `r - y1 = w + (S/D - y1)`, so `|(r - y1) - w| ≤ 2^kw` and `|r - y1| < 2^54 * 2^kw`!
      have hry1_sub_w : (r.toRat.1 * (y1.toRat.2 : Int) - y1.toRat.1 * (r.toRat.2 : Int)) * (w.toRat.2 : Int) -
          w.toRat.1 * ((r.toRat.2 * y1.toRat.2 : Nat) : Int) =
          -(y1.toRat.1 * (D : Int) - S * (y1.toRat.2 : Int)) := by
        simp only [S, D, Int.natCast_mul, Int.sub_mul]
        have t1 : r.toRat.1 * (y1.toRat.2 : Int) * (w.toRat.2 : Int) = r.toRat.1 * (w.toRat.2 : Int) * (y1.toRat.2 : Int) := by ac_rfl
        have t2 : y1.toRat.1 * (r.toRat.2 : Int) * (w.toRat.2 : Int) = y1.toRat.1 * ((r.toRat.2 : Int) * (w.toRat.2 : Int)) := by ac_rfl
        have t3 : w.toRat.1 * ((r.toRat.2 : Int) * (y1.toRat.2 : Int)) = w.toRat.1 * (r.toRat.2 : Int) * (y1.toRat.2 : Int) := by ac_rfl
        rw [t1, t2, t3]; omega
      have hry1_lt : (r.toRat.1 * (y1.toRat.2 : Int) - y1.toRat.1 * (r.toRat.2 : Int)).natAbs * 2 ^ (-(kw + 54)).toNat <
          (r.toRat.2 * y1.toRat.2) * 2 ^ (kw + 54).toNat := by
        have htri := Int.natAbs_add_le (-(y1.toRat.1 * (D : Int) - S * (y1.toRat.2 : Int)))
          (w.toRat.1 * ((r.toRat.2 * y1.toRat.2 : Nat) : Int))
        have hsum_eq : -(y1.toRat.1 * (D : Int) - S * (y1.toRat.2 : Int)) +
            w.toRat.1 * ((r.toRat.2 * y1.toRat.2 : Nat) : Int) =
            (r.toRat.1 * (y1.toRat.2 : Int) - y1.toRat.1 * (r.toRat.2 : Int)) * (w.toRat.2 : Int) := by
          rw [← hry1_sub_w, Int.sub_add_cancel]
        rw [hsum_eq] at htri
        simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] at htri
        have h1 := Nat.mul_le_mul_right (2 ^ (-kw).toNat) htri
        rw [Nat.add_mul] at h1
        have h2 : w.toRat.1.natAbs * 2 ^ (-kw).toNat * (r.toRat.2 * y1.toRat.2) <
            w.toRat.2 * (2 ^ 53 * 2 ^ kw.toNat) * (r.toRat.2 * y1.toRat.2) :=
          Nat.mul_lt_mul_of_pos_right hwnb.2 (Nat.mul_pos hdr hdy1)
        have hA : w.toRat.1.natAbs * (r.toRat.2 * y1.toRat.2) * 2 ^ (-kw).toNat =
            w.toRat.1.natAbs * 2 ^ (-kw).toNat * (r.toRat.2 * y1.toRat.2) := by ac_rfl
        have hB : w.toRat.2 * (2 ^ 53 * 2 ^ kw.toNat) * (r.toRat.2 * y1.toRat.2) =
            D * y1.toRat.2 * (2 ^ 53 * 2 ^ kw.toNat) := by dsimp only [D]; ac_rfl
        rw [hA] at h1; rw [hB] at h2
        have hlt_w : (r.toRat.1 * (y1.toRat.2 : Int) - y1.toRat.1 * (r.toRat.2 : Int)).natAbs * w.toRat.2 * 2 ^ (-kw).toNat <
            D * y1.toRat.2 * (2 ^ 54 * 2 ^ kw.toNat) := by
          have h54 : D * y1.toRat.2 * (2 ^ 54 * 2 ^ kw.toNat) =
              D * y1.toRat.2 * (2 ^ 53 * 2 ^ kw.toNat) + D * y1.toRat.2 * (2 ^ 53 * 2 ^ kw.toNat) := by
            rw [show (2 : Nat) ^ 54 = 2 ^ 53 + 2 ^ 53 by decide, Nat.add_mul, Nat.mul_add]
          have hle1 : D * y1.toRat.2 * 2 ^ kw.toNat ≤ D * y1.toRat.2 * (2 ^ 53 * 2 ^ kw.toNat) := by
            have : D * y1.toRat.2 * 2 ^ kw.toNat = D * y1.toRat.2 * (1 * 2 ^ kw.toNat) := by rw [Nat.one_mul]
            rw [this]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
          omega
        have hlt_c : (r.toRat.1 * (y1.toRat.2 : Int) - y1.toRat.1 * (r.toRat.2 : Int)).natAbs * 2 ^ (-kw).toNat <
            (r.toRat.2 * y1.toRat.2) * (2 ^ 54 * 2 ^ kw.toNat) := by
          have hL : (r.toRat.1 * (y1.toRat.2 : Int) - y1.toRat.1 * (r.toRat.2 : Int)).natAbs * w.toRat.2 * 2 ^ (-kw).toNat =
              ((r.toRat.1 * (y1.toRat.2 : Int) - y1.toRat.1 * (r.toRat.2 : Int)).natAbs * 2 ^ (-kw).toNat) * w.toRat.2 := by ac_rfl
          have hR : D * y1.toRat.2 * (2 ^ 54 * 2 ^ kw.toNat) =
              ((r.toRat.2 * y1.toRat.2) * (2 ^ 54 * 2 ^ kw.toNat)) * w.toRat.2 := by dsimp [D]; ac_rfl
          rw [hL, hR] at hlt_w; exact Nat.lt_of_mul_lt_mul_right hlt_w
        -- Rescale `(kw, 54)` -> `kw + 54`
        have hp1 := Int.toNat_sub_toNat_neg kw
        have hp2 := Int.toNat_sub_toNat_neg (kw + 54)
        have hexp : (-(kw + 54)).toNat + 54 + kw.toNat = (-kw).toNat + (kw + 54).toNat := by omega
        have hpow : 2 ^ (-(kw + 54)).toNat * (2 ^ 54 * 2 ^ kw.toNat) = 2 ^ (-kw).toNat * 2 ^ (kw + 54).toNat := by
          rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        have hm := Nat.mul_lt_mul_of_pos_right hlt_c (Nat.two_pow_pos (-(kw + 54)).toNat)
        have hL : (r.toRat.1 * (y1.toRat.2 : Int) - y1.toRat.1 * (r.toRat.2 : Int)).natAbs * 2 ^ (-kw).toNat * 2 ^ (-(kw + 54)).toNat =
            ((r.toRat.1 * (y1.toRat.2 : Int) - y1.toRat.1 * (r.toRat.2 : Int)).natAbs * 2 ^ (-(kw + 54)).toNat) * 2 ^ (-kw).toNat := by ac_rfl
        have hR : (r.toRat.2 * y1.toRat.2) * (2 ^ 54 * 2 ^ kw.toNat) * 2 ^ (-(kw + 54)).toNat =
            ((r.toRat.2 * y1.toRat.2) * 2 ^ (kw + 54).toNat) * 2 ^ (-kw).toNat := by
          calc _ = (r.toRat.2 * y1.toRat.2) * (2 ^ (-(kw + 54)).toNat * (2 ^ 54 * 2 ^ kw.toNat)) := by ac_rfl
          _ = (r.toRat.2 * y1.toRat.2) * (2 ^ (-kw).toNat * 2 ^ (kw + 54).toNat) := by rw [hpow]
          _ = _ := by ac_rfl
        rw [hL, hR] at hm; exact Nat.lt_of_mul_lt_mul_right hm
      have ht_rr : t = Fl.roundRat (r.toRat.1 * (y1.toRat.2 : Int) - y1.toRat.1 * (r.toRat.2 : Int))
          (r.toRat.2 * y1.toRat.2) (r.signbit && !y1.signbit) := sub_float_eq r y1 hr hy1_fin
      have ht_err := round64_err_int _ (r.toRat.2 * y1.toRat.2) (r.signbit && !y1.signbit) (kw + 54)
        (Nat.mul_pos hdr hdy1) (by omega) (by omega) hry1_lt
      rw [← ht_rr] at ht_err
      have ht_fin : t.isfinite = true := ht_err.1
      have hdt := den_pos t ht_fin
      have herr_t : (t.toRat.1 * ((r.toRat.2 * y1.toRat.2 : Nat) : Int) -
          (r.toRat.1 * (y1.toRat.2 : Int) - y1.toRat.1 * (r.toRat.2 : Int)) * (t.toRat.2 : Int)).natAbs * 2 ^ (-kw).toNat ≤
          (r.toRat.2 * y1.toRat.2) * t.toRat.2 * 2 ^ kw.toNat := by
        have h := ht_err.2
        have h1 : (54 - (kw + 54)).toNat = (-kw).toNat := by congr 1; omega
        have h2 : (kw + 54 - 54).toNat = kw.toNat := by congr 1; omega
        rw [h1, h2] at h; exact h
      -- Hence `|t - w| ≤ |t - (r - y1)| + |(r - y1) - w| ≤ 2 * 2^kw`!
      have htw_le : (t.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (t.toRat.2 : Int)).natAbs * 2 ^ (-kw).toNat ≤
          (t.toRat.2 * w.toRat.2) * (2 * 2 ^ kw.toNat) := by
        have hid : (t.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (t.toRat.2 : Int)) * ((r.toRat.2 * y1.toRat.2 : Nat) : Int) =
            (t.toRat.1 * ((r.toRat.2 * y1.toRat.2 : Nat) : Int) - (r.toRat.1 * (y1.toRat.2 : Int) - y1.toRat.1 * (r.toRat.2 : Int)) * (t.toRat.2 : Int)) * (w.toRat.2 : Int) +
            (-(y1.toRat.1 * (D : Int) - S * (y1.toRat.2 : Int))) * (t.toRat.2 : Int) := by
          rw [← hry1_sub_w]; simp only [Int.natCast_mul, Int.sub_mul, Int.mul_sub]
          have t1 : t.toRat.1 * (w.toRat.2 : Int) * ((r.toRat.2 : Int) * (y1.toRat.2 : Int)) =
              t.toRat.1 * ((r.toRat.2 : Int) * (y1.toRat.2 : Int)) * (w.toRat.2 : Int) := by ac_rfl
          have t2a : r.toRat.1 * (y1.toRat.2 : Int) * (t.toRat.2 : Int) * (w.toRat.2 : Int) =
              r.toRat.1 * (y1.toRat.2 : Int) * (w.toRat.2 : Int) * (t.toRat.2 : Int) := by ac_rfl
          have t2b : y1.toRat.1 * (r.toRat.2 : Int) * (t.toRat.2 : Int) * (w.toRat.2 : Int) =
              y1.toRat.1 * (r.toRat.2 : Int) * (w.toRat.2 : Int) * (t.toRat.2 : Int) := by ac_rfl
          have t3 : w.toRat.1 * (t.toRat.2 : Int) * ((r.toRat.2 : Int) * (y1.toRat.2 : Int)) =
              w.toRat.1 * ((r.toRat.2 : Int) * (y1.toRat.2 : Int)) * (t.toRat.2 : Int) := by ac_rfl
          rw [t1, t2a, t2b, t3]; omega
        have htri := Int.natAbs_add_le
          ((t.toRat.1 * ((r.toRat.2 * y1.toRat.2 : Nat) : Int) - (r.toRat.1 * (y1.toRat.2 : Int) - y1.toRat.1 * (r.toRat.2 : Int)) * (t.toRat.2 : Int)) * (w.toRat.2 : Int))
          ((-(y1.toRat.1 * (D : Int) - S * (y1.toRat.2 : Int))) * (t.toRat.2 : Int))
        rw [← hid] at htri
        simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg] at htri
        have h1 := Nat.mul_le_mul_right (2 ^ (-kw).toNat) htri
        rw [Nat.add_mul] at h1
        have hm1 := Nat.mul_le_mul_right w.toRat.2 herr_t
        have hm2 := Nat.mul_le_mul_right t.toRat.2 herr1
        have hA : (t.toRat.1 * ((r.toRat.2 * y1.toRat.2 : Nat) : Int) - (r.toRat.1 * (y1.toRat.2 : Int) - y1.toRat.1 * (r.toRat.2 : Int)) * (t.toRat.2 : Int)).natAbs *
            w.toRat.2 * 2 ^ (-kw).toNat =
            (t.toRat.1 * ((r.toRat.2 * y1.toRat.2 : Nat) : Int) - (r.toRat.1 * (y1.toRat.2 : Int) - y1.toRat.1 * (r.toRat.2 : Int)) * (t.toRat.2 : Int)).natAbs *
            2 ^ (-kw).toNat * w.toRat.2 := by ac_rfl
        have hB : (y1.toRat.1 * (D : Int) - S * (y1.toRat.2 : Int)).natAbs * t.toRat.2 * 2 ^ (-kw).toNat =
            (y1.toRat.1 * (D : Int) - S * (y1.toRat.2 : Int)).natAbs * 2 ^ (-kw).toNat * t.toRat.2 := by ac_rfl
        rw [hA, hB] at h1
        have hL : (t.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (t.toRat.2 : Int)).natAbs * (r.toRat.2 * y1.toRat.2) * 2 ^ (-kw).toNat =
            ((t.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (t.toRat.2 : Int)).natAbs * 2 ^ (-kw).toNat) * (r.toRat.2 * y1.toRat.2) := by ac_rfl
        have hR1 : (r.toRat.2 * y1.toRat.2) * t.toRat.2 * 2 ^ kw.toNat * w.toRat.2 =
            ((t.toRat.2 * w.toRat.2) * 2 ^ kw.toNat) * (r.toRat.2 * y1.toRat.2) := by ac_rfl
        have hR2 : D * y1.toRat.2 * 2 ^ kw.toNat * t.toRat.2 =
            ((t.toRat.2 * w.toRat.2) * 2 ^ kw.toNat) * (r.toRat.2 * y1.toRat.2) := by dsimp [D]; ac_rfl
        have hR : ((t.toRat.2 * w.toRat.2) * (2 * 2 ^ kw.toNat)) * (r.toRat.2 * y1.toRat.2) =
            ((t.toRat.2 * w.toRat.2) * 2 ^ kw.toNat) * (r.toRat.2 * y1.toRat.2) +
            ((t.toRat.2 * w.toRat.2) * 2 ^ kw.toNat) * (r.toRat.2 * y1.toRat.2) := by
          rw [show 2 * 2 ^ kw.toNat = 2 ^ kw.toNat + 2 ^ kw.toNat by omega, Nat.mul_add, Nat.add_mul]
        rw [hL] at h1; rw [hR1] at hm1; rw [hR2] at hm2
        exact Nat.le_of_mul_le_mul_right (by omega) (Nat.mul_pos hdr hdy1)
      -- Therefore `|t - w| < 2^(kw + 2)` -> `y2 = sub_float t w` is finite and `|y2 - (t - w)| ≤ 2^(kw - 52) ≤ 2^kw`!
      have htw_lt2 : (t.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (t.toRat.2 : Int)).natAbs * 2 ^ (-(kw + 2)).toNat <
          (t.toRat.2 * w.toRat.2) * 2 ^ (kw + 2).toNat := by
        have hlt : (t.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (t.toRat.2 : Int)).natAbs * 2 ^ (-kw).toNat <
            (t.toRat.2 * w.toRat.2) * (2 ^ 2 * 2 ^ kw.toNat) := by
          have : (t.toRat.2 * w.toRat.2) * (2 * 2 ^ kw.toNat) < (t.toRat.2 * w.toRat.2) * (2 ^ 2 * 2 ^ kw.toNat) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right (by decide : 2 < 2 ^ 2) (Nat.two_pow_pos _)) (Nat.mul_pos hdt hdw)
          omega
        have hp1 := Int.toNat_sub_toNat_neg kw
        have hp2 := Int.toNat_sub_toNat_neg (kw + 2)
        have hexp : (-(kw + 2)).toNat + 2 + kw.toNat = (-kw).toNat + (kw + 2).toNat := by omega
        have hpow : 2 ^ (-(kw + 2)).toNat * (2 ^ 2 * 2 ^ kw.toNat) = 2 ^ (-kw).toNat * 2 ^ (kw + 2).toNat := by
          rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        have hm := Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos (-(kw + 2)).toNat)
        have hL : (t.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (t.toRat.2 : Int)).natAbs * 2 ^ (-kw).toNat * 2 ^ (-(kw + 2)).toNat =
            ((t.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (t.toRat.2 : Int)).natAbs * 2 ^ (-(kw + 2)).toNat) * 2 ^ (-kw).toNat := by ac_rfl
        have hR : (t.toRat.2 * w.toRat.2) * (2 ^ 2 * 2 ^ kw.toNat) * 2 ^ (-(kw + 2)).toNat =
            ((t.toRat.2 * w.toRat.2) * 2 ^ (kw + 2).toNat) * 2 ^ (-kw).toNat := by
          calc _ = (t.toRat.2 * w.toRat.2) * (2 ^ (-(kw + 2)).toNat * (2 ^ 2 * 2 ^ kw.toNat)) := by ac_rfl
          _ = (t.toRat.2 * w.toRat.2) * (2 ^ (-kw).toNat * 2 ^ (kw + 2).toNat) := by rw [hpow]
          _ = _ := by ac_rfl
        rw [hL, hR] at hm; exact Nat.lt_of_mul_lt_mul_right hm
      have hy2_rr : y2 = Fl.roundRat (t.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (t.toRat.2 : Int))
          (t.toRat.2 * w.toRat.2) (t.signbit && !w.signbit) := sub_float_eq t w ht_fin hw
      have hy2_err := round64_err_int _ (t.toRat.2 * w.toRat.2) (t.signbit && !w.signbit) (kw + 2)
        (Nat.mul_pos hdt hdw) (by omega) (by omega) htw_lt2
      rw [← hy2_rr] at hy2_err
      have hy2_fin : y2.isfinite = true := hy2_err.1
      have hdy2 := den_pos y2 hy2_fin
      -- `|y2 - (t - w)| ≤ 2^(kw - 52) ≤ 2^kw`!
      have herr2 : (y2.toRat.1 * ((t.toRat.2 * w.toRat.2 : Nat) : Int) -
          (t.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (t.toRat.2 : Int)) * (y2.toRat.2 : Int)).natAbs * 2 ^ (-kw).toNat ≤
          (t.toRat.2 * w.toRat.2) * y2.toRat.2 * 2 ^ kw.toNat := by
        have h := hy2_err.2
        have hp1 := Int.toNat_sub_toNat_neg kw
        have hp2 : ((kw + 2 - 54).toNat : Int) - ((54 - (kw + 2)).toNat : Int) = kw - 52 := by omega
        have hexp : (kw + 2 - 54).toNat + (-kw).toNat ≤ (54 - (kw + 2)).toNat + kw.toNat := by omega
        have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
        have hm := Nat.mul_le_mul_right (2 ^ (-kw).toNat) h
        have hL : (y2.toRat.1 * ((t.toRat.2 * w.toRat.2 : Nat) : Int) -
            (t.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (t.toRat.2 : Int)) * (y2.toRat.2 : Int)).natAbs *
            2 ^ (54 - (kw + 2)).toNat * 2 ^ (-kw).toNat =
            ((y2.toRat.1 * ((t.toRat.2 * w.toRat.2 : Nat) : Int) -
            (t.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (t.toRat.2 : Int)) * (y2.toRat.2 : Int)).natAbs * 2 ^ (-kw).toNat) *
            2 ^ (54 - (kw + 2)).toNat := by ac_rfl
        have hR : (t.toRat.2 * w.toRat.2) * y2.toRat.2 * 2 ^ (kw + 2 - 54).toNat * 2 ^ (-kw).toNat ≤
            ((t.toRat.2 * w.toRat.2) * y2.toRat.2 * 2 ^ kw.toNat) * 2 ^ (54 - (kw + 2)).toNat := by
          have hA : (t.toRat.2 * w.toRat.2) * y2.toRat.2 * 2 ^ (kw + 2 - 54).toNat * 2 ^ (-kw).toNat =
              ((t.toRat.2 * w.toRat.2) * y2.toRat.2) * 2 ^ ((kw + 2 - 54).toNat + (-kw).toNat) := by rw [Nat.pow_add]; ac_rfl
          have hB : ((t.toRat.2 * w.toRat.2) * y2.toRat.2 * 2 ^ kw.toNat) * 2 ^ (54 - (kw + 2)).toNat =
              ((t.toRat.2 * w.toRat.2) * y2.toRat.2) * 2 ^ ((54 - (kw + 2)).toNat + kw.toNat) := by rw [Nat.pow_add]; ac_rfl
          rw [hA, hB]; exact Nat.mul_le_mul_left _ hpow
        rw [hL] at hm
        exact Nat.le_of_mul_le_mul_right (Nat.le_trans hm hR) (Nat.two_pow_pos _)
      -- Hence `|y2| ≤ 3 * 2^kw`, and `|y1| ≥ (2^51 - 1) * 2^kw`, so `|y2| * 2^48 ≤ |y1|`!
      have hy2_le3 : y2.toRat.1.natAbs * 2 ^ (-kw).toNat ≤ y2.toRat.2 * (3 * 2 ^ kw.toNat) := by
        have htri := Int.natAbs_add_le
          (y2.toRat.1 * ((t.toRat.2 * w.toRat.2 : Nat) : Int) - (t.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (t.toRat.2 : Int)) * (y2.toRat.2 : Int))
          ((t.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (t.toRat.2 : Int)) * (y2.toRat.2 : Int))
        rw [Int.sub_add_cancel] at htri
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
        have h1 := Nat.mul_le_mul_right (2 ^ (-kw).toNat) htri
        rw [Nat.add_mul] at h1
        have hm := Nat.mul_le_mul_right y2.toRat.2 htw_le
        have hA : (t.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (t.toRat.2 : Int)).natAbs * y2.toRat.2 * 2 ^ (-kw).toNat =
            (t.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (t.toRat.2 : Int)).natAbs * 2 ^ (-kw).toNat * y2.toRat.2 := by ac_rfl
        have hL : y2.toRat.1.natAbs * (t.toRat.2 * w.toRat.2) * 2 ^ (-kw).toNat =
            (y2.toRat.1.natAbs * 2 ^ (-kw).toNat) * (t.toRat.2 * w.toRat.2) := by ac_rfl
        have hR : (y2.toRat.2 * (3 * 2 ^ kw.toNat)) * (t.toRat.2 * w.toRat.2) =
            (t.toRat.2 * w.toRat.2) * y2.toRat.2 * 2 ^ kw.toNat +
            (t.toRat.2 * w.toRat.2) * (2 * 2 ^ kw.toNat) * y2.toRat.2 := by
          rw [show 3 * 2 ^ kw.toNat = 2 ^ kw.toNat + 2 * 2 ^ kw.toNat by omega, Nat.mul_add, Nat.add_mul]; ac_rfl
        rw [hA, hL] at h1
        exact Nat.le_of_mul_le_mul_right (by omega) (Nat.mul_pos hdt hdw)
      have hy1_ne : y1.toRat.1 ≠ 0 := by
        intro h0; rw [h0, Int.natAbs_zero, Nat.zero_mul] at hy1_lo
        have : 0 < y1.toRat.2 * ((2 ^ 51 - 1) * 2 ^ kw.toNat) :=
          Nat.mul_pos hdy1 (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
        omega
      have hy2_rel : y2.toRat.1.natAbs * 2 ^ 48 * y1.toRat.2 ≤ y1.toRat.1.natAbs * y2.toRat.2 := by
        have h1 := Nat.mul_le_mul_right (2 ^ 48 * y1.toRat.2) hy2_le3
        have h2 := Nat.mul_le_mul_right y2.toRat.2 hy1_lo
        have h3 : 3 * 2 ^ 48 ≤ 2 ^ 51 - 1 := by decide
        have hcomb : y2.toRat.1.natAbs * 2 ^ 48 * y1.toRat.2 * 2 ^ (-kw).toNat ≤
            y1.toRat.1.natAbs * y2.toRat.2 * 2 ^ (-kw).toNat := by
          calc
            y2.toRat.1.natAbs * 2 ^ 48 * y1.toRat.2 * 2 ^ (-kw).toNat =
                (y2.toRat.1.natAbs * 2 ^ (-kw).toNat) * (2 ^ 48 * y1.toRat.2) := by ac_rfl
            _ ≤ (y2.toRat.2 * (3 * 2 ^ kw.toNat)) * (2 ^ 48 * y1.toRat.2) := h1
            _ = (3 * 2 ^ 48) * (y1.toRat.2 * y2.toRat.2 * 2 ^ kw.toNat) := by ac_rfl
            _ ≤ (2 ^ 51 - 1) * (y1.toRat.2 * y2.toRat.2 * 2 ^ kw.toNat) := Nat.mul_le_mul_right _ h3
            _ = (y1.toRat.2 * ((2 ^ 51 - 1) * 2 ^ kw.toNat)) * y2.toRat.2 := by ac_rfl
            _ ≤ (y1.toRat.1.natAbs * 2 ^ (-kw).toNat) * y2.toRat.2 := h2
            _ = _ := by ac_rfl
        exact Nat.le_of_mul_le_mul_right hcomb (Nat.two_pow_pos _)
      -- And `|(y1 + y2) - (r - w)| = |(y2 - (t - w)) + (t - (r - y1))| ≤ 2^kw + 2^kw = 2 * 2^kw ≤ 4 * 2^kw`!
      have htot_err : ((y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) * ((r.toRat.2 * w.toRat.2 : Nat) : Int) -
          (r.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int)) * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int)).natAbs *
          2 ^ (-kw).toNat ≤ (r.toRat.2 * w.toRat.2 * y1.toRat.2 * y2.toRat.2) * (4 * 2 ^ kw.toNat) := by
        have hid : ((y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) * ((r.toRat.2 * w.toRat.2 : Nat) : Int) -
            (r.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int)) * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int)) * (t.toRat.2 : Int) =
            (y2.toRat.1 * ((t.toRat.2 * w.toRat.2 : Nat) : Int) - (t.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (t.toRat.2 : Int)) * (y2.toRat.2 : Int)) * ((r.toRat.2 * y1.toRat.2 : Nat) : Int) +
            (t.toRat.1 * ((r.toRat.2 * y1.toRat.2 : Nat) : Int) - (r.toRat.1 * (y1.toRat.2 : Int) - y1.toRat.1 * (r.toRat.2 : Int)) * (t.toRat.2 : Int)) * ((w.toRat.2 * y2.toRat.2 : Nat) : Int) := by
          simp only [Int.natCast_mul, Int.add_mul, Int.sub_mul, Int.mul_sub]
          have t1 : y1.toRat.1 * (y2.toRat.2 : Int) * ((r.toRat.2 : Int) * (w.toRat.2 : Int)) * (t.toRat.2 : Int) =
              y1.toRat.1 * (r.toRat.2 : Int) * (t.toRat.2 : Int) * ((w.toRat.2 : Int) * (y2.toRat.2 : Int)) := by ac_rfl
          have t2 : y2.toRat.1 * (y1.toRat.2 : Int) * ((r.toRat.2 : Int) * (w.toRat.2 : Int)) * (t.toRat.2 : Int) =
              y2.toRat.1 * ((t.toRat.2 : Int) * (w.toRat.2 : Int)) * ((r.toRat.2 : Int) * (y1.toRat.2 : Int)) := by ac_rfl
          have t3 : r.toRat.1 * (w.toRat.2 : Int) * ((y1.toRat.2 : Int) * (y2.toRat.2 : Int)) * (t.toRat.2 : Int) =
              r.toRat.1 * (y1.toRat.2 : Int) * (t.toRat.2 : Int) * ((w.toRat.2 : Int) * (y2.toRat.2 : Int)) := by ac_rfl
          have t4 : w.toRat.1 * (r.toRat.2 : Int) * ((y1.toRat.2 : Int) * (y2.toRat.2 : Int)) * (t.toRat.2 : Int) =
              w.toRat.1 * (t.toRat.2 : Int) * (y2.toRat.2 : Int) * ((r.toRat.2 : Int) * (y1.toRat.2 : Int)) := by ac_rfl
          have t5 : t.toRat.1 * (w.toRat.2 : Int) * (y2.toRat.2 : Int) * ((r.toRat.2 : Int) * (y1.toRat.2 : Int)) =
              t.toRat.1 * ((r.toRat.2 : Int) * (y1.toRat.2 : Int)) * ((w.toRat.2 : Int) * (y2.toRat.2 : Int)) := by ac_rfl
          rw [t1, t2, t3, t4, t5]; omega
        have htri := Int.natAbs_add_le
          ((y2.toRat.1 * ((t.toRat.2 * w.toRat.2 : Nat) : Int) - (t.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (t.toRat.2 : Int)) * (y2.toRat.2 : Int)) * ((r.toRat.2 * y1.toRat.2 : Nat) : Int))
          ((t.toRat.1 * ((r.toRat.2 * y1.toRat.2 : Nat) : Int) - (r.toRat.1 * (y1.toRat.2 : Int) - y1.toRat.1 * (r.toRat.2 : Int)) * (t.toRat.2 : Int)) * ((w.toRat.2 * y2.toRat.2 : Nat) : Int))
        rw [← hid] at htri
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
        have h1 := Nat.mul_le_mul_right (2 ^ (-kw).toNat) htri
        rw [Nat.add_mul] at h1
        have hm1 := Nat.mul_le_mul_right (r.toRat.2 * y1.toRat.2) herr2
        have hm2 := Nat.mul_le_mul_right (w.toRat.2 * y2.toRat.2) herr_t
        have hA : (y2.toRat.1 * ((t.toRat.2 * w.toRat.2 : Nat) : Int) - (t.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (t.toRat.2 : Int)) * (y2.toRat.2 : Int)).natAbs *
            (r.toRat.2 * y1.toRat.2) * 2 ^ (-kw).toNat =
            (y2.toRat.1 * ((t.toRat.2 * w.toRat.2 : Nat) : Int) - (t.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (t.toRat.2 : Int)) * (y2.toRat.2 : Int)).natAbs *
            2 ^ (-kw).toNat * (r.toRat.2 * y1.toRat.2) := by ac_rfl
        have hB : (t.toRat.1 * ((r.toRat.2 * y1.toRat.2 : Nat) : Int) - (r.toRat.1 * (y1.toRat.2 : Int) - y1.toRat.1 * (r.toRat.2 : Int)) * (t.toRat.2 : Int)).natAbs *
            (w.toRat.2 * y2.toRat.2) * 2 ^ (-kw).toNat =
            (t.toRat.1 * ((r.toRat.2 * y1.toRat.2 : Nat) : Int) - (r.toRat.1 * (y1.toRat.2 : Int) - y1.toRat.1 * (r.toRat.2 : Int)) * (t.toRat.2 : Int)).natAbs *
            2 ^ (-kw).toNat * (w.toRat.2 * y2.toRat.2) := by ac_rfl
        have hL : ((y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) * ((r.toRat.2 * w.toRat.2 : Nat) : Int) -
            (r.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int)) * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int)).natAbs * t.toRat.2 * 2 ^ (-kw).toNat =
            (((y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) * ((r.toRat.2 * w.toRat.2 : Nat) : Int) -
            (r.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int)) * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int)).natAbs * 2 ^ (-kw).toNat) * t.toRat.2 := by ac_rfl
        have hR1 : (t.toRat.2 * w.toRat.2) * y2.toRat.2 * 2 ^ kw.toNat * (r.toRat.2 * y1.toRat.2) =
            (r.toRat.2 * w.toRat.2 * y1.toRat.2 * y2.toRat.2 * 2 ^ kw.toNat) * t.toRat.2 := by ac_rfl
        have hR2 : (r.toRat.2 * y1.toRat.2) * t.toRat.2 * 2 ^ kw.toNat * (w.toRat.2 * y2.toRat.2) =
            (r.toRat.2 * w.toRat.2 * y1.toRat.2 * y2.toRat.2 * 2 ^ kw.toNat) * t.toRat.2 := by ac_rfl
        have hR : ((r.toRat.2 * w.toRat.2 * y1.toRat.2 * y2.toRat.2) * (4 * 2 ^ kw.toNat)) * t.toRat.2 =
            4 * ((r.toRat.2 * w.toRat.2 * y1.toRat.2 * y2.toRat.2 * 2 ^ kw.toNat) * t.toRat.2) := by ac_rfl
        rw [hA, hB, hL] at h1; rw [hR1] at hm1; rw [hR2] at hm2
        exact Nat.le_of_mul_le_mul_right (by omega) hdt
      exact ⟨hy1_fin, hy2_fin, fun h0 => absurd h0 hy1_ne, hy2_rel, fun hle => absurd hle hmag, htot_err⟩

/-! ## Dekker's `add22condh` specification (when `xh.magnitude < yh.magnitude`) -/

/-- Exact specification of `JuliaLean.base.math.add22condh xh xl yh yl` when:
- `yh` is normal with `1020 ≤ yh.expField ≤ 1026` (covers all `±pi1o2H .. ±pi4o2H`),
- `xh.magnitude < yh.magnitude`,
- `|xl| < 2^(-36)` and `|yl| < 2^(-50)`.
Returns:
- `r, s, zh` finite with `zh = add_float r s`,
- `|(r + s) - (xh + xl + yh + yl)| ≤ 2^(-88)`,
- `|zh - (xh + xl + yh + yl)| ≤ 2^(-49)` (for `|xh + xl + yh + yl| < 16`). -/
theorem add22condh_spec (xh xl yh yl : F64)
    (hxh : xh.isfinite = true) (hxl : xl.isfinite = true)
    (hyh : yh.isfinite = true) (hyl : yl.isfinite = true)
    (hyh_eL : 1020 ≤ yh.expField) (hyh_eU : yh.expField ≤ 1026)
    (hmag : xh.magnitude < yh.magnitude)
    (hxl_b : xl.toRat.1.natAbs * 2 ^ 36 < xl.toRat.2)
    (hyl_b : yl.toRat.1.natAbs * 2 ^ 50 < yl.toRat.2) :
    let zh := JuliaLean.base.math.add22condh xh xl yh yl
    let r := add_float xh yh
    let s := add_float (add_float (add_float (sub_float yh r) xh) xl) yl
    zh = add_float r s ∧ r.isfinite = true ∧ s.isfinite = true ∧ zh.isfinite = true ∧
      -- `|(r + s) - (xh + xl + yh + yl)| ≤ 2^(-88)`
      ((r.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (r.toRat.2 : Int)) *
          ((xh.toRat.2 * xl.toRat.2 * yh.toRat.2 * yl.toRat.2 : Nat) : Int) -
        ((xh.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (xh.toRat.2 : Int)) * ((yh.toRat.2 * yl.toRat.2 : Nat) : Int) +
          (yh.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (yh.toRat.2 : Int)) * ((xh.toRat.2 * xl.toRat.2 : Nat) : Int)) *
          ((r.toRat.2 * s.toRat.2 : Nat) : Int)).natAbs * 2 ^ 88 ≤
        r.toRat.2 * s.toRat.2 * xh.toRat.2 * xl.toRat.2 * yh.toRat.2 * yl.toRat.2 := by
  have hlt_false := abs_lt_false_of_mag_le xh yh hxh hyh (Nat.le_of_lt hmag)
  have hzh_eq : JuliaLean.base.math.add22condh xh xl yh yl =
      add_float (add_float xh yh)
        (add_float (add_float (add_float (sub_float yh (add_float xh yh)) xh) xl) yl) := by
    unfold JuliaLean.base.math.add22condh
    change add_float (add_float xh yh)
      (if lt_float (abs_float yh) (abs_float xh) then _ else _) = _
    rw [hlt_false]; rfl
  -- Commutativity of `add_float xh yh = add_float yh xh`!
  have hadd_comm : add_float xh yh = add_float yh xh := by
    rw [add_float_eq xh yh hxh hyh, add_float_eq yh xh hyh hxh, Int.add_comm, Nat.mul_comm, Bool.and_comm]
  have hfts := fastTwoSum_exact yh xh hyh hxh (by omega) (by omega) (Nat.le_of_lt hmag)
  rw [← hadd_comm] at hfts
  let r := add_float xh yh
  let t := sub_float yh r
  let e := add_float t xh
  let u := add_float e xl
  let s := add_float u yl
  have hr_fin : r.isfinite = true := hfts.1
  have ht_fin : t.isfinite = true := hfts.2.1
  have he_fin : e.isfinite = true := hfts.2.2.1
  have hdxh := den_pos xh hxh; have hdxl := den_pos xl hxl
  have hdyh := den_pos yh hyh; have hdyl := den_pos yl hyl
  have hdr := den_pos r hr_fin; have hde := den_pos e he_fin
  -- Bound `|e| = |(xh + yh) - r| ≤ 2^(-49)` (since `|xh + yh| < 2 * |yh| < 2^5`, `round64_err_int` at `e = 5` gives `≤ 2^(-49)`)!
  have hyh_lt16 : yh.toRat.1.natAbs < yh.toRat.2 * 2 ^ 4 := by
    have hu := finite_scale_upper yh hyh
    have hky : decodedScale yh ≤ -49 := by
      unfold decodedScale; rw [ite_eq_right (by omega : yh.expField ≠ 0)]
      change (yh.expField : Int) - 1023 - 52 ≤ -49; omega
    have hscale_lt : yh.toRat.1.natAbs * 2 ^ 49 < yh.toRat.2 * 2 ^ 53 := by
      have hp := Int.toNat_sub_toNat_neg (decodedScale yh)
      have hky0 : (decodedScale yh).toNat = 0 := by omega
      have hkyN : 49 ≤ (-decodedScale yh).toNat := by omega
      dsimp only at hu
      rw [hky0, Nat.pow_zero, Nat.mul_one] at hu
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hkyN)) hu
    have hL : yh.toRat.1.natAbs * 2 ^ 49 < (yh.toRat.2 * 2 ^ 4) * 2 ^ 49 := by
      rw [show (yh.toRat.2 * 2 ^ 4) * 2 ^ 49 = yh.toRat.2 * 2 ^ 53 by rw [Nat.mul_assoc, ← Nat.pow_add]]
      exact hscale_lt
    exact Nat.lt_of_mul_lt_mul_right hL
  have hxh_lt16 : xh.toRat.1.natAbs < xh.toRat.2 * 2 ^ 4 := by
    have hm := magnitude_rat_le .f64 xh yh hxh hyh (Nat.le_of_lt hmag)
    have h1 := Nat.mul_lt_mul_of_pos_right hyh_lt16 hdxh
    have hR : yh.toRat.2 * 2 ^ 4 * xh.toRat.2 = (xh.toRat.2 * 2 ^ 4) * yh.toRat.2 := by ac_rfl
    rw [hR] at h1
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hm h1)
  have hsum_lt32 : (xh.toRat.1 * (yh.toRat.2 : Int) + yh.toRat.1 * (xh.toRat.2 : Int)).natAbs < (xh.toRat.2 * yh.toRat.2) * 2 ^ 5 := by
    have htri := Int.natAbs_add_le (xh.toRat.1 * (yh.toRat.2 : Int)) (yh.toRat.1 * (xh.toRat.2 : Int))
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
    have h1 := Nat.mul_lt_mul_of_pos_right hxh_lt16 hdyh
    have h2 := Nat.mul_lt_mul_of_pos_right hyh_lt16 hdxh
    have hA : xh.toRat.2 * 2 ^ 4 * yh.toRat.2 = (xh.toRat.2 * yh.toRat.2) * 2 ^ 4 := by ac_rfl
    have hB : yh.toRat.2 * 2 ^ 4 * xh.toRat.2 = (xh.toRat.2 * yh.toRat.2) * 2 ^ 4 := by ac_rfl
    rw [hA] at h1; rw [hB] at h2
    have h5 : (xh.toRat.2 * yh.toRat.2) * 2 ^ 5 = (xh.toRat.2 * yh.toRat.2) * 2 ^ 4 + (xh.toRat.2 * yh.toRat.2) * 2 ^ 4 := by
      rw [show (2 : Nat) ^ 5 = 2 ^ 4 + 2 ^ 4 by decide, Nat.mul_add]
    omega
  have hr_err5 := round64_err_int (xh.toRat.1 * (yh.toRat.2 : Int) + yh.toRat.1 * (xh.toRat.2 : Int))
    (xh.toRat.2 * yh.toRat.2) (xh.signbit && yh.signbit) 5 (Nat.mul_pos hdxh hdyh) (by decide) (by decide)
    (by simpa only [show (-(5 : Int)).toNat = 0 by decide, show (5 : Int).toNat = 5 by decide, Nat.pow_zero, Nat.mul_one] using hsum_lt32)
  have hr_eq : r = Fl.roundRat (xh.toRat.1 * (yh.toRat.2 : Int) + yh.toRat.1 * (xh.toRat.2 : Int))
      (xh.toRat.2 * yh.toRat.2) (xh.signbit && yh.signbit) := add_float_eq xh yh hxh hyh
  rw [← hr_eq] at hr_err5
  -- `|e| = |(xh + yh) - r| ≤ 2^(-49)`!
  have he_le49 : e.toRat.1.natAbs * 2 ^ 49 ≤ e.toRat.2 := by
    have hf : (r.toRat.1 * (e.toRat.2 : Int) + e.toRat.1 * (r.toRat.2 : Int)) * ((yh.toRat.2 * xh.toRat.2 : Nat) : Int) =
        (yh.toRat.1 * (xh.toRat.2 : Int) + xh.toRat.1 * (yh.toRat.2 : Int)) * ((r.toRat.2 * e.toRat.2 : Nat) : Int) :=
      hfts.2.2.2.2
    -- From `r + e = yh + xh`, `e * (xh.2 * yh.2 * r.2) = ((xh + yh) * r.2 - r * (xh.2 * yh.2)) * e.2`!
    have heq : e.toRat.1 * ((xh.toRat.2 * yh.toRat.2 * r.toRat.2 : Nat) : Int) =
        ((xh.toRat.1 * (yh.toRat.2 : Int) + yh.toRat.1 * (xh.toRat.2 : Int)) * (r.toRat.2 : Int) -
          r.toRat.1 * ((xh.toRat.2 * yh.toRat.2 : Nat) : Int)) * (e.toRat.2 : Int) := by
      simp only [Int.natCast_mul] at hf ⊢
      rw [Int.add_mul] at hf
      have h1 : r.toRat.1 * (e.toRat.2 : Int) * ((yh.toRat.2 : Int) * (xh.toRat.2 : Int)) =
          r.toRat.1 * ((xh.toRat.2 : Int) * (yh.toRat.2 : Int)) * (e.toRat.2 : Int) := by ac_rfl
      have h2 : e.toRat.1 * (r.toRat.2 : Int) * ((yh.toRat.2 : Int) * (xh.toRat.2 : Int)) =
          e.toRat.1 * ((xh.toRat.2 : Int) * (yh.toRat.2 : Int) * (r.toRat.2 : Int)) := by ac_rfl
      have h3 : (yh.toRat.1 * (xh.toRat.2 : Int) + xh.toRat.1 * (yh.toRat.2 : Int)) * ((r.toRat.2 : Int) * (e.toRat.2 : Int)) =
          (xh.toRat.1 * (yh.toRat.2 : Int) + yh.toRat.1 * (xh.toRat.2 : Int)) * (r.toRat.2 : Int) * (e.toRat.2 : Int) := by
            rw [Int.add_comm (yh.toRat.1 * _)]; ac_rfl
      rw [h1, h2, h3] at hf; rw [Int.sub_mul]; omega
    have ha := congrArg Int.natAbs heq
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha
    have hsub : ((xh.toRat.1 * (yh.toRat.2 : Int) + yh.toRat.1 * (xh.toRat.2 : Int)) * (r.toRat.2 : Int) -
          r.toRat.1 * ((xh.toRat.2 * yh.toRat.2 : Nat) : Int)).natAbs =
        (r.toRat.1 * ((xh.toRat.2 * yh.toRat.2 : Nat) : Int) -
          (xh.toRat.1 * (yh.toRat.2 : Int) + yh.toRat.1 * (xh.toRat.2 : Int)) * (r.toRat.2 : Int)).natAbs := by
      rw [← Int.natAbs_neg, Int.neg_sub]
    rw [hsub] at ha
    have herr := hr_err5.2
    simp only [show (54 - (5 : Int)).toNat = 49 by decide, show ((5 : Int) - 54).toNat = 0 by decide,
      Nat.pow_zero, Nat.mul_one] at herr
    have hm := Nat.mul_le_mul_right e.toRat.2 herr
    have hL : e.toRat.1.natAbs * 2 ^ 49 * (xh.toRat.2 * yh.toRat.2 * r.toRat.2) =
        (e.toRat.1.natAbs * (xh.toRat.2 * yh.toRat.2 * r.toRat.2)) * 2 ^ 49 := by ac_rfl
    have hR : e.toRat.2 * (xh.toRat.2 * yh.toRat.2 * r.toRat.2) = (xh.toRat.2 * yh.toRat.2 * r.toRat.2) * e.toRat.2 := by ac_rfl
    have hM : (r.toRat.1 * ((xh.toRat.2 * yh.toRat.2 : Nat) : Int) -
        (xh.toRat.1 * (yh.toRat.2 : Int) + yh.toRat.1 * (xh.toRat.2 : Int)) * (r.toRat.2 : Int)).natAbs * e.toRat.2 * 2 ^ 49 =
        (r.toRat.1 * ((xh.toRat.2 * yh.toRat.2 : Nat) : Int) -
        (xh.toRat.1 * (yh.toRat.2 : Int) + yh.toRat.1 * (xh.toRat.2 : Int)) * (r.toRat.2 : Int)).natAbs * 2 ^ 49 * e.toRat.2 := by ac_rfl
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos hdxh hdyh) hdr)
    rw [hL, ha, hM, hR]; exact hm
  -- Now `|e + xl| < 2^(-49) + 2^(-36) < 2^(-35)` -> `u = fl(e + xl)` finite, `|u - (e + xl)| ≤ 2^(-89)`!
  have hex_lt35 : (e.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (e.toRat.2 : Int)).natAbs * 2 ^ 35 < e.toRat.2 * xl.toRat.2 := by
    have htri := Int.natAbs_add_le (e.toRat.1 * (xl.toRat.2 : Int)) (xl.toRat.1 * (e.toRat.2 : Int))
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
    have h1 := Nat.mul_le_mul_right (2 ^ 35) htri
    rw [Nat.add_mul] at h1
    have he35 : e.toRat.1.natAbs * xl.toRat.2 * 2 ^ 35 * 2 ^ 14 ≤ e.toRat.2 * xl.toRat.2 := by
      have : e.toRat.1.natAbs * xl.toRat.2 * 2 ^ 35 * 2 ^ 14 = (e.toRat.1.natAbs * 2 ^ 49) * xl.toRat.2 := by
        rw [show (2 : Nat) ^ 49 = 2 ^ 35 * 2 ^ 14 by decide]; ac_rfl
      rw [this]; exact Nat.mul_le_mul_right _ he_le49
    have he_half : e.toRat.1.natAbs * xl.toRat.2 * 2 ^ 35 * 2 ≤ e.toRat.2 * xl.toRat.2 :=
      Nat.le_trans (Nat.mul_le_mul_left _ (by decide : 2 ≤ 2 ^ 14)) he35
    have hxl_half : xl.toRat.1.natAbs * e.toRat.2 * 2 ^ 35 * 2 < e.toRat.2 * xl.toRat.2 := by
      have : xl.toRat.1.natAbs * e.toRat.2 * 2 ^ 35 * 2 = (xl.toRat.1.natAbs * 2 ^ 36) * e.toRat.2 := by
        rw [show (2 : Nat) ^ 36 = 2 ^ 35 * 2 by decide]; ac_rfl
      rw [this, Nat.mul_comm e.toRat.2]; exact Nat.mul_lt_mul_of_pos_right hxl_b hde
    have h2 := Nat.mul_le_mul_right 2 h1
    rw [Nat.add_mul] at h2
    have hsum : e.toRat.1.natAbs * xl.toRat.2 * 2 ^ 35 * 2 + xl.toRat.1.natAbs * e.toRat.2 * 2 ^ 35 * 2 <
        (e.toRat.2 * xl.toRat.2) * 2 := by
      rw [Nat.mul_two (e.toRat.2 * xl.toRat.2)]
      exact Nat.add_lt_add_of_le_of_lt he_half hxl_half
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h2 hsum)
  have hu_rr : u = Fl.roundRat (e.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (e.toRat.2 : Int))
      (e.toRat.2 * xl.toRat.2) (e.signbit && xl.signbit) := add_float_eq e xl he_fin hxl
  have hu_err := round64_err_int _ (e.toRat.2 * xl.toRat.2) (e.signbit && xl.signbit) (-35)
    (Nat.mul_pos hde hdxl) (by decide) (by decide)
    (by simpa only [show (-(-35 : Int)).toNat = 35 by decide, show (-35 : Int).toNat = 0 by decide, Nat.pow_zero, Nat.mul_one] using hex_lt35)
  rw [← hu_rr] at hu_err
  have hu_fin : u.isfinite = true := hu_err.1
  have hdu := den_pos u hu_fin
  have herr_u : (u.toRat.1 * ((e.toRat.2 * xl.toRat.2 : Nat) : Int) -
      (e.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (e.toRat.2 : Int)) * (u.toRat.2 : Int)).natAbs * 2 ^ 89 ≤
      e.toRat.2 * xl.toRat.2 * u.toRat.2 := by
    simpa only [show (54 - (-35 : Int)).toNat = 89 by decide, show ((-35 : Int) - 54).toNat = 0 by decide,
      Nat.pow_zero, Nat.mul_one] using hu_err.2
  -- `|u| < 2^(-35) + 2^(-89)`, so `|u + yl| < 2^(-34)` -> `s = fl(u + yl)` finite, `|s - (u + yl)| ≤ 2^(-88)`...
  -- Wait: use `e = -35`? Better: `|e + xl| ≤ 2^(-49) + 2^(-36)`, `|u| ≤ 2^(-49) + 2^(-36) + 2^(-89)`, `|yl| < 2^(-50)`,
  -- so `|u + yl| < 2^(-36) + 2^(-48) < 2^(-35)` STILL!! So `|s - (u + yl)| ≤ 2^(-89)` TOO!!
  -- Then `|s - (e + xl + yl)| ≤ 2^(-89) + 2^(-89) = 2^(-88)`!!
  have huy_lt35 : (u.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (u.toRat.2 : Int)).natAbs * 2 ^ 35 < u.toRat.2 * yl.toRat.2 := by
    -- Bound `|u| * 2^36 ≤ u.2 * (3 / 2)` (actually `|u| * 2^35 * 4 ≤ 3 * u.2`!)
    have hu_b : u.toRat.1.natAbs * 2 ^ 35 * 4 < 3 * u.toRat.2 := by
      have htri := Int.natAbs_add_le
        (u.toRat.1 * ((e.toRat.2 * xl.toRat.2 : Nat) : Int) - (e.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (e.toRat.2 : Int)) * (u.toRat.2 : Int))
        ((e.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (e.toRat.2 : Int)) * (u.toRat.2 : Int))
      rw [Int.sub_add_cancel] at htri
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
      have h1 := Nat.mul_le_mul_right (2 ^ 35 * 4) htri
      rw [Nat.add_mul] at h1
      -- First term `≤ (err * 2^89) / 2^52`:
      have ht1 : (u.toRat.1 * ((e.toRat.2 * xl.toRat.2 : Nat) : Int) -
          (e.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (e.toRat.2 : Int)) * (u.toRat.2 : Int)).natAbs * (2 ^ 35 * 4) * 4 ≤
          e.toRat.2 * xl.toRat.2 * u.toRat.2 := by
        rw [Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (by decide : (2 ^ 35 * 4) * 4 ≤ 2 ^ 89)) herr_u
      -- Second term: `|e + xl| * 2^35 * 4 < 2 * e.2 * xl.2 + 2 * e.2 * xl.2 / 2^13`
      have htri2 := Int.natAbs_add_le (e.toRat.1 * (xl.toRat.2 : Int)) (xl.toRat.1 * (e.toRat.2 : Int))
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri2
      have he4 : e.toRat.1.natAbs * xl.toRat.2 * (2 ^ 35 * 4) * 4 ≤ e.toRat.2 * xl.toRat.2 := by
        have : e.toRat.1.natAbs * xl.toRat.2 * (2 ^ 35 * 4) * 4 = (e.toRat.1.natAbs * 2 ^ 39) * xl.toRat.2 := by
          rw [show (2 : Nat) ^ 39 = (2 ^ 35 * 4) * 4 by decide]; ac_rfl
        rw [this]
        exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_left _ (by decide : 2 ^ 39 ≤ 2 ^ 49)) he_le49)
      have hxl4 : xl.toRat.1.natAbs * e.toRat.2 * (2 ^ 35 * 4) < 2 * (e.toRat.2 * xl.toRat.2) := by
        have : xl.toRat.1.natAbs * e.toRat.2 * (2 ^ 35 * 4) = 2 * ((xl.toRat.1.natAbs * 2 ^ 36) * e.toRat.2) := by
          rw [show (2 : Nat) ^ 35 * 4 = 2 * 2 ^ 36 by decide]; ac_rfl
        rw [this, Nat.mul_comm e.toRat.2]; exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hxl_b hde) (by decide)
      have hsum2 : (e.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (e.toRat.2 : Int)).natAbs * u.toRat.2 * (2 ^ 35 * 4) * 4 <
          9 * (e.toRat.2 * xl.toRat.2 * u.toRat.2) := by
        have hm := Nat.mul_le_mul_right (2 ^ 35 * 4 * 4) htri2
        rw [Nat.add_mul] at hm
        have hm2 := Nat.mul_le_mul_right u.toRat.2 hm
        rw [Nat.add_mul] at hm2
        have hA : (e.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (e.toRat.2 : Int)).natAbs * u.toRat.2 * (2 ^ 35 * 4) * 4 =
            (e.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (e.toRat.2 : Int)).natAbs * (2 ^ 35 * 4 * 4) * u.toRat.2 := by ac_rfl
        have hB : e.toRat.1.natAbs * xl.toRat.2 * (2 ^ 35 * 4 * 4) * u.toRat.2 ≤ 1 * (e.toRat.2 * xl.toRat.2 * u.toRat.2) := by
          rw [Nat.one_mul, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right u.toRat.2 he4
        have hC : xl.toRat.1.natAbs * e.toRat.2 * (2 ^ 35 * 4 * 4) * u.toRat.2 < 8 * (e.toRat.2 * xl.toRat.2 * u.toRat.2) := by
          calc
            xl.toRat.1.natAbs * e.toRat.2 * (2 ^ 35 * 4 * 4) * u.toRat.2 =
                4 * ((xl.toRat.1.natAbs * e.toRat.2 * (2 ^ 35 * 4)) * u.toRat.2) := by ac_rfl
            _ < 4 * ((2 * (e.toRat.2 * xl.toRat.2)) * u.toRat.2) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hxl4 hdu) (by decide)
            _ = 8 * (e.toRat.2 * xl.toRat.2 * u.toRat.2) := by rw [show (8 : Nat) = 4 * 2 by decide]; ac_rfl
        rw [hA]
        exact Nat.lt_of_le_of_lt hm2 (by rw [show (9 : Nat) = 1 + 8 by decide, Nat.add_mul]; exact Nat.add_lt_add_of_le_of_lt hB hC)
      have hL : u.toRat.1.natAbs * (e.toRat.2 * xl.toRat.2) * (2 ^ 35 * 4) * 4 =
          (u.toRat.1.natAbs * 2 ^ 35 * 4) * (4 * (e.toRat.2 * xl.toRat.2)) := by ac_rfl
      have hR : (3 * u.toRat.2) * (4 * (e.toRat.2 * xl.toRat.2)) = 12 * (e.toRat.2 * xl.toRat.2 * u.toRat.2) := by
        rw [show (12 : Nat) = 3 * 4 by decide]; ac_rfl
      have h1' := Nat.mul_le_mul_right 4 h1
      rw [Nat.add_mul, hL] at h1'
      have hlt : (u.toRat.1.natAbs * 2 ^ 35 * 4) * (4 * (e.toRat.2 * xl.toRat.2)) <
          (3 * u.toRat.2) * (4 * (e.toRat.2 * xl.toRat.2)) := by
        rw [hR]
        refine Nat.lt_of_le_of_lt h1' (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt ht1 hsum2) ?_)
        have h10 : e.toRat.2 * xl.toRat.2 * u.toRat.2 + 9 * (e.toRat.2 * xl.toRat.2 * u.toRat.2) =
            10 * (e.toRat.2 * xl.toRat.2 * u.toRat.2) := by
          rw [show (10 : Nat) = 1 + 9 by decide, Nat.add_mul, Nat.one_mul]
        rw [h10]; exact Nat.mul_le_mul_right _ (by decide)
      exact Nat.lt_of_mul_lt_mul_right hlt
    have htri := Int.natAbs_add_le (u.toRat.1 * (yl.toRat.2 : Int)) (yl.toRat.1 * (u.toRat.2 : Int))
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
    have h1 := Nat.mul_le_mul_right (2 ^ 35 * 4) htri
    rw [Nat.add_mul] at h1
    have hA : u.toRat.1.natAbs * yl.toRat.2 * (2 ^ 35 * 4) = (u.toRat.1.natAbs * 2 ^ 35 * 4) * yl.toRat.2 := by ac_rfl
    have hB : yl.toRat.1.natAbs * u.toRat.2 * (2 ^ 35 * 4) < u.toRat.2 * yl.toRat.2 := by
      have : yl.toRat.1.natAbs * u.toRat.2 * (2 ^ 35 * 4) ≤ (yl.toRat.1.natAbs * 2 ^ 50) * u.toRat.2 := by
        have h : yl.toRat.1.natAbs * u.toRat.2 * (2 ^ 35 * 4) = yl.toRat.1.natAbs * (2 ^ 35 * 4) * u.toRat.2 := by ac_rfl
        rw [h]; exact Nat.mul_le_mul_right u.toRat.2 (Nat.mul_le_mul_left _ (by decide : 2 ^ 35 * 4 ≤ 2 ^ 50))
      exact Nat.lt_of_le_of_lt this (by rw [Nat.mul_comm u.toRat.2]; exact Nat.mul_lt_mul_of_pos_right hyl_b hdu)
    have hC : (u.toRat.1.natAbs * 2 ^ 35 * 4) * yl.toRat.2 < 3 * (u.toRat.2 * yl.toRat.2) := by
      have := Nat.mul_lt_mul_of_pos_right hu_b hdyl; rw [show 3 * u.toRat.2 * yl.toRat.2 = 3 * (u.toRat.2 * yl.toRat.2) by ac_rfl] at this; exact this
    rw [hA] at h1
    have : (u.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (u.toRat.2 : Int)).natAbs * 2 ^ 35 * 4 < (u.toRat.2 * yl.toRat.2) * 4 := by
      rw [← Nat.mul_assoc] at h1
      refine Nat.lt_of_le_of_lt h1 ?_
      have h4 : (u.toRat.2 * yl.toRat.2) * 4 = 3 * (u.toRat.2 * yl.toRat.2) + u.toRat.2 * yl.toRat.2 := by
        rw [Nat.mul_comm _ 4, show (4 : Nat) = 3 + 1 by decide, Nat.add_mul, Nat.one_mul]
      rw [h4]; exact Nat.add_lt_add hC hB
    exact Nat.lt_of_mul_lt_mul_right this
  have hs_rr : s = Fl.roundRat (u.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (u.toRat.2 : Int))
      (u.toRat.2 * yl.toRat.2) (u.signbit && yl.signbit) := add_float_eq u yl hu_fin hyl
  have hs_err := round64_err_int _ (u.toRat.2 * yl.toRat.2) (u.signbit && yl.signbit) (-35)
    (Nat.mul_pos hdu hdyl) (by decide) (by decide)
    (by simpa only [show (-(-35 : Int)).toNat = 35 by decide, show (-35 : Int).toNat = 0 by decide, Nat.pow_zero, Nat.mul_one] using huy_lt35)
  rw [← hs_rr] at hs_err
  have hs_fin : s.isfinite = true := hs_err.1
  have hds := den_pos s hs_fin
  have herr_s : (s.toRat.1 * ((u.toRat.2 * yl.toRat.2 : Nat) : Int) -
      (u.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (u.toRat.2 : Int)) * (s.toRat.2 : Int)).natAbs * 2 ^ 89 ≤
      u.toRat.2 * yl.toRat.2 * s.toRat.2 := by
    simpa only [show (54 - (-35 : Int)).toNat = 89 by decide, show ((-35 : Int) - 54).toNat = 0 by decide,
      Nat.pow_zero, Nat.mul_one] using hs_err.2
  -- Bound `|r + s| < 64` -> `zh = add_float r s` is finite!
  have hzh_fin : (add_float r s).isfinite = true := by
    -- `|r| < 33`, `|s| < 1`, so `|r + s| < 64`!
    have hr_lt33 : r.toRat.1.natAbs < r.toRat.2 * 33 := by
      have htri := Int.natAbs_add_le
        (r.toRat.1 * ((xh.toRat.2 * yh.toRat.2 : Nat) : Int) -
          (xh.toRat.1 * (yh.toRat.2 : Int) + yh.toRat.1 * (xh.toRat.2 : Int)) * (r.toRat.2 : Int))
        ((xh.toRat.1 * (yh.toRat.2 : Int) + yh.toRat.1 * (xh.toRat.2 : Int)) * (r.toRat.2 : Int))
      rw [Int.sub_add_cancel] at htri
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
      have he1 : (r.toRat.1 * ((xh.toRat.2 * yh.toRat.2 : Nat) : Int) -
          (xh.toRat.1 * (yh.toRat.2 : Int) + yh.toRat.1 * (xh.toRat.2 : Int)) * (r.toRat.2 : Int)).natAbs ≤
          xh.toRat.2 * yh.toRat.2 * r.toRat.2 := by
        have h := hr_err5.2
        simp only [show (54 - (5 : Int)).toNat = 49 by decide, show ((5 : Int) - 54).toNat = 0 by decide,
          Nat.pow_zero, Nat.mul_one] at h
        have := Nat.le_mul_of_pos_right (r.toRat.1 * ((xh.toRat.2 * yh.toRat.2 : Nat) : Int) -
          (xh.toRat.1 * (yh.toRat.2 : Int) + yh.toRat.1 * (xh.toRat.2 : Int)) * (r.toRat.2 : Int)).natAbs (by decide : 0 < 2 ^ 49)
        omega
      have h2 := Nat.mul_lt_mul_of_pos_right hsum_lt32 hdr
      have hR : (r.toRat.2 * 33) * (xh.toRat.2 * yh.toRat.2) =
          xh.toRat.2 * yh.toRat.2 * r.toRat.2 + xh.toRat.2 * yh.toRat.2 * 2 ^ 5 * r.toRat.2 := by
        rw [show (33 : Nat) = 1 + 2 ^ 5 by decide, Nat.mul_add, Nat.mul_one, Nat.add_mul]; ac_rfl
      exact Nat.lt_of_mul_lt_mul_right (by rw [hR]; omega)
    have hs_lt1 : s.toRat.1.natAbs < s.toRat.2 := by
      have htri := Int.natAbs_add_le
        (s.toRat.1 * ((u.toRat.2 * yl.toRat.2 : Nat) : Int) -
          (u.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (u.toRat.2 : Int)) * (s.toRat.2 : Int))
        ((u.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (u.toRat.2 : Int)) * (s.toRat.2 : Int))
      rw [Int.sub_add_cancel] at htri
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
      have he1 : (s.toRat.1 * ((u.toRat.2 * yl.toRat.2 : Nat) : Int) -
          (u.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (u.toRat.2 : Int)) * (s.toRat.2 : Int)).natAbs * 2 ≤
          u.toRat.2 * yl.toRat.2 * s.toRat.2 :=
        Nat.le_trans (Nat.mul_le_mul_left _ (by decide : 2 ≤ 2 ^ 89)) herr_s
      have h2 : (u.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (u.toRat.2 : Int)).natAbs * 2 < u.toRat.2 * yl.toRat.2 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by decide : 2 ≤ 2 ^ 35)) huy_lt35
      have hm2 := Nat.mul_lt_mul_of_pos_right h2 hds
      have h1 := Nat.mul_le_mul_right 2 htri
      rw [Nat.add_mul] at h1
      have hL : (u.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (u.toRat.2 : Int)).natAbs * s.toRat.2 * 2 =
          (u.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (u.toRat.2 : Int)).natAbs * 2 * s.toRat.2 := by ac_rfl
      rw [hL] at h1
      have hlt2 : s.toRat.1.natAbs * (u.toRat.2 * yl.toRat.2) * 2 < s.toRat.2 * (u.toRat.2 * yl.toRat.2) * 2 := by
        have : s.toRat.2 * (u.toRat.2 * yl.toRat.2) * 2 = u.toRat.2 * yl.toRat.2 * s.toRat.2 + u.toRat.2 * yl.toRat.2 * s.toRat.2 := by
          rw [Nat.mul_two]; ac_rfl
        omega
      exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right hlt2)
    have hrs_lt64 : (r.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (r.toRat.2 : Int)).natAbs < (r.toRat.2 * s.toRat.2) * 2 ^ 6 := by
      have htri := Int.natAbs_add_le (r.toRat.1 * (s.toRat.2 : Int)) (s.toRat.1 * (r.toRat.2 : Int))
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
      have h1 := Nat.mul_lt_mul_of_pos_right hr_lt33 hds
      have h2 := Nat.mul_lt_mul_of_pos_right hs_lt1 hdr
      have hA : r.toRat.2 * 33 * s.toRat.2 = (r.toRat.2 * s.toRat.2) * 33 := by ac_rfl
      have hB : s.toRat.2 * r.toRat.2 = r.toRat.2 * s.toRat.2 := Nat.mul_comm _ _
      rw [hA] at h1; rw [hB] at h2; omega
    rw [add_float_eq r s hr_fin hs_fin]
    exact (round64_err_int _ (r.toRat.2 * s.toRat.2) (r.signbit && s.signbit) 6 (Nat.mul_pos hdr hds)
      (by decide) (by decide)
      (by simpa only [show (-(6 : Int)).toNat = 0 by decide, show (6 : Int).toNat = 6 by decide, Nat.pow_zero, Nat.mul_one] using hrs_lt64)).1
  -- Finally combine `r + e = xh + yh` (exact!), `|u - (e + xl)| ≤ 2^(-89)`, `|s - (u + yl)| ≤ 2^(-89)` -> `|(r + s) - (xh + xl + yh + yl)| ≤ 2^(-88)`!
  have hmain_err :
      ((r.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (r.toRat.2 : Int)) *
          ((xh.toRat.2 * xl.toRat.2 * yh.toRat.2 * yl.toRat.2 : Nat) : Int) -
        ((xh.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (xh.toRat.2 : Int)) * ((yh.toRat.2 * yl.toRat.2 : Nat) : Int) +
          (yh.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (yh.toRat.2 : Int)) * ((xh.toRat.2 * xl.toRat.2 : Nat) : Int)) *
          ((r.toRat.2 * s.toRat.2 : Nat) : Int)).natAbs * 2 ^ 88 ≤
        r.toRat.2 * s.toRat.2 * xh.toRat.2 * xl.toRat.2 * yh.toRat.2 * yl.toRat.2 := by
    -- First show `|s - (e + xl + yl)| ≤ 2^(-88)`!
    have hs_exl_yl : (s.toRat.1 * ((e.toRat.2 * xl.toRat.2 * yl.toRat.2 : Nat) : Int) -
        ((e.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (e.toRat.2 : Int)) * (yl.toRat.2 : Int) +
          yl.toRat.1 * ((e.toRat.2 * xl.toRat.2 : Nat) : Int)) * (s.toRat.2 : Int)).natAbs * 2 ^ 88 ≤
        s.toRat.2 * e.toRat.2 * xl.toRat.2 * yl.toRat.2 := by
      have hid : (s.toRat.1 * ((e.toRat.2 * xl.toRat.2 * yl.toRat.2 : Nat) : Int) -
          ((e.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (e.toRat.2 : Int)) * (yl.toRat.2 : Int) +
            yl.toRat.1 * ((e.toRat.2 * xl.toRat.2 : Nat) : Int)) * (s.toRat.2 : Int)) * (u.toRat.2 : Int) =
          (s.toRat.1 * ((u.toRat.2 * yl.toRat.2 : Nat) : Int) -
            (u.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (u.toRat.2 : Int)) * (s.toRat.2 : Int)) * ((e.toRat.2 * xl.toRat.2 : Nat) : Int) +
          (u.toRat.1 * ((e.toRat.2 * xl.toRat.2 : Nat) : Int) -
            (e.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (e.toRat.2 : Int)) * (u.toRat.2 : Int)) * ((yl.toRat.2 * s.toRat.2 : Nat) : Int) := by
        simp only [Int.natCast_mul, Int.sub_mul, Int.add_mul]
        have t1 : s.toRat.1 * ((e.toRat.2 : Int) * (xl.toRat.2 : Int) * (yl.toRat.2 : Int)) * (u.toRat.2 : Int) =
            s.toRat.1 * ((u.toRat.2 : Int) * (yl.toRat.2 : Int)) * ((e.toRat.2 : Int) * (xl.toRat.2 : Int)) := by ac_rfl
        have t2a : e.toRat.1 * (xl.toRat.2 : Int) * (yl.toRat.2 : Int) * (s.toRat.2 : Int) * (u.toRat.2 : Int) =
            e.toRat.1 * (xl.toRat.2 : Int) * (u.toRat.2 : Int) * ((yl.toRat.2 : Int) * (s.toRat.2 : Int)) := by ac_rfl
        have t2b : xl.toRat.1 * (e.toRat.2 : Int) * (yl.toRat.2 : Int) * (s.toRat.2 : Int) * (u.toRat.2 : Int) =
            xl.toRat.1 * (e.toRat.2 : Int) * (u.toRat.2 : Int) * ((yl.toRat.2 : Int) * (s.toRat.2 : Int)) := by ac_rfl
        have t3 : yl.toRat.1 * ((e.toRat.2 : Int) * (xl.toRat.2 : Int)) * (s.toRat.2 : Int) * (u.toRat.2 : Int) =
            yl.toRat.1 * (u.toRat.2 : Int) * (s.toRat.2 : Int) * ((e.toRat.2 : Int) * (xl.toRat.2 : Int)) := by ac_rfl
        have t4 : u.toRat.1 * (yl.toRat.2 : Int) * (s.toRat.2 : Int) * ((e.toRat.2 : Int) * (xl.toRat.2 : Int)) =
            u.toRat.1 * ((e.toRat.2 : Int) * (xl.toRat.2 : Int)) * ((yl.toRat.2 : Int) * (s.toRat.2 : Int)) := by ac_rfl
        rw [t1, t2a, t2b, t3, t4]; omega
      have htri := Int.natAbs_add_le
        ((s.toRat.1 * ((u.toRat.2 * yl.toRat.2 : Nat) : Int) -
          (u.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (u.toRat.2 : Int)) * (s.toRat.2 : Int)) * ((e.toRat.2 * xl.toRat.2 : Nat) : Int))
        ((u.toRat.1 * ((e.toRat.2 * xl.toRat.2 : Nat) : Int) -
          (e.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (e.toRat.2 : Int)) * (u.toRat.2 : Int)) * ((yl.toRat.2 * s.toRat.2 : Nat) : Int))
      rw [← hid] at htri
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
      have h1 := Nat.mul_le_mul_right (2 ^ 89) htri
      rw [Nat.add_mul] at h1
      have hm1 := Nat.mul_le_mul_right (e.toRat.2 * xl.toRat.2) herr_s
      have hm2 := Nat.mul_le_mul_right (yl.toRat.2 * s.toRat.2) herr_u
      have hA : (s.toRat.1 * ((u.toRat.2 * yl.toRat.2 : Nat) : Int) - (u.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (u.toRat.2 : Int)) * (s.toRat.2 : Int)).natAbs *
          (e.toRat.2 * xl.toRat.2) * 2 ^ 89 =
          (s.toRat.1 * ((u.toRat.2 * yl.toRat.2 : Nat) : Int) - (u.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (u.toRat.2 : Int)) * (s.toRat.2 : Int)).natAbs *
          2 ^ 89 * (e.toRat.2 * xl.toRat.2) := by ac_rfl
      have hB : (u.toRat.1 * ((e.toRat.2 * xl.toRat.2 : Nat) : Int) - (e.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (e.toRat.2 : Int)) * (u.toRat.2 : Int)).natAbs *
          (yl.toRat.2 * s.toRat.2) * 2 ^ 89 =
          (u.toRat.1 * ((e.toRat.2 * xl.toRat.2 : Nat) : Int) - (e.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (e.toRat.2 : Int)) * (u.toRat.2 : Int)).natAbs *
          2 ^ 89 * (yl.toRat.2 * s.toRat.2) := by ac_rfl
      have hL : (s.toRat.1 * ((e.toRat.2 * xl.toRat.2 * yl.toRat.2 : Nat) : Int) -
          ((e.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (e.toRat.2 : Int)) * (yl.toRat.2 : Int) +
            yl.toRat.1 * ((e.toRat.2 * xl.toRat.2 : Nat) : Int)) * (s.toRat.2 : Int)).natAbs * u.toRat.2 * 2 ^ 89 =
          ((s.toRat.1 * ((e.toRat.2 * xl.toRat.2 * yl.toRat.2 : Nat) : Int) -
          ((e.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (e.toRat.2 : Int)) * (yl.toRat.2 : Int) +
            yl.toRat.1 * ((e.toRat.2 * xl.toRat.2 : Nat) : Int)) * (s.toRat.2 : Int)).natAbs * 2 ^ 88) * (2 * u.toRat.2) := by
        rw [show (2 : Nat) ^ 89 = 2 ^ 88 * 2 by decide]; ac_rfl
      have hR1 : u.toRat.2 * yl.toRat.2 * s.toRat.2 * (e.toRat.2 * xl.toRat.2) =
          (s.toRat.2 * e.toRat.2 * xl.toRat.2 * yl.toRat.2) * u.toRat.2 := by ac_rfl
      have hR2 : e.toRat.2 * xl.toRat.2 * u.toRat.2 * (yl.toRat.2 * s.toRat.2) =
          (s.toRat.2 * e.toRat.2 * xl.toRat.2 * yl.toRat.2) * u.toRat.2 := by ac_rfl
      have hR : (s.toRat.2 * e.toRat.2 * xl.toRat.2 * yl.toRat.2) * (2 * u.toRat.2) =
          (s.toRat.2 * e.toRat.2 * xl.toRat.2 * yl.toRat.2) * u.toRat.2 +
          (s.toRat.2 * e.toRat.2 * xl.toRat.2 * yl.toRat.2) * u.toRat.2 := by
        rw [show 2 * u.toRat.2 = u.toRat.2 + u.toRat.2 by omega, Nat.mul_add]
      rw [hA, hB, hL] at h1; rw [hR1] at hm1; rw [hR2] at hm2
      exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1 (by rw [hR]; exact Nat.add_le_add hm1 hm2)) (Nat.mul_pos (by decide : 0 < 2) hdu)
    -- Substitute `r + e = yh + xh` (`hfts.2.2.2.2`) so `(r + s) - (xh + xl + yh + yl) = s - (e + xl + yl)`!
    have hident : ((r.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (r.toRat.2 : Int)) *
          ((xh.toRat.2 * xl.toRat.2 * yh.toRat.2 * yl.toRat.2 : Nat) : Int) -
        ((xh.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (xh.toRat.2 : Int)) * ((yh.toRat.2 * yl.toRat.2 : Nat) : Int) +
          (yh.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (yh.toRat.2 : Int)) * ((xh.toRat.2 * xl.toRat.2 : Nat) : Int)) *
          ((r.toRat.2 * s.toRat.2 : Nat) : Int)) * (e.toRat.2 : Int) =
        (s.toRat.1 * ((e.toRat.2 * xl.toRat.2 * yl.toRat.2 : Nat) : Int) -
          ((e.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (e.toRat.2 : Int)) * (yl.toRat.2 : Int) +
            yl.toRat.1 * ((e.toRat.2 * xl.toRat.2 : Nat) : Int)) * (s.toRat.2 : Int)) * ((r.toRat.2 * xh.toRat.2 * yh.toRat.2 : Nat) : Int) := by
      have hf : (r.toRat.1 * (e.toRat.2 : Int) + e.toRat.1 * (r.toRat.2 : Int)) * ((yh.toRat.2 * xh.toRat.2 : Nat) : Int) =
          (yh.toRat.1 * (xh.toRat.2 : Int) + xh.toRat.1 * (yh.toRat.2 : Int)) * ((r.toRat.2 * e.toRat.2 : Nat) : Int) :=
        hfts.2.2.2.2
      simp only [Int.natCast_mul] at hf ⊢
      have hre_yhxh : r.toRat.1 * (e.toRat.2 : Int) * (xh.toRat.2 : Int) * (yh.toRat.2 : Int) -
          (xh.toRat.1 * (yh.toRat.2 : Int) + yh.toRat.1 * (xh.toRat.2 : Int)) * (r.toRat.2 : Int) * (e.toRat.2 : Int) =
          -(e.toRat.1 * (r.toRat.2 : Int) * (xh.toRat.2 : Int) * (yh.toRat.2 : Int)) := by
        rw [Int.add_mul] at hf
        have h1 : r.toRat.1 * (e.toRat.2 : Int) * ((yh.toRat.2 : Int) * (xh.toRat.2 : Int)) =
            r.toRat.1 * (e.toRat.2 : Int) * (xh.toRat.2 : Int) * (yh.toRat.2 : Int) := by ac_rfl
        have h2 : e.toRat.1 * (r.toRat.2 : Int) * ((yh.toRat.2 : Int) * (xh.toRat.2 : Int)) =
            e.toRat.1 * (r.toRat.2 : Int) * (xh.toRat.2 : Int) * (yh.toRat.2 : Int) := by ac_rfl
        have h3 : (yh.toRat.1 * (xh.toRat.2 : Int) + xh.toRat.1 * (yh.toRat.2 : Int)) * ((r.toRat.2 : Int) * (e.toRat.2 : Int)) =
            (xh.toRat.1 * (yh.toRat.2 : Int) + yh.toRat.1 * (xh.toRat.2 : Int)) * (r.toRat.2 : Int) * (e.toRat.2 : Int) := by
              rw [Int.add_comm (yh.toRat.1 * _)]; ac_rfl
        rw [h1, h2, h3] at hf; omega
      have hmul := congrArg (fun z => z * ((s.toRat.2 : Int) * (xl.toRat.2 : Int) * (yl.toRat.2 : Int))) hre_yhxh
      simp only [Int.sub_mul, Int.add_mul, Int.neg_mul] at hmul ⊢
      have a1 : r.toRat.1 * (s.toRat.2 : Int) * ((xh.toRat.2 : Int) * (xl.toRat.2 : Int) * (yh.toRat.2 : Int) * (yl.toRat.2 : Int)) * (e.toRat.2 : Int) =
          r.toRat.1 * (e.toRat.2 : Int) * (xh.toRat.2 : Int) * (yh.toRat.2 : Int) * ((s.toRat.2 : Int) * (xl.toRat.2 : Int) * (yl.toRat.2 : Int)) := by ac_rfl
      have a2 : s.toRat.1 * (r.toRat.2 : Int) * ((xh.toRat.2 : Int) * (xl.toRat.2 : Int) * (yh.toRat.2 : Int) * (yl.toRat.2 : Int)) * (e.toRat.2 : Int) =
          s.toRat.1 * ((e.toRat.2 : Int) * (xl.toRat.2 : Int) * (yl.toRat.2 : Int)) * ((r.toRat.2 : Int) * (xh.toRat.2 : Int) * (yh.toRat.2 : Int)) := by ac_rfl
      have a3 : xh.toRat.1 * (xl.toRat.2 : Int) * ((yh.toRat.2 : Int) * (yl.toRat.2 : Int)) * ((r.toRat.2 : Int) * (s.toRat.2 : Int)) * (e.toRat.2 : Int) =
          xh.toRat.1 * (yh.toRat.2 : Int) * (r.toRat.2 : Int) * (e.toRat.2 : Int) * ((s.toRat.2 : Int) * (xl.toRat.2 : Int) * (yl.toRat.2 : Int)) := by ac_rfl
      have a4 : yh.toRat.1 * (yl.toRat.2 : Int) * ((xh.toRat.2 : Int) * (xl.toRat.2 : Int)) * ((r.toRat.2 : Int) * (s.toRat.2 : Int)) * (e.toRat.2 : Int) =
          yh.toRat.1 * (xh.toRat.2 : Int) * (r.toRat.2 : Int) * (e.toRat.2 : Int) * ((s.toRat.2 : Int) * (xl.toRat.2 : Int) * (yl.toRat.2 : Int)) := by ac_rfl
      have a5 : xl.toRat.1 * (xh.toRat.2 : Int) * ((yh.toRat.2 : Int) * (yl.toRat.2 : Int)) * ((r.toRat.2 : Int) * (s.toRat.2 : Int)) * (e.toRat.2 : Int) =
          xl.toRat.1 * (e.toRat.2 : Int) * (yl.toRat.2 : Int) * (s.toRat.2 : Int) * ((r.toRat.2 : Int) * (xh.toRat.2 : Int) * (yh.toRat.2 : Int)) := by ac_rfl
      have a6 : yl.toRat.1 * (yh.toRat.2 : Int) * ((xh.toRat.2 : Int) * (xl.toRat.2 : Int)) * ((r.toRat.2 : Int) * (s.toRat.2 : Int)) * (e.toRat.2 : Int) =
          yl.toRat.1 * ((e.toRat.2 : Int) * (xl.toRat.2 : Int)) * (s.toRat.2 : Int) * ((r.toRat.2 : Int) * (xh.toRat.2 : Int) * (yh.toRat.2 : Int)) := by ac_rfl
      have a7 : e.toRat.1 * (xl.toRat.2 : Int) * (yl.toRat.2 : Int) * (s.toRat.2 : Int) * ((r.toRat.2 : Int) * (xh.toRat.2 : Int) * (yh.toRat.2 : Int)) =
          e.toRat.1 * (r.toRat.2 : Int) * (xh.toRat.2 : Int) * (yh.toRat.2 : Int) * ((s.toRat.2 : Int) * (xl.toRat.2 : Int) * (yl.toRat.2 : Int)) := by ac_rfl
      rw [a1, a2, a3, a4, a5, a6, a7]; omega
    have ha := congrArg Int.natAbs hident
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha
    have hm := Nat.mul_le_mul_right (r.toRat.2 * xh.toRat.2 * yh.toRat.2) hs_exl_yl
    have hL : ((r.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (r.toRat.2 : Int)) *
          ((xh.toRat.2 * xl.toRat.2 * yh.toRat.2 * yl.toRat.2 : Nat) : Int) -
        ((xh.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (xh.toRat.2 : Int)) * ((yh.toRat.2 * yl.toRat.2 : Nat) : Int) +
          (yh.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (yh.toRat.2 : Int)) * ((xh.toRat.2 * xl.toRat.2 : Nat) : Int)) *
          ((r.toRat.2 * s.toRat.2 : Nat) : Int)).natAbs * 2 ^ 88 * e.toRat.2 =
        ((s.toRat.1 * ((e.toRat.2 * xl.toRat.2 * yl.toRat.2 : Nat) : Int) -
          ((e.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (e.toRat.2 : Int)) * (yl.toRat.2 : Int) +
            yl.toRat.1 * ((e.toRat.2 * xl.toRat.2 : Nat) : Int)) * (s.toRat.2 : Int)).natAbs * 2 ^ 88) *
          (r.toRat.2 * xh.toRat.2 * yh.toRat.2) := by
      calc
        _ = ((r.toRat.1 * (s.toRat.2 : Int) + s.toRat.1 * (r.toRat.2 : Int)) *
            ((xh.toRat.2 * xl.toRat.2 * yh.toRat.2 * yl.toRat.2 : Nat) : Int) -
          ((xh.toRat.1 * (xl.toRat.2 : Int) + xl.toRat.1 * (xh.toRat.2 : Int)) * ((yh.toRat.2 * yl.toRat.2 : Nat) : Int) +
            (yh.toRat.1 * (yl.toRat.2 : Int) + yl.toRat.1 * (yh.toRat.2 : Int)) * ((xh.toRat.2 * xl.toRat.2 : Nat) : Int)) *
            ((r.toRat.2 * s.toRat.2 : Nat) : Int)).natAbs * e.toRat.2 * 2 ^ 88 := by ac_rfl
        _ = _ := by rw [ha]; ac_rfl
    have hR : r.toRat.2 * s.toRat.2 * xh.toRat.2 * xl.toRat.2 * yh.toRat.2 * yl.toRat.2 * e.toRat.2 =
        s.toRat.2 * e.toRat.2 * xl.toRat.2 * yl.toRat.2 * (r.toRat.2 * xh.toRat.2 * yh.toRat.2) := by ac_rfl
    apply Nat.le_of_mul_le_mul_right _ hde
    rw [hL, hR]; exact hm
  exact ⟨hzh_eq, hr_fin, hs_fin, by rw [hzh_eq]; exact hzh_fin, hmain_err⟩

end JuliaLean.Proofs.base.special.rem2pi.FloatArith

