import JuliaLean.base.special.trig
import JuliaLean.Proofs.base.special.exp.RoundBound
import JuliaLean.Proofs.base.special.exp.Float64Reduction

/-!
Argument-reduction bounds, dyadic rounding utilities, and scale-`2^(sb-1)` Horner
boxes for `sinpi` / `cospi` / `sincospi` across `Float16`, `Float32`, and `Float64`.
-/

namespace JuliaLean.Proofs.base.special.trig.PiReduce

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov
open JuliaLean.Proofs.RemainingGaps
open RationalError RationalFinite RationalRounding RationalScale RationalOrder
open DecodedPacking FloatOrdering RoundTrip
open JuliaLean.Proofs.base.special.exp.RoundBound

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

/-! ## Exact widening and format arithmetic bridges -/

theorem widen_exact (T : FTy) (x : FV T) (hf : x.isfinite = true) :
    let r := FP.toD x
    Float.F64.isfinite r = true ∧
      (Float.F64.toRat r).1 * (x.toRat.2 : Int) = x.toRat.1 * ((Float.F64.toRat r).2 : Int) ∧
      Float.F64.signbit r = x.signbit := by
  cases T with
  | f64 =>
    have hto : FP.toD x = Fl.toF64 x := by
      change Fl.toF64 (Fl.ofBits x.toBits : FV .f64) = _
      rw [NaNEncoding.ofBits_toBits]
    rw [hto]
    have hrat : (Fl.toF64 x).toRat = x.toRat := by
      rw [← UnitValue.ofF64_toRat, Binary64Rounding.ofF64_toF64]
      rfl
    exact ⟨(Binary64Rounding.toF64_isfinite x).trans hf,
      by rw [hrat], Binary64Rounding.toF64_signbit x⟩
  | f32 =>
    have h := widen32_exact x hf
    have hs : Float.F64.signbit (FP.toD x) = x.signbit := by
      change (Fl.toF64 (Fl.convert x : FV .f64)).signbit = _
      rw [Binary64Rounding.toF64_signbit,
        convert_sign .f32 .f64 x (UnitValue.finite_not_nan x hf)]
    exact ⟨h.1, h.2, hs⟩
  | f16 =>
    have hn := UnitValue.finite_not_nan x hf
    have hne : x.expField ≠ FTy.f16.fmt.emax := by
      simpa only [Fl.isfinite, bne_iff_ne] using hf
    have hi : x.isinf = false := by simp [Fl.isinf, hne]
    have hm := (decodedSignificand_bounds x).1
    have hk := decodedScale_bounds .f16 x hf
    change decodedSignificand x < 2 ^ 11 at hm
    change -24 ≤ decodedScale x ∧ decodedScale x + 15 + 10 < 31 at hk
    have h := round_dyadic_exact .f64 x.signbit (decodedSignificand x) (decodedScale x)
      (by change decodedSignificand x < 2 ^ 53; omega)
      (by change -1074 ≤ decodedScale x; omega)
      (by change decodedScale x + 52 + 1 < 1024; omega)
    simp only [← toRat_dyadic x hf] at h
    let y : FV .f64 := Fl.convert x
    have hy : y = Fl.roundRat x.toRat.1 x.toRat.2 x.signbit := by
      have hd : FTy.f64.fmt ≠ FTy.f16.fmt := by decide
      simp only [y, Fl.convert, beq_iff_eq, hd, hn, hi, Bool.false_eq_true, ite_false]
    have hs : Float.F64.signbit (FP.toD x) = x.signbit := by
      change (Fl.toF64 (Fl.convert x : FV .f64)).signbit = _
      rw [Binary64Rounding.toF64_signbit, convert_sign .f16 .f64 x hn]
    refine ⟨?_, ?_, hs⟩
    · change Float.F64.isfinite (Fl.toF64 y) = true
      rw [Binary64Rounding.toF64_isfinite, hy]
      exact h.1
    · change (Float.F64.toRat (Fl.toF64 y)).1 * (x.toRat.2 : Int) =
        x.toRat.1 * ((Float.F64.toRat (Fl.toF64 y)).2 : Int)
      rw [← UnitValue.ofF64_toRat, Binary64Rounding.ofF64_toF64, hy]
      exact h.2

theorem toD64_eq (x : FV .f64) : FP.toD x = Fl.toF64 x := by
  change Fl.toF64 (Fl.ofBits x.toBits : FV .f64) = _
  rw [NaNEncoding.ofBits_toBits]

theorem ofD64_eq (x : Float.F64) : (FP.ofD x : FV .f64) = Fl.ofF64 x := by
  change (Fl.ofBits (Fl.ofF64 x).toBits : FV .f64) = _
  exact NaNEncoding.ofBits_toBits _

theorem toF64_decode (x : FV .f64) :
    (Fl.toF64 x).isfinite = x.isfinite ∧ (Fl.toF64 x).toRat = x.toRat ∧
      (Fl.toF64 x).signbit = x.signbit := by
  refine ⟨Binary64Rounding.toF64_isfinite x, ?_, Binary64Rounding.toF64_signbit x⟩
  rw [← UnitValue.ofF64_toRat, Binary64Rounding.ofF64_toF64]
  rfl

theorem f64_add_raw (x y : FV .f64) (hx : x.isfinite = true) (hy : y.isfinite = true) :
    FP.add x y = Fl.ofF64 (Float.F64.roundRat
      (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int))
      (x.toRat.2 * y.toRat.2) (x.signbit && y.signbit)) := by
  have hx' := (toF64_decode x).1.trans hx
  have hy' := (toF64_decode y).1.trans hy
  change (FP.ofD (Float.F64.add (FP.toD x) (FP.toD y)) : FV .f64) = _
  rw [ofD64_eq, toD64_eq, toD64_eq]
  simp only [Float.F64.add, Binary64Zeros.finite_not_nan _ hx', Binary64Zeros.finite_not_nan _ hy',
    Binary64Zeros.finite_not_inf _ hx', Binary64Zeros.finite_not_inf _ hy',
    Bool.false_eq_true, ite_false, (toF64_decode x).2.1, (toF64_decode y).2.1,
    (toF64_decode x).2.2, (toF64_decode y).2.2]
  rfl

private theorem ofBits_toBits_poly {f : Fmt} (n : Nat) :
    (Fl.ofBits n : Fl f).toBits = n % 2 ^ f.width := rfl

private theorem fmt_width_two_mul (f : Fmt) : 2 ^ f.width = 2 * 2 ^ (f.eb + f.sb) := by
  rw [Fmt.width, show 1 + f.eb + f.sb = f.eb + f.sb + 1 by omega, Nat.pow_succ, Nat.mul_comm]

theorem neg_parts_poly {f : Fmt} (x : Fl f) :
    (Fl.neg x).magnitude = x.magnitude ∧ (Fl.neg x).signbit = !x.signbit := by
  have hW := fmt_width_two_mul f
  have hlt : x.toBits < 2 * 2 ^ (f.eb + f.sb) := by
    have := x.bits.isLt; change x.toBits < 2 ^ f.width at this; omega
  have hpos : 0 < 2 ^ (f.eb + f.sb) := Nat.two_pow_pos _
  unfold Fl.neg
  cases hs : x.signbit
  · have hxb : x.toBits < 2 ^ (f.eb + f.sb) := Nat.lt_of_not_ge (of_decide_eq_false hs)
    simp only [Bool.false_eq_true, ite_false, Bool.not_false]
    have hb : (Fl.ofBits (x.toBits + 2 ^ (f.eb + f.sb)) : Fl f).toBits = x.toBits + 2 ^ (f.eb + f.sb) := by
      rw [ofBits_toBits_poly, hW, Nat.mod_eq_of_lt (by omega)]
    unfold Fl.magnitude Fl.signbit
    rw [hb]
    exact ⟨by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hxb],
      decide_eq_true (by omega)⟩
  · have hxb : 2 ^ (f.eb + f.sb) ≤ x.toBits := of_decide_eq_true hs
    simp only [ite_true, Bool.not_true]
    have hb : (Fl.ofBits (x.toBits - 2 ^ (f.eb + f.sb)) : Fl f).toBits = x.toBits - 2 ^ (f.eb + f.sb) := by
      rw [ofBits_toBits_poly, hW, Nat.mod_eq_of_lt (by omega)]
    unfold Fl.magnitude Fl.signbit
    rw [hb]
    have hmod : x.toBits % 2 ^ (f.eb + f.sb) = x.toBits - 2 ^ (f.eb + f.sb) := by
      rw [Nat.mod_eq_sub_mod hxb, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by rw [Nat.mod_eq_of_lt (by omega), hmod],
      decide_eq_false (by omega)⟩

theorem neg_fields_poly {f : Fmt} (x : Fl f) :
    (Fl.neg x).expField = x.expField ∧ (Fl.neg x).frac = x.frac ∧
    (Fl.neg x).isfinite = x.isfinite ∧ (Fl.neg x).signbit = !x.signbit := by
  obtain ⟨hm, hs⟩ := neg_parts_poly x
  have hexp : ∀ z : Fl f, z.expField = z.magnitude / 2 ^ f.sb := fun z => by
    unfold Fl.expField Fl.magnitude
    rw [Nat.add_comm f.eb f.sb, Nat.pow_add, Nat.mod_mul_right_div_self]
  have hfrac : ∀ z : Fl f, z.frac = z.magnitude % 2 ^ f.sb := fun z => by
    unfold Fl.frac Fl.magnitude
    rw [Nat.add_comm f.eb f.sb, Nat.pow_add, Nat.mod_mul_right_mod]
  have he : (Fl.neg x).expField = x.expField := by rw [hexp, hexp, hm]
  have hf : (Fl.neg x).frac = x.frac := by rw [hfrac, hfrac, hm]
  exact ⟨he, hf, by simp only [Fl.isfinite, he], hs⟩

theorem f64_sub_raw (x y : FV .f64) (hx : x.isfinite = true) (hy : y.isfinite = true) :
    FP.sub x y = Fl.ofF64 (Float.F64.roundRat
      (x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int))
      (x.toRat.2 * y.toRat.2) (x.signbit && !y.signbit)) := by
  obtain ⟨hye, hyfr, hyfin, hny_sign⟩ := neg_fields_poly y
  have hny : (Fl.neg y).isfinite = true := hyfin.trans hy
  have hx' := (toF64_decode x).1.trans hx
  have hy' := (toF64_decode y).1.trans hy
  have hneg_eq : Float.F64.neg (Fl.toF64 y) = Fl.toF64 (Fl.neg y) := by
    let y' : Fl double := y
    change Float.F64.neg (Fl.toF64 y') = Fl.toF64 (Fl.neg y')
    have hnb : (Fl.toF64 y').signbit = y'.signbit := (toF64_decode y).2.2
    have hbv : Float.F64.toBits (Fl.toF64 y') = y'.toBits := Nat.mod_eq_of_lt y'.bits.isLt
    have toF64_ofBits : ∀ n : Nat, Fl.toF64 (Fl.ofBits n : Fl double) = Float.F64.ofBits n := fun n => by
      apply BitVec.eq_of_toNat_eq
      change (Fl.ofBits n : Fl double).toBits % 2 ^ 64 = n % 2 ^ 64
      rw [ofBits_toBits_poly, show double.width = 64 from rfl, Nat.mod_mod]
    unfold Float.F64.neg Fl.neg
    rw [hnb, hbv, show double.eb + double.sb = 63 from rfl]
    cases y'.signbit <;> simp only [Bool.false_eq_true, ite_false, ite_true, toF64_ofBits]
  have hny_rat : (Fl.neg y).toRat = (-y.toRat.1, y.toRat.2) := by
    have h := toRat_dyadic y hy
    have h' := toRat_dyadic (Fl.neg y) hny
    rw [h', h]
    have hd1 : decodedSignificand (Fl.neg y) = decodedSignificand y := by
      simp [decodedSignificand, hyfr, hye]
    have hd2 : decodedScale (Fl.neg y) = decodedScale y := by
      simp [decodedScale, hye]
    rw [hny_sign, hd1, hd2]
    unfold dyadicPair signedMantissa
    cases y.signbit <;> split <;> simp [Int.neg_mul]
  let ny : FV .f64 := Fl.neg y
  have hny' : (Fl.toF64 ny).isfinite = true := (toF64_decode ny).1.trans hny
  change (FP.ofD (Float.F64.sub (FP.toD x) (FP.toD y)) : FV .f64) = _
  rw [ofD64_eq, toD64_eq, toD64_eq]
  simp only [Float.F64.sub, Binary64Zeros.finite_not_nan _ hx', Binary64Zeros.finite_not_nan _ hy',
    Bool.false_eq_true, ite_false]
  rw [hneg_eq]
  change Fl.ofF64 (Float.F64.add (Fl.toF64 x) (Fl.toF64 ny)) = _
  simp only [Float.F64.add, Binary64Zeros.finite_not_nan _ hx', Binary64Zeros.finite_not_nan _ hny',
    Binary64Zeros.finite_not_inf _ hx', Binary64Zeros.finite_not_inf _ hny',
    Bool.false_eq_true, ite_false, (toF64_decode x).2.1, (toF64_decode ny).2.1,
    (toF64_decode x).2.2, (toF64_decode ny).2.2, ny, hny_rat, hny_sign,
    Int.neg_mul, Int.sub_eq_add_neg]

theorem f64_mul_raw (x y : FV .f64) (hx : x.isfinite = true) (hy : y.isfinite = true) :
    FP.mul x y = Fl.ofF64 (Float.F64.roundRat
      (x.toRat.1 * y.toRat.1) (x.toRat.2 * y.toRat.2) (x.signbit != y.signbit)) := by
  have hx' := (toF64_decode x).1.trans hx
  have hy' := (toF64_decode y).1.trans hy
  change (FP.ofD (Float.F64.mul (FP.toD x) (FP.toD y)) : FV .f64) = _
  rw [ofD64_eq, toD64_eq, toD64_eq]
  simp only [Float.F64.mul, Binary64Zeros.finite_not_nan _ hx', Binary64Zeros.finite_not_nan _ hy',
    Binary64Zeros.finite_not_inf _ hx', Binary64Zeros.finite_not_inf _ hy',
    Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
    (toF64_decode x).2.1, (toF64_decode y).2.1, (toF64_decode x).2.2, (toF64_decode y).2.2]
  rfl

theorem f64_fma_raw (x y z : FV .f64) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : z.isfinite = true) :
    FP.muladd x y z = Fl.ofF64 (Float.F64.roundRat
      (x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int) + z.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int))
      (x.toRat.2 * y.toRat.2 * z.toRat.2) ((x.signbit != y.signbit) && z.signbit)) := by
  have hx' := (toF64_decode x).1.trans hx
  have hy' := (toF64_decode y).1.trans hy
  have hz' := (toF64_decode z).1.trans hz
  change (FP.ofD (Float.F64.fma (FP.toD x) (FP.toD y) (FP.toD z)) : FV .f64) = _
  rw [ofD64_eq, toD64_eq, toD64_eq, toD64_eq]
  simp only [Float.F64.fma, Binary64Zeros.finite_not_nan _ hx', Binary64Zeros.finite_not_nan _ hy',
    Binary64Zeros.finite_not_nan _ hz', Binary64Zeros.finite_not_inf _ hx',
    Binary64Zeros.finite_not_inf _ hy', Binary64Zeros.finite_not_inf _ hz',
    Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
    (toF64_decode x).2.1, (toF64_decode y).2.1, (toF64_decode z).2.1,
    (toF64_decode x).2.2, (toF64_decode y).2.2, (toF64_decode z).2.2, Int.natCast_mul]
  rfl

/-- Binary32 addition/subtraction via exact binary64 widening. For finite inputs
whose sum has magnitude `< 2^12` and whose scales are `≥ -149`, we get exact
sum/difference in binary64 when exponent span ≤ 29, or simply single-rounding
bounds via `f64` error + `f32` rounding. Even better: for `x, y : FV .f32`
whose exact sum is representable in `FV .f64` (e.g., `1 - ax2` or `sub c0 w`),
let's provide a clean 1-step `add32_raw` and `sub32_raw` using `toD`! -/
theorem fp_add_via_toD (T : FTy) (x y : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true) :
    let a := FP.toD x
    let b := FP.toD y
    FP.add x y = (Fl.convert (Fl.ofF64 (Float.F64.roundRat
      ((Float.F64.toRat a).1 * ((Float.F64.toRat b).2 : Int) +
        (Float.F64.toRat b).1 * ((Float.F64.toRat a).2 : Int))
      ((Float.F64.toRat a).2 * (Float.F64.toRat b).2)
      (a.signbit && b.signbit))) : FV T) := by
  have ha := (widen_exact T x hx).1
  have hb := (widen_exact T y hy).1
  change (Fl.convert (Fl.ofF64 (Float.F64.add (FP.toD x) (FP.toD y))) : FV T) = _
  simp only [Float.F64.add, Binary64Zeros.finite_not_nan _ ha, Binary64Zeros.finite_not_nan _ hb,
    Binary64Zeros.finite_not_inf _ ha, Binary64Zeros.finite_not_inf _ hb,
    Bool.false_eq_true, ite_false]

theorem fp_sub_via_toD (T : FTy) (x y : FV T) (hx : x.isfinite = true) (hy : y.isfinite = true) :
    let a := FP.toD x
    let b := FP.toD y
    FP.sub x y = (Fl.convert (Fl.ofF64 (Float.F64.roundRat
      ((Float.F64.toRat a).1 * ((Float.F64.toRat b).2 : Int) -
        (Float.F64.toRat b).1 * ((Float.F64.toRat a).2 : Int))
      ((Float.F64.toRat a).2 * (Float.F64.toRat b).2)
      (a.signbit && !b.signbit))) : FV T) := by
  have ha := (widen_exact T x hx).1
  have hb := (widen_exact T y hy).1
  let ax : FV .f64 := Fl.ofF64 (FP.toD x)
  let bx : FV .f64 := Fl.ofF64 (FP.toD y)
  have hbx : bx.isfinite = true := (Binary64Rounding.ofF64_isfinite _).trans hb
  have hax : ax.isfinite = true := (Binary64Rounding.ofF64_isfinite _).trans ha
  have hsub := f64_sub_raw ax bx hax hbx
  have h1 : FP.toD ax = FP.toD x := by
    rw [toD64_eq]
    apply BitVec.eq_of_toNat_eq
    change (FP.toD x).toNat % 2 ^ 64 % 2 ^ 64 = (FP.toD x).toNat
    rw [Nat.mod_mod, Nat.mod_eq_of_lt (FP.toD x).isLt]
  have h2 : FP.toD bx = FP.toD y := by
    rw [toD64_eq]
    apply BitVec.eq_of_toNat_eq
    change (FP.toD y).toNat % 2 ^ 64 % 2 ^ 64 = (FP.toD y).toNat
    rw [Nat.mod_mod, Nat.mod_eq_of_lt (FP.toD y).isLt]
  have hsub' : Fl.ofF64 (Float.F64.sub (FP.toD x) (FP.toD y)) =
      Fl.ofF64 (Float.F64.roundRat
        ((Float.F64.toRat (FP.toD x)).1 * ((Float.F64.toRat (FP.toD y)).2 : Int) -
          (Float.F64.toRat (FP.toD y)).1 * ((Float.F64.toRat (FP.toD x)).2 : Int))
        ((Float.F64.toRat (FP.toD x)).2 * (Float.F64.toRat (FP.toD y)).2)
        ((FP.toD x).signbit && !(FP.toD y).signbit)) := by
    have h0 : FP.sub ax bx = Fl.ofF64 (Float.F64.sub (FP.toD x) (FP.toD y)) := by
      change (FP.ofD (Float.F64.sub (FP.toD ax) (FP.toD bx)) : FV .f64) = _
      rw [ofD64_eq, h1, h2]
    have hra : ax.toRat = (FP.toD x).toRat := UnitValue.ofF64_toRat (FP.toD x)
    have hrb : bx.toRat = (FP.toD y).toRat := UnitValue.ofF64_toRat (FP.toD y)
    have hsa : ax.signbit = (FP.toD x).signbit := Binary64Rounding.ofF64_signbit (FP.toD x)
    have hsb : bx.signbit = (FP.toD y).signbit := Binary64Rounding.ofF64_signbit (FP.toD y)
    rw [← h0, hsub, hra, hrb, hsa, hsb]
  change (Fl.convert (Fl.ofF64 (Float.F64.sub (FP.toD x) (FP.toD y))) : FV T) = _
  rw [hsub']

/-- `fma` for `.f16` or `.f32` rounds the exact rational sum directly. -/
theorem fma_eq_roundRat_narrow (T : FTy) (hT : T ≠ .f64) (x y z : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : z.isfinite = true) :
    ∃ s : Bool, FP.muladd x y z = Fl.roundRat
      (x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int) + z.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int))
      (x.toRat.2 * y.toRat.2 * z.toRat.2) s := by
  let n := x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int) +
    z.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int)
  let d := x.toRat.2 * y.toRat.2 * z.toRat.2
  have hd : 0 < d := Nat.mul_pos (Nat.mul_pos (finite_denominator_positive x hx)
    (finite_denominator_positive y hy)) (finite_denominator_positive z hz)
  by_cases hn : n = 0
  · let a := FP.toD x
    let b := FP.toD y
    let c := FP.toD z
    have ha := widen_exact T x hx
    have hb := widen_exact T y hy
    have hc := widen_exact T z hz
    let pn := a.toRat.1 * b.toRat.1 * (c.toRat.2 : Int) +
      c.toRat.1 * ((a.toRat.2 * b.toRat.2 : Nat) : Int)
    let pd := a.toRat.2 * b.toRat.2 * c.toRat.2
    have hpd : 0 < pd := Nat.mul_pos (Nat.mul_pos (Binary64Zeros.finite_denominator a ha.1)
      (Binary64Zeros.finite_denominator b hb.1)) (Binary64Zeros.finite_denominator c hc.1)
    have hcongr : pn * (d : Int) = n * (pd : Int) := by
      simp only [pn, pd, n, d, Int.natCast_mul, Int.add_mul]
      calc
        _ = ((a.toRat.1 * (x.toRat.2 : Int)) * (b.toRat.1 * (y.toRat.2 : Int))) *
              ((c.toRat.2 : Int) * (z.toRat.2 : Int)) +
            (c.toRat.1 * (z.toRat.2 : Int)) *
              (((a.toRat.2 : Int) * (b.toRat.2 : Int)) *
                ((x.toRat.2 : Int) * (y.toRat.2 : Int))) := by
            congr 1 <;> ac_rfl
        _ = _ := by rw [ha.2.1, hb.2.1, hc.2.1]; dsimp only [a, b, c]; congr 1 <;> ac_rfl
    have hpn : pn = 0 := by
      rw [hn, Int.zero_mul] at hcongr
      exact (Int.mul_eq_zero.mp hcongr).resolve_right (Int.ne_of_gt (Int.natCast_pos.mpr hd))
    let s := (a.signbit != b.signbit) && c.signbit
    have hv : Float.F64.fma a b c = Float.F64.zero s := by
      simp only [Float.F64.fma, Binary64Zeros.finite_not_nan a ha.1,
        Binary64Zeros.finite_not_nan b hb.1, Binary64Zeros.finite_not_nan c hc.1,
        Binary64Zeros.finite_not_inf a ha.1, Binary64Zeros.finite_not_inf b hb.1,
        Binary64Zeros.finite_not_inf c hc.1, Bool.false_and, Bool.and_false, Bool.false_or,
        Bool.false_eq_true, ite_false]
      have hpd0 : pd ≠ 0 := Nat.ne_of_gt hpd
      change Float.F64.roundRat pn pd s = _
      simp only [Float.F64.roundRat, beq_iff_eq, hpd0, hpn, ite_false, ite_true]
    refine ⟨s, ?_⟩
    change FP.fma x y z = Fl.roundRat n d s
    unfold FP.fma
    change (if T = .f64 then FP.ofD (Float.F64.fma a b c)
      else if x.isfinite && y.isfinite && z.isfinite then
        if n == 0 then FP.ofD (Float.F64.fma a b c) else Fl.roundRat n d false
      else FP.ofD (Float.F64.fma a b c)) = _
    simp only [hT, ite_false, hx, hy, hz, Bool.true_and, ite_true, hn,
      beq_self_eq_true, hv]
    have hd0 : d ≠ 0 := Nat.ne_of_gt hd
    simp only [Fl.roundRat, beq_iff_eq, hd0, ite_false, ite_true]
    cases T <;> cases s <;> decide
  · refine ⟨false, ?_⟩
    change FP.fma x y z = Fl.roundRat n d false
    unfold FP.fma
    change (if T = .f64 then _
      else if x.isfinite && y.isfinite && z.isfinite then
        if n == 0 then _ else Fl.roundRat n d false
      else _) = _
    simp only [hT, ite_false, hx, hy, hz, Bool.true_and, ite_true, beq_iff_eq, hn]

/-! ## Dyadic rounding bounds -/

/-- If `|n / d| ≤ 2^(-p)` with `p ≤ 4`, rounding preserves `isfinite = true`
and `2^p * |r| ≤ 1` for every IEEE format `T`. -/
theorem roundRat_abs_le_pow_neg (T : FTy) (n : Int) (d : Nat) (s : Bool) (p : Nat)
    (hd : 0 < d) (hp : p ≤ 4) (hb : 2 ^ p * n.natAbs ≤ d) :
    let r : FV T := Fl.roundRat n d s
    r.isfinite = true ∧ 2 ^ p * r.toRat.1.natAbs ≤ r.toRat.2 := by
  let r : FV T := Fl.roundRat n d s
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  by_cases hn : n = 0
  · have hr : r = Fl.zero s := by
      simp only [r, Fl.roundRat, beq_iff_eq, hd0, hn, ite_false, ite_true]
    change r.isfinite = true ∧ 2 ^ p * r.toRat.1.natAbs ≤ r.toRat.2
    rw [hr, zero_numerator]
    exact ⟨zero_finite T s, by simp⟩
  have hna : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  have h2p : 0 < 2 ^ p := Nat.pow_pos (by decide)
  have hnd : n.natAbs ≤ d := by
    have h1 := Nat.le_mul_of_pos_left n.natAbs h2p
    exact Nat.le_trans h1 hb
  have hlimit : 1 ≤ maxFiniteMagnitude T := by cases T <;> decide
  have hfin : r.isfinite = true := roundRat_finite_of_maxFiniteBound T n d s hd
    (Nat.le_trans hnd (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left d hlimit))
  change r.isfinite = true ∧ 2 ^ p * r.toRat.1.natAbs ≤ r.toRat.2
  refine ⟨hfin, ?_⟩
  let e := Fl.floorLog2Rat n.natAbs d
  have he : e ≤ -(p : Int) := by
    by_cases hle : e ≤ -(p : Int)
    · exact hle
    · rcases p with _ | p'
      · have hsc := scaled_numerator_ge n.natAbs d 0 1 hna hd (by omega)
        simp at hb hsc; omega
      · have hsc := scaled_numerator_ge n.natAbs d 0 (-(p' : Int)) hna hd (by omega)
        have h1 : (-(p' : Int)).toNat = 0 := by omega
        have h2 : (-(-(p' : Int))).toNat = p' := by omega
        rw [h1, h2] at hsc
        simp only [Nat.pow_zero, Nat.mul_one] at hsc
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ p') 2] at hb
        have hmul : 2 * (n.natAbs * 2 ^ p') ≤ d := by
          simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hb
        omega
  have hfmt : (15 : Int) ≤ T.fmt.bias ∧ (10 : Int) ≤ T.fmt.sb ∧
      (15 : Int) ≤ (T.fmt.emax : Int) - T.fmt.bias := by
    cases T <;> decide
  have hover : ¬ Fl.floorLog2Rat n.natAbs d ≥ (T.fmt.emax : Int) - T.fmt.bias := by
    dsimp only [e] at he; omega
  by_cases huf : Fl.floorLog2Rat n.natAbs d < -((T.fmt.bias : Int) + T.fmt.sb) - 1
  · have hr : r = Fl.zero (decide (n < 0)) := by
      simp only [r, Fl.roundRat, beq_iff_eq, hd0, hn, ite_false]
      rw [ite_eq_right hover, ite_eq_left huf]
    rw [hr, zero_numerator]; simp
  · let k := max (e - T.fmt.sb) (1 - (T.fmt.bias : Int) - T.fmt.sb)
    let q := roundedPayload n.natAbs d k
    have hk : k ≤ -(p : Int) := by dsimp only [k]; omega
    have hk_neg : ¬ k ≥ 0 := by omega
    have hk0 : k.toNat = 0 := by omega
    have hkmin : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ k := Int.le_max_right _ _
    have hr : r = Fl.packRounded (decide (n < 0)) q k := by
      simp only [r, Fl.roundRat, beq_iff_eq, hd0, hn, ite_false]
      rw [ite_eq_right hover, ite_eq_right huf]
      rfl
    have hq_bound : q ≤ 2 ^ (T.fmt.sb + 1) :=
      scaled_roundQuotient_bound n.natAbs d T.fmt.sb k hd (by dsimp only [k]; omega)
    have hnorm : 2 ^ T.fmt.sb ≤ q ∨ k = 1 - (T.fmt.bias : Int) - T.fmt.sb :=
      roundedPayload_normalized n.natAbs d T.fmt.sb (1 - (T.fmt.bias : Int) - T.fmt.sb) hna hd
    have hval := packRounded_value_of_finite (decide (n < 0)) q k hq_bound hkmin hnorm (hr ▸ hfin)
    rw [← hr, hk0, Nat.pow_zero, Int.natCast_one, Int.mul_one] at hval
    have hvalN := congrArg Int.natAbs hval
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at hvalN
    have hsabs : (signedMantissa (decide (n < 0)) q).natAbs = q := by
      cases decide (n < 0) <;> simp [signedMantissa]
    rw [hsabs] at hvalN
    let m := (-(p : Int) - k).toNat
    have hsplit : (-k).toNat = p + m := by dsimp only [m]; omega
    have hq_le : q ≤ 2 ^ m := by
      change roundedPayload n.natAbs d k ≤ 2 ^ m
      simp only [roundedPayload, hk_neg, ite_false, hsplit, Nat.pow_add]
      apply roundQuotient_le_of_le _ d (2 ^ m) hd
      have hmul := Nat.mul_le_mul_right (2 ^ m) hb
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hmul
    have hmul := Nat.mul_le_mul_right r.toRat.2 hq_le
    rw [← hvalN, hsplit, Nat.pow_add] at hmul
    have hmpos : 0 < 2 ^ m := Nat.pow_pos (by decide)
    apply Nat.le_of_mul_le_mul_right _ hmpos
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hmul

theorem raw64_roundRat_abs_le_pow_neg (n : Int) (d : Nat) (s : Bool) (p : Nat)
    (hd : 0 < d) (hp : p ≤ 4) (hb : 2 ^ p * n.natAbs ≤ d) :
    let r : FV .f64 := Fl.ofF64 (Float.F64.roundRat n d s)
    r.isfinite = true ∧ 2 ^ p * r.toRat.1.natAbs ≤ r.toRat.2 := by
  let r : FV .f64 := Fl.ofF64 (Float.F64.roundRat n d s)
  change r.isfinite = true ∧ 2 ^ p * r.toRat.1.natAbs ≤ r.toRat.2
  by_cases hn : n = 0
  · have hd0 : d ≠ 0 := Nat.ne_of_gt hd
    have hr : r = Fl.zero s := by
      simp only [r, Float.F64.roundRat, beq_iff_eq, hd0, hn, ite_false, ite_true,
        Binary64Rounding.ofF64_zero]
    rw [hr, zero_numerator]
    exact ⟨zero_finite .f64 s, by simp⟩
  by_cases he : -1075 ≤ Float.F64.floorLog2Rat n.natAbs d
  · have hr : r = Fl.roundRat n d s := FloatOperations.ofF64_roundRat_above_underflow n d s hd hn he
    rw [hr]
    exact roundRat_abs_le_pow_neg .f64 n d s p hd hp hb
  · have hd0 : d ≠ 0 := Nat.ne_of_gt hd
    have hlt : Float.F64.floorLog2Rat n.natAbs d < -1075 := by omega
    have hover : ¬ Float.F64.floorLog2Rat n.natAbs d ≥ 1024 := by omega
    have hr : r = Fl.zero (decide (n < 0)) := by
      simp only [r, Float.F64.roundRat, beq_iff_eq, hd0, hn, ite_false, hover, hlt, ite_true,
        Binary64Rounding.ofF64_zero]
    rw [hr, zero_numerator]
    exact ⟨zero_finite .f64 _, by simp⟩

/-- If `n / d ≤ K / 2^(sb+1)` with `K ≤ 2^sb` and `|n / d| < 16`, then
rounding to `FV T` preserves `≤ K / 2^(sb+1)`. Works for both signs of `n`. -/
theorem roundRat_le_dyadic_half (T : FTy) (n : Int) (d : Nat) (s : Bool) (K : Nat)
    (hd : 0 < d) (hK : K ≤ 2 ^ T.fmt.sb) (hcap : n.natAbs < d * 16)
    (hb : (2 ^ (T.fmt.sb + 1) : Nat) * n ≤ (K : Int) * (d : Int)) :
    let r : FV T := Fl.roundRat n d s
    r.isfinite = true ∧
      (2 ^ (T.fmt.sb + 1) : Nat) * r.toRat.1 ≤ (K : Int) * (r.toRat.2 : Int) := by
  let r : FV T := Fl.roundRat n d s
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  have hlimit : 16 ≤ maxFiniteMagnitude T := by cases T <;> decide
  have hfin : r.isfinite = true := roundRat_finite_of_maxFiniteBound T n d s hd
    (Nat.le_trans (Nat.le_of_lt hcap) (Nat.mul_le_mul_left d hlimit))
  change r.isfinite = true ∧ (2 ^ (T.fmt.sb + 1) : Nat) * r.toRat.1 ≤ (K : Int) * (r.toRat.2 : Int)
  refine ⟨hfin, ?_⟩
  by_cases hn0 : n ≤ 0
  · have hsign : r.toRat.1 ≤ 0 := by
      by_cases hz : n = 0
      · have hr : r = Fl.zero s := by
          simp only [r, Fl.roundRat, beq_iff_eq, hd0, hz, ite_false, ite_true]
        rw [hr, zero_numerator]; omega
      · have hneg : n < 0 := by omega
        have hrs : r.signbit = true := by
          change (Fl.roundRat n d s : FV T).signbit = true
          rw [roundRat_sign T n d s hd]
          simp [hz, hneg]
        exact (finite_numerator_sign r hfin).2 hrs
    have h1 : (2 ^ (T.fmt.sb + 1) : Nat) * r.toRat.1 ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hsign
    have h2 : (0 : Int) ≤ (K : Int) * (r.toRat.2 : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    omega
  · have hpos : 0 < n := by omega
    have hne : n ≠ 0 := by omega
    have hna : (n.natAbs : Int) = n := Int.natAbs_of_nonneg (by omega)
    have hna_pos : 0 < n.natAbs := Int.natAbs_pos.mpr hne
    have hnat : 2 ^ (T.fmt.sb + 1) * n.natAbs ≤ K * d := by
      apply Int.ofNat_le.mp
      rw [Int.natCast_mul, Int.natCast_mul, hna]
      exact hb
    have hhalf : 2 * n.natAbs ≤ d := by
      have h1 : 2 ^ (T.fmt.sb + 1) * n.natAbs ≤ 2 ^ T.fmt.sb * d :=
        Nat.le_trans hnat (Nat.mul_le_mul_right d hK)
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ T.fmt.sb) 2, Nat.mul_assoc] at h1
      have h2 : 2 ^ T.fmt.sb * (2 * n.natAbs) ≤ 2 ^ T.fmt.sb * d := by
        simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h1
      exact Nat.le_of_mul_le_mul_left h2 (Nat.pow_pos (by decide))
    let e := Fl.floorLog2Rat n.natAbs d
    have he : e ≤ -1 := by
      by_cases hle : e ≤ -1
      · exact hle
      · have hsc := scaled_numerator_ge n.natAbs d 0 0 hna_pos hd (by omega)
        simp at hsc; omega
    have hfmt : (15 : Int) ≤ T.fmt.bias ∧ (10 : Int) ≤ T.fmt.sb ∧
        (15 : Int) ≤ (T.fmt.emax : Int) - T.fmt.bias := by
      cases T <;> decide
    have hover : ¬ Fl.floorLog2Rat n.natAbs d ≥ (T.fmt.emax : Int) - T.fmt.bias := by
      dsimp only [e] at he; omega
    by_cases huf : Fl.floorLog2Rat n.natAbs d < -((T.fmt.bias : Int) + T.fmt.sb) - 1
    · have hr : r = Fl.zero (decide (n < 0)) := by
        simp only [r, Fl.roundRat, beq_iff_eq, hd0, hne, ite_false]
        rw [ite_eq_right hover, ite_eq_left huf]
      rw [hr, zero_numerator, Int.mul_zero]
      exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    · let k := max (e - T.fmt.sb) (1 - (T.fmt.bias : Int) - T.fmt.sb)
      let q := roundedPayload n.natAbs d k
      have hk : k ≤ -((T.fmt.sb + 1 : Nat) : Int) := by dsimp only [k]; omega
      have hk_neg : ¬ k ≥ 0 := by omega
      have hk0 : k.toNat = 0 := by omega
      have hkmin : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ k := Int.le_max_right _ _
      have hr : r = Fl.packRounded (decide (n < 0)) q k := by
        simp only [r, Fl.roundRat, beq_iff_eq, hd0, hne, ite_false]
        rw [ite_eq_right hover, ite_eq_right huf]
        rfl
      have hq_bound : q ≤ 2 ^ (T.fmt.sb + 1) :=
        scaled_roundQuotient_bound n.natAbs d T.fmt.sb k hd (by dsimp only [k]; omega)
      have hnorm : 2 ^ T.fmt.sb ≤ q ∨ k = 1 - (T.fmt.bias : Int) - T.fmt.sb :=
        roundedPayload_normalized n.natAbs d T.fmt.sb (1 - (T.fmt.bias : Int) - T.fmt.sb) hna_pos hd
      have hval := packRounded_value_of_finite (decide (n < 0)) q k hq_bound hkmin hnorm (hr ▸ hfin)
      rw [← hr, hk0, Nat.pow_zero, Int.natCast_one, Int.mul_one] at hval
      have hnotneg : decide (n < 0) = false := decide_eq_false (by omega)
      rw [hnotneg] at hval
      simp only [signedMantissa, Bool.false_eq_true, ite_false] at hval
      let m := (-((T.fmt.sb + 1 : Nat) : Int) - k).toNat
      have hsplit : (-k).toNat = (T.fmt.sb + 1) + m := by dsimp only [m]; omega
      have hq_le : q ≤ K * 2 ^ m := by
        change roundedPayload n.natAbs d k ≤ K * 2 ^ m
        simp only [roundedPayload, hk_neg, ite_false, hsplit, Nat.pow_add]
        apply roundQuotient_le_of_le _ d (K * 2 ^ m) hd
        calc
          n.natAbs * (2 ^ (T.fmt.sb + 1) * 2 ^ m) =
              (2 ^ (T.fmt.sb + 1) * n.natAbs) * 2 ^ m := by ac_rfl
          _ ≤ (K * d) * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) hnat
          _ = d * (K * 2 ^ m) := by ac_rfl
      have hq_leI : (q : Int) ≤ (K : Int) * (2 ^ m : Nat) := by
        rw [← Int.natCast_mul]; exact Int.ofNat_le.mpr hq_le
      have hmul := Int.mul_le_mul_of_nonneg_right hq_leI (Int.natCast_nonneg r.toRat.2)
      rw [← hval, hsplit, Nat.pow_add, Int.natCast_mul] at hmul
      have hmpos : (0 : Int) < (2 ^ m : Nat) := Int.natCast_pos.mpr (Nat.pow_pos (by decide))
      apply Int.le_of_mul_le_mul_right _ hmpos
      calc
        ((2 ^ (T.fmt.sb + 1) : Nat) * r.toRat.1) * (2 ^ m : Nat) =
            r.toRat.1 * ((2 ^ (T.fmt.sb + 1) : Nat) * (2 ^ m : Nat)) := by ac_rfl
        _ ≤ ((K : Int) * (2 ^ m : Nat)) * (r.toRat.2 : Int) := hmul
        _ = ((K : Int) * (r.toRat.2 : Int)) * (2 ^ m : Nat) := by ac_rfl

theorem raw64_roundRat_le_dyadic_half (n : Int) (d : Nat) (s : Bool) (K : Nat)
    (hd : 0 < d) (hK : K ≤ 2 ^ 52) (hcap : n.natAbs < d * 16)
    (hb : (2 ^ 53 : Nat) * n ≤ (K : Int) * (d : Int)) :
    let r : FV .f64 := Fl.ofF64 (Float.F64.roundRat n d s)
    r.isfinite = true ∧ (2 ^ 53 : Nat) * r.toRat.1 ≤ (K : Int) * (r.toRat.2 : Int) := by
  let r : FV .f64 := Fl.ofF64 (Float.F64.roundRat n d s)
  change r.isfinite = true ∧ (2 ^ 53 : Nat) * r.toRat.1 ≤ (K : Int) * (r.toRat.2 : Int)
  by_cases hn : n = 0
  · have hd0 : d ≠ 0 := Nat.ne_of_gt hd
    have hr : r = Fl.zero s := by
      simp only [r, Float.F64.roundRat, beq_iff_eq, hd0, hn, ite_false, ite_true,
        Binary64Rounding.ofF64_zero]
    rw [hr, zero_numerator, Int.mul_zero]
    exact ⟨zero_finite .f64 s, Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)⟩
  by_cases he : -1075 ≤ Float.F64.floorLog2Rat n.natAbs d
  · have hr : r = Fl.roundRat n d s := FloatOperations.ofF64_roundRat_above_underflow n d s hd hn he
    rw [hr]
    exact roundRat_le_dyadic_half .f64 n d s K hd hK hcap hb
  · have hd0 : d ≠ 0 := Nat.ne_of_gt hd
    have hlt : Float.F64.floorLog2Rat n.natAbs d < -1075 := by omega
    have hover : ¬ Float.F64.floorLog2Rat n.natAbs d ≥ 1024 := by omega
    have hr : r = Fl.zero (decide (n < 0)) := by
      simp only [r, Float.F64.roundRat, beq_iff_eq, hd0, hn, ite_false, hover, hlt, ite_true,
        Binary64Rounding.ofF64_zero]
    rw [hr, zero_numerator, Int.mul_zero]
    exact ⟨zero_finite .f64 _, Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)⟩

/-- Universal half-unit rounding error bound relative to any positive reference
rational `un / ud ≥ 2^(1 - bias - sb)` (such as a positive finite float `x2`). -/
theorem roundRat_err_le_half_unit (T : FTy) (n : Int) (d : Nat) (s : Bool) (un ud : Nat)
    (hd : 0 < d) (hud : 0 < ud) (hcap : n.natAbs < d * 16)
    (hmin : ud ≤ un * 2 ^ ((T.fmt.bias : Int) + T.fmt.sb - 1).toNat)
    (hrel : n.natAbs * ud ≤ 2 ^ T.fmt.sb * un * d) :
    let r : FV T := Fl.roundRat n d s
    r.isfinite = true ∧
      2 * (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs * ud ≤
        un * (d * r.toRat.2) := by
  let r : FV T := Fl.roundRat n d s
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  have hlimit : 16 ≤ maxFiniteMagnitude T := by cases T <;> decide
  have hfin : r.isfinite = true := roundRat_finite_of_maxFiniteBound T n d s hd
    (Nat.le_trans (Nat.le_of_lt hcap) (Nat.mul_le_mul_left d hlimit))
  change r.isfinite = true ∧
    2 * (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs * ud ≤ un * (d * r.toRat.2)
  refine ⟨hfin, ?_⟩
  by_cases hn : n = 0
  · have hr : r = Fl.zero s := by
      simp only [r, Fl.roundRat, beq_iff_eq, hd0, hn, ite_false, ite_true]
    rw [hr, hn, zero_numerator]; simp
  have hna : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  have hlog := floorLog2Rat_lt_of_lt_pow n.natAbs d 4 hna hd hcap
  let e := Fl.floorLog2Rat n.natAbs d
  let k := roundingScale T.fmt n d
  have hfmt : (15 : Int) ≤ T.fmt.bias ∧ (10 : Int) ≤ T.fmt.sb := by cases T <;> decide
  have hk_le : k ≤ 3 - (T.fmt.sb : Int) := by
    dsimp only [k, roundingScale]
    exact Int.max_le.mpr ⟨by omega, by omega⟩
  have hk0 : k.toNat = 0 := by omega
  have herr := roundRat_half_spacing_abs T n d s hd hfin
  change 2 * (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs * 2 ^ (-k).toNat ≤
    d * r.toRat.2 * 2 ^ k.toNat at herr
  rw [hk0, Nat.pow_zero, Nat.mul_one] at herr
  have hud_le : ud ≤ un * 2 ^ (-k).toNat := by
    by_cases hsub : e - T.fmt.sb ≤ 1 - (T.fmt.bias : Int) - T.fmt.sb
    · have hk_eq : (-k).toNat = ((T.fmt.bias : Int) + T.fmt.sb - 1).toNat := by
        dsimp only [k, roundingScale]; omega
      rw [hk_eq]
      exact hmin
    · have hk_eq : k = e - T.fmt.sb := by
        dsimp only [k, roundingScale]; omega
      have hsc := scaled_numerator_ge n.natAbs d 0 e hna hd (by omega)
      simp only [Nat.pow_zero, Nat.mul_one] at hsc
      have he_split := Int.toNat_sub_toNat_neg e
      have hpow_eq : e.toNat + (-k).toNat = T.fmt.sb + (-e).toNat := by omega
      have h1 : (d * 2 ^ T.fmt.sb * 2 ^ (-e).toNat) * ud ≤
          (d * 2 ^ T.fmt.sb * 2 ^ (-e).toNat) * (un * 2 ^ (-k).toNat) := by
        have ha : (d * 2 ^ e.toNat) * (2 ^ (-k).toNat * ud) ≤
            (n.natAbs * 2 ^ (-e).toNat) * (2 ^ (-k).toNat * ud) :=
          Nat.mul_le_mul_right _ hsc
        have hb : (n.natAbs * ud) * (2 ^ (-e).toNat * 2 ^ (-k).toNat) ≤
            (2 ^ T.fmt.sb * un * d) * (2 ^ (-e).toNat * 2 ^ (-k).toNat) :=
          Nat.mul_le_mul_right _ hrel
        have hL : (d * 2 ^ e.toNat) * (2 ^ (-k).toNat * ud) =
            (d * 2 ^ T.fmt.sb * 2 ^ (-e).toNat) * ud := by
          calc
            _ = d * (2 ^ e.toNat * 2 ^ (-k).toNat) * ud := by ac_rfl
            _ = d * 2 ^ (e.toNat + (-k).toNat) * ud := by rw [← Nat.pow_add]
            _ = d * 2 ^ (T.fmt.sb + (-e).toNat) * ud := by rw [hpow_eq]
            _ = (d * 2 ^ T.fmt.sb * 2 ^ (-e).toNat) * ud := by rw [Nat.pow_add]; ac_rfl
        have hM : (n.natAbs * 2 ^ (-e).toNat) * (2 ^ (-k).toNat * ud) =
            (n.natAbs * ud) * (2 ^ (-e).toNat * 2 ^ (-k).toNat) := by ac_rfl
        have hR : (2 ^ T.fmt.sb * un * d) * (2 ^ (-e).toNat * 2 ^ (-k).toNat) =
            (d * 2 ^ T.fmt.sb * 2 ^ (-e).toNat) * (un * 2 ^ (-k).toNat) := by ac_rfl
        rw [hL, hM] at ha
        rw [hR] at hb
        exact Nat.le_trans ha hb
      exact Nat.le_of_mul_le_mul_left h1
        (Nat.mul_pos (Nat.mul_pos hd (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide)))
  have hstep1 := Nat.mul_le_mul_left (2 * (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs) hud_le
  have hstep2 := Nat.mul_le_mul_left un herr
  calc
    2 * (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs * ud ≤
        2 * (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs * (un * 2 ^ (-k).toNat) := hstep1
    _ = un * (2 * (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs * 2 ^ (-k).toNat) := by ac_rfl
    _ ≤ un * (d * r.toRat.2) := hstep2

theorem raw64_roundRat_err_le_half_unit (n : Int) (d : Nat) (s : Bool) (un ud : Nat)
    (hd : 0 < d) (hud : 0 < ud) (hcap : n.natAbs < d * 16)
    (hmin : ud ≤ un * 2 ^ 1074)
    (hrel : n.natAbs * ud ≤ 2 ^ 52 * un * d) :
    let r : FV .f64 := Fl.ofF64 (Float.F64.roundRat n d s)
    r.isfinite = true ∧
      2 * (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs * ud ≤
        un * (d * r.toRat.2) := by
  let r : FV .f64 := Fl.ofF64 (Float.F64.roundRat n d s)
  change r.isfinite = true ∧
    2 * (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs * ud ≤ un * (d * r.toRat.2)
  by_cases hn : n = 0
  · have hd0 : d ≠ 0 := Nat.ne_of_gt hd
    have hr : r = Fl.zero s := by
      simp only [r, Float.F64.roundRat, beq_iff_eq, hd0, hn, ite_false, ite_true,
        Binary64Rounding.ofF64_zero]
    rw [hr, hn, zero_numerator]; exact ⟨zero_finite .f64 s, by simp⟩
  by_cases he : -1075 ≤ Float.F64.floorLog2Rat n.natAbs d
  · have hr : r = Fl.roundRat n d s := FloatOperations.ofF64_roundRat_above_underflow n d s hd hn he
    rw [hr]
    exact roundRat_err_le_half_unit .f64 n d s un ud hd hud hcap hmin hrel
  · have hd0 : d ≠ 0 := Nat.ne_of_gt hd
    have hlt : Float.F64.floorLog2Rat n.natAbs d < -1075 := by omega
    have hover : ¬ Float.F64.floorLog2Rat n.natAbs d ≥ 1024 := by omega
    have hr : r = Fl.zero (decide (n < 0)) := by
      simp only [r, Float.F64.roundRat, beq_iff_eq, hd0, hn, ite_false, hover, hlt, ite_true,
        Binary64Rounding.ofF64_zero]
    have hsmall := scaled_numerator_lt n.natAbs d 0 (-1076) hd (by
      change Fl.floorLog2Rat n.natAbs d < -1075 at hlt; omega)
    have hzero : (-1076 : Int).toNat = 0 := rfl
    have hneg : (-(-1076 : Int)).toNat = 1076 := rfl
    simp only [hzero, hneg, Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.pow_one] at hsmall
    have h2 : 2 * n.natAbs * 2 ^ 1074 ≤ d := by
      have hp : 2 ^ 1076 = 2 * (2 * 2 ^ 1074) := by
        calc
          2 ^ 1076 = 2 ^ 1075 * 2 := Nat.pow_succ _ _
          _ = (2 ^ 1074 * 2) * 2 := by rw [Nat.pow_succ]
          _ = 2 * (2 * 2 ^ 1074) := by ac_rfl
      rw [hp] at hsmall
      have h' : (2 * n.natAbs * 2 ^ 1074) * 2 < d * 2 := by
        calc
          (2 * n.natAbs * 2 ^ 1074) * 2 = n.natAbs * (2 * (2 * 2 ^ 1074)) := by ac_rfl
          _ < d * 2 := hsmall
      exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right h')
    rw [hr, zero_numerator]
    refine ⟨zero_finite .f64 _, ?_⟩
    simp only [Int.zero_mul, Int.zero_sub, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
    have hstep1 := Nat.mul_le_mul_left (2 * n.natAbs) hmin
    have hstep2 := Nat.mul_le_mul_left un h2
    have hbase : 2 * n.natAbs * ud ≤ un * d := by
      calc
        2 * n.natAbs * ud ≤ 2 * n.natAbs * (un * 2 ^ 1074) := hstep1
        _ = un * (2 * n.natAbs * 2 ^ 1074) := by ac_rfl
        _ ≤ un * d := hstep2
    have hmul := Nat.mul_le_mul_right (Fl.zero (decide (n < 0)) : FV .f64).toRat.2 hbase
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hmul

/-- A positive finite float `x` satisfies `x ≥ 2^(1 - bias - sb)`. -/
theorem finite_pos_ge_min_subnormal (T : FTy) (x : FV T) (hf : x.isfinite = true)
    (hpos : 0 < x.toRat.1) :
    x.toRat.2 ≤ x.toRat.1.natAbs * 2 ^ ((T.fmt.bias : Int) + T.fmt.sb - 1).toNat := by
  have hd := toRat_dyadic x hf
  have hparts := dyadicPair_parts x.signbit (decodedSignificand x) (decodedScale x)
  rw [← hd] at hparts
  have hm_pos : 0 < decodedSignificand x := by
    have hna : 0 < x.toRat.1.natAbs := by omega
    rw [hparts.1] at hna
    exact Nat.pos_of_mul_pos_right hna
  have hk := (decodedScale_bounds T x hf).1
  have hle : (-decodedScale x).toNat ≤ ((T.fmt.bias : Int) + T.fmt.sb - 1).toNat := by omega
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hle
  rw [hparts.1, hparts.2]
  have h1 : 1 ≤ decodedSignificand x * 2 ^ (decodedScale x).toNat :=
    Nat.mul_pos hm_pos (Nat.pow_pos (by decide))
  calc
    2 ^ (-decodedScale x).toNat = 1 * 2 ^ (-decodedScale x).toNat := (Nat.one_mul _).symm
    _ ≤ (decodedSignificand x * 2 ^ (decodedScale x).toNat) *
        2 ^ ((T.fmt.bias : Int) + T.fmt.sb - 1).toNat :=
      Nat.mul_le_mul h1 hpow

/-! ## Magnitude bounds in `[-1, 1]` -/

theorem magnitude_le_one_of_rat (T : FTy) (x : FV T) (hf : x.isfinite = true)
    (h : x.toRat.1.natAbs ≤ x.toRat.2) :
    x.magnitude ≤ (Promotion.one T).magnitude := by
  let a : FV T := Fl.ofBits x.magnitude
  have hlt : x.magnitude < 2 ^ (T.fmt.eb + T.fmt.sb) := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hwid : 2 ^ (T.fmt.eb + T.fmt.sb) < 2 ^ T.fmt.width := by cases T <;> decide
  have hab : a.toBits = x.magnitude := Nat.mod_eq_of_lt (Nat.lt_trans hlt hwid)
  have has : a.signbit = false := by
    unfold Fl.signbit; rw [hab]; exact decide_eq_false (Nat.not_le.mpr hlt)
  have haf : a.isfinite = true := by
    have he : a.expField = x.expField := by
      change a.toBits / 2 ^ T.fmt.sb % 2 ^ T.fmt.eb = x.toBits / 2 ^ T.fmt.sb % 2 ^ T.fmt.eb
      rw [hab]
      have hxlt := x.bits.isLt
      cases T <;> simp [Fl.magnitude, FTy.fmt, half, single, double, Fmt.width] at hxlt ⊢ <;> omega
    simpa only [Fl.isfinite, he] using hf
  have hrat : a.toRat.1 ≤ (a.toRat.2 : Int) := by
    have he : a.expField = x.expField := by
      change a.toBits / 2 ^ T.fmt.sb % 2 ^ T.fmt.eb = x.toBits / 2 ^ T.fmt.sb % 2 ^ T.fmt.eb
      rw [hab]
      have hxlt := x.bits.isLt
      cases T <;> simp [Fl.magnitude, FTy.fmt, half, single, double, Fmt.width] at hxlt ⊢ <;> omega
    have hfr : a.frac = x.frac := by
      change a.toBits % 2 ^ T.fmt.sb = x.toBits % 2 ^ T.fmt.sb
      rw [hab]
      have hdvd : 2 ^ T.fmt.sb ∣ 2 ^ (T.fmt.eb + T.fmt.sb) :=
        ⟨2 ^ T.fmt.eb, by rw [Nat.pow_add, Nat.mul_comm]⟩
      exact Nat.mod_mod_of_dvd _ hdvd
    have hda := toRat_dyadic a haf
    have hdx := toRat_dyadic x hf
    have hpa := dyadicPair_parts a.signbit (decodedSignificand a) (decodedScale a)
    have hpx := dyadicPair_parts x.signbit (decodedSignificand x) (decodedScale x)
    rw [← hda] at hpa; rw [← hdx] at hpx
    have hds : decodedSignificand a = decodedSignificand x := by simp [decodedSignificand, hfr, he]
    have hdk : decodedScale a = decodedScale x := by simp [decodedScale, he]
    have hnn : 0 ≤ a.toRat.1 := (finite_numerator_sign a haf).1 has
    have h1 : a.toRat.1.natAbs = x.toRat.1.natAbs := by rw [hpa.1, hpx.1, hds, hdk]
    have h2 : a.toRat.2 = x.toRat.2 := by rw [hpa.2, hpx.2, hdk]
    omega
  have hle := (UnitValue.le_one_iff T a haf has).mpr hrat
  have hbits := (nonnegative_le_iff a (Promotion.one T) (UnitValue.finite_not_nan a haf)
    (UnitValue.one_class T).1 has (UnitValue.one_class T).2).mp hle
  rw [hab, UnitValue.one_bits] at hbits
  have hone : (Promotion.one T).magnitude = T.fmt.bias * 2 ^ T.fmt.sb := by
    cases T <;> decide
  rw [hone]
  exact hbits

theorem sub_zero_mag_le_one (T : FTy) (x : FV T) (hf : x.isfinite = true)
    (h : x.toRat.1.natAbs ≤ x.toRat.2) :
    (FP.sub (FP.zero T) x).magnitude ≤ (Promotion.one T).magnitude := by
  have hz : (FP.zero T).isfinite = true := zero_finite T false
  have hzrat : (FP.toD (FP.zero T)).toRat.1 = 0 ∧ 0 < (FP.toD (FP.zero T)).toRat.2 := by
    cases T <;> decide
  have hw := widen_exact T x hf
  have hda := Binary64Zeros.finite_denominator (FP.toD x) hw.1
  have hdx := finite_denominator_positive x hf
  have hnab : (FP.toD x).toRat.1.natAbs ≤ (FP.toD x).toRat.2 := by
    have hprod := congrArg Int.natAbs hw.2.1
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at hprod
    apply Nat.le_of_mul_le_mul_right _ hdx
    rw [hprod, Nat.mul_comm (FP.toD x).toRat.2]
    exact Nat.mul_le_mul_right (FP.toD x).toRat.2 h
  have hsub := fp_sub_via_toD T (FP.zero T) x hz hf
  dsimp only at hsub
  rw [hzrat.1, Int.zero_mul, Int.zero_sub] at hsub
  let y : FV .f64 := Fl.ofF64 (Float.F64.roundRat
    (-((FP.toD x).toRat.1 * ((FP.toD (FP.zero T)).toRat.2 : Int)))
    ((FP.toD (FP.zero T)).toRat.2 * (FP.toD x).toRat.2)
    ((FP.toD (FP.zero T)).signbit && !(FP.toD x).signbit))
  have hy := raw64_roundRat_abs_le_pow_neg
    (-((FP.toD x).toRat.1 * ((FP.toD (FP.zero T)).toRat.2 : Int)))
    ((FP.toD (FP.zero T)).toRat.2 * (FP.toD x).toRat.2)
    ((FP.toD (FP.zero T)).signbit && !(FP.toD x).signbit) 0
    (Nat.mul_pos hzrat.2 hda) (by decide)
    (by
      simp only [Nat.pow_zero, Nat.one_mul, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
      rw [Nat.mul_comm (FP.toD (FP.zero T)).toRat.2]
      exact Nat.mul_le_mul_right _ hnab)
  change y.isfinite = true ∧ 1 * y.toRat.1.natAbs ≤ y.toRat.2 at hy
  rw [Nat.one_mul] at hy
  rw [hsub]
  change (Fl.convert y : FV T).magnitude ≤ (Promotion.one T).magnitude
  cases T with
  | f64 =>
    have hc : (Fl.convert y : FV .f64) = y := by
      simp only [Fl.convert, show (FTy.f64.fmt == FTy.f64.fmt) = true from rfl,
        ite_true, NaNEncoding.ofBits_toBits]
    rw [hc]
    exact magnitude_le_one_of_rat .f64 y hy.1 hy.2
  | f32 =>
    have hfmt : FTy.f32.fmt ≠ FTy.f64.fmt := by decide
    have hyn := UnitValue.finite_not_nan y hy.1
    have hyi : y.isinf = false := by
      have he : y.expField ≠ FTy.f64.fmt.emax := by simpa only [Fl.isfinite, bne_iff_ne] using hy.1
      simp [Fl.isinf, he]
    have hconv : (Fl.convert y : FV .f32) = Fl.roundRat y.toRat.1 y.toRat.2 y.signbit := by
      simp only [Fl.convert, beq_iff_eq, hfmt, hyn, hyi, Bool.false_eq_true, ite_false]
    rw [hconv]
    have hr := roundRat_abs_le_pow_neg .f32 y.toRat.1 y.toRat.2 y.signbit 0
      (finite_denominator_positive y hy.1) (by decide) (by simpa only [Nat.pow_zero, Nat.one_mul] using hy.2)
    exact magnitude_le_one_of_rat .f32 _ hr.1 (by simpa only [Nat.pow_zero, Nat.one_mul] using hr.2)
  | f16 =>
    have hfmt : FTy.f16.fmt ≠ FTy.f64.fmt := by decide
    have hyn := UnitValue.finite_not_nan y hy.1
    have hyi : y.isinf = false := by
      have he : y.expField ≠ FTy.f64.fmt.emax := by simpa only [Fl.isfinite, bne_iff_ne] using hy.1
      simp [Fl.isinf, he]
    have hconv : (Fl.convert y : FV .f16) = Fl.roundRat y.toRat.1 y.toRat.2 y.signbit := by
      simp only [Fl.convert, beq_iff_eq, hfmt, hyn, hyi, Bool.false_eq_true, ite_false]
    rw [hconv]
    have hr := roundRat_abs_le_pow_neg .f16 y.toRat.1 y.toRat.2 y.signbit 0
      (finite_denominator_positive y hy.1) (by decide) (by simpa only [Nat.pow_zero, Nat.one_mul] using hy.2)
    exact magnitude_le_one_of_rat .f16 _ hr.1 (by simpa only [Nat.pow_zero, Nat.one_mul] using hr.2)

/-! ## `piReduce` argument reduction bound: `|rx| ≤ 1/4` -/

private theorem abs_nonneg_finite (T : FTy) (x : FV T) (hf : x.isfinite = true) :
    (FP.abs x).isfinite = true ∧ (FP.abs x).signbit = false := by
  have hlt : x.magnitude < 2 ^ (T.fmt.eb + T.fmt.sb) := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hwid : 2 ^ (T.fmt.eb + T.fmt.sb) < 2 ^ T.fmt.width := by cases T <;> decide
  have hab : (FP.abs x).toBits = x.magnitude := Nat.mod_eq_of_lt (Nat.lt_trans hlt hwid)
  have has : (FP.abs x).signbit = false := by
    unfold Fl.signbit; rw [hab]; exact decide_eq_false (Nat.not_le.mpr hlt)
  have haf : (FP.abs x).isfinite = true := by
    have he : (FP.abs x).expField = x.expField := by
      change (FP.abs x).toBits / 2 ^ T.fmt.sb % 2 ^ T.fmt.eb = x.toBits / 2 ^ T.fmt.sb % 2 ^ T.fmt.eb
      rw [hab]
      have hxlt := x.bits.isLt
      cases T <;> simp [Fl.magnitude, FTy.fmt, half, single, double, Fmt.width] at hxlt ⊢ <;> omega
    simpa only [Fl.isfinite, he] using hf
  exact ⟨haf, has⟩

private theorem maxintfloat_bits (T : FTy) :
    (Bits.maxintfloat T).isnan = false ∧ (Bits.maxintfloat T).signbit = false ∧
      (Bits.maxintfloat T).toBits = (T.fmt.bias + T.fmt.sb + 1) * 2 ^ T.fmt.sb := by
  cases T <;> decide

private theorem expField_lt_of_maxintfloat_false (T : FTy) (a : FV T)
    (hf : a.isfinite = true) (hs : a.signbit = false)
    (hl : FP.le (Bits.maxintfloat T) a = false) :
    a.expField < T.fmt.bias + T.fmt.sb + 1 := by
  have hm := maxintfloat_bits T
  have hlt : a.toBits < (Bits.maxintfloat T).toBits := by
    by_cases hle : (Bits.maxintfloat T).toBits ≤ a.toBits
    · have htrue := (nonnegative_le_iff (Bits.maxintfloat T) a hm.1 (UnitValue.finite_not_nan a hf)
        hm.2.1 hs).mpr hle
      exact False.elim (Bool.false_ne_true (hl.symm.trans htrue))
    · omega
  rw [hm.2.2, UnitValue.nonnegative_bits_parts T a hs] at hlt
  have hfr : a.frac < 2 ^ T.fmt.sb := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hp : 0 < 2 ^ T.fmt.sb := Nat.pow_pos (by decide)
  by_cases hge : T.fmt.bias + T.fmt.sb + 1 ≤ a.expField
  · have h1 : (T.fmt.bias + T.fmt.sb + 1) * 2 ^ T.fmt.sb ≤ 2 ^ T.fmt.sb * a.expField := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hge
    omega
  · omega

private theorem mul_two_exact (T : FTy) (a : FV T) (hf : a.isfinite = true)
    (hs : a.signbit = false) (he : a.expField < T.fmt.bias + T.fmt.sb + 1) :
    let y := FP.mul (FP.ofInt T 2) a
    y.isfinite = true ∧ y.signbit = false ∧
      y.toRat.1 * (a.toRat.2 : Int) = 2 * a.toRat.1 * (y.toRat.2 : Int) := by
  let m := decodedSignificand a
  let k := decodedScale a
  have hm : m < 2 ^ (T.fmt.sb + 1) := (decodedSignificand_bounds a).1
  have hklo : 1 - (T.fmt.bias : Int) - T.fmt.sb ≤ k := (decodedScale_bounds T a hf).1
  have hkhi : k ≤ 0 := by
    unfold k decodedScale
    by_cases h0 : a.expField = 0
    · have hb : (15 : Int) ≤ T.fmt.bias := by cases T <;> decide
      simp [h0]; omega
    · simp [h0]; omega
  have hfmt : (T.fmt.sb : Int) + 2 < (T.fmt.emax : Int) - T.fmt.bias := by cases T <;> decide
  have h2rat : (FP.toD (FP.ofInt T 2)).isfinite = true ∧
      (FP.toD (FP.ofInt T 2)).toRat.1 = 2 * ((FP.toD (FP.ofInt T 2)).toRat.2 : Int) ∧
      0 < (FP.toD (FP.ofInt T 2)).toRat.2 ∧
      (FP.toD (FP.ofInt T 2)).signbit = false ∧
      (FP.toD (FP.ofInt T 2)).iszero = false := by
    cases T <;> decide
  have hwa := widen_exact T a hf
  let da := FP.toD a
  have hda_pos := Binary64Zeros.finite_denominator da hwa.1
  have hax_pos := finite_denominator_positive a hf
  let d2 := (FP.toD (FP.ofInt T 2)).toRat.2
  have hmul_raw : Float.F64.mul (FP.toD (FP.ofInt T 2)) da =
      Float.F64.roundRat ((2 * (d2 : Int)) * da.toRat.1) (d2 * da.toRat.2) false := by
    have hda_f : da.isfinite = true := hwa.1
    have hda_s : da.signbit = false := hwa.2.2.trans hs
    dsimp only [d2]
    simp only [Float.F64.mul, Binary64Zeros.finite_not_nan _ h2rat.1,
      Binary64Zeros.finite_not_nan da hda_f, Binary64Zeros.finite_not_inf _ h2rat.1,
      Binary64Zeros.finite_not_inf da hda_f, h2rat.2.1, h2rat.2.2.2.1, h2rat.2.2.2.2,
      hda_s, bne_self_eq_false, Bool.false_and, Bool.false_or,
      Bool.false_eq_true, ite_false]
  let w := dyadicPair false m (k + 1)
  have hw_parts := dyadicPair_parts false m (k + 1)
  have hwd : 0 < w.2 := by rw [hw_parts.2]; exact Nat.pow_pos (by decide)
  have ha_dyad : a.toRat = dyadicPair false m k := by
    simpa only [hs] using toRat_dyadic a hf
  have h2a_w : (2 * a.toRat.1) * (w.2 : Int) = w.1 * (a.toRat.2 : Int) := by
    rw [ha_dyad]
    change (2 * (dyadicPair false m k).1) * (dyadicPair false m (k + 1)).2 =
      (dyadicPair false m (k + 1)).1 * ((dyadicPair false m k).2 : Int)
    by_cases hk0 : k = 0
    · rw [hk0]; simp [dyadicPair, signedMantissa, Int.mul_comm]
    · by_cases hk1_z : k + 1 = 0
      · have hk_m1 : k = -1 := by omega
        rw [hk_m1]; simp [dyadicPair, signedMantissa, Int.mul_comm]
      · have hneg : (-k).toNat = (-(k + 1)).toNat + 1 := by omega
        have hkn : ¬ (0 : Int) ≤ k := by omega
        have hk1_n : ¬ (0 : Int) ≤ k + 1 := by omega
        simp only [dyadicPair, signedMantissa, Bool.false_eq_true, ite_false,
          show ¬ k ≥ 0 from hkn, show ¬ k + 1 ≥ 0 from hk1_n, hneg, Nat.pow_succ, Int.natCast_mul]
        change 2 * (m : Int) * (2 ^ (-(k + 1)).toNat : Nat) =
          (m : Int) * ((2 ^ (-(k + 1)).toNat : Nat) * ((2 : Nat) : Int))
        have h2 : ((2 : Nat) : Int) = 2 := rfl
        rw [h2]; ac_rfl
  have hda_w : ((2 * (d2 : Int)) * da.toRat.1) * (w.2 : Int) = w.1 * ((d2 * da.toRat.2 : Nat) : Int) := by
    apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr hax_pos))
    simp only [Int.natCast_mul]
    calc
      ((2 * (d2 : Int)) * da.toRat.1) * (w.2 : Int) * (a.toRat.2 : Int) =
          (d2 : Int) * (2 * (da.toRat.1 * (a.toRat.2 : Int)) * (w.2 : Int)) := by ac_rfl
      _ = (d2 : Int) * (2 * (a.toRat.1 * (da.toRat.2 : Int)) * (w.2 : Int)) := by rw [hwa.2.1]
      _ = (d2 : Int) * (((2 * a.toRat.1) * (w.2 : Int)) * (da.toRat.2 : Int)) := by ac_rfl
      _ = (d2 : Int) * ((w.1 * (a.toRat.2 : Int)) * (da.toRat.2 : Int)) := by rw [h2a_w]
      _ = w.1 * ((d2 : Int) * (da.toRat.2 : Int)) * (a.toRat.2 : Int) := by ac_rfl
  have hd2_pos : 0 < d2 * da.toRat.2 := Nat.mul_pos h2rat.2.2.1 hda_pos
  have hof64 : Fl.ofF64 (Float.F64.roundRat ((2 * (d2 : Int)) * da.toRat.1) (d2 * da.toRat.2) false) =
      (Fl.roundRat w.1 w.2 false : FV .f64) := by
    by_cases hz : da.toRat.1 = 0
    · have hw0 : w.1 = 0 := by
        rw [hz, Int.mul_zero, Int.zero_mul] at hda_w
        exact (Int.mul_eq_zero.mp hda_w.symm).resolve_right
          (Int.ne_of_gt (Int.natCast_pos.mpr hd2_pos))
      have hd1 : d2 * da.toRat.2 ≠ 0 := Nat.ne_of_gt hd2_pos
      have hd2' : w.2 ≠ 0 := Nat.ne_of_gt hwd
      simp only [Float.F64.roundRat, Fl.roundRat, beq_iff_eq, hd1, hd2', hz, hw0,
        Int.mul_zero, ite_false, ite_true, Binary64Rounding.ofF64_zero]
      rfl
    · have h2nz : (2 * (d2 : Int)) * da.toRat.1 ≠ 0 := by
        have hpos2 : (0 : Int) < 2 * (d2 : Int) := by
          have := h2rat.2.2.1; change 0 < d2 at this; omega
        exact Int.mul_ne_zero (Int.ne_of_gt hpos2) hz
      have hw0 : w.1 ≠ 0 := by
        intro hwz
        rw [hwz, Int.zero_mul] at hda_w
        exact h2nz ((Int.mul_eq_zero.mp hda_w).resolve_right
          (Int.ne_of_gt (Int.natCast_pos.mpr hwd)))
      have hmpos : 0 < m := by
        have hwa' : 0 < w.1.natAbs := Int.natAbs_pos.mpr hw0
        rw [hw_parts.1] at hwa'
        exact Nat.pos_of_mul_pos_right hwa'
      have heq_abs : ((2 * (d2 : Int)) * da.toRat.1).natAbs * w.2 = w.1.natAbs * (d2 * da.toRat.2) := by
        have h := congrArg Int.natAbs hda_w
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
      have he_eq : Fl.floorLog2Rat ((2 * (d2 : Int)) * da.toRat.1).natAbs (d2 * da.toRat.2) =
          Fl.floorLog2Rat w.1.natAbs w.2 := by
        rw [← floorLog2Rat_common_factor _ _ w.2 (Int.natAbs_pos.mpr h2nz) hd2_pos hwd,
          heq_abs, Nat.mul_comm (d2 * da.toRat.2) w.2,
          floorLog2Rat_common_factor _ _ (d2 * da.toRat.2) (Int.natAbs_pos.mpr hw0) hwd hd2_pos]
      have hk_ge : -1074 ≤ k + 1 := by
        have hminT : (-1074 : Int) ≤ 1 - (T.fmt.bias : Int) - T.fmt.sb := by cases T <;> decide
        omega
      have hge := dyadic_exponent_ge m 0 (k + 1) (by simp; omega)
      rw [← hw_parts.1, ← hw_parts.2] at hge
      have hge' : k + 1 ≤ Fl.floorLog2Rat w.1.natAbs w.2 := by simpa only [Int.natCast_zero, Int.add_zero] using hge
      rw [FloatOperations.ofF64_roundRat_above_underflow _ _ _ hd2_pos h2nz
        (by change -1075 ≤ Fl.floorLog2Rat _ _; rw [he_eq]; omega)]
      exact ratios_round_equal false hd2_pos hwd hda_w
  have hm64 : m < 2 ^ 53 := by
    have hsb : T.fmt.sb + 1 ≤ 53 := by cases T <;> decide
    exact Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hsb)
  have hk64_lo : -1074 ≤ k + 1 := by
    have hminT : (-1074 : Int) ≤ 1 - (T.fmt.bias : Int) - T.fmt.sb := by cases T <;> decide
    omega
  have hk64_hi : k + 1 + 52 + 1 < 1024 := by omega
  have hex64 := round_dyadic_exact .f64 false m (k + 1) hm64 hk64_lo hk64_hi
  have hexT := round_dyadic_exact T false m (k + 1) hm (by omega) (by omega)
  let u64 : FV .f64 := Fl.roundRat w.1 w.2 false
  have hu64_nn : 0 ≤ w.1 := by
    unfold w dyadicPair signedMantissa
    split <;> simp only [Bool.false_eq_true, ite_false]
    · exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    · exact Int.natCast_nonneg _
  have hu64_sign : u64.signbit = false := by
    change (Fl.roundRat w.1 w.2 false : FV .f64).signbit = false
    rw [roundRat_sign .f64 w.1 w.2 false hwd]
    split
    · rfl
    · exact decide_eq_false (by omega)
  have hmul_eq : FP.mul (FP.ofInt T 2) a = (Fl.roundRat w.1 w.2 false : FV T) := by
    change (Fl.convert (Fl.ofF64 (Float.F64.mul (FP.toD (FP.ofInt T 2)) da)) : FV T) = _
    rw [hmul_raw, hof64]
    change (Fl.convert u64 : FV T) = _
    cases T with
    | f64 =>
      simp only [Fl.convert, show (FTy.f64.fmt == FTy.f64.fmt) = true from rfl,
        ite_true, NaNEncoding.ofBits_toBits]
      rfl
    | f32 =>
      have hfmt : FTy.f32.fmt ≠ FTy.f64.fmt := by decide
      have huf : u64.isfinite = true := hex64.1
      have hun := UnitValue.finite_not_nan u64 huf
      have hui : u64.isinf = false := by
        have he : u64.expField ≠ FTy.f64.fmt.emax := by simpa only [Fl.isfinite, bne_iff_ne] using huf
        simp [Fl.isinf, he]
      simp only [Fl.convert, beq_iff_eq, hfmt, hun, hui, Bool.false_eq_true, ite_false, hu64_sign]
      exact ratios_round_equal false (finite_denominator_positive u64 huf) hwd hex64.2
    | f16 =>
      have hfmt : FTy.f16.fmt ≠ FTy.f64.fmt := by decide
      have huf : u64.isfinite = true := hex64.1
      have hun := UnitValue.finite_not_nan u64 huf
      have hui : u64.isinf = false := by
        have he : u64.expField ≠ FTy.f64.fmt.emax := by simpa only [Fl.isfinite, bne_iff_ne] using huf
        simp [Fl.isinf, he]
      simp only [Fl.convert, beq_iff_eq, hfmt, hun, hui, Bool.false_eq_true, ite_false, hu64_sign]
      exact ratios_round_equal false (finite_denominator_positive u64 huf) hwd hex64.2
  dsimp only
  rw [hmul_eq]
  have hy_sign : (Fl.roundRat w.1 w.2 false : FV T).signbit = false := by
    rw [roundRat_sign T w.1 w.2 false hwd]
    split
    · rfl
    · exact decide_eq_false (by omega)
  refine ⟨hexT.1, hy_sign, ?_⟩
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr hwd))
  calc
    (Fl.roundRat w.1 w.2 false : FV T).toRat.1 * (a.toRat.2 : Int) * (w.2 : Int) =
        ((Fl.roundRat w.1 w.2 false : FV T).toRat.1 * (w.2 : Int)) * (a.toRat.2 : Int) := by ac_rfl
    _ = (w.1 * ((Fl.roundRat w.1 w.2 false : FV T).toRat.2 : Int)) * (a.toRat.2 : Int) := by
        rw [hexT.2]
    _ = (w.1 * (a.toRat.2 : Int)) * ((Fl.roundRat w.1 w.2 false : FV T).toRat.2 : Int) := by ac_rfl
    _ = ((2 * a.toRat.1) * (w.2 : Int)) * ((Fl.roundRat w.1 w.2 false : FV T).toRat.2 : Int) := by
        rw [← h2a_w]
    _ = 2 * a.toRat.1 * ((Fl.roundRat w.1 w.2 false : FV T).toRat.2 : Int) * (w.2 : Int) := by ac_rfl

/-- `roundI (2 * a)` for finite `0 ≤ a < maxintfloat T` is finite and equals an
exact integer within `1/2` of `2 * a`. -/
private theorem roundI_mul_two (T : FTy) (a : FV T) (hf : a.isfinite = true)
    (hs : a.signbit = false) (he : a.expField < T.fmt.bias + T.fmt.sb + 1) :
    let y := FP.mul (FP.ofInt T 2) a
    let n := FP.roundI y
    n.isfinite = true ∧
      2 * (n.toRat.1 * (a.toRat.2 : Int) - 2 * a.toRat.1 * (n.toRat.2 : Int)).natAbs ≤
        a.toRat.2 * n.toRat.2 := by
  let y := FP.mul (FP.ofInt T 2) a
  have hy := mul_two_exact T a hf hs he
  change y.isfinite = true ∧ y.signbit = false ∧
    y.toRat.1 * (a.toRat.2 : Int) = 2 * a.toRat.1 * (y.toRat.2 : Int) at hy
  let dy := FP.toD y
  have hwy := widen_exact T y hy.1
  change dy.isfinite = true ∧
    dy.toRat.1 * (y.toRat.2 : Int) = y.toRat.1 * (dy.toRat.2 : Int) ∧
    dy.signbit = y.signbit at hwy
  have hdy_s : dy.signbit = false := hwy.2.2.trans hy.2.1
  have hdy_nn : 0 ≤ dy.toRat.1 := FloatOperations.raw_nonnegative_numerator dy hwy.1 hdy_s
  have hdy_d := Binary64Zeros.finite_denominator dy hwy.1
  have hy_d := finite_denominator_positive y hy.1
  have ha_d := finite_denominator_positive a hf
  let q := Fl.roundQuotient dy.toRat.1.natAbs dy.toRat.2
  have hhalf := roundQuotient_half_error dy.toRat.1.natAbs dy.toRat.2 hdy_d
  have hdy_nat : (dy.toRat.1.natAbs : Int) = dy.toRat.1 := Int.natAbs_of_nonneg hdy_nn
  have hround : Float.F64.round dy .RoundNearest = Float.F64.roundRat (q : Int) 1 false := by
    have hnan := Binary64Zeros.finite_not_nan dy hwy.1
    have hinf := Binary64Zeros.finite_not_inf dy hwy.1
    change (if dy.isnan then _ else if dy.isinf then dy else _) = _
    simp only [hnan, hinf, Bool.false_eq_true, ite_false]
    have hq_eq : (dy.toRat.1.natAbs / dy.toRat.2 +
        if (2 * (dy.toRat.1.natAbs % dy.toRat.2) > dy.toRat.2 ||
          (2 * (dy.toRat.1.natAbs % dy.toRat.2) == dy.toRat.2 &&
            dy.toRat.1.natAbs / dy.toRat.2 % 2 == 1)) then 1 else 0) = q := by
      by_cases hh : (2 * (dy.toRat.1.natAbs % dy.toRat.2) > dy.toRat.2 ||
          (2 * (dy.toRat.1.natAbs % dy.toRat.2) == dy.toRat.2 &&
            dy.toRat.1.natAbs / dy.toRat.2 % 2 == 1)) = true <;>
        simp only [q, Fl.roundQuotient, hh, Bool.false_eq_true, ite_true, ite_false, Nat.add_zero]
    change (if (dy.toRat.1.natAbs / dy.toRat.2 +
        if (2 * (dy.toRat.1.natAbs % dy.toRat.2) > dy.toRat.2 ||
          (2 * (dy.toRat.1.natAbs % dy.toRat.2) == dy.toRat.2 &&
            dy.toRat.1.natAbs / dy.toRat.2 % 2 == 1)) then 1 else 0) == 0 then
      Float.F64.zero dy.signbit else _) = _
    rw [hq_eq, hdy_s]
    by_cases hq0 : q = 0
    · simp only [hq0, beq_self_eq_true, ite_true]; rfl
    · simp only [beq_iff_eq, hq0, ite_false, Bool.false_eq_true]
      rfl
  have hdy_eq_2a : dy.toRat.1 * (a.toRat.2 : Int) = 2 * a.toRat.1 * (dy.toRat.2 : Int) := by
    apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr hy_d))
    calc
      (dy.toRat.1 * (a.toRat.2 : Int)) * (y.toRat.2 : Int) =
          (dy.toRat.1 * (y.toRat.2 : Int)) * (a.toRat.2 : Int) := by ac_rfl
      _ = (y.toRat.1 * (dy.toRat.2 : Int)) * (a.toRat.2 : Int) := by rw [hwy.2.1]
      _ = (y.toRat.1 * (a.toRat.2 : Int)) * (dy.toRat.2 : Int) := by ac_rfl
      _ = (2 * a.toRat.1 * (y.toRat.2 : Int)) * (dy.toRat.2 : Int) := by rw [hy.2.2]
      _ = (2 * a.toRat.1 * (dy.toRat.2 : Int)) * (y.toRat.2 : Int) := by ac_rfl
  -- Two cases: `decodedScale a = 0` (so `a` is an integer `< 2^(sb+1)`, `2*a` is an exact even integer `2*m`),
  -- or `decodedScale a < 0` (so `2*a < 2^(sb+1)`, hence `q ≤ 2^(sb+1)` and `roundRat_integer` applies).
  have hof64_q : Fl.ofF64 (Float.F64.roundRat (q : Int) 1 false) = (Fl.roundRat (q : Int) 1 false : FV .f64) := by
    by_cases hq0 : q = 0
    · simp only [hq0, Int.natCast_zero, Float.F64.roundRat, Fl.roundRat,
        beq_iff_eq, show (1 : Nat) ≠ 0 by decide, ite_false, ite_true, Binary64Rounding.ofF64_zero]
      rfl
    · apply FloatOperations.ofF64_roundRat_above_underflow _ 1 false (by decide) (by omega)
      exact Int.le_trans (by decide) (floorLog2Rat_nonnegative q 1 (by omega))
  -- Prove that `(Fl.roundRat q 1 false : FV .f64)` and `(Fl.roundRat q 1 false : FV T)` both represent `q` exactly!
  have hq_exact : (Fl.roundRat (q : Int) 1 false : FV .f64).isfinite = true ∧
      (Fl.roundRat (q : Int) 1 false : FV .f64).toRat.1 = (q : Int) * ((Fl.roundRat (q : Int) 1 false : FV .f64).toRat.2 : Int) ∧
      (Fl.roundRat (q : Int) 1 false : FV T).isfinite = true ∧
      (Fl.roundRat (q : Int) 1 false : FV T).toRat.1 = (q : Int) * ((Fl.roundRat (q : Int) 1 false : FV T).toRat.2 : Int) := by
    by_cases hk0 : decodedScale a = 0
    · -- `a = m` (integer `< 2^(sb+1)`), `2 * a = 2 * m = dy`, so `q = 2 * m`!
      let m := decodedSignificand a
      have hm : m < 2 ^ (T.fmt.sb + 1) := (decodedSignificand_bounds a).1
      have ha_eq : a.toRat = ((m : Int), 1) := by
        have h := toRat_dyadic a hf
        rw [hs, hk0] at h
        simpa [dyadicPair, signedMantissa] using h
      have hdy_val : dy.toRat.1 = 2 * (m : Int) * (dy.toRat.2 : Int) := by
        rw [ha_eq] at hdy_eq_2a
        simpa only [Int.natCast_one, Int.mul_one] using hdy_eq_2a
      have hdy_nat_eq : dy.toRat.1.natAbs = (2 * m) * dy.toRat.2 := by
        apply Int.ofNat.inj
        change (dy.toRat.1.natAbs : Int) = ((2 * m * dy.toRat.2 : Nat) : Int)
        rw [hdy_nat, hdy_val, Int.natCast_mul, Int.natCast_mul]
        rfl
      have hq_eq : q = 2 * m := by
        dsimp only [q]
        rw [hdy_nat_eq, roundQuotient_exact (2 * m) dy.toRat.2 hdy_d]
      have hdyad : dyadicPair false m 1 = (((2 * m : Nat) : Int), 1) := by
        simp [dyadicPair, signedMantissa, Int.natCast_mul, Int.mul_comm]
      have hm64 : m < 2 ^ 53 := by
        have hsb : T.fmt.sb + 1 ≤ 53 := by cases T <;> decide
        exact Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hsb)
      have h64 := round_dyadic_exact .f64 false m 1 hm64 (by decide) (by decide)
      have hT := round_dyadic_exact T false m 1 hm (by cases T <;> decide) (by cases T <;> decide)
      rw [hdyad] at h64 hT
      rw [hq_eq]
      simpa only [Int.natCast_one, Int.mul_one] using And.intro h64.1 (And.intro h64.2 (And.intro hT.1 hT.2))
    · -- `decodedScale a ≤ -1`, so `2 * a < 2^(sb+1)`, hence `q ≤ 2^(sb+1)`!
      have hk_le : decodedScale a ≤ -1 := by
        unfold decodedScale at hk0 ⊢
        by_cases h0 : a.expField = 0
        · have hb : (15 : Int) ≤ T.fmt.bias := by cases T <;> decide
          simp [h0]; omega
        · simp only [h0, ite_false] at hk0 ⊢; omega
      have h2a_lt : 2 * a.toRat.1.natAbs ≤ 2 ^ (T.fmt.sb + 1) * a.toRat.2 := by
        have ha_d' := toRat_dyadic a hf
        have hparts := dyadicPair_parts a.signbit (decodedSignificand a) (decodedScale a)
        rw [← ha_d'] at hparts
        have hk_0 : (decodedScale a).toNat = 0 := by omega
        have hk_pos : 1 ≤ (-decodedScale a).toNat := by omega
        rw [hparts.1, hparts.2, hk_0, Nat.pow_zero, Nat.mul_one]
        have hm := Nat.le_of_lt (decodedSignificand_bounds a).1
        have hp : 2 ≤ 2 ^ (-decodedScale a).toNat := by
          simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk_pos
        calc
          2 * decodedSignificand a ≤ 2 * 2 ^ (T.fmt.sb + 1) := Nat.mul_le_mul_left 2 hm
          _ = 2 ^ (T.fmt.sb + 1) * 2 := Nat.mul_comm _ _
          _ ≤ 2 ^ (T.fmt.sb + 1) * 2 ^ (-decodedScale a).toNat := Nat.mul_le_mul_left _ hp
      have hdy_le : dy.toRat.1.natAbs ≤ dy.toRat.2 * 2 ^ (T.fmt.sb + 1) := by
        have hprod := congrArg Int.natAbs hdy_eq_2a
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at hprod
        have h2 : (2 : Int).natAbs = 2 := rfl
        rw [h2] at hprod
        apply Nat.le_of_mul_le_mul_right _ ha_d
        rw [hprod]
        have hmul := Nat.mul_le_mul_right dy.toRat.2 h2a_lt
        simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hmul
      have hq_le : q ≤ 2 ^ (T.fmt.sb + 1) := roundQuotient_le_of_le _ _ _ hdy_d hdy_le
      have hq64 : q ≤ 2 ^ (FTy.f64.fmt.sb + 1) :=
        Nat.le_trans hq_le (Nat.pow_le_pow_right (by decide) (by cases T <;> decide))
      have h64 := IntegerRounding.roundRat_integer .f64 (q : Int) false (by simpa only [Int.natAbs_natCast] using hq64)
      have hT := IntegerRounding.roundRat_integer T (q : Int) false (by simpa only [Int.natAbs_natCast] using hq_le)
      exact ⟨h64.1, h64.2, hT.1, hT.2⟩
  let v64 : FV .f64 := Fl.roundRat (q : Int) 1 false
  have hv64_s : v64.signbit = false := by
    change (Fl.roundRat (q : Int) 1 false : FV .f64).signbit = false
    rw [roundRat_sign .f64 (q : Int) 1 false (by decide)]
    split
    · rfl
    · exact decide_eq_false (by omega)
  have hn_eq : FP.roundI y = (Fl.roundRat (q : Int) 1 false : FV T) := by
    change (Fl.convert (Fl.ofF64 (Float.F64.round dy .RoundNearest)) : FV T) = _
    rw [hround, hof64_q]
    change (Fl.convert v64 : FV T) = _
    cases T with
    | f64 =>
      simp only [Fl.convert, show (FTy.f64.fmt == FTy.f64.fmt) = true from rfl,
        ite_true, NaNEncoding.ofBits_toBits]
      rfl
    | f32 =>
      have hfmt : FTy.f32.fmt ≠ FTy.f64.fmt := by decide
      have hvn := UnitValue.finite_not_nan v64 hq_exact.1
      have hvi : v64.isinf = false := by
        have he : v64.expField ≠ FTy.f64.fmt.emax := by simpa only [Fl.isfinite, bne_iff_ne] using hq_exact.1
        simp [Fl.isinf, he]
      simp only [Fl.convert, beq_iff_eq, hfmt, hvn, hvi, Bool.false_eq_true, ite_false, hv64_s]
      exact ratios_round_equal false (finite_denominator_positive v64 hq_exact.1) (by decide)
        (by simpa only [Int.natCast_one, Int.mul_one] using hq_exact.2.1)
    | f16 =>
      have hfmt : FTy.f16.fmt ≠ FTy.f64.fmt := by decide
      have hvn := UnitValue.finite_not_nan v64 hq_exact.1
      have hvi : v64.isinf = false := by
        have he : v64.expField ≠ FTy.f64.fmt.emax := by simpa only [Fl.isfinite, bne_iff_ne] using hq_exact.1
        simp [Fl.isinf, he]
      simp only [Fl.convert, beq_iff_eq, hfmt, hvn, hvi, Bool.false_eq_true, ite_false, hv64_s]
      exact ratios_round_equal false (finite_denominator_positive v64 hq_exact.1) (by decide)
        (by simpa only [Int.natCast_one, Int.mul_one] using hq_exact.2.1)
  dsimp only
  rw [hn_eq]
  refine ⟨hq_exact.2.2.1, ?_⟩
  let rT : FV T := Fl.roundRat (q : Int) 1 false
  have hrT_val : rT.toRat.1 = (q : Int) * (rT.toRat.2 : Int) := hq_exact.2.2.2
  have herr_dy : 2 * ((q : Int) * (dy.toRat.2 : Int) - dy.toRat.1).natAbs ≤ dy.toRat.2 := by
    have h1 : ((2 * dy.toRat.1.natAbs : Nat) : Int) ≤ (((2 * q + 1) * dy.toRat.2 : Nat) : Int) :=
      Int.ofNat_le.mpr hhalf.1
    have h2 : (((2 * q) * dy.toRat.2 : Nat) : Int) ≤ ((2 * dy.toRat.1.natAbs + dy.toRat.2 : Nat) : Int) :=
      Int.ofNat_le.mpr hhalf.2
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, hdy_nat] at h1 h2
    have h1' : 2 * dy.toRat.1 ≤ 2 * ((q : Int) * (dy.toRat.2 : Int)) + (dy.toRat.2 : Int) := by grind
    have h2' : 2 * ((q : Int) * (dy.toRat.2 : Int)) ≤ 2 * dy.toRat.1 + (dy.toRat.2 : Int) := by grind
    omega
  have hmul := Nat.mul_le_mul_right (a.toRat.2 * rT.toRat.2) herr_dy
  have hEq : (rT.toRat.1 * (a.toRat.2 : Int) - 2 * a.toRat.1 * (rT.toRat.2 : Int)) * (dy.toRat.2 : Int) =
      ((q : Int) * (dy.toRat.2 : Int) - dy.toRat.1) * ((a.toRat.2 * rT.toRat.2 : Nat) : Int) := by
    rw [hrT_val, Int.sub_mul, Int.sub_mul, Int.natCast_mul]
    have hL : 2 * a.toRat.1 * (rT.toRat.2 : Int) * (dy.toRat.2 : Int) =
        (2 * a.toRat.1 * (dy.toRat.2 : Int)) * (rT.toRat.2 : Int) := by ac_rfl
    rw [hL, ← hdy_eq_2a]
    congr 1 <;> ac_rfl
  have hAbs := congrArg Int.natAbs hEq
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hAbs
  apply Nat.le_of_mul_le_mul_right _ hdy_d
  calc
    2 * (rT.toRat.1 * (a.toRat.2 : Int) - 2 * a.toRat.1 * (rT.toRat.2 : Int)).natAbs * dy.toRat.2 =
        2 * ((rT.toRat.1 * (a.toRat.2 : Int) - 2 * a.toRat.1 * (rT.toRat.2 : Int)).natAbs * dy.toRat.2) := by ac_rfl
    _ = 2 * (((q : Int) * (dy.toRat.2 : Int) - dy.toRat.1).natAbs * (a.toRat.2 * rT.toRat.2)) := by rw [hAbs]
    _ = 2 * ((q : Int) * (dy.toRat.2 : Int) - dy.toRat.1).natAbs * (a.toRat.2 * rT.toRat.2) := by ac_rfl
    _ ≤ dy.toRat.2 * (a.toRat.2 * rT.toRat.2) := hmul
    _ = a.toRat.2 * rT.toRat.2 * dy.toRat.2 := by ac_rfl

/-- Main argument-reduction theorem for `piReduce`: for every finite `x` with
`abs x < maxintfloat T`, the reduced argument `rx` is finite and `|rx| ≤ 1/4`. -/
theorem piReduce_bound (T : FTy) (x : FV T) (hf : x.isfinite = true)
    (hl : FP.le (Bits.maxintfloat T) (FP.abs x) = false) :
    let rx := (JuliaLean.base.special.trig.piReduce (FP.abs x)).1
    rx.isfinite = true ∧ 4 * rx.toRat.1.natAbs ≤ rx.toRat.2 := by
  let a := FP.abs x
  obtain ⟨haf, has⟩ := abs_nonneg_finite T x hf
  have he := expField_lt_of_maxintfloat_false T a haf has hl
  let n := FP.roundI (FP.mul (FP.ofInt T 2) a)
  obtain ⟨hnf, herr⟩ := roundI_mul_two T a haf has he
  let mh : FV T := FP.neg (FP.div (Promotion.one T) (FP.ofInt T 2))
  have hmh : mh.isfinite = true ∧ 2 * mh.toRat.1 = -(mh.toRat.2 : Int) ∧ 0 < mh.toRat.2 := by
    cases T <;> decide
  have ha_d := finite_denominator_positive a haf
  have hn_d := finite_denominator_positive n hnf
  have hden : 0 < mh.toRat.2 * n.toRat.2 * a.toRat.2 :=
    Nat.mul_pos (Nat.mul_pos hmh.2.2 hn_d) ha_d
  have hnum_eq : 2 * (mh.toRat.1 * n.toRat.1 * (a.toRat.2 : Int) +
      a.toRat.1 * ((mh.toRat.2 * n.toRat.2 : Nat) : Int)) =
      -(mh.toRat.2 : Int) * (n.toRat.1 * (a.toRat.2 : Int) - 2 * a.toRat.1 * (n.toRat.2 : Int)) := by
    simp only [Int.natCast_mul]
    have hmh1 := hmh.2.1
    grind
  have hbound : 4 * (mh.toRat.1 * n.toRat.1 * (a.toRat.2 : Int) +
      a.toRat.1 * ((mh.toRat.2 * n.toRat.2 : Nat) : Int)).natAbs ≤
      mh.toRat.2 * n.toRat.2 * a.toRat.2 := by
    have hAbs := congrArg Int.natAbs hnum_eq
    simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] at hAbs
    have h2abs : (2 : Int).natAbs = 2 := rfl
    rw [h2abs] at hAbs
    have hmul := Nat.mul_le_mul_left mh.toRat.2 herr
    calc
      4 * (mh.toRat.1 * n.toRat.1 * (a.toRat.2 : Int) +
            a.toRat.1 * ((mh.toRat.2 * n.toRat.2 : Nat) : Int)).natAbs =
          2 * (2 * (mh.toRat.1 * n.toRat.1 * (a.toRat.2 : Int) +
            a.toRat.1 * ((mh.toRat.2 * n.toRat.2 : Nat) : Int)).natAbs) := by ac_rfl
      _ = 2 * (mh.toRat.2 * (n.toRat.1 * (a.toRat.2 : Int) - 2 * a.toRat.1 * (n.toRat.2 : Int)).natAbs) := by rw [hAbs]
      _ = mh.toRat.2 * (2 * (n.toRat.1 * (a.toRat.2 : Int) - 2 * a.toRat.1 * (n.toRat.2 : Int)).natAbs) := by ac_rfl
      _ ≤ mh.toRat.2 * (a.toRat.2 * n.toRat.2) := hmul
      _ = mh.toRat.2 * n.toRat.2 * a.toRat.2 := by ac_rfl
  dsimp only
  unfold JuliaLean.base.special.trig.piReduce
  change (FP.muladd mh n a).isfinite = true ∧ 4 * (FP.muladd mh n a).toRat.1.natAbs ≤ (FP.muladd mh n a).toRat.2
  cases T with
  | f64 =>
    rw [f64_fma_raw mh n a hmh.1 hnf haf]
    exact raw64_roundRat_abs_le_pow_neg _ _ _ 2 hden (by decide) hbound
  | f32 =>
    obtain ⟨s, hs⟩ := fma_eq_roundRat_narrow .f32 (by decide) mh n a hmh.1 hnf haf
    rw [hs]
    exact roundRat_abs_le_pow_neg .f32 _ _ s 2 hden (by decide) hbound
  | f16 =>
    obtain ⟨s, hs⟩ := fma_eq_roundRat_narrow .f16 (by decide) mh n a hmh.1 hnf haf
    rw [hs]
    exact roundRat_abs_le_pow_neg .f16 _ _ s 2 hden (by decide) hbound

/-! ## Scale-`2^(sb-1)` signed Horner boxes (range `[-8, 8]`, `e = 3`) -/

/-- A finite binary32 value in `[lo / 2^22, hi / 2^22]`. -/
def Box32_3 (lo hi : Int) (x : FV .f32) : Prop :=
  x.isfinite = true ∧ lo * (x.toRat.2 : Int) ≤ 4194304 * x.toRat.1 ∧
    4194304 * x.toRat.1 ≤ hi * (x.toRat.2 : Int)

instance (lo hi : Int) (x : FV .f32) : Decidable (Box32_3 lo hi x) := by
  unfold Box32_3; infer_instance

/-- A finite binary64 value in `[lo / 2^51, hi / 2^51]`. -/
def Box64_3 (lo hi : Int) (x : FV .f64) : Prop :=
  x.isfinite = true ∧ lo * (x.toRat.2 : Int) ≤ 2251799813685248 * x.toRat.1 ∧
    2251799813685248 * x.toRat.1 ≤ hi * (x.toRat.2 : Int)

instance (lo hi : Int) (x : FV .f64) : Decidable (Box64_3 lo hi x) := by
  unfold Box64_3; infer_instance

private theorem prod_nonneg_signed (S a b dx dy X A B pLo pHi : Int)
    (hS : 0 < S) (hdx : 0 ≤ dx) (hdy : 0 ≤ dy)
    (ha0 : 0 ≤ S * a) (haU : S * a ≤ X * dx)
    (hbL : A * dy ≤ S * b) (hbU : S * b ≤ B * dy)
    (hpL : pLo ≤ 0) (hpLA : pLo ≤ X * A)
    (hpH : 0 ≤ pHi) (hpHB : X * B ≤ pHi) :
    pLo * (dx * dy) ≤ (S * S) * (a * b) ∧ (S * S) * (a * b) ≤ pHi * (dx * dy) := by
  have h1 := Int.mul_le_mul_of_nonneg_left hbL ha0
  have h2 := Int.mul_le_mul_of_nonneg_left hbU ha0
  have hS_prod : (S * a) * (S * b) = (S * S) * (a * b) := by ac_rfl
  rw [hS_prod] at h1 h2
  have hlo : pLo * (dx * dy) ≤ (S * a) * (A * dy) := by
    by_cases hA : 0 ≤ A
    · have hnn : 0 ≤ (S * a) * (A * dy) := Int.mul_nonneg ha0 (Int.mul_nonneg hA hdy)
      have hnp : pLo * (dx * dy) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hpL (Int.mul_nonneg hdx hdy)
      omega
    · have hAneg : 0 ≤ -A := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right haU (Int.mul_nonneg hAneg hdy)
      have hneg := Int.neg_le_neg hmul
      simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg] at hneg
      have h3 := Int.mul_le_mul_of_nonneg_right hpLA (Int.mul_nonneg hdx hdy)
      have hr : (X * A) * (dx * dy) = X * dx * (A * dy) := by ac_rfl
      rw [hr] at h3
      exact Int.le_trans h3 hneg
  have hhi : (S * a) * (B * dy) ≤ pHi * (dx * dy) := by
    by_cases hB : 0 ≤ B
    · have hmul := Int.mul_le_mul_of_nonneg_right haU (Int.mul_nonneg hB hdy)
      have h3 := Int.mul_le_mul_of_nonneg_right hpHB (Int.mul_nonneg hdx hdy)
      have hr : (X * dx) * (B * dy) = (X * B) * (dx * dy) := by ac_rfl
      rw [hr] at hmul
      exact Int.le_trans hmul h3
    · have hnp : (S * a) * (B * dy) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos ha0 (Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hdy)
      have hnn : 0 ≤ pHi * (dx * dy) := Int.mul_nonneg hpH (Int.mul_nonneg hdx hdy)
      omega
  exact ⟨Int.le_trans hlo h1, Int.le_trans h2 hhi⟩

theorem box32_3_fma (X A B L U pLo pHi lo hi : Int) (x y z : FV .f32)
    (hx : Box32_3 0 X x) (hy : Box32_3 A B y) (hz : Box32_3 L U z)
    (hpL : pLo ≤ 0) (hpLA : pLo ≤ X * A)
    (hpH : 0 ≤ pHi) (hpHB : X * B ≤ pHi)
    (hL : (lo + 1) * 4194304 ≤ L * 4194304 + pLo)
    (hU : U * 4194304 + pHi ≤ (hi - 1) * 4194304)
    (hlo : -33554432 ≤ lo) (hhi : hi ≤ 33554432) :
    Box32_3 lo hi (FP.muladd x y z) := by
  let S : Int := 4194304
  let dx : Int := x.toRat.2
  let dy : Int := y.toRat.2
  let dz : Int := z.toRat.2
  let d := x.toRat.2 * y.toRat.2 * z.toRat.2
  let n := x.toRat.1 * y.toRat.1 * dz + z.toRat.1 * (dx * dy)
  have hd : 0 < d := Nat.mul_pos (Nat.mul_pos (finite_denominator_positive x hx.1)
    (finite_denominator_positive y hy.1)) (finite_denominator_positive z hz.1)
  have hdI : (d : Int) = dx * dy * dz := by simp only [d, dx, dy, dz, Int.natCast_mul]
  have hD : (0 : Int) < d := Int.natCast_pos.mpr hd
  have hprod := prod_nonneg_signed S x.toRat.1 y.toRat.1 dx dy X A B pLo pHi
    (by decide) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by simpa only [Int.zero_mul] using hx.2.1) hx.2.2 hy.2.1 hy.2.2 hpL hpLA hpH hpHB
  have hpl := Int.mul_le_mul_of_nonneg_right hprod.1 (Int.natCast_nonneg z.toRat.2)
  have hpu := Int.mul_le_mul_of_nonneg_right hprod.2 (Int.natCast_nonneg z.toRat.2)
  rw [Int.mul_assoc pLo, Int.mul_assoc (S * S), ← hdI] at hpl
  rw [Int.mul_assoc pHi, Int.mul_assoc (S * S), ← hdI] at hpu
  have hzt_pos : 0 ≤ S * (dx * dy) := Int.mul_nonneg (by decide)
    (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  have hzl : (L * S) * (d : Int) ≤ (S * S) * (z.toRat.1 * (dx * dy)) := by
    have h := Int.mul_le_mul_of_nonneg_right hz.2.1 hzt_pos
    change (L * dz) * (S * (dx * dy)) ≤ (S * z.toRat.1) * (S * (dx * dy)) at h
    rw [hdI]; simpa only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using h
  have hzu : (S * S) * (z.toRat.1 * (dx * dy)) ≤ (U * S) * (d : Int) := by
    have h := Int.mul_le_mul_of_nonneg_right hz.2.2 hzt_pos
    change (S * z.toRat.1) * (S * (dx * dy)) ≤ (U * dz) * (S * (dx * dy)) at h
    rw [hdI]; simpa only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using h
  have hll := Int.mul_le_mul_of_nonneg_right hL (Int.le_of_lt hD)
  have huu := Int.mul_le_mul_of_nonneg_right hU (Int.le_of_lt hD)
  change ((lo + 1) * S) * (d : Int) ≤ (L * S + pLo) * (d : Int) at hll
  change (U * S + pHi) * (d : Int) ≤ ((hi - 1) * S) * (d : Int) at huu
  rw [Int.add_mul (L * S) pLo] at hll
  rw [Int.add_mul (U * S) pHi] at huu
  have hlow : (lo + 1) * (d : Int) ≤ S * n := by
    have h : ((lo + 1) * (d : Int)) * S ≤ (S * n) * S := by
      rw [Int.mul_right_comm (lo + 1), Int.mul_right_comm S n S]
      change ((lo + 1) * S) * (d : Int) ≤ (S * S) * (x.toRat.1 * y.toRat.1 * dz + z.toRat.1 * (dx * dy))
      rw [Int.mul_add]
      dsimp only [dz] at *
      omega
    exact Int.le_of_mul_le_mul_right h (by decide : 0 < S)
  have hhigh : S * n ≤ (hi - 1) * (d : Int) := by
    have h : (S * n) * S ≤ ((hi - 1) * (d : Int)) * S := by
      rw [Int.mul_right_comm (hi - 1), Int.mul_right_comm S n S]
      change (S * S) * (x.toRat.1 * y.toRat.1 * dz + z.toRat.1 * (dx * dy)) ≤ ((hi - 1) * S) * (d : Int)
      rw [Int.mul_add]
      dsimp only [dz] at *
      omega
    exact Int.le_of_mul_le_mul_right h (by decide : 0 < S)
  have hcap : n.natAbs < d * 2 ^ 3 := by
    have h1 := Int.mul_le_mul_of_nonneg_right (show -33554431 ≤ lo + 1 by omega) (Int.le_of_lt hD)
    have h2 := Int.mul_le_mul_of_nonneg_right (show hi - 1 ≤ 33554431 by omega) (Int.le_of_lt hD)
    change (lo + 1) * (d : Int) ≤ 4194304 * n at hlow
    change 4194304 * n ≤ (hi - 1) * (d : Int) at hhigh
    omega
  obtain ⟨s, hs⟩ := fma_eq_roundRat_narrow .f32 (by decide) x y z hx.1 hy.1 hz.1
  rw [hs]
  have hn_eq : x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int) +
      z.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int) = n := by
    simp only [n, dx, dy, dz, Int.natCast_mul]
  rw [hn_eq]
  exact round_between .f32 n d s 3 lo hi hd (by decide) hcap hlow hhigh

private theorem raw64_box3_between (n : Int) (d : Nat) (s : Bool) (lo hi : Int)
    (hd : 0 < d) (hlo : -18014398509481984 ≤ lo) (hhi : hi ≤ 18014398509481984)
    (hL : (lo + 1) * (d : Int) ≤ 2251799813685248 * n)
    (hU : 2251799813685248 * n ≤ (hi - 1) * (d : Int)) :
    Box64_3 lo hi (Fl.ofF64 (Float.F64.roundRat n d s)) := by
  have hD : (0 : Int) < d := Int.natCast_pos.mpr hd
  have hcap : n.natAbs < d * 2 ^ 3 := by
    have h1 := Int.mul_le_mul_of_nonneg_right (show -18014398509481983 ≤ lo + 1 by omega) (Int.le_of_lt hD)
    have h2 := Int.mul_le_mul_of_nonneg_right (show hi - 1 ≤ 18014398509481983 by omega) (Int.le_of_lt hD)
    omega
  let r : FV .f64 := Fl.ofF64 (Float.F64.roundRat n d s)
  change Box64_3 lo hi r
  by_cases hn : n = 0
  · have hd0 : d ≠ 0 := Nat.ne_of_gt hd
    have hr : r = Fl.zero s := by
      simp only [r, Float.F64.roundRat, beq_iff_eq, hd0, hn, ite_false, ite_true,
        Binary64Rounding.ofF64_zero]
    have h1 : lo ≤ 0 := by
      by_cases h : lo ≤ 0
      · exact h
      · have := Int.mul_pos (show 0 < lo + 1 by omega) hD; omega
    have h2 : 0 ≤ hi := by
      by_cases h : 0 ≤ hi
      · exact h
      · have := Int.mul_neg_of_neg_of_pos (show hi - 1 < 0 by omega) hD; omega
    rw [hr]
    refine ⟨zero_finite .f64 s, ?_, ?_⟩
    · rw [zero_numerator, Int.mul_zero]
      exact Int.mul_nonpos_of_nonpos_of_nonneg h1 (Int.natCast_nonneg _)
    · rw [zero_numerator, Int.mul_zero]
      exact Int.mul_nonneg h2 (Int.natCast_nonneg _)
  by_cases he : -1075 ≤ Float.F64.floorLog2Rat n.natAbs d
  · have hr : r = Fl.roundRat n d s := FloatOperations.ofF64_roundRat_above_underflow n d s hd hn he
    rw [hr]
    exact round_between .f64 n d s 3 lo hi hd (by decide) hcap hL hU
  · have hd0 : d ≠ 0 := Nat.ne_of_gt hd
    have hlt : Float.F64.floorLog2Rat n.natAbs d < -1075 := by omega
    have hover : ¬ Float.F64.floorLog2Rat n.natAbs d ≥ 1024 := by omega
    have hr : r = Fl.zero (decide (n < 0)) := by
      simp only [r, Float.F64.roundRat, beq_iff_eq, hd0, hn, ite_false, hover, hlt, ite_true,
        Binary64Rounding.ofF64_zero]
    have hs := scaled_numerator_lt n.natAbs d 0 (-52) hd (by
      change Fl.floorLog2Rat n.natAbs d < -1075 at hlt; omega)
    change n.natAbs * 4503599627370496 < d * 1 * 2 at hs
    have ha : ((n.natAbs : Nat) : Int) * 4503599627370496 < (d : Int) * 2 := by
      have h := Int.ofNat_lt.mpr hs
      simp only [Nat.mul_one, Int.natCast_mul] at h
      exact h
    have h1 : lo ≤ 0 := by
      by_cases h : lo ≤ 0
      · exact h
      · have hp := Int.mul_le_mul_of_nonneg_right (show 1 ≤ lo + 1 by omega) (Int.le_of_lt hD)
        rw [Int.one_mul] at hp; omega
    have h2 : 0 ≤ hi := by
      by_cases h : 0 ≤ hi
      · exact h
      · have hp := Int.mul_le_mul_of_nonneg_right (show hi - 1 ≤ -1 by omega) (Int.le_of_lt hD)
        rw [Int.neg_mul, Int.one_mul] at hp; omega
    rw [hr]
    refine ⟨zero_finite .f64 _, ?_, ?_⟩
    · rw [zero_numerator, Int.mul_zero]
      exact Int.mul_nonpos_of_nonpos_of_nonneg h1 (Int.natCast_nonneg _)
    · rw [zero_numerator, Int.mul_zero]
      exact Int.mul_nonneg h2 (Int.natCast_nonneg _)

theorem box64_3_fma (X A B L U pLo pHi lo hi : Int) (x y z : FV .f64)
    (hx : Box64_3 0 X x) (hy : Box64_3 A B y) (hz : Box64_3 L U z)
    (hpL : pLo ≤ 0) (hpLA : pLo ≤ X * A)
    (hpH : 0 ≤ pHi) (hpHB : X * B ≤ pHi)
    (hL : (lo + 1) * 2251799813685248 ≤ L * 2251799813685248 + pLo)
    (hU : U * 2251799813685248 + pHi ≤ (hi - 1) * 2251799813685248)
    (hlo : -18014398509481984 ≤ lo) (hhi : hi ≤ 18014398509481984) :
    Box64_3 lo hi (FP.muladd x y z) := by
  let S : Int := 2251799813685248
  let dx : Int := x.toRat.2
  let dy : Int := y.toRat.2
  let dz : Int := z.toRat.2
  let d := x.toRat.2 * y.toRat.2 * z.toRat.2
  let n := x.toRat.1 * y.toRat.1 * dz + z.toRat.1 * (dx * dy)
  have hd : 0 < d := Nat.mul_pos (Nat.mul_pos (finite_denominator_positive x hx.1)
    (finite_denominator_positive y hy.1)) (finite_denominator_positive z hz.1)
  have hdI : (d : Int) = dx * dy * dz := by simp only [d, dx, dy, dz, Int.natCast_mul]
  have hD : (0 : Int) < d := Int.natCast_pos.mpr hd
  have hprod := prod_nonneg_signed S x.toRat.1 y.toRat.1 dx dy X A B pLo pHi
    (by decide) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by simpa only [Int.zero_mul] using hx.2.1) hx.2.2 hy.2.1 hy.2.2 hpL hpLA hpH hpHB
  have hpl := Int.mul_le_mul_of_nonneg_right hprod.1 (Int.natCast_nonneg z.toRat.2)
  have hpu := Int.mul_le_mul_of_nonneg_right hprod.2 (Int.natCast_nonneg z.toRat.2)
  rw [Int.mul_assoc pLo, Int.mul_assoc (S * S), ← hdI] at hpl
  rw [Int.mul_assoc pHi, Int.mul_assoc (S * S), ← hdI] at hpu
  have hzt_pos : 0 ≤ S * (dx * dy) := Int.mul_nonneg (by decide)
    (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  have hzl : (L * S) * (d : Int) ≤ (S * S) * (z.toRat.1 * (dx * dy)) := by
    have h := Int.mul_le_mul_of_nonneg_right hz.2.1 hzt_pos
    change (L * dz) * (S * (dx * dy)) ≤ (S * z.toRat.1) * (S * (dx * dy)) at h
    rw [hdI]; simpa only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using h
  have hzu : (S * S) * (z.toRat.1 * (dx * dy)) ≤ (U * S) * (d : Int) := by
    have h := Int.mul_le_mul_of_nonneg_right hz.2.2 hzt_pos
    change (S * z.toRat.1) * (S * (dx * dy)) ≤ (U * dz) * (S * (dx * dy)) at h
    rw [hdI]; simpa only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using h
  have hll := Int.mul_le_mul_of_nonneg_right hL (Int.le_of_lt hD)
  have huu := Int.mul_le_mul_of_nonneg_right hU (Int.le_of_lt hD)
  change ((lo + 1) * S) * (d : Int) ≤ (L * S + pLo) * (d : Int) at hll
  change (U * S + pHi) * (d : Int) ≤ ((hi - 1) * S) * (d : Int) at huu
  rw [Int.add_mul (L * S) pLo] at hll
  rw [Int.add_mul (U * S) pHi] at huu
  have hlow : (lo + 1) * (d : Int) ≤ S * n := by
    have h : ((lo + 1) * (d : Int)) * S ≤ (S * n) * S := by
      rw [Int.mul_right_comm (lo + 1), Int.mul_right_comm S n S]
      change ((lo + 1) * S) * (d : Int) ≤ (S * S) * (x.toRat.1 * y.toRat.1 * dz + z.toRat.1 * (dx * dy))
      rw [Int.mul_add]
      dsimp only [dz] at *
      omega
    exact Int.le_of_mul_le_mul_right h (by decide : 0 < S)
  have hhigh : S * n ≤ (hi - 1) * (d : Int) := by
    have h : (S * n) * S ≤ ((hi - 1) * (d : Int)) * S := by
      rw [Int.mul_right_comm (hi - 1), Int.mul_right_comm S n S]
      change (S * S) * (x.toRat.1 * y.toRat.1 * dz + z.toRat.1 * (dx * dy)) ≤ ((hi - 1) * S) * (d : Int)
      rw [Int.mul_add]
      dsimp only [dz] at *
      omega
    exact Int.le_of_mul_le_mul_right h (by decide : 0 < S)
  rw [f64_fma_raw x y z hx.1 hy.1 hz.1]
  have hn_eq : x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int) +
      z.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int) = n := by
    simp only [n, dx, dy, dz, Int.natCast_mul]
  rw [hn_eq]
  exact raw64_box3_between n d _ lo hi hd hlo hhi hlow hhigh

end JuliaLean.Proofs.base.special.trig.PiReduce
