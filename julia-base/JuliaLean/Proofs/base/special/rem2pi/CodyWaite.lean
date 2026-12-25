import JuliaLean.base.special.rem_pio2
import JuliaLean.Proofs.RemainingGaps.Arithmetic.Nearest
import JuliaLean.Proofs.base.special.exp.RoundBound
import JuliaLean.Proofs.base.special.rem2pi.FloatArith

/-!
# Cody-Waite `rem_pio2` specification (`codyWaite2cPio2` and `codyWaiteExtPio2`)

Proves the range and rational approximation invariants for the two Cody-Waite
branches of `JuliaLean.base.special.rem_pio2.remPio2Kernel` when `|x| ≥ pi4o2_h`:
- `codyWaite2cPio2_spec` for `0x401921fc ≤ poshighword64 x ≤ 0x401c463b` (`|n| = 4`),
- `codyWaiteExtPio2_spec` for `poshighword64 x = 0x401921fb ∧ |x| ≥ pi4o2_h` or
  `0x401c463c ≤ poshighword64 x < 0x413921fb` (`4 ≤ |n| ≤ 2^20`).
-/

namespace JuliaLean.Proofs.base.special.rem2pi.CodyWaite

open JuliaLean JuliaLean.C JuliaLean.Promotion
open JuliaLean.base.float JuliaLean.base.int JuliaLean.base.math JuliaLean.base.special.rem_pio2
open JuliaLean.Proofs.RemainingGaps
open JuliaLean.Proofs.RemainingGaps.DecodedPacking
open JuliaLean.Proofs.RemainingGaps.RoundTrip
open JuliaLean.Proofs.base.special.rem2pi.FloatArith

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 2048

/-- Numerator of the exact 156-bit Cody-Waite π/2 sum:
`Pio2CW_num / 2^156 = pio2_1 + pio2_2 + pio2_3 + pio2_3t`. -/
def Pio2CW_num : Nat := 143482587720256841293275162491978472764192344513

/-! ## Concrete `F64` Cody-Waite constants -/

private def pio2_1_c : F64 := Fl.ofBits 0x3ff921fb54400000
private def pio2_1t_c : F64 := Fl.ofBits 0x3dd0b4611a626331
private def pio2_2_c : F64 := Fl.ofBits 0x3dd0b4611a600000
private def pio2_2t_c : F64 := Fl.ofBits 0x3ba3198a2e037073
private def pio2_3_c : F64 := Fl.ofBits 0x3ba3198a2e000000
private def pio2_3t_c : F64 := Fl.ofBits 0x397b839a252049c1
private def twoOverPi_c : F64 := Fl.ofBits 0x3fe45f306dc9c883

private theorem pio2_1_props :
    pio2_1_c.isfinite = true ∧ pio2_1_c.toRat = (7074237751754752, 2 ^ 52) ∧
    pio2_1_c.toRat.1 * (2 ^ 30 : Nat) = (1686629713 : Int) * (pio2_1_c.toRat.2 : Int) := by
  decide +kernel

private theorem pio2_1t_props :
    pio2_1t_c.isfinite = true ∧ pio2_1t_c.toRat = (4701928774853425, 2 ^ 86) := by
  decide +kernel

private theorem pio2_2_props :
    pio2_2_c.isfinite = true ∧ pio2_2_c.toRat = (4701928774696960, 2 ^ 86) ∧
    pio2_2_c.toRat.1 * (2 ^ 65 : Nat) = (2242054355 : Int) * (pio2_2_c.toRat.2 : Int) := by
  decide +kernel

private theorem pio2_2t_props :
    pio2_2t_c.isfinite = true ∧ pio2_2t_c.toRat = (5376105825661043, 2 ^ 121) := by
  decide +kernel

private theorem pio2_3_props :
    pio2_3_c.isfinite = true ∧ pio2_3_c.toRat = (5376105825435648, 2 ^ 121) ∧
    pio2_3_c.toRat.1 * (2 ^ 96 : Nat) = (160220439 : Int) * (pio2_3_c.toRat.2 : Int) := by
  decide +kernel

private theorem pio2_3t_props :
    pio2_3t_c.isfinite = true ∧ pio2_3t_c.toRat = (7744522442262977, 2 ^ 156) := by
  decide +kernel

private theorem twoOverPi_props :
    twoOverPi_c.isfinite = true ∧ twoOverPi_c.toRat = (5734161139222659, 2 ^ 53) := by
  decide +kernel

/-! ## `JInt` / bit-word / truncation / nearest-rounding helpers -/

private theorem natAbs_ofLit (n : Nat) : (OfNat.ofNat n : Int).natAbs = n := rfl

private theorem int_add_sub_cancel_left (a b : Int) : a + (b - a) = b := by
  rw [Int.add_comm, Int.sub_add_cancel]

private theorem int_eq_sub_of_add_eq {a b c : Int} (h : a + b = c) : a = c - b := by omega

private theorem ofBits_toBits_mod (n : Nat) :
    (Fl.ofBits n : F64).toBits = n % 2 ^ base.float.FTy.f64.fmt.width := rfl

private theorem fromJInt_u_toNat {t : IntTy} (ht : t.signed = false) (x : JInt t) :
    (fromJInt x).toNat = x.val.toNat := by
  have hr := x.property
  simp only [IntTy.min, IntTy.max, ht, Bool.false_eq_true, ite_false] at hr
  have hpow : (2 : Int) ^ t.bits = ((2 ^ t.bits : Nat) : Int) := by cases t <;> decide
  unfold fromJInt
  rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt hr.1 (by omega)]

private theorem fromJInt_nonneg_toNat {t : IntTy} (x : JInt t) (hx : 0 ≤ x.val) :
    (fromJInt x).toNat = x.val.toNat := by
  have hr := x.property
  have hpow : (2 : Int) ^ t.bits = ((2 ^ t.bits : Nat) : Int) := by cases t <;> decide
  have hpow1 : (2 : Int) ^ (t.bits - 1) = ((2 ^ (t.bits - 1) : Nat) : Int) := by cases t <;> decide
  have hlt : x.val < (2 ^ t.bits : Nat) := by
    unfold IntTy.max at hr
    cases hs : t.signed
    · simp only [hs, Bool.false_eq_true, ite_false] at hr; omega
    · simp only [hs, ite_true] at hr
      have hp : (2 : Nat) ^ (t.bits - 1) ≤ 2 ^ t.bits := by cases t <;> decide
      have hpI : ((2 ^ (t.bits - 1) : Nat) : Int) ≤ (2 ^ t.bits : Nat) := Int.ofNat_le.mpr hp
      omega
  unfold fromJInt
  rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt hx hlt]

private theorem fromJInt_signed_toInt {t : IntTy} (ht : t.signed = true) (x : JInt t) :
    (fromJInt x).toInt = x.val := by
  have hr := x.property
  simp only [IntTy.min, IntTy.max, ht, ite_true] at hr
  unfold fromJInt
  rw [BitVec.toInt_ofInt]
  cases t <;> simp only [IntTy.signed] at ht <;> try contradiction
  all_goals (simp only [IntTy.bits] at hr ⊢; unfold Int.bmod; dsimp only; split <;> omega)

private theorem toJInt_u_val {t : IntTy} (ht : t.signed = false) (bv : BitVec t.bits) :
    (toJInt t bv).val = (bv.toNat : Int) := by
  unfold toJInt JInt.wrap
  simp only [ht, Bool.false_eq_true, ite_false]
  change wrapInt t (bv.toNat : Int) = (bv.toNat : Int)
  unfold wrapInt
  simp only [ht, Bool.false_eq_true, ite_false]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr bv.isLt)

private theorem toJInt_s_val {t : IntTy} (ht : t.signed = true) (bv : BitVec t.bits) :
    (toJInt t bv).val = bv.toInt := by
  unfold toJInt JInt.wrap
  simp only [ht, ite_true]
  change wrapInt t bv.toInt = bv.toInt
  have hlo : -(2 ^ (t.bits - 1) : Int) ≤ bv.toInt := by
    cases t <;> simp only [IntTy.signed] at ht <;> try contradiction
    all_goals (have h := BitVec.le_toInt bv; simpa using h)
  have hhi : bv.toInt < (2 ^ (t.bits - 1) : Int) := by
    cases t <;> simp only [IntTy.signed] at ht <;> try contradiction
    all_goals (have h := @BitVec.toInt_lt _ bv; simpa using h)
  have hbits : 1 ≤ t.bits := by cases t <;> decide
  unfold wrapInt
  simp only [ht, ite_true]
  have h2 : (2 : Int) ^ t.bits = 2 * 2 ^ (t.bits - 1) := by cases t <;> decide
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem highword64_val (x : F64) :
    (highword64 x).val = ((x.toBits / 2 ^ 32 : Nat) : Int) := by
  have hlt : x.toBits < 2 ^ 64 := x.bits.isLt
  have hdiv : x.toBits / 2 ^ 32 < 2 ^ 32 := by omega
  unfold highword64 highwordUInt64 JInt.wrap wrapInt
  simp only [IntTy.signed, IntTy.bits, Bool.false_eq_true, ite_false]
  rw [show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) by decide,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt), Int.toNat_natCast,
    show (2 : Int) ^ 32 = ((2 ^ 32 : Nat) : Int) by decide]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hdiv)

theorem poshighword64_val (x : F64) :
    (poshighword64 x).val = ((x.magnitude / 2 ^ 32 : Nat) : Int) := by
  have hlt : x.toBits < 2 ^ 64 := x.bits.isLt
  have hmag : x.magnitude = x.toBits % 2 ^ 63 := rfl
  have hland : Nat.land (x.toBits / 2 ^ 32) 0x7fffffff = x.magnitude / 2 ^ 32 := by
    have h1 : Nat.land (x.toBits / 2 ^ 32) (2 ^ 31 - 1) = (x.toBits / 2 ^ 32) % 2 ^ 31 :=
      Nat.and_two_pow_sub_one_eq_mod (x.toBits / 2 ^ 32) 31
    change Nat.land (x.toBits / 2 ^ 32) (2 ^ 31 - 1) = (x.toBits % 2 ^ 63) / 2 ^ 32
    rw [h1]
    have h63 : 2 ^ 63 = 2 ^ 32 * 2 ^ 31 := by decide
    rw [h63, Nat.mod_mul_right_div_self]
  have hdiv : x.magnitude / 2 ^ 32 < 2 ^ 32 := by
    have : x.magnitude < 2 ^ 63 := Nat.mod_lt _ (by decide : 0 < 2 ^ 63)
    omega
  unfold poshighword64 poshighwordUInt64 JInt.wrap wrapInt
  simp only [IntTy.signed, IntTy.bits, Bool.false_eq_true, ite_false]
  rw [show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) by decide,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt), Int.toNat_natCast, hland,
    show (2 : Int) ^ 32 = ((2 ^ 32 : Nat) : Int) by decide]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hdiv)

private theorem shr_u32_20_val (u : JInt .u32) :
    (shr_Int u (JInt.lit .i64 20)).val = ((u.val.toNat / 2 ^ 20 : Nat) : Int) := by
  have hub := u.property
  simp only [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, Bool.false_eq_true, ite_false] at hub
  have hle : le_BitSigned (lit .i64 0) (JInt.lit .i64 20) = true := by decide
  have hu20 : (unsigned (JInt.lit .i64 20)).val = 20 := by decide
  unfold shr_Int ifelse
  rw [hle]
  simp only [ite_true, shrU, IntTy.signed, Bool.false_eq_true, ite_false,
    shr_BitUnsigned_BitUnsigned, lshr_int]
  rw [toJInt_u_val rfl]
  unfold jlLshrInt
  rw [fromJInt_u_toNat rfl u, fromJInt_u_toNat rfl (unsigned (JInt.lit .i64 20)), hu20]
  simp only [IntTy.bits, show (20 : Int).toNat = 20 by decide, show ¬ (20 : Nat) ≥ 32 by decide, ite_false,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem band_u32_7ff_val (u : JInt .u32) :
    (band u (JInt.lit .u32 0x7ff)).val = ((u.val.toNat % 2048 : Nat) : Int) := by
  have hub := u.property
  simp only [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, Bool.false_eq_true, ite_false] at hub
  unfold band and_int
  rw [toJInt_u_val rfl]
  unfold jlAndInt
  rw [BitVec.toNat_and, fromJInt_u_toNat rfl u, fromJInt_u_toNat rfl (JInt.lit .u32 0x7ff)]
  have h7 : (JInt.lit .u32 0x7ff).val.toNat = 2 ^ 11 - 1 := by decide
  rw [h7, Nat.and_two_pow_sub_one_eq_mod]

private theorem codyWaite_i_val (x y : F64) (hy_exp : y.expField ≤ x.expField) :
    (shr_Int (poshighword64 x) (JInt.lit .i64 20) -
      band (shr_Int (highword64 y) (JInt.lit .i64 20)) (JInt.lit .u32 0x7ff)).val =
      (x.expField : Int) - (y.expField : Int) := by
  have hj : (shr_Int (poshighword64 x) (JInt.lit .i64 20)).val = (x.expField : Int) := by
    rw [shr_u32_20_val, poshighword64_val, Int.toNat_natCast]
    congr 1
    rw [Nat.div_div_eq_div_mul]
    have hx_exp : x.expField = x.magnitude / 2 ^ 52 := by
      unfold Fl.expField Fl.magnitude
      change (x.toBits / 2 ^ 52) % 2 ^ 11 = (x.toBits % 2 ^ 63) / 2 ^ 52
      have h63 : 2 ^ 63 = 2 ^ 52 * 2 ^ 11 := by decide
      rw [h63, Nat.mod_mul_right_div_self]
    rw [hx_exp]
  have hk : (band (shr_Int (highword64 y) (JInt.lit .i64 20)) (JInt.lit .u32 0x7ff)).val =
      (y.expField : Int) := by
    rw [band_u32_7ff_val, shr_u32_20_val, highword64_val, Int.toNat_natCast, Int.toNat_natCast]
    congr 1
    rw [Nat.div_div_eq_div_mul]
    rfl
  change wrapInt .u32 ((shr_Int (poshighword64 x) (JInt.lit .i64 20)).val -
    (band (shr_Int (highword64 y) (JInt.lit .i64 20)) (JInt.lit .u32 0x7ff)).val) = _
  rw [hj, hk]
  unfold wrapInt
  simp only [IntTy.signed, IntTy.bits, Bool.false_eq_true, ite_false]
  have hx_lt : x.expField < 2048 := Nat.mod_lt _ (by decide : 0 < 2048)
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem unsafe_trunc_i64_exact (fn : F64) (z : Int)
    (hfin : fn.isfinite = true) (hval : fn.toRat.1 = z * (fn.toRat.2 : Int))
    (hz : z.natAbs < 2 ^ 63) :
    (unsafe_trunc .i64 fn).val = z := by
  change (toJInt .i64 (jlFptosi IntTy.i64.bits fn)).val = z
  rw [toJInt_s_val (t := .i64) rfl]
  unfold jlFptosi
  simp only [hfin, ite_true]
  have hd : (fn.toRat.2 : Int) ≠ 0 := by have := den_pos fn hfin; omega
  have htr : fn.truncVal = z := by
    unfold Fl.truncVal
    rw [hval, Int.mul_tdiv_cancel z hd]
  rw [htr, BitVec.toInt_ofInt]
  simp only [IntTy.bits]
  unfold Int.bmod
  dsimp only
  split <;> omega

/-- Unconditional nearest-integer rounding of any finite `F64` whose nearest
integer fits in `[-2^53, 2^53]` (works even on exact half-integers). -/
theorem round_Nearest_llvm_int_exact (u : F64) (hu : u.isfinite = true)
    (hbd : (NearestInteger.nearestInt u.toRat.1 u.toRat.2).natAbs ≤ 2 ^ 53) :
    let fn := round_Nearest_llvm u
    let z := NearestInteger.nearestInt u.toRat.1 u.toRat.2
    fn.isfinite = true ∧ fn.toRat.1 = z * (fn.toRat.2 : Int) ∧
      2 * (z * (u.toRat.2 : Int) - u.toRat.1) ≤ u.toRat.2 ∧
      2 * (u.toRat.1 - z * (u.toRat.2 : Int)) ≤ u.toRat.2 := by
  let z := NearestInteger.nearestInt u.toRat.1 u.toRat.2
  have hden := den_pos u hu
  have hh := NearestInteger.nearestInt_half_error u.toRat.1 u.toRat.2 hden
  have hsel : round_Nearest_llvm u = Fl.roundRat z 1 u.signbit := by
    cases huz : u.iszero with
    | false =>
      have hnan := DivisionZero.finite_not_nan u hu
      simp only [round_Nearest_llvm, rint_llvm, jlRintLlvm, unaryFloat, hnan, Bool.and_false,
        Bool.false_eq_true, ite_false, DivisionZero.finish_ieee, roundFloat, hu, Bool.not_true,
        huz, Bool.false_or]
      rfl
    | true =>
      have hn := DivisionZero.numerator_of_iszero .f64 u huz
      have hz0 : z = 0 := by
        dsimp only [z]; rw [hn]
        simpa using NearestInteger.nearestInt_exact 0 u.toRat.2 hden
      rw [hz0]
      have hx := DivisionZero.iszero_encoding u huz
      calc
        round_Nearest_llvm u = round_Nearest_llvm (Fl.zero u.signbit : F64) :=
          congrArg round_Nearest_llvm hx
        _ = Fl.zero u.signbit := DivisionZero.round_zero .f64 u.signbit
        _ = Fl.roundRat 0 1 u.signbit := rfl
  have hint := IntegerRounding.roundRat_integer_base .f64 z u.signbit hbd
  change (round_Nearest_llvm u).isfinite = true ∧ (round_Nearest_llvm u).toRat.1 = z * (round_Nearest_llvm u).toRat.2 ∧
    2 * (z * (u.toRat.2 : Int) - u.toRat.1) ≤ u.toRat.2 ∧
    2 * (u.toRat.1 - z * (u.toRat.2 : Int)) ≤ u.toRat.2
  rw [hsel]
  exact ⟨hint.1, hint.2, hh.1, hh.2⟩

/-! ## Dyadic grid exactness & binade-exponent helpers -/

/-- Exact subtraction of two floats lying on dyadic grid `2^(-p)`. -/
private theorem sub_exact_from_grid (a b : F64) (p : Nat) (ma mb : Int)
    (ha : a.isfinite = true) (hb : b.isfinite = true) (hp : p ≤ 1074)
    (hma : a.toRat.1 * (2 ^ p : Nat) = ma * (a.toRat.2 : Int))
    (hmb : b.toRat.1 * (2 ^ p : Nat) = mb * (b.toRat.2 : Int))
    (hbd : (ma - mb).natAbs < 2 ^ 53) :
    let r := sub_float a b
    r.isfinite = true ∧
      r.toRat.1 * (2 ^ p : Nat) = (ma - mb) * (r.toRat.2 : Int) ∧
      r.toRat.1 * ((a.toRat.2 * b.toRat.2 : Nat) : Int) =
        (a.toRat.1 * (b.toRat.2 : Int) - b.toRat.1 * (a.toRat.2 : Int)) * (r.toRat.2 : Int) := by
  rw [sub_float_eq a b ha hb]
  let M := ma - mb
  have hda := den_pos a ha; have hdb := den_pos b hb
  have hdab := Nat.mul_pos hda hdb
  have hsm := RationalError.signedMantissa_natAbs M
  have heq : (a.toRat.1 * (b.toRat.2 : Int) - b.toRat.1 * (a.toRat.2 : Int)) * (2 ^ (-(-(p : Int))).toNat : Nat) =
      signedMantissa (decide (M < 0)) M.natAbs * (2 ^ (-(p : Int)).toNat : Nat) * ((a.toRat.2 * b.toRat.2 : Nat) : Int) := by
    have h1 : (-(-(p : Int))).toNat = p := by omega
    have h2 : (-(p : Int)).toNat = 0 := by omega
    rw [h1, h2, Nat.pow_zero, Int.natCast_one, Int.mul_one, hsm, Int.sub_mul, Int.natCast_mul]
    calc
      a.toRat.1 * (b.toRat.2 : Int) * (2 ^ p : Nat) - b.toRat.1 * (a.toRat.2 : Int) * (2 ^ p : Nat) =
          (a.toRat.1 * (2 ^ p : Nat)) * (b.toRat.2 : Int) - (b.toRat.1 * (2 ^ p : Nat)) * (a.toRat.2 : Int) := by
          congr 1 <;> ac_rfl
      _ = ma * ((a.toRat.2 : Int) * (b.toRat.2 : Int)) - mb * ((a.toRat.2 : Int) * (b.toRat.2 : Int)) := by
          rw [hma, hmb]; congr 1 <;> ac_rfl
      _ = M * ((a.toRat.2 : Int) * (b.toRat.2 : Int)) := by rw [← Int.sub_mul]
  have hex := round64_dyadic_exact _ (a.toRat.2 * b.toRat.2) (a.signbit && !b.signbit)
    (decide (M < 0)) M.natAbs (-(p : Int))
    hdab hbd (by omega) (by omega) heq
  refine ⟨hex.1, ?_, hex.2⟩
  have h1 : (-(-(p : Int))).toNat = p := by omega
  have h2 : (-(p : Int)).toNat = 0 := by omega
  rw [h1, h2, Nat.pow_zero, Int.natCast_one, Int.mul_one, hsm] at heq
  apply Int.eq_of_mul_eq_mul_right (by omega : ((a.toRat.2 * b.toRat.2 : Nat) : Int) ≠ 0)
  calc
    (Fl.roundRat (a.toRat.1 * (b.toRat.2 : Int) - b.toRat.1 * (a.toRat.2 : Int)) (a.toRat.2 * b.toRat.2)
        (a.signbit && !b.signbit) : F64).toRat.1 * (2 ^ p : Nat) * ((a.toRat.2 * b.toRat.2 : Nat) : Int) =
      ((Fl.roundRat (a.toRat.1 * (b.toRat.2 : Int) - b.toRat.1 * (a.toRat.2 : Int)) (a.toRat.2 * b.toRat.2)
        (a.signbit && !b.signbit) : F64).toRat.1 * ((a.toRat.2 * b.toRat.2 : Nat) : Int)) * (2 ^ p : Nat) := by ac_rfl
    _ = ((a.toRat.1 * (b.toRat.2 : Int) - b.toRat.1 * (a.toRat.2 : Int)) * (2 ^ p : Nat)) *
        ((Fl.roundRat (a.toRat.1 * (b.toRat.2 : Int) - b.toRat.1 * (a.toRat.2 : Int)) (a.toRat.2 * b.toRat.2)
          (a.signbit && !b.signbit) : F64).toRat.2 : Int) := by rw [hex.2]; ac_rfl
    _ = M * ((Fl.roundRat (a.toRat.1 * (b.toRat.2 : Int) - b.toRat.1 * (a.toRat.2 : Int)) (a.toRat.2 * b.toRat.2)
          (a.signbit && !b.signbit) : F64).toRat.2 : Int) * ((a.toRat.2 * b.toRat.2 : Nat) : Int) := by
        rw [heq]; ac_rfl

/-- Exact product of an integer-valued `F64` with a positive dyadic constant `cm / 2^p`. -/
private theorem mul_exact_from_int (fn c : F64) (z : Int) (cm p : Nat)
    (hfn : fn.isfinite = true) (hc : c.isfinite = true) (hp : p ≤ 1074)
    (hz : fn.toRat.1 = z * (fn.toRat.2 : Int))
    (hcm : c.toRat.1 * (2 ^ p : Nat) = (cm : Int) * (c.toRat.2 : Int))
    (hbd : z.natAbs * cm < 2 ^ 53) :
    let w := mul_float fn c
    w.isfinite = true ∧
      w.toRat.1 * (2 ^ p : Nat) = (z * (cm : Int)) * (w.toRat.2 : Int) := by
  rw [mul_float_eq fn c hfn hc]
  let M := z * (cm : Int)
  have hMlt : M.natAbs < 2 ^ 53 := by
    have : M.natAbs = z.natAbs * cm := by dsimp [M]; rw [Int.natAbs_mul, Int.natAbs_natCast]
    omega
  have hsm := RationalError.signedMantissa_natAbs M
  have heq : (fn.toRat.1 * c.toRat.1) * (2 ^ (-(-(p : Int))).toNat : Nat) =
      signedMantissa (decide (M < 0)) M.natAbs * (2 ^ (-(p : Int)).toNat : Nat) * ((fn.toRat.2 * c.toRat.2 : Nat) : Int) := by
    have h1 : (-(-(p : Int))).toNat = p := by omega
    have h2 : (-(p : Int)).toNat = 0 := by omega
    rw [h1, h2, Nat.pow_zero, Int.natCast_one, Int.mul_one, hsm, hz, Int.natCast_mul]
    calc
      z * (fn.toRat.2 : Int) * c.toRat.1 * (2 ^ p : Nat) =
          z * (fn.toRat.2 : Int) * (c.toRat.1 * (2 ^ p : Nat)) := by ac_rfl
      _ = z * (fn.toRat.2 : Int) * ((cm : Int) * (c.toRat.2 : Int)) := by rw [hcm]
      _ = M * ((fn.toRat.2 : Int) * (c.toRat.2 : Int)) := by dsimp [M]; ac_rfl
  have hex := round64_dyadic_exact _ (fn.toRat.2 * c.toRat.2) (fn.signbit ^^ c.signbit)
    (decide (M < 0)) M.natAbs (-(p : Int))
    (Nat.mul_pos (den_pos fn hfn) (den_pos c hc)) hMlt (by omega) (by omega) heq
  refine ⟨hex.1, ?_⟩
  have h1 : (-(-(p : Int))).toNat = p := by omega
  have h2 : (-(p : Int)).toNat = 0 := by omega
  rw [h1, h2, Nat.pow_zero, Int.natCast_one, Int.mul_one, hsm] at heq
  have hdf : ((fn.toRat.2 * c.toRat.2 : Nat) : Int) ≠ 0 := by
    have := Nat.mul_pos (den_pos fn hfn) (den_pos c hc); omega
  apply Int.eq_of_mul_eq_mul_right hdf
  calc
    (Fl.roundRat (fn.toRat.1 * c.toRat.1) (fn.toRat.2 * c.toRat.2) (fn.signbit ^^ c.signbit) : F64).toRat.1 *
        (2 ^ p : Nat) * ((fn.toRat.2 * c.toRat.2 : Nat) : Int) =
      ((Fl.roundRat (fn.toRat.1 * c.toRat.1) (fn.toRat.2 * c.toRat.2) (fn.signbit ^^ c.signbit) : F64).toRat.1 *
        ((fn.toRat.2 * c.toRat.2 : Nat) : Int)) * (2 ^ p : Nat) := by ac_rfl
    _ = ((fn.toRat.1 * c.toRat.1) * (2 ^ p : Nat)) *
        ((Fl.roundRat (fn.toRat.1 * c.toRat.1) (fn.toRat.2 * c.toRat.2) (fn.signbit ^^ c.signbit) : F64).toRat.2 : Int) := by
        rw [hex.2]; ac_rfl
    _ = M * ((Fl.roundRat (fn.toRat.1 * c.toRat.1) (fn.toRat.2 * c.toRat.2) (fn.signbit ^^ c.signbit) : F64).toRat.2 : Int) *
        ((fn.toRat.2 * c.toRat.2 : Nat) : Int) := by rw [heq]; ac_rfl

/-- Exact FMA `muladd_float (neg_float fn) c x = x - fn * c` on dyadic grid `2^(-px)`. -/
private theorem muladd_sub_exact_from_grid (fn c x : F64) (z mx : Int) (cm pc px : Nat)
    (hfn : fn.isfinite = true) (hc : c.isfinite = true) (hx : x.isfinite = true)
    (hpc : pc ≤ px) (hpx : px ≤ 1074)
    (hz : fn.toRat.1 = z * (fn.toRat.2 : Int))
    (hcm : c.toRat.1 * (2 ^ pc : Nat) = (cm : Int) * (c.toRat.2 : Int))
    (hmx : x.toRat.1 * (2 ^ px : Nat) = mx * (x.toRat.2 : Int))
    (hbd : (mx - z * (cm : Int) * (2 ^ (px - pc) : Nat)).natAbs < 2 ^ 53) :
    let r := muladd_float (neg_float fn) c x
    r.isfinite = true ∧
      r.toRat.1 * (2 ^ px : Nat) = (mx - z * (cm : Int) * (2 ^ (px - pc) : Nat)) * (r.toRat.2 : Int) := by
  have hnf : fn.neg.isfinite = true := by rw [DivisionZero.neg_finite .f64]; exact hfn
  have hnr := RemainderSigned.neg_toRat .f64 fn hfn
  rw [neg_float_eq, muladd_float_eq fn.neg c x hnf hc hx, hnr]
  dsimp only
  let M := mx - z * (cm : Int) * (2 ^ (px - pc) : Nat)
  have hsm := RationalError.signedMantissa_natAbs M
  have hpow : (2 ^ px : Nat) = 2 ^ pc * 2 ^ (px - pc) := by rw [← Nat.pow_add, Nat.add_sub_of_le hpc]
  have hD_pos : 0 < fn.toRat.2 * c.toRat.2 * x.toRat.2 :=
    Nat.mul_pos (Nat.mul_pos (den_pos fn hfn) (den_pos c hc)) (den_pos x hx)
  have heq : (-fn.toRat.1 * c.toRat.1 * (x.toRat.2 : Int) +
      x.toRat.1 * ((fn.toRat.2 * c.toRat.2 : Nat) : Int)) * (2 ^ (-(-(px : Int))).toNat : Nat) =
      signedMantissa (decide (M < 0)) M.natAbs * (2 ^ (-(px : Int)).toNat : Nat) *
        ((fn.toRat.2 * c.toRat.2 * x.toRat.2 : Nat) : Int) := by
    have h1 : (-(-(px : Int))).toNat = px := by omega
    have h2 : (-(px : Int)).toNat = 0 := by omega
    rw [h1, h2, Nat.pow_zero, Int.natCast_one, Int.mul_one, hsm, Int.add_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
    have hterm1 : -fn.toRat.1 * c.toRat.1 * (x.toRat.2 : Int) * (2 ^ px : Nat) =
        -(z * (cm : Int) * (2 ^ (px - pc) : Nat)) * ((fn.toRat.2 : Int) * (c.toRat.2 : Int) * (x.toRat.2 : Int)) := by
      rw [hpow, Int.natCast_mul, hz]
      calc
        -(z * (fn.toRat.2 : Int)) * c.toRat.1 * (x.toRat.2 : Int) * ((2 ^ pc : Nat) * (2 ^ (px - pc) : Nat)) =
            -(z * (c.toRat.1 * (2 ^ pc : Nat)) * (2 ^ (px - pc) : Nat) * (fn.toRat.2 : Int) * (x.toRat.2 : Int)) := by
            simp only [Int.neg_mul]; congr 1; ac_rfl
        _ = -(z * ((cm : Int) * (c.toRat.2 : Int)) * (2 ^ (px - pc) : Nat) * (fn.toRat.2 : Int) * (x.toRat.2 : Int)) := by
            rw [hcm]
        _ = -(z * (cm : Int) * (2 ^ (px - pc) : Nat)) * ((fn.toRat.2 : Int) * (c.toRat.2 : Int) * (x.toRat.2 : Int)) := by
            simp only [Int.neg_mul]; congr 1; ac_rfl
    have hterm2 : x.toRat.1 * ((fn.toRat.2 : Int) * (c.toRat.2 : Int)) * (2 ^ px : Nat) =
        mx * ((fn.toRat.2 : Int) * (c.toRat.2 : Int) * (x.toRat.2 : Int)) := by
      calc
        x.toRat.1 * ((fn.toRat.2 : Int) * (c.toRat.2 : Int)) * (2 ^ px : Nat) =
            (x.toRat.1 * (2 ^ px : Nat)) * ((fn.toRat.2 : Int) * (c.toRat.2 : Int)) := by ac_rfl
        _ = mx * (x.toRat.2 : Int) * ((fn.toRat.2 : Int) * (c.toRat.2 : Int)) := by rw [hmx]
        _ = mx * ((fn.toRat.2 : Int) * (c.toRat.2 : Int) * (x.toRat.2 : Int)) := by ac_rfl
    rw [hterm1, hterm2, ← Int.add_mul]
    have hM : -(z * (cm : Int) * (2 ^ (px - pc) : Nat)) + mx = M := by dsimp [M]; omega
    rw [hM]
  have hex := round64_dyadic_exact _ (fn.toRat.2 * c.toRat.2 * x.toRat.2)
    (((fn.neg.signbit ^^ c.signbit) && x.signbit)) (decide (M < 0)) M.natAbs (-(px : Int))
    hD_pos hbd (by omega) (by omega) heq
  refine ⟨hex.1, ?_⟩
  have h1 : (-(-(px : Int))).toNat = px := by omega
  have h2 : (-(px : Int)).toNat = 0 := by omega
  rw [h1, h2, Nat.pow_zero, Int.natCast_one, Int.mul_one, hsm] at heq
  apply Int.eq_of_mul_eq_mul_right (by omega : ((fn.toRat.2 * c.toRat.2 * x.toRat.2 : Nat) : Int) ≠ 0)
  calc
    (Fl.roundRat (-fn.toRat.1 * c.toRat.1 * (x.toRat.2 : Int) + x.toRat.1 * ((fn.toRat.2 * c.toRat.2 : Nat) : Int))
        (fn.toRat.2 * c.toRat.2 * x.toRat.2) (((fn.neg.signbit ^^ c.signbit) && x.signbit)) : F64).toRat.1 *
        (2 ^ px : Nat) * ((fn.toRat.2 * c.toRat.2 * x.toRat.2 : Nat) : Int) =
      ((Fl.roundRat (-fn.toRat.1 * c.toRat.1 * (x.toRat.2 : Int) + x.toRat.1 * ((fn.toRat.2 * c.toRat.2 : Nat) : Int))
        (fn.toRat.2 * c.toRat.2 * x.toRat.2) (((fn.neg.signbit ^^ c.signbit) && x.signbit)) : F64).toRat.1 *
        ((fn.toRat.2 * c.toRat.2 * x.toRat.2 : Nat) : Int)) * (2 ^ px : Nat) := by ac_rfl
    _ = ((-fn.toRat.1 * c.toRat.1 * (x.toRat.2 : Int) + x.toRat.1 * ((fn.toRat.2 * c.toRat.2 : Nat) : Int)) * (2 ^ px : Nat)) *
        ((Fl.roundRat (-fn.toRat.1 * c.toRat.1 * (x.toRat.2 : Int) + x.toRat.1 * ((fn.toRat.2 * c.toRat.2 : Nat) : Int))
          (fn.toRat.2 * c.toRat.2 * x.toRat.2) (((fn.neg.signbit ^^ c.signbit) && x.signbit)) : F64).toRat.2 : Int) := by
        rw [hex.2]; ac_rfl
    _ = M * ((Fl.roundRat (-fn.toRat.1 * c.toRat.1 * (x.toRat.2 : Int) + x.toRat.1 * ((fn.toRat.2 * c.toRat.2 : Nat) : Int))
          (fn.toRat.2 * c.toRat.2 * x.toRat.2) (((fn.neg.signbit ^^ c.signbit) && x.signbit)) : F64).toRat.2 : Int) *
        ((fn.toRat.2 * c.toRat.2 * x.toRat.2 : Nat) : Int) := by rw [heq]; ac_rfl

private theorem f64_neg_neg (x : F64) : x.neg.neg = x := by
  apply Fl.ext_toBits
  have hx : x.toBits < 2 ^ 64 := x.bits.isLt
  have h63 : 2 ^ (base.float.FTy.f64.fmt.eb + base.float.FTy.f64.fmt.sb) = 2 ^ 63 := rfl
  have h64 : 2 ^ base.float.FTy.f64.fmt.width = 2 ^ 64 := rfl
  have h1 : ∀ y : F64, y.neg.toBits = if y.toBits ≥ 2 ^ 63 then y.toBits - 2 ^ 63 else y.toBits + 2 ^ 63 := by
    intro y
    have hy : y.toBits < 2 ^ 64 := y.bits.isLt
    unfold Fl.neg Fl.signbit
    rw [h63]
    by_cases h : y.toBits ≥ 2 ^ 63
    · simp only [h, decide_true, ite_true]
      rw [ofBits_toBits_mod, h64]
      exact Nat.mod_eq_of_lt (by omega)
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      rw [ofBits_toBits_mod, h64]
      exact Nat.mod_eq_of_lt (by omega)
  rw [h1 x.neg, h1 x]
  by_cases h : x.toBits ≥ 2 ^ 63
  · simp only [h, ite_true, show ¬ (x.toBits - 2 ^ 63 ≥ 2 ^ 63) by omega, ite_false]; omega
  · simp only [h, ite_false, show x.toBits + 2 ^ 63 ≥ 2 ^ 63 by omega, ite_true]; omega

/-- Binade lower bound: if `1 ≤ E ≤ x.expField` and `x` is finite, then `|x| ≥ 2^(E - 1023)`. -/
private theorem rat_ge_of_expField_ge (x : F64) (E : Nat)
    (hx : x.isfinite = true) (hE : 1 ≤ E) (hge : E ≤ x.expField) :
    x.toRat.2 * 2 ^ ((E : Int) - 1023).toNat ≤ x.toRat.1.natAbs * 2 ^ (1023 - (E : Int)).toNat := by
  have hnb := normal_bounds x hx (by omega)
  have hk_eq : decodedScale x = (x.expField : Int) - 1075 := by
    unfold decodedScale; split <;> simp only [base.float.FTy.fmt, double, Fmt.bias, Fmt.sb] <;> omega
  have hpk := Int.toNat_sub_toNat_neg (decodedScale x)
  have hpE : (((E : Int) - 1023).toNat : Int) - ((1023 - (E : Int)).toNat : Int) = (E : Int) - 1023 := by omega
  have hexp : ((E : Int) - 1023).toNat + (-decodedScale x).toNat ≤
      52 + (decodedScale x).toNat + (1023 - (E : Int)).toNat := by omega
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
  have h1 := Nat.mul_le_mul_right (2 ^ (1023 - (E : Int)).toNat) hnb.1
  have hL : x.toRat.2 * 2 ^ ((E : Int) - 1023).toNat * 2 ^ (-decodedScale x).toNat ≤
      x.toRat.2 * (2 ^ 52 * 2 ^ (decodedScale x).toNat) * 2 ^ (1023 - (E : Int)).toNat := by
    have hA : x.toRat.2 * 2 ^ ((E : Int) - 1023).toNat * 2 ^ (-decodedScale x).toNat =
        x.toRat.2 * 2 ^ (((E : Int) - 1023).toNat + (-decodedScale x).toNat) := by rw [Nat.pow_add]; ac_rfl
    have hB : x.toRat.2 * (2 ^ 52 * 2 ^ (decodedScale x).toNat) * 2 ^ (1023 - (E : Int)).toNat =
        x.toRat.2 * 2 ^ (52 + (decodedScale x).toNat + (1023 - (E : Int)).toNat) := by
      rw [Nat.pow_add, Nat.pow_add]; ac_rfl
    rw [hA, hB]; exact Nat.mul_le_mul_left _ hpow
  have hR : x.toRat.1.natAbs * 2 ^ (-decodedScale x).toNat * 2 ^ (1023 - (E : Int)).toNat =
      x.toRat.1.natAbs * 2 ^ (1023 - (E : Int)).toNat * 2 ^ (-decodedScale x).toNat := by ac_rfl
  rw [hR] at h1
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hL h1) (Nat.two_pow_pos _)

/-- Binade upper bound: if `x.expField < E` (`1 ≤ E`) and `x` is finite, then `|x| < 2^(E - 1023)`. -/
private theorem rat_lt_of_expField_lt (x : F64) (E : Nat)
    (hx : x.isfinite = true) (hE : 1 ≤ E) (hlt : x.expField < E) :
    x.toRat.1.natAbs * 2 ^ (1023 - (E : Int)).toNat < x.toRat.2 * 2 ^ ((E : Int) - 1023).toNat := by
  by_cases hsub : x.expField = 0
  · have hsc : decodedScale x = -1074 := by
      unfold decodedScale; rw [hsub]; decide
    have hsig : decodedSignificand x = x.frac := by
      unfold decodedSignificand; rw [hsub]; simp only [ite_true, Nat.add_zero]
    have hfr_lt : x.frac < 2 ^ 52 := Nat.mod_lt _ (by decide : 0 < 2 ^ 52)
    have hts := congrArg Int.natAbs (toRat_scaled x hx)
    have hsm : (signedMantissa x.signbit x.frac).natAbs = x.frac := by
      cases x.signbit <;> simp only [signedMantissa, Bool.false_eq_true, ite_true, ite_false, Int.natAbs_neg, Int.natAbs_natCast]
    simp only [Int.natAbs_mul, Int.natAbs_natCast, hsc, hsig,
      show (-(-1074 : Int)).toNat = 1074 by decide, show (-1074 : Int).toNat = 0 by decide,
      Nat.pow_zero, Nat.mul_one, hsm] at hts
    have h1 := Nat.mul_lt_mul_of_pos_right hfr_lt (Nat.mul_pos (den_pos x hx) (Nat.two_pow_pos (1023 - (E : Int)).toNat))
    have hexp : 52 + (1023 - (E : Int)).toNat ≤ ((E : Int) - 1023).toNat + 1074 := by omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
    have hL : x.frac * (x.toRat.2 * 2 ^ (1023 - (E : Int)).toNat) =
        (x.toRat.1.natAbs * 2 ^ (1023 - (E : Int)).toNat) * 2 ^ 1074 := by
      calc
        x.frac * (x.toRat.2 * 2 ^ (1023 - (E : Int)).toNat) =
            (x.frac * x.toRat.2) * 2 ^ (1023 - (E : Int)).toNat := by ac_rfl
        _ = (x.toRat.1.natAbs * 2 ^ 1074) * 2 ^ (1023 - (E : Int)).toNat := by rw [← hts]
        _ = _ := by ac_rfl
    have hR : 2 ^ 52 * (x.toRat.2 * 2 ^ (1023 - (E : Int)).toNat) ≤
        (x.toRat.2 * 2 ^ ((E : Int) - 1023).toNat) * 2 ^ 1074 := by
      have hA : 2 ^ 52 * (x.toRat.2 * 2 ^ (1023 - (E : Int)).toNat) =
          x.toRat.2 * 2 ^ (52 + (1023 - (E : Int)).toNat) := by rw [Nat.pow_add]; ac_rfl
      have hB : (x.toRat.2 * 2 ^ ((E : Int) - 1023).toNat) * 2 ^ 1074 =
          x.toRat.2 * 2 ^ (((E : Int) - 1023).toNat + 1074) := by rw [Nat.pow_add]; ac_rfl
      rw [hA, hB]; exact Nat.mul_le_mul_left _ hpow
    rw [hL] at h1
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le h1 hR)
  · have hup := finite_scale_upper x hx
    have hk_le : decodedScale x ≤ (E : Int) - 1076 := by
      unfold decodedScale; split
      · contradiction
      · change (x.expField : Int) - 1023 - 52 ≤ (E : Int) - 1076; omega
    have hpk := Int.toNat_sub_toNat_neg (decodedScale x)
    have hpE : (((E : Int) - 1023).toNat : Int) - ((1023 - (E : Int)).toNat : Int) = (E : Int) - 1023 := by omega
    have hexp : 53 + (decodedScale x).toNat + (1023 - (E : Int)).toNat ≤
        ((E : Int) - 1023).toNat + (-decodedScale x).toNat := by omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
    have h1 := Nat.mul_lt_mul_of_pos_right hup (Nat.two_pow_pos (1023 - (E : Int)).toNat)
    have hL : x.toRat.1.natAbs * 2 ^ (-decodedScale x).toNat * 2 ^ (1023 - (E : Int)).toNat =
        x.toRat.1.natAbs * 2 ^ (1023 - (E : Int)).toNat * 2 ^ (-decodedScale x).toNat := by ac_rfl
    have hR : x.toRat.2 * (2 ^ 53 * 2 ^ (decodedScale x).toNat) * 2 ^ (1023 - (E : Int)).toNat ≤
        x.toRat.2 * 2 ^ ((E : Int) - 1023).toNat * 2 ^ (-decodedScale x).toNat := by
      have hA : x.toRat.2 * (2 ^ 53 * 2 ^ (decodedScale x).toNat) * 2 ^ (1023 - (E : Int)).toNat =
          x.toRat.2 * 2 ^ (53 + (decodedScale x).toNat + (1023 - (E : Int)).toNat) := by
        rw [Nat.pow_add, Nat.pow_add]; ac_rfl
      have hB : x.toRat.2 * 2 ^ ((E : Int) - 1023).toNat * 2 ^ (-decodedScale x).toNat =
          x.toRat.2 * 2 ^ (((E : Int) - 1023).toNat + (-decodedScale x).toNat) := by rw [Nat.pow_add]; ac_rfl
      rw [hA, hB]; exact Nat.mul_le_mul_left _ hpow
    rw [hL] at h1
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le h1 hR)

/-- Contrapositive: if `|x| ≥ 2^(E - 1023)` (`1 ≤ E`), then `E ≤ x.expField`. -/
private theorem expField_ge_of_rat_ge (x : F64) (E : Nat)
    (hx : x.isfinite = true) (hE : 1 ≤ E)
    (hge : x.toRat.2 * 2 ^ ((E : Int) - 1023).toNat ≤ x.toRat.1.natAbs * 2 ^ (1023 - (E : Int)).toNat) :
    E ≤ x.expField := by
  by_cases h : E ≤ x.expField
  · exact h
  · exfalso
    have hlt := rat_lt_of_expField_lt x E hx hE (by omega)
    omega

/-- Contrapositive: if `|x| < 2^(E - 1023)` (`1 ≤ E`), then `x.expField < E`. -/
private theorem expField_lt_of_rat_lt (x : F64) (E : Nat)
    (hx : x.isfinite = true) (hE : 1 ≤ E)
    (hlt : x.toRat.1.natAbs * 2 ^ (1023 - (E : Int)).toNat < x.toRat.2 * 2 ^ ((E : Int) - 1023).toNat) :
    x.expField < E := by
  by_cases h : x.expField < E
  · exact h
  · exfalso
    have hge := rat_ge_of_expField_ge x E hx hE (by omega)
    omega

/-- Magnitude comparison from strict rational comparison: if `|a| ≤ |b|` (strictly or non-strictly),
and `|a| < |b|`, then `a.magnitude ≤ b.magnitude`. -/
private theorem mag_le_of_rat_lt (a b : F64)
    (ha : a.isfinite = true) (hb : b.isfinite = true)
    (hlt : a.toRat.1.natAbs * b.toRat.2 < b.toRat.1.natAbs * a.toRat.2) :
    a.magnitude ≤ b.magnitude := by
  by_cases h : a.magnitude ≤ b.magnitude
  · exact h
  · exfalso
    have hrev := JuliaLean.Proofs.base.special.exp.RoundBound.magnitude_rat_le .f64 b a hb ha (by omega)
    omega

/-- FastTwoSum subtraction wrapper: given `100 ≤ r.expField ≤ 2000`, `w.magnitude ≤ r.magnitude`,
and `100 ≤ y1.expField`, proves `y1, y2` finite, `y1 + y2 = r - w` exact, `y1 ≠ 0`, and
`|y2| * 2^40 ≤ |y1|`. -/
private theorem fastTwoSum_sub_exact_and_ratio (r w : F64)
    (hr : r.isfinite = true) (hw : w.isfinite = true)
    (hreL : 100 ≤ r.expField) (hreU : r.expField ≤ 2000)
    (hmag : w.magnitude ≤ r.magnitude)
    (hy1e : 100 ≤ (sub_float r w).expField) :
    let y1 := sub_float r w
    let y2 := sub_float (sub_float r y1) w
    y1.isfinite = true ∧ y2.isfinite = true ∧
      y1.toRat.1 ≠ 0 ∧
      y2.toRat.1.natAbs * 2 ^ 40 * y1.toRat.2 ≤ y1.toRat.1.natAbs * y2.toRat.2 ∧
      (y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) * ((r.toRat.2 * w.toRat.2 : Nat) : Int) =
        (r.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int)) * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int) := by
  have hnw_fin : w.neg.isfinite = true := by rw [DivisionZero.neg_finite .f64]; exact hw
  have hnw_rat := RemainderSigned.neg_toRat .f64 w hw
  have hnw_mag : w.neg.magnitude = w.magnitude := by
    rw [NaNEncoding.magnitude_parts, NaNEncoding.magnitude_parts,
      (DivisionZero.neg_fields .f64 w).1, (DivisionZero.neg_fields .f64 w).2.1]
  have hy1_eq : sub_float r w = add_float r w.neg := by
    unfold sub_float jlSubFloat floatSub add_float jlAddFloat
    simp only [DivisionZero.finite_not_nan r hr, DivisionZero.finite_not_nan w hw,
      Bool.false_eq_true, ite_false]
  have hfts := fastTwoSum_exact r w.neg hr hnw_fin hreL hreU (by rw [hnw_mag]; exact hmag)
  dsimp only at hfts
  rw [← hy1_eq] at hfts
  let y1 := sub_float r w
  let t := sub_float r y1
  let y2 := sub_float t w
  have hy1_fin : y1.isfinite = true := hfts.1
  have ht_fin : t.isfinite = true := hfts.2.1
  have hy2_eq : y2 = add_float t w.neg := by
    unfold y2 sub_float jlSubFloat floatSub add_float jlAddFloat
    simp only [DivisionZero.finite_not_nan t ht_fin, DivisionZero.finite_not_nan w hw,
      Bool.false_eq_true, ite_false]
  rw [← hy2_eq] at hfts
  have hy2_fin : y2.isfinite = true := hfts.2.2.1
  have hexact : (y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) * ((r.toRat.2 * w.toRat.2 : Nat) : Int) =
      (r.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int)) * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int) := by
    have h5 := hfts.2.2.2.2
    rw [hnw_rat] at h5
    simpa only [Int.neg_mul, ← Int.sub_eq_add_neg] using h5
  have hy1_ne0 : y1.toRat.1 ≠ 0 := by
    have hge := rat_ge_of_expField_ge y1 100 hy1_fin (by decide) hy1e
    have hd := den_pos y1 hy1_fin
    intro h0; rw [h0] at hge; simp at hge; omega
  -- Prove `|y2| * 2^52 ≤ |y1|` from `y1 = Fl.roundRat N D s` and `y1 + y2 = N/D`
  let N := r.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int)
  let D := r.toRat.2 * w.toRat.2
  have hD : 0 < D := Nat.mul_pos (den_pos r hr) (den_pos w hw)
  have hy1_rr : y1 = Fl.roundRat N D (r.signbit && !w.signbit) := sub_float_eq r w hr hw
  have hN_ne0 : N ≠ 0 := by
    intro h0
    rw [h0] at hy1_rr
    have : y1 = Fl.zero (r.signbit && !w.signbit) := by
      rw [hy1_rr]; simp [Fl.roundRat, Nat.ne_of_gt hD]
    have hzero_n : y1.toRat.1 = 0 := by rw [this]; exact DecodedPacking.zero_numerator _
    exact hy1_ne0 hzero_n
  let fl := Fl.floorLog2Rat N.natAbs D
  have hfl_ge : -1000 ≤ fl := by
    by_cases h : -1000 ≤ fl
    · exact h
    · exfalso
      have hN_lt := (floorLog2Rat_lt_iff N.natAbs D (-1000) (by omega) hD).mp (by omega)
      have herr := round64_err_int N D (r.signbit && !w.signbit) (-1000) hD (by omega) (by omega) hN_lt
      rw [← hy1_rr] at herr
      have hy1_ge := rat_ge_of_expField_ge y1 100 hy1_fin (by decide) hy1e
      -- `|y1| ≥ 2^(-923)` while `|y1| ≤ |N/D| + 2^(-1054) < 2^(-1000) + 2^(-1054) < 2^(-923)`
      have htri : y1.toRat.1.natAbs * D ≤
          (y1.toRat.1 * (D : Int) - N * (y1.toRat.2 : Int)).natAbs + N.natAbs * y1.toRat.2 := by
        have := Int.natAbs_add_le (y1.toRat.1 * (D : Int) - N * (y1.toRat.2 : Int)) (N * (y1.toRat.2 : Int))
        simp only [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast] at this
        exact this
      have h1 := Nat.mul_le_mul_right (2 ^ 1054) htri
      rw [Nat.add_mul] at h1
      have he2 : (y1.toRat.1 * (D : Int) - N * (y1.toRat.2 : Int)).natAbs * 2 ^ 1054 ≤ D * y1.toRat.2 := by
        simpa [show (54 - (-1000 : Int)).toNat = 1054 by decide,
          show ((-1000 : Int) - 54).toNat = 0 by decide] using herr.2
      have hN_lt' : N.natAbs * 2 ^ 1000 < D := by
        simpa [show (-(-1000 : Int)).toNat = 1000 by decide,
          show (-1000 : Int).toNat = 0 by decide] using hN_lt
      have hN2 : N.natAbs * y1.toRat.2 * 2 ^ 1054 < D * y1.toRat.2 * 2 ^ 54 := by
        have hpow : 2 ^ 1054 = 2 ^ 1000 * 2 ^ 54 := by rw [← Nat.pow_add]
        rw [hpow]
        have := Nat.mul_lt_mul_of_pos_right hN_lt' (Nat.mul_pos (den_pos y1 hy1_fin) (Nat.two_pow_pos 54))
        calc
          N.natAbs * y1.toRat.2 * (2 ^ 1000 * 2 ^ 54) = N.natAbs * 2 ^ 1000 * (y1.toRat.2 * 2 ^ 54) := by ac_rfl
          _ < D * (y1.toRat.2 * 2 ^ 54) := this
          _ = D * y1.toRat.2 * 2 ^ 54 := by ac_rfl
      have hy1_lo : D * y1.toRat.2 * 2 ^ 131 ≤ y1.toRat.1.natAbs * D * 2 ^ 1054 := by
        have hpow : 2 ^ 1054 = 2 ^ 923 * 2 ^ 131 := by rw [← Nat.pow_add]
        rw [hpow]
        have h' : y1.toRat.2 ≤ y1.toRat.1.natAbs * 2 ^ 923 := by
          simpa [show ((100 : Int) - 1023).toNat = 0 by decide,
            show (1023 - (100 : Int)).toNat = 923 by decide] using hy1_ge
        have := Nat.mul_le_mul_right (D * 2 ^ 131) h'
        calc
          D * y1.toRat.2 * 2 ^ 131 = y1.toRat.2 * (D * 2 ^ 131) := by ac_rfl
          _ ≤ y1.toRat.1.natAbs * 2 ^ 923 * (D * 2 ^ 131) := this
          _ = y1.toRat.1.natAbs * D * (2 ^ 923 * 2 ^ 131) := by ac_rfl
      have hbig : 1 + 2 ^ 54 < 2 ^ 131 := by decide
      have : D * y1.toRat.2 * (1 + 2 ^ 54) < D * y1.toRat.2 * 2 ^ 131 :=
        Nat.mul_lt_mul_of_pos_left hbig (Nat.mul_pos hD (den_pos y1 hy1_fin))
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
  -- `roundingScale double N D = fl - 52`
  have hsc : RationalError.roundingScale Promotion.FTy.f64.fmt N D = fl - 52 := by
    unfold RationalError.roundingScale
    change max (fl - 52) (1 - 1023 - 52) = fl - 52
    omega
  have herr := RationalError.roundRat_half_spacing_abs Promotion.FTy.f64 N D (r.signbit && !w.signbit) hD
    (show (Fl.roundRat N D (r.signbit && !w.signbit) : Promotion.FV Promotion.FTy.f64).isfinite = true by
      change (Fl.roundRat (f := base.float.FTy.f64.fmt) N D (r.signbit && !w.signbit)).isfinite = true
      rw [← hy1_rr]; exact hy1_fin)
  change 2 * ((Fl.roundRat (f := base.float.FTy.f64.fmt) N D (r.signbit && !w.signbit)).toRat.1 * (D : Int) -
      N * ((Fl.roundRat (f := base.float.FTy.f64.fmt) N D (r.signbit && !w.signbit)).toRat.2 : Int)).natAbs *
      2 ^ (-RationalError.roundingScale Promotion.FTy.f64.fmt N D).toNat ≤
    D * (Fl.roundRat (f := base.float.FTy.f64.fmt) N D (r.signbit && !w.signbit)).toRat.2 *
      2 ^ (RationalError.roundingScale Promotion.FTy.f64.fmt N D).toNat at herr
  rw [← hy1_rr, hsc] at herr
  -- Relate `y2` to `y1 - N/D`: `y2 * D * y1.2 = (N * y1.2 - y1.1 * D) * y2.2`
  have hy2_id : y2.toRat.1 * (D : Int) * (y1.toRat.2 : Int) =
      (N * (y1.toRat.2 : Int) - y1.toRat.1 * (D : Int)) * (y2.toRat.2 : Int) := by
    have h1 := hexact
    simp only [Int.add_mul, Int.natCast_mul] at h1
    have t1 : y1.toRat.1 * (y2.toRat.2 : Int) * ((r.toRat.2 : Int) * (w.toRat.2 : Int)) =
        y1.toRat.1 * (D : Int) * (y2.toRat.2 : Int) := by dsimp only [D]; rw [Int.natCast_mul]; ac_rfl
    have t2 : y2.toRat.1 * (y1.toRat.2 : Int) * ((r.toRat.2 : Int) * (w.toRat.2 : Int)) =
        y2.toRat.1 * (D : Int) * (y1.toRat.2 : Int) := by dsimp only [D]; rw [Int.natCast_mul]; ac_rfl
    have t3 : (r.toRat.1 * (w.toRat.2 : Int) - w.toRat.1 * (r.toRat.2 : Int)) * ((y1.toRat.2 : Int) * (y2.toRat.2 : Int)) =
        N * (y1.toRat.2 : Int) * (y2.toRat.2 : Int) := by dsimp [N]; ac_rfl
    rw [t1, t2, t3] at h1; rw [Int.sub_mul]; omega
  have hy2_abs : y2.toRat.1.natAbs * D * y1.toRat.2 =
      (y1.toRat.1 * (D : Int) - N * (y1.toRat.2 : Int)).natAbs * y2.toRat.2 := by
    have h := congrArg Int.natAbs hy2_id
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
    have hsym : (N * (y1.toRat.2 : Int) - y1.toRat.1 * (D : Int)).natAbs =
        (y1.toRat.1 * (D : Int) - N * (y1.toRat.2 : Int)).natAbs := by
      rw [show N * (y1.toRat.2 : Int) - y1.toRat.1 * (D : Int) = -(y1.toRat.1 * (D : Int) - N * (y1.toRat.2 : Int)) by omega,
        Int.natAbs_neg]
    rw [hsym] at h; exact h
  -- Lower bound on `|N/D|`: `D * 2^fl.toNat ≤ N.natAbs * 2^(-fl).toNat`
  have hN_ge : D * 2 ^ fl.toNat ≤ N.natAbs * 2 ^ (-fl).toNat := by
    by_cases hlt : N.natAbs * 2 ^ (-fl).toNat < D * 2 ^ fl.toNat
    · exfalso
      have := (floorLog2Rat_lt_iff N.natAbs D fl (by omega) hD).mpr hlt
      omega
    · omega
  -- From `herr`: `2 * |y1*D - N*y1.2| * 2^(52 - fl).toNat ≤ D * y1.2 * 2^(fl - 52).toNat`
  -- Multiply `y2` bound and combine with `|y1| ≥ |N/D| - |y2|`:
  have hy2_bound : 2 * y2.toRat.1.natAbs * 2 ^ (52 - fl).toNat ≤ y2.toRat.2 * 2 ^ (fl - 52).toNat := by
    have h1 := Nat.mul_le_mul_right y2.toRat.2 herr
    have hL : 2 * (y1.toRat.1 * (D : Int) - N * (y1.toRat.2 : Int)).natAbs * 2 ^ (-(fl - 52)).toNat * y2.toRat.2 =
        (2 * y2.toRat.1.natAbs * 2 ^ (52 - fl).toNat) * (D * y1.toRat.2) := by
      rw [show -(fl - 52) = 52 - fl by omega]
      calc
        2 * (y1.toRat.1 * (D : Int) - N * (y1.toRat.2 : Int)).natAbs * 2 ^ (52 - fl).toNat * y2.toRat.2 =
            2 * ((y1.toRat.1 * (D : Int) - N * (y1.toRat.2 : Int)).natAbs * y2.toRat.2) * 2 ^ (52 - fl).toNat := by ac_rfl
        _ = 2 * (y2.toRat.1.natAbs * D * y1.toRat.2) * 2 ^ (52 - fl).toNat := by rw [← hy2_abs]
        _ = (2 * y2.toRat.1.natAbs * 2 ^ (52 - fl).toNat) * (D * y1.toRat.2) := by ac_rfl
    have hR : D * y1.toRat.2 * 2 ^ (fl - 52).toNat * y2.toRat.2 =
        (y2.toRat.2 * 2 ^ (fl - 52).toNat) * (D * y1.toRat.2) := by ac_rfl
    rw [hL, hR] at h1
    exact Nat.le_of_mul_le_mul_right h1 (Nat.mul_pos hD (den_pos y1 hy1_fin))
  -- Also `2 * |y1| * 2^(-fl).toNat ≥ y1.2 * 2^fl.toNat` (since `|N/D| ≥ 2^fl` and `|y1 - N/D| ≤ 2^(fl - 53)`)
  have hy1_ge_half : y1.toRat.2 * 2 ^ fl.toNat ≤ 2 * y1.toRat.1.natAbs * 2 ^ (-fl).toNat := by
    have htri : N.natAbs * y1.toRat.2 ≤
        y1.toRat.1.natAbs * D + (y1.toRat.1 * (D : Int) - N * (y1.toRat.2 : Int)).natAbs := by
      have := Int.natAbs_add_le (y1.toRat.1 * (D : Int)) (N * (y1.toRat.2 : Int) - y1.toRat.1 * (D : Int))
      rw [show y1.toRat.1 * (D : Int) + (N * (y1.toRat.2 : Int) - y1.toRat.1 * (D : Int)) = N * (y1.toRat.2 : Int) by omega] at this
      have hsym : (N * (y1.toRat.2 : Int) - y1.toRat.1 * (D : Int)).natAbs =
          (y1.toRat.1 * (D : Int) - N * (y1.toRat.2 : Int)).natAbs := by
        rw [show N * (y1.toRat.2 : Int) - y1.toRat.1 * (D : Int) = -(y1.toRat.1 * (D : Int) - N * (y1.toRat.2 : Int)) by omega,
          Int.natAbs_neg]
      simp only [Int.natAbs_mul, Int.natAbs_natCast, hsym] at this
      exact this
    have hp1 := Int.toNat_sub_toNat_neg fl
    have hp2 : ((fl - 52).toNat : Int) - ((52 - fl).toNat : Int) = fl - 52 := by omega
    have hexp_eq : fl.toNat + (52 - fl).toNat = (fl - 52).toNat + 52 + (-fl).toNat := by omega
    have hmul_tri := Nat.mul_le_mul_right (2 * 2 ^ (-fl).toNat * 2 ^ (52 - fl).toNat) htri
    rw [Nat.add_mul] at hmul_tri
    have hL : D * y1.toRat.2 * (2 * 2 ^ fl.toNat * 2 ^ (52 - fl).toNat) ≤
        N.natAbs * y1.toRat.2 * (2 * 2 ^ (-fl).toNat * 2 ^ (52 - fl).toNat) := by
      have := Nat.mul_le_mul_right (2 * y1.toRat.2 * 2 ^ (52 - fl).toNat) hN_ge
      calc
        D * y1.toRat.2 * (2 * 2 ^ fl.toNat * 2 ^ (52 - fl).toNat) =
            D * 2 ^ fl.toNat * (2 * y1.toRat.2 * 2 ^ (52 - fl).toNat) := by ac_rfl
        _ ≤ N.natAbs * 2 ^ (-fl).toNat * (2 * y1.toRat.2 * 2 ^ (52 - fl).toNat) := this
        _ = N.natAbs * y1.toRat.2 * (2 * 2 ^ (-fl).toNat * 2 ^ (52 - fl).toNat) := by ac_rfl
    have herr' : (y1.toRat.1 * (D : Int) - N * (y1.toRat.2 : Int)).natAbs * (2 * 2 ^ (-fl).toNat * 2 ^ (52 - fl).toNat) ≤
        D * y1.toRat.2 * (2 ^ (fl - 52).toNat * 2 ^ (-fl).toNat) := by
      have h := Nat.mul_le_mul_right (2 ^ (-fl).toNat) herr
      rw [show -(fl - 52) = 52 - fl by omega] at h
      calc
        (y1.toRat.1 * (D : Int) - N * (y1.toRat.2 : Int)).natAbs * (2 * 2 ^ (-fl).toNat * 2 ^ (52 - fl).toNat) =
            2 * (y1.toRat.1 * (D : Int) - N * (y1.toRat.2 : Int)).natAbs * 2 ^ (52 - fl).toNat * 2 ^ (-fl).toNat := by ac_rfl
        _ ≤ D * y1.toRat.2 * 2 ^ (fl - 52).toNat * 2 ^ (-fl).toNat := h
        _ = D * y1.toRat.2 * (2 ^ (fl - 52).toNat * 2 ^ (-fl).toNat) := by ac_rfl
    have hpow_rel : 2 ^ fl.toNat * 2 ^ (52 - fl).toNat = 2 ^ 52 * (2 ^ (fl - 52).toNat * 2 ^ (-fl).toNat) := by
      rw [← Nat.pow_add, hexp_eq, Nat.pow_add, Nat.pow_add]; ac_rfl
    have hcomb := Nat.le_trans hL hmul_tri
    -- `D * y1.2 * (2 * 2^52 - 1) * K ≤ y1.1.natAbs * D * 2 * 2^(-fl) * 2^(52-fl)`
    -- and `2 * 2^52 - 1 ≥ 2^52` -> cancel `D * 2^(52 - fl)`!
    have hsub_le : D * y1.toRat.2 * (2 ^ fl.toNat * 2 ^ (52 - fl).toNat) ≤
        y1.toRat.1.natAbs * D * (2 * 2 ^ (-fl).toNat * 2 ^ (52 - fl).toNat) := by
      have h1 : D * y1.toRat.2 * (2 ^ (fl - 52).toNat * 2 ^ (-fl).toNat) ≤
          D * y1.toRat.2 * (2 ^ fl.toNat * 2 ^ (52 - fl).toNat) := by
        rw [hpow_rel]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide))
      have h2 : D * y1.toRat.2 * (2 * 2 ^ fl.toNat * 2 ^ (52 - fl).toNat) =
          D * y1.toRat.2 * (2 ^ fl.toNat * 2 ^ (52 - fl).toNat) +
          D * y1.toRat.2 * (2 ^ fl.toNat * 2 ^ (52 - fl).toNat) := by
        rw [Nat.two_mul, Nat.add_mul, Nat.mul_add]
      omega
    have hA : D * y1.toRat.2 * (2 ^ fl.toNat * 2 ^ (52 - fl).toNat) =
        (y1.toRat.2 * 2 ^ fl.toNat) * (D * 2 ^ (52 - fl).toNat) := by ac_rfl
    have hB : y1.toRat.1.natAbs * D * (2 * 2 ^ (-fl).toNat * 2 ^ (52 - fl).toNat) =
        (2 * y1.toRat.1.natAbs * 2 ^ (-fl).toNat) * (D * 2 ^ (52 - fl).toNat) := by ac_rfl
    rw [hA, hB] at hsub_le
    exact Nat.le_of_mul_le_mul_right hsub_le (Nat.mul_pos hD (Nat.two_pow_pos _))
  -- Combine `hy2_bound` and `hy1_ge_half` to get `y2.natAbs * 2^40 * y1.2 ≤ y1.natAbs * y2.2`!
  have hratio : y2.toRat.1.natAbs * 2 ^ 40 * y1.toRat.2 ≤ y1.toRat.1.natAbs * y2.toRat.2 := by
    have hp1 := Int.toNat_sub_toNat_neg fl
    have hp2 : ((fl - 52).toNat : Int) - ((52 - fl).toNat : Int) = fl - 52 := by omega
    have hexp_eq : fl.toNat + (52 - fl).toNat = (fl - 52).toNat + 52 + (-fl).toNat := by omega
    have h1 := Nat.mul_le_mul hy2_bound hy1_ge_half
    have hpow_ge : 2 ^ 40 * (2 ^ (fl - 52).toNat * 2 ^ (-fl).toNat) * 4 ≤
        2 * (2 ^ fl.toNat * 2 ^ (52 - fl).toNat) := by
      have hpow_rel : 2 ^ fl.toNat * 2 ^ (52 - fl).toNat = 2 ^ 52 * (2 ^ (fl - 52).toNat * 2 ^ (-fl).toNat) := by
        rw [← Nat.pow_add, hexp_eq, Nat.pow_add, Nat.pow_add]; ac_rfl
      rw [hpow_rel]
      have : 2 ^ 40 * 4 ≤ 2 * 2 ^ 52 := by decide
      calc
        2 ^ 40 * (2 ^ (fl - 52).toNat * 2 ^ (-fl).toNat) * 4 =
            (2 ^ 40 * 4) * (2 ^ (fl - 52).toNat * 2 ^ (-fl).toNat) := by ac_rfl
        _ ≤ (2 * 2 ^ 52) * (2 ^ (fl - 52).toNat * 2 ^ (-fl).toNat) := Nat.mul_le_mul_right _ this
        _ = 2 * (2 ^ 52 * (2 ^ (fl - 52).toNat * 2 ^ (-fl).toNat)) := by ac_rfl
    have hL : (y2.toRat.1.natAbs * 2 ^ 40 * y1.toRat.2) * (2 * (2 ^ (fl - 52).toNat * 2 ^ (-fl).toNat)) * 2 ≤
        (2 * y2.toRat.1.natAbs * 2 ^ (52 - fl).toNat) * (y1.toRat.2 * 2 ^ fl.toNat) := by
      calc
        (y2.toRat.1.natAbs * 2 ^ 40 * y1.toRat.2) * (2 * (2 ^ (fl - 52).toNat * 2 ^ (-fl).toNat)) * 2 =
            y2.toRat.1.natAbs * y1.toRat.2 * (2 ^ 40 * (2 ^ (fl - 52).toNat * 2 ^ (-fl).toNat) * 4) := by
            rw [show (4 : Nat) = 2 * 2 by decide]; ac_rfl
        _ ≤ y2.toRat.1.natAbs * y1.toRat.2 * (2 * (2 ^ fl.toNat * 2 ^ (52 - fl).toNat)) :=
            Nat.mul_le_mul_left _ hpow_ge
        _ = (2 * y2.toRat.1.natAbs * 2 ^ (52 - fl).toNat) * (y1.toRat.2 * 2 ^ fl.toNat) := by ac_rfl
    have hR : (y2.toRat.2 * 2 ^ (fl - 52).toNat) * (2 * y1.toRat.1.natAbs * 2 ^ (-fl).toNat) =
        (y1.toRat.1.natAbs * y2.toRat.2) * (2 * (2 ^ (fl - 52).toNat * 2 ^ (-fl).toNat)) := by ac_rfl
    rw [hR] at h1
    have h2 : (y2.toRat.1.natAbs * 2 ^ 40 * y1.toRat.2) * (2 * (2 ^ (fl - 52).toNat * 2 ^ (-fl).toNat)) ≤
        (y1.toRat.1.natAbs * y2.toRat.2) * (2 * (2 ^ (fl - 52).toNat * 2 ^ (-fl).toNat)) := by omega
    exact Nat.le_of_mul_le_mul_right h2 (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)))
  exact ⟨hy1_fin, hy2_fin, hy1_ne0, hratio, hexact⟩

/-! ## Branch 1: `codyWaite2cPio2_spec` (`0x401921fc ≤ poshighword64 x ≤ 0x401c463b`) -/

private theorem four_pos_props :
    (Fl.ofBits 0x4010000000000000 : F64).isfinite = true ∧
    (Fl.ofBits 0x4010000000000000 : F64).toRat = (2 ^ 52, 2 ^ 50) := by decide +kernel

private theorem four_neg_props :
    (Fl.ofBits 0xc010000000000000 : F64).isfinite = true ∧
    (Fl.ofBits 0xc010000000000000 : F64).toRat = (-(2 ^ 52), 2 ^ 50) := by decide +kernel

private theorem four_pio2_1t_pos :
    (Fl.ofBits 0x3df0b4611a626331 : F64).isfinite = true ∧
    (Fl.ofBits 0x3df0b4611a626331 : F64).toRat = (4701928774853425, 2 ^ 84) ∧
    (Fl.ofBits 0x3df0b4611a626331 : F64).expField = 991 := by decide +kernel

private theorem four_pio2_1t_neg :
    (Fl.ofBits 0xbdf0b4611a626331 : F64).isfinite = true ∧
    (Fl.ofBits 0xbdf0b4611a626331 : F64).toRat = (-4701928774853425, 2 ^ 84) ∧
    (Fl.ofBits 0xbdf0b4611a626331 : F64).expField = 991 := by decide +kernel

private theorem codyWaite2cPio2_core (x fn p : F64) (nv : Int)
    (hx : x.isfinite = true) (hfn : fn.isfinite = true) (hp : p.isfinite = true)
    (hmag_lo : 0x401921fc * 2 ^ 32 ≤ x.magnitude) (hmag_hi : x.magnitude < 0x401c463c * 2 ^ 32)
    (hn_abs : nv.natAbs = 4)
    (hfn_val : fn.toRat = (nv * (2 ^ 50 : Nat), 2 ^ 50))
    (hsgn : (x.signbit = false ∧ nv = 4) ∨ (x.signbit = true ∧ nv = -4))
    (hp_r : p.toRat = (-(nv / 4) * 4701928774853425, 2 ^ 84))
    (hp_exp : p.expField = 991) :
    let y := (codyWaite2cPio2 (fun v : F64 => neg_float v)
      (fun (a b c : F64) => muladd_float a b c) x fn nv).2
    y.hi.isfinite = true ∧ y.lo.isfinite = true ∧
    y.hi.toRat.1.natAbs * 10000 ≤ 7855 * y.hi.toRat.2 ∧
    (y.hi.toRat.1 = 0 → y.lo.toRat.1 = 0) ∧
    y.lo.toRat.1.natAbs * 2 ^ 40 * y.hi.toRat.2 ≤ y.hi.toRat.1.natAbs * y.lo.toRat.2 ∧
    ((y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) *
        ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
      (x.toRat.1 * (2 ^ 156 : Nat) - nv * (Pio2CW_num : Int) * (x.toRat.2 : Int)) *
        ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int)).natAbs * 2 ^ 65 ≤
      x.toRat.2 * y.hi.toRat.2 * y.lo.toRat.2 * 2 ^ 156 := by
  unfold codyWaite2cPio2
  dsimp only
  simp only [show (Fl.ofBits 0x3ff921fb54400000 : F64) = pio2_1_c from rfl,
    show (Fl.ofBits 0x3dd0b4611a626331 : F64) = pio2_1t_c from rfl]
  generalize hz_def : muladd_float (neg_float fn) pio2_1_c x = z
  generalize hy1_def : muladd_float (neg_float fn) pio2_1t_c z = y1
  generalize ht_def : sub_float z y1 = t
  generalize hy2_def : muladd_float (neg_float fn) pio2_1t_c t = y2
  have hx_exp : x.expField = 1025 := by
    have : x.expField = x.magnitude / 2 ^ 52 := by
      unfold Fl.expField Fl.magnitude
      change (x.toBits / 2 ^ 52) % 2 ^ 11 = (x.toBits % 2 ^ 63) / 2 ^ 52
      have h63 : 2 ^ 63 = 2 ^ 52 * 2 ^ 11 := by decide
      rw [h63, Nat.mod_mul_right_div_self]
    omega
  have hx_scale : decodedScale x = -50 := by
    unfold decodedScale; rw [hx_exp]; decide
  have hx_sig : decodedSignificand x = 2 ^ 52 + x.frac := by
    unfold decodedSignificand; rw [hx_exp]; change x.frac + 2 ^ 52 = 2 ^ 52 + x.frac; exact Nat.add_comm _ _
  have hx_frac : x.frac = x.magnitude - 1025 * 2 ^ 52 := by
    have h1 : x.frac = x.magnitude % 2 ^ 52 := by
      unfold Fl.frac Fl.magnitude
      change x.toBits % 2 ^ 52 = (x.toBits % 2 ^ 63) % 2 ^ 52
      have h63 : 2 ^ 63 = 2 ^ 52 * 2 ^ 11 := by decide
      rw [h63, Nat.mod_mul_right_mod]
    have h2 : x.magnitude / 2 ^ 52 = 1025 := by
      have : x.expField = x.magnitude / 2 ^ 52 := by
        unfold Fl.expField Fl.magnitude
        change (x.toBits / 2 ^ 52) % 2 ^ 11 = (x.toBits % 2 ^ 63) / 2 ^ 52
        have h63 : 2 ^ 63 = 2 ^ 52 * 2 ^ 11 := by decide
        rw [h63, Nat.mod_mul_right_div_self]
      rw [← this, hx_exp]
    omega
  have hsig_lo : 0x1921fc * 2 ^ 32 ≤ decodedSignificand x := by omega
  have hsig_hi : decodedSignificand x < 0x1c463c * 2 ^ 32 := by omega
  have hp_d : p.toRat.2 = 2 ^ 84 := congrArg Prod.snd hp_r
  have hp_n : p.toRat.1 * 4 = -nv * 4701928774853425 := by
    rw [hp_r]; dsimp only
    rcases hsgn with ⟨_, h⟩ | ⟨_, h⟩ <;> subst h <;> decide
  let mx := signedMantissa x.signbit (decodedSignificand x)
  have hmx : x.toRat.1 * (2 ^ 50 : Nat) = mx * (x.toRat.2 : Int) := by
    have h := toRat_scaled x hx
    rw [hx_scale] at h
    simpa [show (-(-50 : Int)).toNat = 50 by decide, show (-50 : Int).toNat = 0 by decide] using h
  -- `z = muladd (-fn) pio2_1 x` is 100% EXACT on grid `2^(-50)`!
  let mz : Int := mx - nv * (1686629713 : Int) * (2 ^ 20 : Nat)
  have hmz_bounds : 2 ^ 31 < mz.natAbs ∧ mz.natAbs * 100000 < 78541 * 2 ^ 50 := by
    clear hp_d hp_n hmx hz_def hy1_def ht_def hy2_def hfn_val hp_r hp_exp hfn hp fn p z y1 t y2
    rcases hsgn with ⟨hs, hn⟩ | ⟨hs, hn⟩
    · have hmx_eq : mx = (decodedSignificand x : Int) := by dsimp [mx]; rw [hs]; rfl
      dsimp only [mz]; rw [hmx_eq, hn]; omega
    · have hmx_eq : mx = -(decodedSignificand x : Int) := by dsimp [mx]; rw [hs]; rfl
      dsimp only [mz]; rw [hmx_eq, hn]; omega
  have hz_ex := muladd_sub_exact_from_grid fn pio2_1_c x nv mx 1686629713 30 50
    hfn pio2_1_props.1 hx (by decide) (by decide) (by rw [hfn_val]) pio2_1_props.2.2 hmx
    (by
      have h1 : mz.natAbs * 100000 < 2 ^ 53 * 100000 :=
        Nat.lt_of_lt_of_le hmz_bounds.2 (by decide)
      exact Nat.lt_of_mul_lt_mul_right h1)
  rw [hz_def] at hz_ex
  have hz_fin : z.isfinite = true := hz_ex.1
  have hz_grid : z.toRat.1 * (2 ^ 50 : Nat) = mz * (z.toRat.2 : Int) := hz_ex.2
  have hz_abs_ge : z.toRat.2 * 2 ^ 0 ≤ z.toRat.1.natAbs * 2 ^ 19 := by
    have ha := congrArg Int.natAbs hz_grid
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha
    have h1 : z.toRat.2 * 2 ^ 50 ≤ z.toRat.1.natAbs * 2 ^ 69 := by
      have : z.toRat.2 * 2 ^ 31 ≤ mz.natAbs * z.toRat.2 := by
        rw [Nat.mul_comm z.toRat.2 (2 ^ 31)]
        exact Nat.mul_le_mul_right z.toRat.2 (Nat.le_of_lt hmz_bounds.1)
      rw [Nat.mul_comm z.toRat.2 (2 ^ 31)] at this
      have := Nat.mul_le_mul_right (2 ^ 19) this
      rw [← ha] at this
      calc
        z.toRat.2 * 2 ^ 50 = 2 ^ 31 * z.toRat.2 * 2 ^ 19 := by
          rw [show (50 : Nat) = 31 + 19 by decide, Nat.pow_add]; ac_rfl
        _ ≤ z.toRat.1.natAbs * 2 ^ 50 * 2 ^ 19 := this
        _ = z.toRat.1.natAbs * 2 ^ 69 := by rw [show (69 : Nat) = 50 + 19 by decide, Nat.pow_add]; ac_rfl
    have hpow : 2 ^ 69 = 2 ^ 19 * 2 ^ 50 := by rw [← Nat.pow_add]
    rw [hpow, ← Nat.mul_assoc] at h1
    simpa using Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos 50)
  have hz_exp_ge : 1004 ≤ z.expField :=
    expField_ge_of_rat_ge z 1004 hz_fin (by decide)
      (by simpa [show ((1004 : Int) - 1023).toNat = 0 by decide, show (1023 - (1004 : Int)).toNat = 19 by decide] using hz_abs_ge)
  have hz_exp_lt : z.expField < 1023 := by
    apply expField_lt_of_rat_lt z 1023 hz_fin (by decide)
    change z.toRat.1.natAbs * 2 ^ 0 < z.toRat.2 * 2 ^ 0
    simp only [Nat.pow_zero, Nat.mul_one]
    have ha := congrArg Int.natAbs hz_grid
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha
    have hmz_lt50 : mz.natAbs < 2 ^ 50 :=
      Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hmz_bounds.2 (by decide : 78541 * 2 ^ 50 ≤ 2 ^ 50 * 100000))
    have hlt : mz.natAbs * z.toRat.2 < 2 ^ 50 * z.toRat.2 :=
      Nat.mul_lt_mul_of_pos_right hmz_lt50 (den_pos z hz_fin)
    rw [← ha] at hlt
    exact Nat.lt_of_mul_lt_mul_right (by simpa only [Nat.mul_comm] using hlt)
  have hp_lt_z : p.expField < z.expField := Nat.lt_of_le_of_lt (Nat.le_of_eq hp_exp) (Nat.lt_of_lt_of_le (by decide : 991 < 1004) hz_exp_ge)
  have hp_mag_le : p.magnitude ≤ z.magnitude := by
    by_cases h : p.magnitude ≤ z.magnitude
    · exact h
    · exfalso; have hle := expField_le_of_mag_le z p (Nat.le_of_lt (Nat.not_le.mp h))
      exact Nat.not_lt.mpr hle hp_lt_z
  -- Relate `muladd_float (neg_float fn) pio2_1t_c a` to `add_float a p` (exact rational equality)
  have hfma_add_rat : ∀ (a : F64), a.isfinite = true →
      let r1 := muladd_float (neg_float fn) pio2_1t_c a
      let r2 := add_float a p
      r1.isfinite = r2.isfinite ∧ r1.toRat = r2.toRat ∧ r1.expField = r2.expField := by
    intro a ha
    have hnf : fn.neg.isfinite = true := by rw [DivisionZero.neg_finite .f64]; exact hfn
    have hnr := RemainderSigned.neg_toRat .f64 fn hfn
    rw [neg_float_eq, muladd_float_eq fn.neg pio2_1t_c a hnf pio2_1t_props.1 ha, add_float_eq a p ha hp]
    rw [hnr, hfn_val, pio2_1t_props.2]
    dsimp only
    let N1 : Int := -(nv * (2 ^ 50 : Nat)) * 4701928774853425 * (a.toRat.2 : Int) +
      a.toRat.1 * ((2 ^ 50 * 2 ^ 86 : Nat) : Int)
    let D1 : Nat := 2 ^ 50 * 2 ^ 86 * a.toRat.2
    let N2 : Int := a.toRat.1 * (p.toRat.2 : Int) + p.toRat.1 * (a.toRat.2 : Int)
    let D2 : Nat := a.toRat.2 * p.toRat.2
    have hN : N1 = N2 * (2 ^ 52 : Nat) := by
      dsimp only [N1, N2]
      rw [hp_d, Int.add_mul]
      have s1 : a.toRat.1 * (2 ^ 84 : Nat) * (2 ^ 52 : Nat) = a.toRat.1 * ((2 ^ 50 * 2 ^ 86 : Nat) : Int) := by
        rw [Int.mul_assoc, ← Int.natCast_mul, show 2 ^ 84 * 2 ^ 52 = 2 ^ 50 * 2 ^ 86 by decide]
      have s2 : p.toRat.1 * (a.toRat.2 : Int) * (2 ^ 52 : Nat) =
          -(nv * (2 ^ 50 : Nat)) * 4701928774853425 * (a.toRat.2 : Int) := by
        have hp52 : p.toRat.1 * (2 ^ 52 : Nat) = -(nv * (2 ^ 50 : Nat)) * 4701928774853425 := by
          rw [show ((2 ^ 52 : Nat) : Int) = 4 * (2 ^ 50 : Nat) by decide, ← Int.mul_assoc, hp_n]
          simp only [Int.neg_mul]; congr 1; ac_rfl
        calc
          p.toRat.1 * (a.toRat.2 : Int) * (2 ^ 52 : Nat) = p.toRat.1 * (2 ^ 52 : Nat) * (a.toRat.2 : Int) := by ac_rfl
          _ = -(nv * (2 ^ 50 : Nat)) * 4701928774853425 * (a.toRat.2 : Int) := by rw [hp52]
      rw [s1, s2, Int.add_comm]
    have hD : D1 = D2 * 2 ^ 52 := by
      dsimp only [D1, D2]
      rw [hp_d, show 2 ^ 50 * 2 ^ 86 = 2 ^ 84 * 2 ^ 52 by decide]; ac_rfl
    have hD_pos : 0 < D2 := Nat.mul_pos (den_pos a ha) (den_pos p hp)
    change (Fl.roundRat N1 D1 _ : F64).isfinite = (Fl.roundRat N2 D2 _ : F64).isfinite ∧
      (Fl.roundRat N1 D1 _ : F64).toRat = (Fl.roundRat N2 D2 _ : F64).toRat ∧
      (Fl.roundRat N1 D1 _ : F64).expField = (Fl.roundRat N2 D2 _ : F64).expField
    rw [hN, hD, roundRat_common_factor N2 D2 (2 ^ 52) _ hD_pos (by decide)]
    by_cases h0 : N2 = 0
    · rw [h0]; simp [Fl.roundRat, Nat.ne_of_gt hD_pos]
      cases (fn.neg.signbit ^^ pio2_1t_c.signbit) && a.signbit <;> cases a.signbit && p.signbit <;> decide
    · have heq : (Fl.roundRat N2 D2 (((fn.neg.signbit ^^ pio2_1t_c.signbit) && a.signbit)) : F64) =
          Fl.roundRat N2 D2 (a.signbit && p.signbit) := by
        simp only [Fl.roundRat, beq_iff_eq, Nat.ne_of_gt hD_pos, h0, ite_false]
      rw [heq]; exact ⟨rfl, rfl, rfl⟩
  -- Since `z + p ≠ 0`, `y1 = muladd (-fn) pio2_1t z = add_float z p` BIT-FOR-BIT!
  generalize hy1'_def : add_float z p = y1'
  have hy1_eq : y1 = y1' := by
    have hnf : fn.neg.isfinite = true := by rw [DivisionZero.neg_finite .f64]; exact hfn
    have hnr := RemainderSigned.neg_toRat .f64 fn hfn
    rw [← hy1_def, ← hy1'_def]
    rw [neg_float_eq, muladd_float_eq fn.neg pio2_1t_c z hnf pio2_1t_props.1 hz_fin, add_float_eq z p hz_fin hp]
    rw [hnr, hfn_val, pio2_1t_props.2]; dsimp only
    let N2 : Int := z.toRat.1 * (p.toRat.2 : Int) + p.toRat.1 * (z.toRat.2 : Int)
    let D2 : Nat := z.toRat.2 * p.toRat.2
    have hN : -(nv * (2 ^ 50 : Nat)) * 4701928774853425 * (z.toRat.2 : Int) +
        z.toRat.1 * ((2 ^ 50 * 2 ^ 86 : Nat) : Int) = N2 * (2 ^ 52 : Nat) := by
      dsimp only [N2]
      rw [hp_d, Int.add_mul]
      have s1 : z.toRat.1 * (2 ^ 84 : Nat) * (2 ^ 52 : Nat) = z.toRat.1 * ((2 ^ 50 * 2 ^ 86 : Nat) : Int) := by
        rw [Int.mul_assoc, ← Int.natCast_mul, show 2 ^ 84 * 2 ^ 52 = 2 ^ 50 * 2 ^ 86 by decide]
      have s2 : p.toRat.1 * (z.toRat.2 : Int) * (2 ^ 52 : Nat) =
          -(nv * (2 ^ 50 : Nat)) * 4701928774853425 * (z.toRat.2 : Int) := by
        have hp52 : p.toRat.1 * (2 ^ 52 : Nat) = -(nv * (2 ^ 50 : Nat)) * 4701928774853425 := by
          rw [show ((2 ^ 52 : Nat) : Int) = 4 * (2 ^ 50 : Nat) by decide, ← Int.mul_assoc, hp_n]
          simp only [Int.neg_mul]; congr 1; ac_rfl
        calc
          p.toRat.1 * (z.toRat.2 : Int) * (2 ^ 52 : Nat) = p.toRat.1 * (2 ^ 52 : Nat) * (z.toRat.2 : Int) := by ac_rfl
          _ = -(nv * (2 ^ 50 : Nat)) * 4701928774853425 * (z.toRat.2 : Int) := by rw [hp52]
      rw [s1, s2, Int.add_comm]
    have hD : 2 ^ 50 * 2 ^ 86 * z.toRat.2 = D2 * 2 ^ 52 := by
      dsimp only [D2]
      rw [hp_d, show 2 ^ 50 * 2 ^ 86 = 2 ^ 84 * 2 ^ 52 by decide]; ac_rfl
    have hN_ne : N2 ≠ 0 := by
      intro h0
      have h04 : N2 * 4 = 0 := by rw [h0, Int.zero_mul]
      dsimp only [N2] at h04
      rw [hp_d, Int.add_mul, Int.mul_assoc, show ((2 ^ 84 : Nat) : Int) * 4 = (2 ^ 86 : Nat) by decide,
        Int.mul_right_comm p.toRat.1, hp_n] at h04
      have h1 : z.toRat.1 * (2 ^ 86 : Nat) = nv * 4701928774853425 * (z.toRat.2 : Int) := by
        rw [Int.neg_mul, Int.neg_mul, ← Int.sub_eq_add_neg] at h04
        exact Int.sub_eq_zero.mp h04
      have h2 : z.toRat.1 * (2 ^ 86 : Nat) = mz * (2 ^ 36 : Nat) * (z.toRat.2 : Int) := by
        rw [show (2 ^ 86 : Nat) = 2 ^ 50 * 2 ^ 36 by rw [← Nat.pow_add], Int.natCast_mul, ← Int.mul_assoc, hz_grid]
        ac_rfl
      have h3 : mz * (2 ^ 36 : Nat) = nv * 4701928774853425 :=
        Int.eq_of_mul_eq_mul_right (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (den_pos z hz_fin))) (h2.symm.trans h1)
      have ha := congrArg Int.natAbs h3
      simp only [Int.natAbs_mul, Int.natAbs_natCast, show (4701928774853425 : Int).natAbs = 4701928774853425 by decide, hn_abs] at ha
      have hlt : 4 * 4701928774853425 < 2 ^ 31 * 2 ^ 36 := by decide
      have hle : 2 ^ 31 * 2 ^ 36 ≤ mz.natAbs * 2 ^ 36 :=
        Nat.mul_le_mul_right (2 ^ 36) (Nat.le_of_lt hmz_bounds.1)
      exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hle) ha
    have hD_pos : 0 < D2 := Nat.mul_pos (den_pos z hz_fin) (den_pos p hp)
    rw [hN, hD, roundRat_common_factor N2 D2 (2 ^ 52) _ hD_pos (by decide)]
    change (Fl.roundRat N2 D2 _ : F64) = Fl.roundRat N2 D2 _
    simp only [Fl.roundRat, beq_iff_eq, Nat.ne_of_gt hD_pos, hN_ne, ite_false]
  -- Apply `fastTwoSum_exact z p`!
  have hfts := fastTwoSum_exact z p hz_fin hp (Nat.le_trans (by decide : 100 ≤ 1004) hz_exp_ge)
    (Nat.le_trans (Nat.le_of_lt hz_exp_lt) (by decide : 1023 ≤ 2000)) hp_mag_le
  generalize hy2'_def : add_float t p = y2'
  have hy1'_fin : y1'.isfinite = true := by rw [← hy1'_def]; exact hfts.1
  have hy1_fin : y1.isfinite = true := by rw [hy1_eq]; exact hy1'_fin
  have ht_fin : t.isfinite = true := by rw [← ht_def, hy1_eq, ← hy1'_def]; exact hfts.2.1
  have hy2_rel := hfma_add_rat t ht_fin
  rw [hy2_def, hy2'_def] at hy2_rel
  have hy2'_fin : y2'.isfinite = true := by rw [← hy2'_def, ← ht_def, hy1_eq, ← hy1'_def]; exact hfts.2.2.1
  have hy2_fin : y2.isfinite = true := hy2_rel.1.trans hy2'_fin
  -- Exact identity: `y1 + y2 = z + p`!
  have hsum_exact : (y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) * ((z.toRat.2 * p.toRat.2 : Nat) : Int) =
      (z.toRat.1 * (p.toRat.2 : Int) + p.toRat.1 * (z.toRat.2 : Int)) * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int) := by
    have h5 := hfts.2.2.2.2
    rw [hy1'_def, ← hy1_eq, ht_def, hy2'_def] at h5
    rw [hy2_rel.2.1]; exact h5
  -- Prove `y1.expField ≥ 1003` and `|y1| ≤ 7855/10000`
  have hz_plus_p : (z.toRat.1 * (p.toRat.2 : Int) + p.toRat.1 * (z.toRat.2 : Int)) * 4 =
      (mz * (2 ^ 36 : Nat) - nv * 4701928774853425) * (z.toRat.2 : Int) := by
    rw [hp_d, Int.add_mul, Int.mul_assoc, show ((2 ^ 84 : Nat) : Int) * 4 = (2 ^ 86 : Nat) by decide,
      Int.mul_right_comm p.toRat.1, hp_n]
    rw [show (2 ^ 86 : Nat) = 2 ^ 50 * 2 ^ 36 by rw [← Nat.pow_add], Int.natCast_mul, ← Int.mul_assoc, hz_grid]
    rw [Int.sub_mul (mz * (2 ^ 36 : Nat)), Int.sub_eq_add_neg, Int.neg_mul, Int.neg_mul]
    congr 1; ac_rfl
  let Nzp : Int := mz * (2 ^ 36 : Nat) - nv * 4701928774853425
  have hNzp_lo : 3 * 2 ^ 65 < Nzp.natAbs := by
    have h1 : (nv * 4701928774853425).natAbs = 4 * 4701928774853425 := by
      rw [Int.natAbs_mul, hn_abs]; rfl
    have h2 : (mz * (2 ^ 36 : Nat)).natAbs = mz.natAbs * 2 ^ 36 := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have htri := Int.natAbs_add_le Nzp (nv * 4701928774853425)
    rw [show Nzp + nv * 4701928774853425 = mz * (2 ^ 36 : Nat) from Int.sub_add_cancel _ _, h1, h2] at htri
    have hmz_lo' : 2 ^ 31 * 2 ^ 36 < mz.natAbs * 2 ^ 36 :=
      Nat.mul_lt_mul_of_pos_right hmz_bounds.1 (by decide)
    have hgap : 3 * 2 ^ 65 + 4 * 4701928774853425 < 2 ^ 31 * 2 ^ 36 := by decide
    have hcomb := Nat.lt_of_lt_of_le (Nat.lt_trans hgap hmz_lo') htri
    exact Nat.lt_of_add_lt_add_right hcomb
  have hNzp_hi : Nzp.natAbs * 100000 < 78545 * 2 ^ 86 := by
    have h1 : (nv * 4701928774853425).natAbs = 4 * 4701928774853425 := by
      rw [Int.natAbs_mul, hn_abs]; rfl
    have h2 : (mz * (2 ^ 36 : Nat)).natAbs = mz.natAbs * 2 ^ 36 := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have htri := Int.natAbs_sub_le (mz * (2 ^ 36 : Nat)) (nv * 4701928774853425)
    rw [h1, h2] at htri
    have hm := Nat.mul_le_mul_right 100000 htri
    rw [Nat.add_mul] at hm
    have hA : mz.natAbs * 2 ^ 36 * 100000 < 78541 * 2 ^ 86 := by
      have h' := Nat.mul_lt_mul_of_pos_right hmz_bounds.2 (by decide : 0 < 2 ^ 36)
      have hL : mz.natAbs * 2 ^ 36 * 100000 = mz.natAbs * 100000 * 2 ^ 36 := by ac_rfl
      have hR : 78541 * 2 ^ 50 * 2 ^ 36 = 78541 * 2 ^ 86 := by
        rw [Nat.mul_assoc, ← Nat.pow_add]
      rw [hL, ← hR]; exact h'
    have hB : 4 * 4701928774853425 * 100000 ≤ 4 * 2 ^ 86 := by decide
    have hsum := Nat.add_lt_add_of_lt_of_le hA hB
    rw [← Nat.add_mul 78541 4 (2 ^ 86)] at hsum
    exact Nat.lt_of_le_of_lt hm hsum
  have hy1_rr : y1 = Fl.roundRat (Nzp * (z.toRat.2 : Int)) (z.toRat.2 * 2 ^ 86) (z.signbit && p.signbit) := by
    rw [hy1_eq, ← hy1'_def, add_float_eq z p hz_fin hp]
    rw [← roundRat_common_factor (z.toRat.1 * (p.toRat.2 : Int) + p.toRat.1 * (z.toRat.2 : Int))
      (z.toRat.2 * p.toRat.2) 4 (z.signbit && p.signbit) (Nat.mul_pos (den_pos z hz_fin) (den_pos p hp)) (by decide)]
    rw [show ((4 : Nat) : Int) = 4 from rfl, hz_plus_p, hp_d, Nat.mul_assoc, show 2 ^ 84 * 4 = 2 ^ 86 by decide]
  have hy1_err := round64_err_int (Nzp * (z.toRat.2 : Int)) (z.toRat.2 * 2 ^ 86)
    (z.signbit && p.signbit) 0
    (Nat.mul_pos (den_pos z hz_fin) (by decide)) (by decide) (by decide)
    (by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      simp only [show (-(0 : Int)).toNat = 0 by decide, show (0 : Int).toNat = 0 by decide, Nat.pow_zero, Nat.mul_one]
      have hNzp_lt86 : Nzp.natAbs < 2 ^ 86 :=
        Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hNzp_hi (by decide : 78545 * 2 ^ 86 ≤ 2 ^ 86 * 100000))
      have := Nat.mul_lt_mul_of_pos_right hNzp_lt86 (den_pos z hz_fin)
      simpa only [Nat.mul_comm] using this)
  rw [← hy1_rr] at hy1_err
  have hy1_err_s : (y1.toRat.1 * (2 ^ 86 : Nat) - Nzp * (y1.toRat.2 : Int)).natAbs * 2 ^ 54 ≤
      y1.toRat.2 * 2 ^ 86 := by
    have h := hy1_err.2
    simp only [show (54 - (0 : Int)).toNat = 54 by decide, show ((0 : Int) - 54).toNat = 0 by decide,
      Nat.pow_zero, Nat.mul_one] at h
    have hL : (y1.toRat.1 * ((z.toRat.2 * 2 ^ 86 : Nat) : Int) - Nzp * (z.toRat.2 : Int) * (y1.toRat.2 : Int)).natAbs =
        (y1.toRat.1 * (2 ^ 86 : Nat) - Nzp * (y1.toRat.2 : Int)).natAbs * z.toRat.2 := by
      have : y1.toRat.1 * ((z.toRat.2 * 2 ^ 86 : Nat) : Int) - Nzp * (z.toRat.2 : Int) * (y1.toRat.2 : Int) =
          (y1.toRat.1 * (2 ^ 86 : Nat) - Nzp * (y1.toRat.2 : Int)) * (z.toRat.2 : Int) := by
        rw [Int.natCast_mul, Int.sub_mul (y1.toRat.1 * (2 ^ 86 : Nat))]; congr 1 <;> ac_rfl
      rw [this, Int.natAbs_mul, Int.natAbs_natCast]
    rw [hL] at h
    have hA : (y1.toRat.1 * (2 ^ 86 : Nat) - Nzp * (y1.toRat.2 : Int)).natAbs * z.toRat.2 * 2 ^ 54 =
        ((y1.toRat.1 * (2 ^ 86 : Nat) - Nzp * (y1.toRat.2 : Int)).natAbs * 2 ^ 54) * z.toRat.2 := by ac_rfl
    have hB : z.toRat.2 * 2 ^ 86 * y1.toRat.2 = (y1.toRat.2 * 2 ^ 86) * z.toRat.2 := by ac_rfl
    rw [hA, hB] at h
    exact Nat.le_of_mul_le_mul_right h (den_pos z hz_fin)
  have hy1_le_7855 : y1.toRat.1.natAbs * 10000 ≤ 7855 * y1.toRat.2 := by
    have htri := Int.natAbs_add_le (y1.toRat.1 * (2 ^ 86 : Nat) - Nzp * (y1.toRat.2 : Int)) (Nzp * (y1.toRat.2 : Int))
    simp only [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast] at htri
    have h1 := Nat.mul_le_mul_right (100000 * 2 ^ 54) htri
    rw [Nat.add_mul] at h1
    have hA : (y1.toRat.1 * (2 ^ 86 : Nat) - Nzp * (y1.toRat.2 : Int)).natAbs * (100000 * 2 ^ 54) ≤
        100000 * y1.toRat.2 * 2 ^ 86 := by
      have := Nat.mul_le_mul_right 100000 hy1_err_s
      calc
        _ = (y1.toRat.1 * (2 ^ 86 : Nat) - Nzp * (y1.toRat.2 : Int)).natAbs * 2 ^ 54 * 100000 := by ac_rfl
        _ ≤ y1.toRat.2 * 2 ^ 86 * 100000 := this
        _ = 100000 * y1.toRat.2 * 2 ^ 86 := by ac_rfl
    have hB : Nzp.natAbs * y1.toRat.2 * (100000 * 2 ^ 54) ≤ 78545 * y1.toRat.2 * 2 ^ 140 := by
      have := Nat.mul_le_mul_right (y1.toRat.2 * 2 ^ 54) (Nat.le_of_lt hNzp_hi)
      calc
        _ = Nzp.natAbs * 100000 * (y1.toRat.2 * 2 ^ 54) := by ac_rfl
        _ ≤ 78545 * 2 ^ 86 * (y1.toRat.2 * 2 ^ 54) := this
        _ = 78545 * y1.toRat.2 * 2 ^ 140 := by rw [show (140 : Nat) = 86 + 54 by decide, Nat.pow_add]; ac_rfl
    have hsum : y1.toRat.1.natAbs * 10000 * (10 * 2 ^ 140) ≤ 7855 * y1.toRat.2 * (10 * 2 ^ 140) := by
      have hL : y1.toRat.1.natAbs * 2 ^ 86 * (100000 * 2 ^ 54) = y1.toRat.1.natAbs * 10000 * (10 * 2 ^ 140) := by
        rw [show (140 : Nat) = 86 + 54 by decide, Nat.pow_add, show 100000 = 10000 * 10 by decide]; ac_rfl
      rw [hL] at h1
      have hC : 100000 * 2 ^ 86 + 78545 * 2 ^ 140 ≤ 78550 * 2 ^ 140 := by decide
      have := Nat.mul_le_mul_right y1.toRat.2 hC
      rw [Nat.add_mul] at this
      calc
        y1.toRat.1.natAbs * 10000 * (10 * 2 ^ 140) ≤ 100000 * y1.toRat.2 * 2 ^ 86 + 78545 * y1.toRat.2 * 2 ^ 140 :=
          Nat.le_trans h1 (Nat.add_le_add hA hB)
        _ = 100000 * 2 ^ 86 * y1.toRat.2 + 78545 * 2 ^ 140 * y1.toRat.2 := by
            rw [Nat.mul_right_comm 100000 y1.toRat.2 (2 ^ 86), Nat.mul_right_comm 78545 y1.toRat.2 (2 ^ 140)]
        _ ≤ 78550 * 2 ^ 140 * y1.toRat.2 := this
        _ = 7855 * y1.toRat.2 * (10 * 2 ^ 140) := by rw [show 78550 = 7855 * 10 by decide]; ac_rfl
    exact Nat.le_of_mul_le_mul_right hsum (by decide)
  -- `|y1| > 2^(-20)` -> `y1 ≠ 0` and `|y2| * 2^40 ≤ |y1|`!
  have hy1_ge_20 : y1.toRat.2 * 2 ^ 66 ≤ y1.toRat.1.natAbs * 2 ^ 86 := by
    have htri := Int.natAbs_add_le (Nzp * (y1.toRat.2 : Int) - y1.toRat.1 * (2 ^ 86 : Nat)) (y1.toRat.1 * (2 ^ 86 : Nat))
    have hsym : (Nzp * (y1.toRat.2 : Int) - y1.toRat.1 * (2 ^ 86 : Nat)).natAbs =
        (y1.toRat.1 * (2 ^ 86 : Nat) - Nzp * (y1.toRat.2 : Int)).natAbs := by
      rw [← Int.natAbs_neg, Int.neg_sub]
    simp only [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast, hsym] at htri
    have h1 := Nat.mul_le_mul_right (2 ^ 54) htri
    rw [Nat.add_mul] at h1
    have hN1 : y1.toRat.2 * (3 * 2 ^ 119) ≤ Nzp.natAbs * y1.toRat.2 * 2 ^ 54 := by
      have := Nat.mul_le_mul_right (y1.toRat.2 * 2 ^ 54) (Nat.le_of_lt hNzp_lo)
      calc
        y1.toRat.2 * (3 * 2 ^ 119) = (3 * 2 ^ 65) * (y1.toRat.2 * 2 ^ 54) := by
          rw [show (119 : Nat) = 65 + 54 by decide, Nat.pow_add]; ac_rfl
        _ ≤ Nzp.natAbs * (y1.toRat.2 * 2 ^ 54) := this
        _ = Nzp.natAbs * y1.toRat.2 * 2 ^ 54 := by ac_rfl
    have hgap : y1.toRat.2 * 2 ^ 86 + y1.toRat.2 * 2 ^ 120 ≤ y1.toRat.2 * (3 * 2 ^ 119) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by decide)
    have h2 : y1.toRat.2 * 2 ^ 120 ≤ y1.toRat.1.natAbs * 2 ^ 86 * 2 ^ 54 :=
      Nat.le_of_add_le_add_left (Nat.le_trans hgap (Nat.le_trans hN1 (Nat.le_trans h1 (Nat.add_le_add_right hy1_err_s _))))
    rw [show (120 : Nat) = 66 + 54 by decide, Nat.pow_add, ← Nat.mul_assoc] at h2
    exact Nat.le_of_mul_le_mul_right h2 (Nat.two_pow_pos 54)
  have hy1_ne0 : y1.toRat.1 ≠ 0 := by
    intro h0; rw [h0] at hy1_ge_20; simp only [Int.natAbs_zero, Nat.zero_mul] at hy1_ge_20
    exact Nat.not_lt.mpr hy1_ge_20 (Nat.mul_pos (den_pos y1 hy1_fin) (by decide))
  have hy2_ratio : y2.toRat.1.natAbs * 2 ^ 40 * y1.toRat.2 ≤ y1.toRat.1.natAbs * y2.toRat.2 := by
    have hpn_fin : p.neg.isfinite = true := by rw [DivisionZero.neg_finite .f64]; exact hp
    have hpn_mag : p.neg.magnitude = p.magnitude := by
      rw [NaNEncoding.magnitude_parts, NaNEncoding.magnitude_parts,
        (DivisionZero.neg_fields .f64 p).1, (DivisionZero.neg_fields .f64 p).2.1]
    have hpn_neg : p.neg.neg = p := f64_neg_neg p
    have hy1_sub : sub_float z p.neg = y1 := by
      rw [hy1_eq, ← hy1'_def]; unfold sub_float jlSubFloat floatSub add_float jlAddFloat
      simp only [DivisionZero.finite_not_nan z hz_fin, DivisionZero.finite_not_nan p.neg hpn_fin,
        Bool.false_eq_true, ite_false, hpn_neg]
    have hy1_exp : 1003 ≤ y1.expField := by
      apply expField_ge_of_rat_ge y1 1003 hy1_fin (by decide)
      change y1.toRat.2 * 1 ≤ y1.toRat.1.natAbs * 2 ^ 20
      rw [Nat.mul_one]
      have hpow : 2 ^ 86 = 2 ^ 20 * 2 ^ 66 := by rw [← Nat.pow_add]
      rw [hpow, ← Nat.mul_assoc] at hy1_ge_20
      exact Nat.le_of_mul_le_mul_right hy1_ge_20 (Nat.two_pow_pos 66)
    have hfts_r := fastTwoSum_sub_exact_and_ratio z p.neg hz_fin hpn_fin
      (Nat.le_trans (by decide : 100 ≤ 1004) hz_exp_ge)
      (Nat.le_trans (Nat.le_of_lt hz_exp_lt) (by decide : 1023 ≤ 2000))
      (by rw [hpn_mag]; exact hp_mag_le) (by rw [hy1_sub]; exact Nat.le_trans (by decide : 100 ≤ 1003) hy1_exp)
    have hy2_sub : sub_float t p.neg = y2' := by
      rw [← hy2'_def]; unfold sub_float jlSubFloat floatSub add_float jlAddFloat
      simp only [DivisionZero.finite_not_nan t ht_fin, DivisionZero.finite_not_nan p.neg hpn_fin,
        Bool.false_eq_true, ite_false, hpn_neg]
    have h4 := hfts_r.2.2.2.1
    rw [hy1_sub, ht_def, hy2_sub, ← hy2_rel.2.1] at h4
    exact h4
  -- Accuracy: `y1 + y2 = z + p = x - n * (pio2_1 + pio2_1t)`, and `|n * (pio2_1 + pio2_1t - Pio2CW)| ≤ 4 * 321672844298539761664 / 2^156 < 2^(-65)`!
  have hacc : ((y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) *
        ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
      (x.toRat.1 * (2 ^ 156 : Nat) - nv * (Pio2CW_num : Int) * (x.toRat.2 : Int)) *
        ((y1.toRat.2 * y2.toRat.2 : Nat) : Int)).natAbs * 2 ^ 65 ≤
      x.toRat.2 * y1.toRat.2 * y2.toRat.2 * 2 ^ 156 := by
    have hsum2 : (y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) * (2 ^ 86 : Nat) =
        Nzp * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int) := by
      have h4 := congrArg (· * 4) hsum_exact
      rw [hp_d] at h4
      have hR4 : (z.toRat.1 * (p.toRat.2 : Int) + p.toRat.1 * (z.toRat.2 : Int)) * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int) * 4 =
          Nzp * (z.toRat.2 : Int) * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int) := by
        calc
          _ = (z.toRat.1 * (p.toRat.2 : Int) + p.toRat.1 * (z.toRat.2 : Int)) * 4 * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int) := by ac_rfl
          _ = Nzp * (z.toRat.2 : Int) * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int) := by rw [hz_plus_p]
      rw [hp_d] at hR4
      rw [hR4] at h4
      apply Int.eq_of_mul_eq_mul_right (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (den_pos z hz_fin)))
      calc
        (y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) * (2 ^ 86 : Nat) * (z.toRat.2 : Int) =
            (y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) * ((z.toRat.2 * 2 ^ 84 : Nat) : Int) * 4 := by
            rw [Int.natCast_mul, show ((2 ^ 86 : Nat) : Int) = (2 ^ 84 : Nat) * 4 by decide]; ac_rfl
        _ = Nzp * (z.toRat.2 : Int) * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int) := h4
        _ = Nzp * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int) * (z.toRat.2 : Int) := by ac_rfl
    have hx_156 : x.toRat.1 * (2 ^ 156 : Nat) = mx * (2 ^ 106 : Nat) * (x.toRat.2 : Int) := by
      rw [show (2 ^ 156 : Nat) = 2 ^ 50 * 2 ^ 106 by rw [← Nat.pow_add], Int.natCast_mul, ← Int.mul_assoc, hmx]; ac_rfl
    have hdiff : (y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
        (x.toRat.1 * (2 ^ 156 : Nat) - nv * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int) =
        nv * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat) - 4701928774853425 * (2 ^ 70 : Nat)) *
          ((x.toRat.2 * y1.toRat.2 * y2.toRat.2 : Nat) : Int) := by
      have hterm1 : (y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) =
          Nzp * (2 ^ 70 : Nat) * ((x.toRat.2 * y1.toRat.2 * y2.toRat.2 : Nat) : Int) := by
        rw [show (2 ^ 156 : Nat) = 2 ^ 86 * 2 ^ 70 by rw [← Nat.pow_add], Int.natCast_mul, Int.natCast_mul,
          Int.natCast_mul, Int.natCast_mul]
        calc
          (y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) *
              ((x.toRat.2 : Int) * ((2 ^ 86 : Nat) * (2 ^ 70 : Nat))) =
            ((y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) * (2 ^ 86 : Nat)) *
              ((x.toRat.2 : Int) * (2 ^ 70 : Nat)) := by ac_rfl
          _ = Nzp * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int) * ((x.toRat.2 : Int) * (2 ^ 70 : Nat)) := by rw [hsum2]
          _ = Nzp * (2 ^ 70 : Nat) * ((x.toRat.2 : Int) * (y1.toRat.2 : Int) * (y2.toRat.2 : Int)) := by
              rw [Int.natCast_mul]; ac_rfl
      have hterm2 : (x.toRat.1 * (2 ^ 156 : Nat) - nv * (Pio2CW_num : Int) * (x.toRat.2 : Int)) *
          ((y1.toRat.2 * y2.toRat.2 : Nat) : Int) =
          (mx * (2 ^ 106 : Nat) - nv * (Pio2CW_num : Int)) * ((x.toRat.2 * y1.toRat.2 * y2.toRat.2 : Nat) : Int) := by
        rw [hx_156, ← Int.sub_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]; ac_rfl
      rw [hterm1, hterm2, ← Int.sub_mul]
      congr 1
      dsimp only [Nzp, mz]
      simp only [Int.sub_mul, Int.mul_sub]
      have s1 : mx * (2 ^ 36 : Nat) * (2 ^ 70 : Nat) = mx * (2 ^ 106 : Nat) := by
        rw [Int.mul_assoc, ← Int.natCast_mul, show 2 ^ 36 * 2 ^ 70 = 2 ^ 106 by decide]
      have s2 : nv * 1686629713 * (2 ^ 20 : Nat) * (2 ^ 36 : Nat) * (2 ^ 70 : Nat) =
          nv * (1686629713 * (2 ^ 126 : Nat)) := by
        rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, ← Int.natCast_mul, ← Int.natCast_mul,
          show 2 ^ 20 * (2 ^ 36 * 2 ^ 70) = 2 ^ 126 by decide]
      have s3 : nv * 4701928774853425 * (2 ^ 70 : Nat) = nv * (4701928774853425 * (2 ^ 70 : Nat)) := by ac_rfl
      rw [s1, s2, s3]
      clear hp_d hp_n hp_r hfn_val hmx hmz_bounds hz_grid hsum_exact hz_plus_p hNzp_lo hNzp_hi hy1_rr hy1_err hy1_err_s hy1_le_7855 hy1_ge_20 hy2_ratio hsum2 hx_156 hterm1 hterm2
      omega
    rw [hdiff, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, hn_abs]
    have hconst : 4 * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat) - 4701928774853425 * (2 ^ 70 : Nat)).natAbs * 2 ^ 65 ≤ 2 ^ 156 := by
      decide
    calc
      4 * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat) - 4701928774853425 * (2 ^ 70 : Nat)).natAbs *
          (x.toRat.2 * y1.toRat.2 * y2.toRat.2) * 2 ^ 65 =
        (4 * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat) - 4701928774853425 * (2 ^ 70 : Nat)).natAbs * 2 ^ 65) *
          (x.toRat.2 * y1.toRat.2 * y2.toRat.2) := by ac_rfl
      _ ≤ 2 ^ 156 * (x.toRat.2 * y1.toRat.2 * y2.toRat.2) := Nat.mul_le_mul_right _ hconst
      _ = x.toRat.2 * y1.toRat.2 * y2.toRat.2 * 2 ^ 156 := by ac_rfl
  exact ⟨hy1_fin, hy2_fin, hy1_le_7855, fun h0 => absurd h0 hy1_ne0, hy2_ratio, hacc⟩

theorem codyWaite2cPio2_spec (x : F64) (hx : x.isfinite = true)
    (hlo : 0x401921fc ≤ (poshighword64 x).val)
    (hhi : (poshighword64 x).val ≤ 0x401c463b) :
    let pos := lt_float (zero_float .f64) x
    let (n, y) :=
      if pos then
        codyWaite2cPio2 (fun v : F64 => neg_float v)
          (fun (a b c : F64) => muladd_float a b c)
          x (Fl.ofBits 0x4010000000000000) (JInt.lit .i64 4)
      else
        codyWaite2cPio2 (fun v : F64 => neg_float v)
          (fun (a b c : F64) => muladd_float a b c)
          x (Fl.ofBits 0xc010000000000000) (JInt.lit .i64 (-4))
    n.val.natAbs = 4 ∧
    y.hi.isfinite = true ∧ y.lo.isfinite = true ∧
    y.hi.toRat.1.natAbs * 10000 ≤ 7855 * y.hi.toRat.2 ∧
    (y.hi.toRat.1 = 0 → y.lo.toRat.1 = 0) ∧
    y.lo.toRat.1.natAbs * 2 ^ 40 * y.hi.toRat.2 ≤ y.hi.toRat.1.natAbs * y.lo.toRat.2 ∧
    ((y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) *
        ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
      (x.toRat.1 * (2 ^ 156 : Nat) - n.val * (Pio2CW_num : Int) * (x.toRat.2 : Int)) *
        ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int)).natAbs * 2 ^ 65 ≤
      x.toRat.2 * y.hi.toRat.2 * y.lo.toRat.2 * 2 ^ 156 := by
  have hlo' : 0x401921fc ≤ x.magnitude / 2 ^ 32 :=
    Int.ofNat_le.mp (by rw [← poshighword64_val x]; exact hlo)
  have hhi' : x.magnitude / 2 ^ 32 ≤ 0x401c463b :=
    Int.ofNat_le.mp (by rw [← poshighword64_val x]; exact hhi)
  have hmag_lo : 0x401921fc * 2 ^ 32 ≤ x.magnitude :=
    Nat.le_trans (Nat.mul_le_mul_right (2 ^ 32) hlo') (Nat.div_mul_le_self x.magnitude (2 ^ 32))
  have hmag_hi : x.magnitude < 0x401c463c * 2 ^ 32 := by
    have hdm := Nat.div_add_mod x.magnitude (2 ^ 32)
    have hml := Nat.mod_lt x.magnitude (by decide : 0 < 2 ^ 32)
    have hm := Nat.mul_le_mul_left (2 ^ 32) hhi'
    have hstep : 2 ^ 32 * (x.magnitude / 2 ^ 32) + x.magnitude % 2 ^ 32 < 2 ^ 32 * 0x401c463b + 2 ^ 32 :=
      Nat.add_lt_add_of_le_of_lt hm hml
    rw [hdm] at hstep
    exact Nat.lt_of_lt_of_le hstep (by decide)
  clear hlo hhi hlo' hhi'
  have hx_ne0 : x.toRat.1 ≠ 0 := by
    have hx_exp : 1025 ≤ x.expField := by
      have : x.expField = x.magnitude / 2 ^ 52 := by
        unfold Fl.expField Fl.magnitude
        change (x.toBits / 2 ^ 52) % 2 ^ 11 = (x.toBits % 2 ^ 63) / 2 ^ 52
        have h63 : 2 ^ 63 = 2 ^ 52 * 2 ^ 11 := by decide
        rw [h63, Nat.mod_mul_right_div_self]
      omega
    have hge := rat_ge_of_expField_ge x 1025 hx (by decide) hx_exp
    have hd := den_pos x hx
    intro h0; rw [h0] at hge; simp at hge; omega
  have hz0_r1 : (zero_float .f64).toRat.1 = 0 := rfl
  have hz0_r2 : (0 : Int) < ((zero_float .f64).toRat.2 : Int) := Int.natCast_pos.mpr (den_pos _ (by decide))
  cases hpos : lt_float (zero_float .f64) x
  · simp only [Bool.false_eq_true, ite_false]
    have hxs : x.signbit = true := by
      cases hs : x.signbit
      · exfalso
        have hnn := (finite_numerator_sign x hx).1 hs
        have hlt := (lt_rat_iff (zero_float .f64) x (by decide) hx).mpr
          (by rw [hz0_r1, Int.zero_mul]; exact Int.mul_pos (by omega) hz0_r2)
        rw [hlt] at hpos; cases hpos
      · rfl
    have hcore := codyWaite2cPio2_core x (Fl.ofBits 0xc010000000000000) (Fl.ofBits 0x3df0b4611a626331) (-4)
      hx four_neg_props.1 four_pio2_1t_pos.1 hmag_lo hmag_hi (by decide)
      (by rw [four_neg_props.2]; decide) (Or.inr ⟨hxs, rfl⟩)
      (by rw [four_pio2_1t_pos.2.1]; decide) four_pio2_1t_pos.2.2
    exact ⟨by unfold codyWaite2cPio2; dsimp only; decide, hcore⟩
  · simp only [ite_true]
    have hxs : x.signbit = false := by
      have hlt := (lt_rat_iff (zero_float .f64) x (by decide) hx).mp hpos
      rw [hz0_r1, Int.zero_mul] at hlt
      cases hs : x.signbit
      · rfl
      · exfalso
        have hnp := (finite_numerator_sign x hx).2 hs
        have := Int.mul_nonpos_of_nonpos_of_nonneg hnp (Int.le_of_lt hz0_r2)
        omega
    have hcore := codyWaite2cPio2_core x (Fl.ofBits 0x4010000000000000) (Fl.ofBits 0xbdf0b4611a626331) 4
      hx four_pos_props.1 four_pio2_1t_neg.1 hmag_lo hmag_hi (by decide)
      (by rw [four_pos_props.2]; decide) (Or.inl ⟨hxs, rfl⟩)
      (by rw [four_pio2_1t_neg.2.1]; decide) four_pio2_1t_neg.2.2
    exact ⟨by unfold codyWaite2cPio2; dsimp only; decide, hcore⟩

/-! ## Branch 2: `codyWaiteExtPio2_spec` (all three Cody-Waite iterations) -/

theorem codyWaiteExtPio2_spec (x : F64) (hx : x.isfinite = true)
    (hdom : ((poshighword64 x).val = 0x401921fb ∧
        (Fl.ofBits 0x401921fb54442d18 : F64).magnitude ≤ x.magnitude) ∨
      (0x401c463c ≤ (poshighword64 x).val ∧ (poshighword64 x).val < 0x413921fb)) :
    let (n, y) := codyWaiteExtPio2 (fun h => shr_Int h (JInt.lit .i64 20)) x (poshighword64 x)
    4 ≤ n.val.natAbs ∧ n.val.natAbs ≤ 2 ^ 20 ∧
    y.hi.isfinite = true ∧ y.lo.isfinite = true ∧
    y.hi.toRat.1.natAbs * 10000 ≤ 7855 * y.hi.toRat.2 ∧
    (y.hi.toRat.1 = 0 → y.lo.toRat.1 = 0) ∧
    y.lo.toRat.1.natAbs * 2 ^ 40 * y.hi.toRat.2 ≤ y.hi.toRat.1.natAbs * y.lo.toRat.2 ∧
    ((y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) *
        ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
      (x.toRat.1 * (2 ^ 156 : Nat) - n.val * (Pio2CW_num : Int) * (x.toRat.2 : Int)) *
        ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int)).natAbs * 2 ^ 65 ≤
      x.toRat.2 * y.hi.toRat.2 * y.lo.toRat.2 * 2 ^ 156 := by
  have hxhp := poshighword64_val x
  rw [hxhp] at hdom
  clear hxhp
  have hmag_lo : 0x401921fb54442d18 ≤ x.magnitude := by
    rcases hdom with ⟨_, h⟩ | ⟨h1, _⟩
    · exact h
    · omega
  have hmag_hi : x.magnitude < 0x413921fb * 2 ^ 32 := by
    rcases hdom with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
  clear hdom
  have hx_exp_eq : x.expField = x.magnitude / 2 ^ 52 := by
    unfold Fl.expField Fl.magnitude
    change (x.toBits / 2 ^ 52) % 2 ^ 11 = (x.toBits % 2 ^ 63) / 2 ^ 52
    have h63 : 2 ^ 63 = 2 ^ 52 * 2 ^ 11 := by decide
    rw [h63, Nat.mod_mul_right_div_self]
  have hx_exp_lo : 1025 ≤ x.expField := by omega
  have hx_exp_hi : x.expField ≤ 1043 := by omega
  let J := x.expField
  have hJ_lo : 1025 ≤ J := hx_exp_lo
  have hJ_hi : J ≤ 1043 := hx_exp_hi
  have hx_scale_eq : decodedScale x = (J : Int) - 1075 := by
    unfold decodedScale; split
    · omega
    · change (x.expField : Int) - 1023 - 52 = (J : Int) - 1075; omega
  -- `x` lies on grid `2^(-50)` since `-50 ≤ decodedScale x`!
  let mx := signedMantissa x.signbit (decodedSignificand x * 2 ^ (decodedScale x + 50).toNat)
  have hmx : x.toRat.1 * (2 ^ 50 : Nat) = mx * (x.toRat.2 : Int) := by
    have h := toRat_on_coarser_scale x (-50) hx (by omega)
    simpa [show (-(-50 : Int)).toNat = 50 by decide, show (-50 : Int).toNat = 0 by decide] using h
  -- Exact magnitude bounds on `|x|`: `7074237752028440 / 2^50 ≤ |x| < 1647099` and `|x| < 2^(J - 1022)`!
  have hx_abs_lo : 7074237752028440 * x.toRat.2 ≤ x.toRat.1.natAbs * 2 ^ 50 := by
    have h := JuliaLean.Proofs.base.special.exp.RoundBound.magnitude_rat_le .f64 (Fl.ofBits 0x401921fb54442d18) x (by decide) hx hmag_lo
    have hr : (Fl.ofBits 0x401921fb54442d18 : F64).toRat = (7074237752028440, 2 ^ 50) := by decide +kernel
    rw [hr] at h; simpa using h
  have hx_abs_hi_dom : x.toRat.1.natAbs * 2 ^ 32 < 7074237751754752 * x.toRat.2 := by
    -- `x.magnitude < 0x413921fb00000000`, so `|x| ≤ 7074236338274303 / 2^32 < 7074237751754752 / 2^32`!
    have h1 : x.magnitude ≤ (Fl.ofBits 0x413921faffffffff : F64).magnitude := by
      change x.magnitude ≤ 0x413921faffffffff; omega
    have h2 := JuliaLean.Proofs.base.special.exp.RoundBound.magnitude_rat_le .f64 x (Fl.ofBits 0x413921faffffffff) hx (by decide) h1
    have hr : (Fl.ofBits 0x413921faffffffff : F64).toRat = (7074236338274303, 2 ^ 32) := by decide +kernel
    rw [hr] at h2
    dsimp only at h2
    rw [show (7074236338274303 : Int).natAbs = 7074236338274303 by decide] at h2
    have hdx := den_pos x hx
    omega
  have hx_abs_J : x.toRat.1.natAbs < x.toRat.2 * 2 ^ (J - 1022) := by
    have h := rat_lt_of_expField_lt x (J + 1) hx (by omega) (by omega)
    have h1 : (1023 - ((J + 1 : Nat) : Int)).toNat = 0 := by omega
    have h2 : (((J + 1 : Nat) : Int) - 1023).toNat = J - 1022 := by omega
    rw [h1, h2, Nat.pow_zero, Nat.mul_one] at h; exact h
  -- Step 1: `u = mul_float x twoOverPi_c` and `fn = round_Nearest_llvm u`
  generalize hu_def : mul_float x twoOverPi_c = u
  have hu_rr : u = Fl.roundRat (x.toRat.1 * 5734161139222659) (x.toRat.2 * 2 ^ 53)
      (x.signbit ^^ twoOverPi_c.signbit) := by
    rw [← hu_def, mul_float_eq x twoOverPi_c hx twoOverPi_props.1, twoOverPi_props.2]
  have hu_cap : (x.toRat.1 * 5734161139222659).natAbs * 2 ^ (-(20 : Int)).toNat <
      (x.toRat.2 * 2 ^ 53) * 2 ^ (20 : Int).toNat := by
    rw [Int.natAbs_mul, natAbs_ofLit]
    simp only [show (-(20 : Int)).toNat = 0 by decide, show (20 : Int).toNat = 20 by decide,
      Nat.pow_zero, Nat.mul_one]
    have h1 := Nat.mul_lt_mul_of_pos_right hx_abs_hi_dom (by decide : 0 < 5734161139222659)
    have h2 : 7074237751754752 * 5734161139222659 < 2 ^ 105 := by decide
    have h3 : x.toRat.1.natAbs * 5734161139222659 * 2 ^ 32 < x.toRat.2 * 2 ^ 105 := by
      calc
        x.toRat.1.natAbs * 5734161139222659 * 2 ^ 32 = x.toRat.1.natAbs * 2 ^ 32 * 5734161139222659 := by ac_rfl
        _ < 7074237751754752 * x.toRat.2 * 5734161139222659 := h1
        _ = (7074237751754752 * 5734161139222659) * x.toRat.2 := by ac_rfl
        _ < 2 ^ 105 * x.toRat.2 := Nat.mul_lt_mul_of_pos_right h2 (den_pos x hx)
        _ = x.toRat.2 * 2 ^ 105 := by ac_rfl
    rw [show (105 : Nat) = 73 + 32 by decide, Nat.pow_add, ← Nat.mul_assoc] at h3
    have h4 := Nat.lt_of_mul_lt_mul_right h3
    rw [show x.toRat.2 * 2 ^ 53 * 2 ^ 20 = x.toRat.2 * 2 ^ 73 by
      rw [Nat.mul_assoc, ← Nat.pow_add]]
    exact h4
  have hu_err := round64_err_int (x.toRat.1 * 5734161139222659) (x.toRat.2 * 2 ^ 53)
    (x.signbit ^^ twoOverPi_c.signbit) 20 (Nat.mul_pos (den_pos x hx) (by decide)) (by decide) (by decide) hu_cap
  rw [← hu_rr] at hu_err
  have hu_fin : u.isfinite = true := hu_err.1
  have hu_err_s : (u.toRat.1 * ((x.toRat.2 * 2 ^ 53 : Nat) : Int) -
      x.toRat.1 * 5734161139222659 * (u.toRat.2 : Int)).natAbs * 2 ^ 34 ≤
      x.toRat.2 * 2 ^ 53 * u.toRat.2 := by
    simpa [show (54 - (20 : Int)).toNat = 34 by decide, show ((20 : Int) - 54).toNat = 0 by decide] using hu_err.2
  -- Bound `|u|` below and above to bound `z = nearestInt u.toRat.1 u.toRat.2`!
  generalize hz_def : NearestInteger.nearestInt u.toRat.1 u.toRat.2 = z
  have hz_half := NearestInteger.nearestInt_half_error u.toRat.1 u.toRat.2 (den_pos u hu_fin)
  rw [hz_def] at hz_half
  -- `|z - x * twoOverPi| ≤ 1/2 + 2^(-34)`!
  have hz_vs_x : (z * ((x.toRat.2 * 2 ^ 53 : Nat) : Int) - x.toRat.1 * 5734161139222659).natAbs * 2 ^ 34 ≤
      (2 ^ 33 + 1) * (x.toRat.2 * 2 ^ 53) := by
    have htri := Int.natAbs_add_le
      ((z * (u.toRat.2 : Int) - u.toRat.1) * ((x.toRat.2 * 2 ^ 53 : Nat) : Int))
      (u.toRat.1 * ((x.toRat.2 * 2 ^ 53 : Nat) : Int) - x.toRat.1 * 5734161139222659 * (u.toRat.2 : Int))
    have hsum_id : (z * (u.toRat.2 : Int) - u.toRat.1) * ((x.toRat.2 * 2 ^ 53 : Nat) : Int) +
        (u.toRat.1 * ((x.toRat.2 * 2 ^ 53 : Nat) : Int) - x.toRat.1 * 5734161139222659 * (u.toRat.2 : Int)) =
        (z * ((x.toRat.2 * 2 ^ 53 : Nat) : Int) - x.toRat.1 * 5734161139222659) * (u.toRat.2 : Int) := by
      rw [Int.sub_mul, Int.sub_mul]; have : z * (u.toRat.2 : Int) * ((x.toRat.2 * 2 ^ 53 : Nat) : Int) =
        z * ((x.toRat.2 * 2 ^ 53 : Nat) : Int) * (u.toRat.2 : Int) := by ac_rfl
      rw [this]; omega
    rw [hsum_id, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at htri
    have h1 := Nat.mul_le_mul_right (2 ^ 34) htri
    rw [Nat.add_mul] at h1
    have hA : (z * (u.toRat.2 : Int) - u.toRat.1).natAbs * (x.toRat.2 * 2 ^ 53) * 2 ^ 34 ≤
        2 ^ 33 * (x.toRat.2 * 2 ^ 53) * u.toRat.2 := by
      have hhalf_abs : 2 * (z * (u.toRat.2 : Int) - u.toRat.1).natAbs ≤ u.toRat.2 := by omega
      have := Nat.mul_le_mul_right (2 ^ 33 * (x.toRat.2 * 2 ^ 53)) hhalf_abs
      calc
        (z * (u.toRat.2 : Int) - u.toRat.1).natAbs * (x.toRat.2 * 2 ^ 53) * 2 ^ 34 =
            2 * (z * (u.toRat.2 : Int) - u.toRat.1).natAbs * (2 ^ 33 * (x.toRat.2 * 2 ^ 53)) := by
            rw [show (2 ^ 34 : Nat) = 2 * 2 ^ 33 by decide]; ac_rfl
        _ ≤ u.toRat.2 * (2 ^ 33 * (x.toRat.2 * 2 ^ 53)) := this
        _ = 2 ^ 33 * (x.toRat.2 * 2 ^ 53) * u.toRat.2 := by ac_rfl
    have hcomb : (z * ((x.toRat.2 * 2 ^ 53 : Nat) : Int) - x.toRat.1 * 5734161139222659).natAbs * 2 ^ 34 * u.toRat.2 ≤
        (2 ^ 33 + 1) * (x.toRat.2 * 2 ^ 53) * u.toRat.2 := by
      have hL : (z * ((x.toRat.2 * 2 ^ 53 : Nat) : Int) - x.toRat.1 * 5734161139222659).natAbs * u.toRat.2 * 2 ^ 34 =
          (z * ((x.toRat.2 * 2 ^ 53 : Nat) : Int) - x.toRat.1 * 5734161139222659).natAbs * 2 ^ 34 * u.toRat.2 := by ac_rfl
      rw [hL] at h1
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]; omega
    exact Nat.le_of_mul_le_mul_right hcomb (den_pos u hu_fin)
  -- Hence `4 ≤ z.natAbs ≤ 2^20` and `z.natAbs ≤ 2^(J - 1022)`!
  have hz_lo : 4 ≤ z.natAbs := by
    have htri := Int.natAbs_add_le
      (z * ((x.toRat.2 * 2 ^ 53 : Nat) : Int))
      (x.toRat.1 * 5734161139222659 - z * ((x.toRat.2 * 2 ^ 53 : Nat) : Int))
    have hsym : (x.toRat.1 * 5734161139222659 - z * ((x.toRat.2 * 2 ^ 53 : Nat) : Int)).natAbs =
        (z * ((x.toRat.2 * 2 ^ 53 : Nat) : Int) - x.toRat.1 * 5734161139222659).natAbs := by
      rw [show x.toRat.1 * 5734161139222659 - z * ((x.toRat.2 * 2 ^ 53 : Nat) : Int) =
        -(z * ((x.toRat.2 * 2 ^ 53 : Nat) : Int) - x.toRat.1 * 5734161139222659) by omega, Int.natAbs_neg]
    simp only [Int.natAbs_mul, Int.natAbs_natCast, hsym] at htri
    have h1 := Nat.mul_le_mul_right (2 ^ 50 * 2 ^ 34) htri
    rw [Nat.add_mul] at h1
    have hA : 7074237752028440 * 5734161139222659 * 2 ^ 34 * x.toRat.2 ≤
        x.toRat.1.natAbs * 5734161139222659 * (2 ^ 50 * 2 ^ 34) := by
      have := Nat.mul_le_mul_right (5734161139222659 * 2 ^ 34) hx_abs_lo
      calc
        _ = 7074237752028440 * x.toRat.2 * (5734161139222659 * 2 ^ 34) := by ac_rfl
        _ ≤ x.toRat.1.natAbs * 2 ^ 50 * (5734161139222659 * 2 ^ 34) := this
        _ = x.toRat.1.natAbs * 5734161139222659 * (2 ^ 50 * 2 ^ 34) := by ac_rfl
    have hB : (z * ((x.toRat.2 * 2 ^ 53 : Nat) : Int) - x.toRat.1 * 5734161139222659).natAbs * (2 ^ 50 * 2 ^ 34) ≤
        (2 ^ 33 + 1) * 2 ^ 103 * x.toRat.2 := by
      have := Nat.mul_le_mul_right (2 ^ 50) hz_vs_x
      calc
        _ = (z * ((x.toRat.2 * 2 ^ 53 : Nat) : Int) - x.toRat.1 * 5734161139222659).natAbs * 2 ^ 34 * 2 ^ 50 := by ac_rfl
        _ ≤ (2 ^ 33 + 1) * (x.toRat.2 * 2 ^ 53) * 2 ^ 50 := this
        _ = (2 ^ 33 + 1) * 2 ^ 103 * x.toRat.2 := by
            rw [show (103 : Nat) = 53 + 50 by decide, Nat.pow_add]; ac_rfl
    have hconst : 3 * 2 ^ 137 + (2 ^ 33 + 1) * 2 ^ 103 < 7074237752028440 * 5734161139222659 * 2 ^ 34 := by decide
    have hgt : 3 * 2 ^ 137 * x.toRat.2 < z.natAbs * 2 ^ 137 * x.toRat.2 := by
      have hL : z.natAbs * (x.toRat.2 * 2 ^ 53) * (2 ^ 50 * 2 ^ 34) = z.natAbs * 2 ^ 137 * x.toRat.2 := by
        rw [show (137 : Nat) = 53 + 50 + 34 by decide, Nat.pow_add, Nat.pow_add]; ac_rfl
      rw [hL] at h1
      have := Nat.mul_lt_mul_of_pos_right hconst (den_pos x hx)
      rw [Nat.add_mul] at this; omega
    have := Nat.lt_of_mul_lt_mul_right hgt
    have := Nat.lt_of_mul_lt_mul_right this
    omega
  have hz_hi : z.natAbs ≤ 2 ^ 20 := by
    have htri := Int.natAbs_add_le
      (z * ((x.toRat.2 * 2 ^ 53 : Nat) : Int) - x.toRat.1 * 5734161139222659)
      (x.toRat.1 * 5734161139222659)
    simp only [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast] at htri
    have h1 := Nat.mul_le_mul_right (2 ^ 32 * 2 ^ 34) htri
    rw [Nat.add_mul] at h1
    have hA : (z * ((x.toRat.2 * 2 ^ 53 : Nat) : Int) - x.toRat.1 * 5734161139222659).natAbs * (2 ^ 32 * 2 ^ 34) ≤
        (2 ^ 33 + 1) * 2 ^ 85 * x.toRat.2 := by
      have := Nat.mul_le_mul_right (2 ^ 32) hz_vs_x
      calc
        _ = (z * ((x.toRat.2 * 2 ^ 53 : Nat) : Int) - x.toRat.1 * 5734161139222659).natAbs * 2 ^ 34 * 2 ^ 32 := by ac_rfl
        _ ≤ (2 ^ 33 + 1) * (x.toRat.2 * 2 ^ 53) * 2 ^ 32 := this
        _ = (2 ^ 33 + 1) * 2 ^ 85 * x.toRat.2 := by rw [show (85 : Nat) = 53 + 32 by decide, Nat.pow_add]; ac_rfl
    have hB : x.toRat.1.natAbs * 5734161139222659 * (2 ^ 32 * 2 ^ 34) <
        7074237751754752 * 5734161139222659 * 2 ^ 34 * x.toRat.2 := by
      have := Nat.mul_lt_mul_of_pos_right hx_abs_hi_dom (by decide : 0 < 5734161139222659 * 2 ^ 34)
      calc
        _ = x.toRat.1.natAbs * 2 ^ 32 * (5734161139222659 * 2 ^ 34) := by ac_rfl
        _ < 7074237751754752 * x.toRat.2 * (5734161139222659 * 2 ^ 34) := this
        _ = 7074237751754752 * 5734161139222659 * 2 ^ 34 * x.toRat.2 := by ac_rfl
    have hconst : (2 ^ 33 + 1) * 2 ^ 85 + 7074237751754752 * 5734161139222659 * 2 ^ 34 <
        (2 ^ 20 + 1) * 2 ^ 119 := by decide
    have hL : z.natAbs * (x.toRat.2 * 2 ^ 53) * (2 ^ 32 * 2 ^ 34) = z.natAbs * 2 ^ 119 * x.toRat.2 := by
      rw [show (119 : Nat) = 53 + 32 + 34 by decide, Nat.pow_add, Nat.pow_add]; ac_rfl
    rw [hL] at h1
    have hlt : z.natAbs * 2 ^ 119 * x.toRat.2 < (2 ^ 20 + 1) * 2 ^ 119 * x.toRat.2 := by
      have := Nat.mul_lt_mul_of_pos_right hconst (den_pos x hx)
      rw [Nat.add_mul] at this
      exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.add_le_add hA (Nat.le_of_lt hB))) this
    have := Nat.lt_of_mul_lt_mul_right hlt
    have := Nat.lt_of_mul_lt_mul_right this
    omega
  have hz_J : z.natAbs ≤ 2 ^ (J - 1022) := by
    have htri := Int.natAbs_add_le
      (z * ((x.toRat.2 * 2 ^ 53 : Nat) : Int) - x.toRat.1 * 5734161139222659)
      (x.toRat.1 * 5734161139222659)
    simp only [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast] at htri
    have h1 := Nat.mul_le_mul_right (2 ^ 34) htri
    rw [Nat.add_mul] at h1
    have hB : x.toRat.1.natAbs * 5734161139222659 * 2 ^ 34 <
        5734161139222659 * 2 ^ 34 * 2 ^ (J - 1022) * x.toRat.2 := by
      have := Nat.mul_lt_mul_of_pos_right hx_abs_J (by decide : 0 < 5734161139222659 * 2 ^ 34)
      calc
        _ = x.toRat.1.natAbs * (5734161139222659 * 2 ^ 34) := by ac_rfl
        _ < x.toRat.2 * 2 ^ (J - 1022) * (5734161139222659 * 2 ^ 34) := this
        _ = 5734161139222659 * 2 ^ 34 * 2 ^ (J - 1022) * x.toRat.2 := by ac_rfl
    have h2 : (2 ^ 33 + 1) * 2 ^ 53 + 5734161139222659 * 2 ^ 34 * 2 ^ (J - 1022) ≤
        2 ^ (J - 1022) * 2 ^ 87 := by
      have hge8 : 8 ≤ 2 ^ (J - 1022) := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ J - 1022 by omega)
        simpa using this
      have hc : (2 ^ 33 + 1) * 2 ^ 53 ≤ 8 * (2 ^ 87 - 5734161139222659 * 2 ^ 34) := by decide
      have hc2 : 5734161139222659 * 2 ^ 34 ≤ 2 ^ 87 := by decide
      have hmul := Nat.mul_le_mul_right (2 ^ 87 - 5734161139222659 * 2 ^ 34) hge8
      rw [Nat.mul_sub (2 ^ (J - 1022))] at hmul
      have hle_sub : (2 ^ 33 + 1) * 2 ^ 53 ≤ 2 ^ (J - 1022) * 2 ^ 87 - 2 ^ (J - 1022) * (5734161139222659 * 2 ^ 34) :=
        Nat.le_trans hc hmul
      have hsub_le : 2 ^ (J - 1022) * (5734161139222659 * 2 ^ 34) ≤ 2 ^ (J - 1022) * 2 ^ 87 :=
        Nat.mul_le_mul_left _ hc2
      have hcomm : 5734161139222659 * 2 ^ 34 * 2 ^ (J - 1022) = 2 ^ (J - 1022) * (5734161139222659 * 2 ^ 34) := by ac_rfl
      rw [hcomm]
      exact Nat.le_trans (Nat.add_le_add_right hle_sub _) (Nat.le_of_eq (Nat.sub_add_cancel hsub_le))
    have hL : z.natAbs * (x.toRat.2 * 2 ^ 53) * 2 ^ 34 = z.natAbs * 2 ^ 87 * x.toRat.2 := by
      rw [show (87 : Nat) = 53 + 34 by decide, Nat.pow_add]; ac_rfl
    have hA : (2 ^ 33 + 1) * (x.toRat.2 * 2 ^ 53) = (2 ^ 33 + 1) * 2 ^ 53 * x.toRat.2 := by ac_rfl
    rw [hL] at h1; rw [hA] at hz_vs_x
    have hlt : z.natAbs * 2 ^ 87 * x.toRat.2 < (2 ^ (J - 1022) + 1) * 2 ^ 87 * x.toRat.2 := by
      have := Nat.mul_le_mul_right x.toRat.2 h2
      rw [Nat.add_mul] at this
      have hadd1 : 2 ^ (J - 1022) * 2 ^ 87 * x.toRat.2 < (2 ^ (J - 1022) + 1) * 2 ^ 87 * x.toRat.2 := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
        exact Nat.lt_add_of_pos_right (Nat.mul_pos (by decide : 0 < 2 ^ 87) (den_pos x hx))
      exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add hz_vs_x (Nat.le_of_lt hB)) this)) hadd1
    have := Nat.lt_of_mul_lt_mul_right hlt
    have := Nat.lt_of_mul_lt_mul_right this
    omega
  -- `fn = round_Nearest_llvm u` is finite and exact integer `z`!
  generalize hfn_def : round_Nearest_llvm u = fn
  have hfn_ex := round_Nearest_llvm_int_exact u hu_fin (by rw [hz_def]; omega)
  rw [hfn_def, hz_def] at hfn_ex
  have hfn_fin : fn.isfinite = true := hfn_ex.1
  have hfn : fn.isfinite = true := hfn_fin
  have hfn_val : fn.toRat.1 = z * (fn.toRat.2 : Int) := hfn_ex.2.1
  have htrunc : (unsafe_trunc .i64 fn).val = z :=
    unsafe_trunc_i64_exact fn z hfn_fin hfn_val (by omega)
  -- Bound `|x - z * Pio2CW|` ≤ `0.78541` (and `|x - z * pio2_1|` ≤ `0.7855`)!
  -- Using `|z * 2^53 - x * 5734161139222659| ≤ (1/2 + 2^(-34)) * 2^53`, multiply by `Pio2CW`:
  -- `|5734161139222659 * Pio2CW / 2^53 - 1| < 2^(-53)`!
  have hx_sub_z_cw : (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)).natAbs * 100000 ≤
      78541 * (x.toRat.2 * 2 ^ 156) := by
    -- Identity: `(x * 2^156 - z * Pio2CW * x.2) * 2^53 = x * (2^209 - 5734161139222659 * Pio2CW) - (z * x.2 * 2^53 - x * 5734161139222659) * Pio2CW`
    have hid : (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * (2 ^ 53 : Nat) =
        x.toRat.1 * ((2 ^ 209 : Nat) - (5734161139222659 * Pio2CW_num : Nat)) -
        (z * ((x.toRat.2 * 2 ^ 53 : Nat) : Int) - x.toRat.1 * 5734161139222659) * (Pio2CW_num : Int) := by
      simp only [Int.sub_mul, Int.mul_sub, Int.natCast_mul]
      have s1 : x.toRat.1 * (2 ^ 156 : Nat) * (2 ^ 53 : Nat) = x.toRat.1 * (2 ^ 209 : Nat) := by
        rw [Int.mul_assoc, ← Int.natCast_mul, show 2 ^ 156 * 2 ^ 53 = 2 ^ 209 by decide]
      have s2 : z * (Pio2CW_num : Int) * (x.toRat.2 : Int) * (2 ^ 53 : Nat) =
          z * ((x.toRat.2 : Int) * (2 ^ 53 : Nat)) * (Pio2CW_num : Int) := by ac_rfl
      have s3 : x.toRat.1 * ((5734161139222659 : Nat) * (Pio2CW_num : Int)) =
          x.toRat.1 * 5734161139222659 * (Pio2CW_num : Int) := by ac_rfl
      rw [s1, s2, s3]; omega
    have htri := Int.natAbs_sub_le
      (x.toRat.1 * ((2 ^ 209 : Nat) - (5734161139222659 * Pio2CW_num : Nat)))
      ((z * ((x.toRat.2 * 2 ^ 53 : Nat) : Int) - x.toRat.1 * 5734161139222659) * (Pio2CW_num : Int))
    rw [← hid, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at htri
    have h1 := Nat.mul_le_mul_right (100000 * 2 ^ 34 * 2 ^ 32) htri
    rw [Nat.add_mul] at h1
    have hA : x.toRat.1.natAbs * ((2 ^ 209 : Nat) - (5734161139222659 * Pio2CW_num : Nat) : Int).natAbs * (100000 * 2 ^ 34 * 2 ^ 32) ≤
        7074237751754752 * ((2 ^ 209 : Nat) - (5734161139222659 * Pio2CW_num : Nat) : Int).natAbs * (100000 * 2 ^ 34) * x.toRat.2 := by
      have := Nat.mul_le_mul_right (((2 ^ 209 : Nat) - (5734161139222659 * Pio2CW_num : Nat) : Int).natAbs * (100000 * 2 ^ 34))
        (Nat.le_of_lt hx_abs_hi_dom)
      calc
        _ = x.toRat.1.natAbs * 2 ^ 32 * (((2 ^ 209 : Nat) - (5734161139222659 * Pio2CW_num : Nat) : Int).natAbs * (100000 * 2 ^ 34)) := by ac_rfl
        _ ≤ 7074237751754752 * x.toRat.2 * (((2 ^ 209 : Nat) - (5734161139222659 * Pio2CW_num : Nat) : Int).natAbs * (100000 * 2 ^ 34)) := this
        _ = _ := by ac_rfl
    have hB : (z * ((x.toRat.2 * 2 ^ 53 : Nat) : Int) - x.toRat.1 * 5734161139222659).natAbs * Pio2CW_num * (100000 * 2 ^ 34 * 2 ^ 32) ≤
        (2 ^ 33 + 1) * 2 ^ 53 * Pio2CW_num * (100000 * 2 ^ 32) * x.toRat.2 := by
      have := Nat.mul_le_mul_right (Pio2CW_num * (100000 * 2 ^ 32)) hz_vs_x
      calc
        _ = (z * ((x.toRat.2 * 2 ^ 53 : Nat) : Int) - x.toRat.1 * 5734161139222659).natAbs * 2 ^ 34 * (Pio2CW_num * (100000 * 2 ^ 32)) := by ac_rfl
        _ ≤ (2 ^ 33 + 1) * (x.toRat.2 * 2 ^ 53) * (Pio2CW_num * (100000 * 2 ^ 32)) := this
        _ = _ := by ac_rfl
    have hconst : 7074237751754752 * ((2 ^ 209 : Nat) - (5734161139222659 * Pio2CW_num : Nat) : Int).natAbs * (100000 * 2 ^ 34) +
        (2 ^ 33 + 1) * 2 ^ 53 * Pio2CW_num * (100000 * 2 ^ 32) ≤ 78541 * 2 ^ 156 * (2 ^ 53 * 2 ^ 34 * 2 ^ 32) := by decide
    have hcomb : (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)).natAbs * 100000 * (2 ^ 53 * 2 ^ 34 * 2 ^ 32) ≤
        78541 * (x.toRat.2 * 2 ^ 156) * (2 ^ 53 * 2 ^ 34 * 2 ^ 32) := by
      have hL : (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)).natAbs * 2 ^ 53 * (100000 * 2 ^ 34 * 2 ^ 32) =
          (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)).natAbs * 100000 * (2 ^ 53 * 2 ^ 34 * 2 ^ 32) := by ac_rfl
      rw [hL] at h1
      have hC := Nat.mul_le_mul_right x.toRat.2 hconst
      rw [Nat.add_mul] at hC
      calc
        _ ≤ _ := Nat.le_trans h1 (Nat.add_le_add hA hB)
        _ ≤ 78541 * 2 ^ 156 * (2 ^ 53 * 2 ^ 34 * 2 ^ 32) * x.toRat.2 := hC
        _ = 78541 * (x.toRat.2 * 2 ^ 156) * (2 ^ 53 * 2 ^ 34 * 2 ^ 32) := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hcomb (by decide)
  -- Step 2: `r0 = muladd_float (neg_float fn) pio2_1_c x` is 100% EXACT on grid `2^(-50)`!
  let mr0 : Int := mx - z * (1686629713 : Int) * (2 ^ 20 : Nat)
  have hmr0_bound : mr0.natAbs * 10000 < 7855 * 2 ^ 50 := by
    have hx_156 : x.toRat.1 * (2 ^ 156 : Nat) = mx * (2 ^ 106 : Nat) * (x.toRat.2 : Int) := by
      rw [show (2 ^ 156 : Nat) = 2 ^ 50 * 2 ^ 106 by rw [← Nat.pow_add], Int.natCast_mul, ← Int.mul_assoc, hmx]; ac_rfl
    have hdiff : x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int) =
        (mr0 * (2 ^ 106 : Nat) - z * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat))) * (x.toRat.2 : Int) := by
      rw [hx_156, ← Int.sub_mul]; congr 1
      have hs : z * 1686629713 * (2 ^ 20 : Nat) * (2 ^ 106 : Nat) = z * (1686629713 * (2 ^ 126 : Nat)) := by
        rw [Int.mul_assoc, Int.mul_assoc, ← Int.natCast_mul, show 2 ^ 20 * 2 ^ 106 = 2 ^ 126 by decide]
      change mx * (2 ^ 106 : Nat) - z * (Pio2CW_num : Int) =
        (mx - z * 1686629713 * (2 ^ 20 : Nat)) * (2 ^ 106 : Nat) - z * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat))
      rw [Int.sub_mul, Int.mul_sub, hs]; omega
    rw [hdiff, Int.natAbs_mul, Int.natAbs_natCast] at hx_sub_z_cw
    have h1 : (mr0 * (2 ^ 106 : Nat) - z * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat))).natAbs * 100000 ≤ 78541 * 2 ^ 156 := by
      have hA : (mr0 * (2 ^ 106 : Nat) - z * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat))).natAbs * x.toRat.2 * 100000 =
          (mr0 * (2 ^ 106 : Nat) - z * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat))).natAbs * 100000 * x.toRat.2 := by ac_rfl
      have hB : 78541 * (x.toRat.2 * 2 ^ 156) = (78541 * 2 ^ 156) * x.toRat.2 := by ac_rfl
      rw [hA, hB] at hx_sub_z_cw
      exact Nat.le_of_mul_le_mul_right hx_sub_z_cw (den_pos x hx)
    have htri := Int.natAbs_add_le
      (mr0 * (2 ^ 106 : Nat) - z * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat)))
      (z * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat)))
    simp only [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast] at htri
    have htail : z.natAbs * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat)).natAbs * 100000 ≤
        2 ^ 20 * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat)).natAbs * 100000 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hz_hi)
    have hconst : 78541 * 2 ^ 156 + 2 ^ 20 * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat)).natAbs * 100000 <
        78550 * 2 ^ 156 := by decide
    have h2 := Nat.mul_le_mul_right 100000 htri
    rw [Nat.add_mul] at h2
    have hL : mr0.natAbs * 2 ^ 106 * 100000 = mr0.natAbs * 10000 * (10 * 2 ^ 106) := by
      rw [show 100000 = 10000 * 10 by decide]; ac_rfl
    have hR : 78550 * 2 ^ 156 = 7855 * 2 ^ 50 * (10 * 2 ^ 106) := by decide
    rw [hL] at h2; rw [hR] at hconst
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_trans h2 (Nat.add_le_add h1 htail)) hconst)
  generalize hr0_def : muladd_float (neg_float fn) pio2_1_c x = r0
  have hr0_ex := muladd_sub_exact_from_grid fn pio2_1_c x z mx 1686629713 30 50
    hfn pio2_1_props.1 hx (by decide) (by decide) hfn_val pio2_1_props.2.2 hmx
    (by change mr0.natAbs < 2 ^ 53; omega)
  rw [hr0_def] at hr0_ex
  have hr0_fin : r0.isfinite = true := hr0_ex.1
  have hr0_grid : r0.toRat.1 * (2 ^ 50 : Nat) = mr0 * (r0.toRat.2 : Int) := hr0_ex.2
  -- Step 3: `w0 = mul_float fn pio2_1t_c`
  generalize hw0_def : mul_float fn pio2_1t_c = w0
  have hw0_rr : w0 = Fl.roundRat (fn.toRat.1 * 4701928774853425) (fn.toRat.2 * 2 ^ 86)
      (fn.signbit ^^ pio2_1t_c.signbit) := by
    rw [← hw0_def, mul_float_eq fn pio2_1t_c hfn pio2_1t_props.1, pio2_1t_props.2]
  -- `|fn * pio2_1t| < 2^(J - 1055)` (since `|z| ≤ 2^(J - 1022)` and `pio2_1t < 2^(-33)`)!
  have hw0_cap : (fn.toRat.1 * 4701928774853425).natAbs * 2 ^ (-((J : Int) - 1055)).toNat <
      (fn.toRat.2 * 2 ^ 86) * 2 ^ ((J : Int) - 1055).toNat := by
    rw [hfn_val, Int.mul_right_comm, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, natAbs_ofLit]
    have h1 : (-((J : Int) - 1055)).toNat = 1055 - J := by omega
    have h2 : ((J : Int) - 1055).toNat = 0 := by omega
    rw [h1, h2, Nat.pow_zero, Nat.mul_one]
    have hc : 4701928774853425 * 2 ^ 33 < 2 ^ 86 := by decide
    have hpow : 2 ^ (J - 1022) * 2 ^ (1055 - J) = 2 ^ 33 := by
      rw [← Nat.pow_add]; congr 1; omega
    have hmul := Nat.mul_le_mul_right (4701928774853425 * 2 ^ (1055 - J)) hz_J
    have hlt : z.natAbs * 4701928774853425 * 2 ^ (1055 - J) < 2 ^ 86 := by
      calc
        z.natAbs * 4701928774853425 * 2 ^ (1055 - J) = z.natAbs * (4701928774853425 * 2 ^ (1055 - J)) := by ac_rfl
        _ ≤ 2 ^ (J - 1022) * (4701928774853425 * 2 ^ (1055 - J)) := hmul
        _ = 4701928774853425 * (2 ^ (J - 1022) * 2 ^ (1055 - J)) := by ac_rfl
        _ = 4701928774853425 * 2 ^ 33 := by rw [hpow]
        _ < 2 ^ 86 := hc
    have := Nat.mul_lt_mul_of_pos_left hlt (den_pos fn hfn)
    calc
      z.natAbs * 4701928774853425 * fn.toRat.2 * 2 ^ (1055 - J) =
          fn.toRat.2 * (z.natAbs * 4701928774853425 * 2 ^ (1055 - J)) := by ac_rfl
      _ < fn.toRat.2 * 2 ^ 86 := this
  have hw0_err := round64_err_int (fn.toRat.1 * 4701928774853425) (fn.toRat.2 * 2 ^ 86)
    (fn.signbit ^^ pio2_1t_c.signbit) ((J : Int) - 1055)
    (Nat.mul_pos (den_pos fn hfn) (by decide)) (by omega) (by omega) hw0_cap
  rw [← hw0_rr] at hw0_err
  have hw0_fin : w0.isfinite = true := hw0_err.1
  have hw0_err_s : (w0.toRat.1 * (2 ^ 86 : Nat) - z * 4701928774853425 * (w0.toRat.2 : Int)).natAbs *
      2 ^ (1109 - J) ≤ w0.toRat.2 * 2 ^ 86 := by
    have h := hw0_err.2
    rw [hfn_val] at h
    have h1 : (54 - ((J : Int) - 1055)).toNat = 1109 - J := by omega
    have h2 : (((J : Int) - 1055) - 54).toNat = 0 := by omega
    rw [h1, h2, Nat.pow_zero, Nat.mul_one] at h
    have hL : (w0.toRat.1 * ((fn.toRat.2 * 2 ^ 86 : Nat) : Int) - z * (fn.toRat.2 : Int) * 4701928774853425 * (w0.toRat.2 : Int)).natAbs =
        (w0.toRat.1 * (2 ^ 86 : Nat) - z * 4701928774853425 * (w0.toRat.2 : Int)).natAbs * fn.toRat.2 := by
      have : w0.toRat.1 * ((fn.toRat.2 * 2 ^ 86 : Nat) : Int) - z * (fn.toRat.2 : Int) * 4701928774853425 * (w0.toRat.2 : Int) =
          (w0.toRat.1 * (2 ^ 86 : Nat) - z * 4701928774853425 * (w0.toRat.2 : Int)) * (fn.toRat.2 : Int) := by
        rw [Int.natCast_mul, Int.sub_mul]; congr 1 <;> ac_rfl
      rw [this, Int.natAbs_mul, Int.natAbs_natCast]
    rw [hL] at h
    have hA : (w0.toRat.1 * (2 ^ 86 : Nat) - z * 4701928774853425 * (w0.toRat.2 : Int)).natAbs * fn.toRat.2 * 2 ^ (1109 - J) =
        ((w0.toRat.1 * (2 ^ 86 : Nat) - z * 4701928774853425 * (w0.toRat.2 : Int)).natAbs * 2 ^ (1109 - J)) * fn.toRat.2 := by ac_rfl
    have hB : fn.toRat.2 * 2 ^ 86 * w0.toRat.2 = (w0.toRat.2 * 2 ^ 86) * fn.toRat.2 := by ac_rfl
    rw [hA, hB] at h
    exact Nat.le_of_mul_le_mul_right h (den_pos fn hfn)
  -- `|w0| ≤ 2^(J - 1055)` (in fact `< 2^(J - 1054)`)!
  have hw0_abs_J : w0.toRat.1.natAbs * 2 ^ (1055 - J) ≤ w0.toRat.2 := by
    -- `w0 = round(z * pio2_1t)`, and `|z * pio2_1t| < 2^(J - 1055)` while `2^(J - 1055)` is an exact float!
    have htri := Int.natAbs_add_le
      (w0.toRat.1 * (2 ^ 86 : Nat) - z * 4701928774853425 * (w0.toRat.2 : Int))
      (z * 4701928774853425 * (w0.toRat.2 : Int))
    simp only [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast] at htri
    have h1 := Nat.mul_le_mul_right (2 ^ (1109 - J)) htri
    rw [Nat.add_mul] at h1
    have hpow : 2 ^ (J - 1022) * 2 ^ (1055 - J) = 2 ^ 33 := by rw [← Nat.pow_add]; congr 1; omega
    have hz_term : z.natAbs * 4701928774853425 * 2 ^ (1055 - J) ≤ 4701928774853425 * 2 ^ 33 := by
      have := Nat.mul_le_mul_right (4701928774853425 * 2 ^ (1055 - J)) hz_J
      calc
        _ = z.natAbs * (4701928774853425 * 2 ^ (1055 - J)) := by ac_rfl
        _ ≤ 2 ^ (J - 1022) * (4701928774853425 * 2 ^ (1055 - J)) := this
        _ = 4701928774853425 * (2 ^ (J - 1022) * 2 ^ (1055 - J)) := by ac_rfl
        _ = 4701928774853425 * 2 ^ 33 := by rw [hpow]
    have hpow2 : 2 ^ (1109 - J) = 2 ^ (1055 - J) * 2 ^ 54 := by rw [← Nat.pow_add]; congr 1; omega
    have hgap : 2 ^ 86 + 4701928774853425 * 2 ^ 33 * 2 ^ 54 ≤ 2 ^ 86 * 2 ^ 54 := by decide
    have hB : z.natAbs * 4701928774853425 * w0.toRat.2 * 2 ^ (1109 - J) ≤
        4701928774853425 * 2 ^ 33 * 2 ^ 54 * w0.toRat.2 := by
      rw [hpow2]
      have := Nat.mul_le_mul_right (w0.toRat.2 * 2 ^ 54) hz_term
      calc
        _ = z.natAbs * 4701928774853425 * 2 ^ (1055 - J) * (w0.toRat.2 * 2 ^ 54) := by ac_rfl
        _ ≤ 4701928774853425 * 2 ^ 33 * (w0.toRat.2 * 2 ^ 54) := this
        _ = _ := by ac_rfl
    have hL : w0.toRat.1.natAbs * 2 ^ 86 * 2 ^ (1109 - J) =
        (w0.toRat.1.natAbs * 2 ^ (1055 - J)) * (2 ^ 86 * 2 ^ 54) := by rw [hpow2]; ac_rfl
    rw [hL] at h1
    have hcomb : (w0.toRat.1.natAbs * 2 ^ (1055 - J)) * (2 ^ 86 * 2 ^ 54) ≤
        w0.toRat.2 * (2 ^ 86 * 2 ^ 54) := by
      have := Nat.mul_le_mul_right w0.toRat.2 hgap
      rw [Nat.add_mul] at this
      have hcomm : w0.toRat.2 * 2 ^ 86 = 2 ^ 86 * w0.toRat.2 := by ac_rfl
      have hcomm2 : 2 ^ 86 * 2 ^ 54 * w0.toRat.2 = w0.toRat.2 * (2 ^ 86 * 2 ^ 54) := by ac_rfl
      rw [hcomm] at hw0_err_s
      rw [hcomm2] at this
      exact Nat.le_trans (Nat.le_trans h1 (Nat.add_le_add hw0_err_s hB)) this
    exact Nat.le_of_mul_le_mul_right hcomb (by decide)
  -- Step 4: `y1_0 = sub_float r0 w0`
  generalize hy1_0_def : sub_float r0 w0 = y1_0
  have hy1_0_rr : y1_0 = Fl.roundRat (r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int))
      (r0.toRat.2 * w0.toRat.2) (r0.signbit && !w0.signbit) := by
    rw [← hy1_0_def]; exact sub_float_eq r0 w0 hr0_fin hw0_fin
  have hr0_sub_w0_lt1 : (r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)).natAbs * 10000 <
      7855 * (r0.toRat.2 * w0.toRat.2) := by
    have hdiff_id : (r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) =
        (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((r0.toRat.2 * w0.toRat.2 : Nat) : Int) +
        z * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat) - 4701928774853425 * (2 ^ 70 : Nat)) *
          ((x.toRat.2 * r0.toRat.2 * w0.toRat.2 : Nat) : Int) -
        (w0.toRat.1 * (2 ^ 86 : Nat) - z * 4701928774853425 * (w0.toRat.2 : Int)) * (2 ^ 70 : Nat) *
          ((x.toRat.2 * r0.toRat.2 : Nat) : Int) := by
      have hx_156 : x.toRat.1 * (2 ^ 156 : Nat) = mx * (2 ^ 106 : Nat) * (x.toRat.2 : Int) := by
        rw [show (2 ^ 156 : Nat) = 2 ^ 50 * 2 ^ 106 by rw [← Nat.pow_add], Int.natCast_mul, ← Int.mul_assoc, hmx]; ac_rfl
      have hr0_156 : r0.toRat.1 * (2 ^ 156 : Nat) = mr0 * (2 ^ 106 : Nat) * (r0.toRat.2 : Int) := by
        rw [show (2 ^ 156 : Nat) = 2 ^ 50 * 2 ^ 106 by rw [← Nat.pow_add], Int.natCast_mul, ← Int.mul_assoc, hr0_grid]; ac_rfl
      simp only [Int.sub_mul, Int.natCast_mul]
      have t1 : r0.toRat.1 * (w0.toRat.2 : Int) * ((x.toRat.2 : Int) * (2 ^ 156 : Nat)) =
          mr0 * (2 ^ 106 : Nat) * ((x.toRat.2 : Int) * (r0.toRat.2 : Int) * (w0.toRat.2 : Int)) := by
        calc
          _ = (r0.toRat.1 * (2 ^ 156 : Nat)) * ((x.toRat.2 : Int) * (w0.toRat.2 : Int)) := by ac_rfl
          _ = mr0 * (2 ^ 106 : Nat) * (r0.toRat.2 : Int) * ((x.toRat.2 : Int) * (w0.toRat.2 : Int)) := by rw [hr0_156]
          _ = _ := by ac_rfl
      have t2 : w0.toRat.1 * (r0.toRat.2 : Int) * ((x.toRat.2 : Int) * (2 ^ 156 : Nat)) =
          w0.toRat.1 * (2 ^ 86 : Nat) * (2 ^ 70 : Nat) * ((x.toRat.2 : Int) * (r0.toRat.2 : Int)) := by
        rw [show (2 ^ 156 : Nat) = 2 ^ 86 * 2 ^ 70 by rw [← Nat.pow_add], Int.natCast_mul]; ac_rfl
      have t3 : x.toRat.1 * (2 ^ 156 : Nat) * ((r0.toRat.2 : Int) * (w0.toRat.2 : Int)) =
          mx * (2 ^ 106 : Nat) * ((x.toRat.2 : Int) * (r0.toRat.2 : Int) * (w0.toRat.2 : Int)) := by
        calc
          _ = (x.toRat.1 * (2 ^ 156 : Nat)) * ((r0.toRat.2 : Int) * (w0.toRat.2 : Int)) := by ac_rfl
          _ = mx * (2 ^ 106 : Nat) * (x.toRat.2 : Int) * ((r0.toRat.2 : Int) * (w0.toRat.2 : Int)) := by rw [hx_156]
          _ = _ := by ac_rfl
      have t3b : z * (Pio2CW_num : Int) * (x.toRat.2 : Int) * ((r0.toRat.2 : Int) * (w0.toRat.2 : Int)) =
          z * (Pio2CW_num : Int) * ((x.toRat.2 : Int) * (r0.toRat.2 : Int) * (w0.toRat.2 : Int)) := by ac_rfl
      have t4 : z * 4701928774853425 * (w0.toRat.2 : Int) * (2 ^ 70 : Nat) * ((x.toRat.2 : Int) * (r0.toRat.2 : Int)) =
          z * (4701928774853425 * (2 ^ 70 : Nat)) * ((x.toRat.2 : Int) * (r0.toRat.2 : Int) * (w0.toRat.2 : Int)) := by ac_rfl
      have t5 : mr0 * (2 ^ 106 : Nat) = mx * (2 ^ 106 : Nat) - z * (1686629713 * (2 ^ 126 : Nat)) := by
        change (mx - z * 1686629713 * (2 ^ 20 : Nat)) * (2 ^ 106 : Nat) = _
        rw [Int.sub_mul]; congr 1
        rw [Int.mul_assoc, Int.mul_assoc, ← Int.natCast_mul, show 2 ^ 20 * 2 ^ 106 = 2 ^ 126 by decide]
      rw [t1, t2, t3, t3b, t5]
      simp only [Int.sub_mul, Int.mul_sub, t4]
      omega
    -- Now take `natAbs` of `hdiff_id` and bound each of the 3 terms!
    have htri1 := Int.natAbs_sub_le
      ((x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((r0.toRat.2 * w0.toRat.2 : Nat) : Int) +
        z * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat) - 4701928774853425 * (2 ^ 70 : Nat)) *
          ((x.toRat.2 * r0.toRat.2 * w0.toRat.2 : Nat) : Int))
      ((w0.toRat.1 * (2 ^ 86 : Nat) - z * 4701928774853425 * (w0.toRat.2 : Int)) * (2 ^ 70 : Nat) *
        ((x.toRat.2 * r0.toRat.2 : Nat) : Int))
    have htri2 := Int.natAbs_add_le
      ((x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((r0.toRat.2 * w0.toRat.2 : Nat) : Int))
      (z * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat) - 4701928774853425 * (2 ^ 70 : Nat)) *
        ((x.toRat.2 * r0.toRat.2 * w0.toRat.2 : Nat) : Int))
    rw [← hdiff_id] at htri1
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri1 htri2
    have htot := Nat.le_trans htri1 (Nat.add_le_add_right htri2 _)
    have h1 := Nat.mul_le_mul_right (100000 * 2 ^ 66) htot
    rw [Nat.add_mul, Nat.add_mul] at h1
    have hpow_w0 : 2 ^ 66 ≤ 2 ^ (1109 - J) := Nat.pow_le_pow_right (by decide) (by omega)
    have hT1 : (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)).natAbs *
        (r0.toRat.2 * w0.toRat.2) * (100000 * 2 ^ 66) ≤
        78541 * 2 ^ 156 * 2 ^ 66 * (x.toRat.2 * r0.toRat.2 * w0.toRat.2) := by
      have := Nat.mul_le_mul_right (r0.toRat.2 * w0.toRat.2 * 2 ^ 66) hx_sub_z_cw
      calc
        _ = (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)).natAbs * 100000 * (r0.toRat.2 * w0.toRat.2 * 2 ^ 66) := by ac_rfl
        _ ≤ 78541 * (x.toRat.2 * 2 ^ 156) * (r0.toRat.2 * w0.toRat.2 * 2 ^ 66) := this
        _ = _ := by ac_rfl
    have hT2 : z.natAbs * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat) - 4701928774853425 * (2 ^ 70 : Nat)).natAbs *
        (x.toRat.2 * r0.toRat.2 * w0.toRat.2) * (100000 * 2 ^ 66) ≤
        2 ^ 20 * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat) - 4701928774853425 * (2 ^ 70 : Nat)).natAbs * (100000 * 2 ^ 66) *
          (x.toRat.2 * r0.toRat.2 * w0.toRat.2) := by
      have := Nat.mul_le_mul_right (((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat) - 4701928774853425 * (2 ^ 70 : Nat)).natAbs *
        (100000 * 2 ^ 66) * (x.toRat.2 * r0.toRat.2 * w0.toRat.2)) hz_hi
      calc
        _ = z.natAbs * (((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat) - 4701928774853425 * (2 ^ 70 : Nat)).natAbs *
              (100000 * 2 ^ 66) * (x.toRat.2 * r0.toRat.2 * w0.toRat.2)) := by ac_rfl
        _ ≤ _ := this
        _ = _ := by ac_rfl
    have hT3 : (w0.toRat.1 * (2 ^ 86 : Nat) - z * 4701928774853425 * (w0.toRat.2 : Int)).natAbs * 2 ^ 70 *
        (x.toRat.2 * r0.toRat.2) * (100000 * 2 ^ 66) ≤
        100000 * 2 ^ 156 * (x.toRat.2 * r0.toRat.2 * w0.toRat.2) := by
      have hw0_66 : (w0.toRat.1 * (2 ^ 86 : Nat) - z * 4701928774853425 * (w0.toRat.2 : Int)).natAbs * 2 ^ 66 ≤
          w0.toRat.2 * 2 ^ 86 :=
        Nat.le_trans (Nat.mul_le_mul_left _ hpow_w0) hw0_err_s
      have := Nat.mul_le_mul_right (100000 * 2 ^ 70 * (x.toRat.2 * r0.toRat.2)) hw0_66
      calc
        _ = (w0.toRat.1 * (2 ^ 86 : Nat) - z * 4701928774853425 * (w0.toRat.2 : Int)).natAbs * 2 ^ 66 *
              (100000 * 2 ^ 70 * (x.toRat.2 * r0.toRat.2)) := by ac_rfl
        _ ≤ w0.toRat.2 * 2 ^ 86 * (100000 * 2 ^ 70 * (x.toRat.2 * r0.toRat.2)) := this
        _ = 100000 * 2 ^ 156 * (x.toRat.2 * r0.toRat.2 * w0.toRat.2) := by
            rw [show (156 : Nat) = 86 + 70 by decide, Nat.pow_add]; ac_rfl
    have hconst : 78541 * 2 ^ 156 * 2 ^ 66 +
        2 ^ 20 * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat) - 4701928774853425 * (2 ^ 70 : Nat)).natAbs * (100000 * 2 ^ 66) +
        100000 * 2 ^ 156 < 78550 * 2 ^ 156 * 2 ^ 66 := by decide
    have hpos_d : 0 < x.toRat.2 * r0.toRat.2 * w0.toRat.2 :=
      Nat.mul_pos (Nat.mul_pos (den_pos x hx) (den_pos r0 hr0_fin)) (den_pos w0 hw0_fin)
    have hlt := Nat.mul_lt_mul_of_pos_right hconst hpos_d
    rw [Nat.add_mul, Nat.add_mul] at hlt
    have hL : (r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)).natAbs * (x.toRat.2 * 2 ^ 156) * (100000 * 2 ^ 66) =
        ((r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)).natAbs * 10000) * (10 * (x.toRat.2 * 2 ^ 156 * 2 ^ 66)) := by
      rw [show 100000 = 10000 * 10 by decide]; ac_rfl
    have hR : 78550 * 2 ^ 156 * 2 ^ 66 * (x.toRat.2 * r0.toRat.2 * w0.toRat.2) =
        (7855 * (r0.toRat.2 * w0.toRat.2)) * (10 * (x.toRat.2 * 2 ^ 156 * 2 ^ 66)) := by
      rw [show 78550 = 7855 * 10 by decide]; ac_rfl
    rw [hL] at h1; rw [hR] at hlt
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.add_le_add (Nat.add_le_add hT1 hT2) hT3)) hlt)
  have hy1_0_err := round64_err_int (r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int))
    (r0.toRat.2 * w0.toRat.2) (r0.signbit && !w0.signbit) 0
    (Nat.mul_pos (den_pos r0 hr0_fin) (den_pos w0 hw0_fin)) (by decide) (by decide)
    (by
      simp only [show (-(0 : Int)).toNat = 0 by decide, show (0 : Int).toNat = 0 by decide, Nat.pow_zero, Nat.mul_one]
      omega)
  rw [← hy1_0_rr] at hy1_0_err
  have hy1_0_fin : y1_0.isfinite = true := hy1_0_err.1
  have hy1_0_lt1 : y1_0.toRat.1.natAbs < y1_0.toRat.2 := by
    have htri := Int.natAbs_add_le
      (y1_0.toRat.1 * ((r0.toRat.2 * w0.toRat.2 : Nat) : Int) -
        (r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)) * (y1_0.toRat.2 : Int))
      ((r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)) * (y1_0.toRat.2 : Int))
    simp only [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast] at htri
    have he := hy1_0_err.2
    simp only [show (54 - (0 : Int)).toNat = 54 by decide, show ((0 : Int) - 54).toNat = 0 by decide,
      Nat.pow_zero, Nat.mul_one] at he
    have h1 := Nat.mul_le_mul_right (10000 * 2 ^ 54) htri
    rw [Nat.add_mul] at h1
    have hL : y1_0.toRat.1.natAbs * (r0.toRat.2 * w0.toRat.2) * (10000 * 2 ^ 54) =
        y1_0.toRat.1.natAbs * (r0.toRat.2 * w0.toRat.2 * (10000 * 2 ^ 54)) := by ac_rfl
    have hA : (y1_0.toRat.1 * ((r0.toRat.2 * w0.toRat.2 : Nat) : Int) -
        (r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)) * (y1_0.toRat.2 : Int)).natAbs *
        (10000 * 2 ^ 54) ≤ 10000 * (r0.toRat.2 * w0.toRat.2 * y1_0.toRat.2) := by
      have := Nat.mul_le_mul_right 10000 he
      calc
        _ = (y1_0.toRat.1 * ((r0.toRat.2 * w0.toRat.2 : Nat) : Int) -
              (r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)) * (y1_0.toRat.2 : Int)).natAbs * 2 ^ 54 * 10000 := by ac_rfl
        _ ≤ r0.toRat.2 * w0.toRat.2 * y1_0.toRat.2 * 10000 := this
        _ = 10000 * (r0.toRat.2 * w0.toRat.2 * y1_0.toRat.2) := by ac_rfl
    have hB : (r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)).natAbs * y1_0.toRat.2 * (10000 * 2 ^ 54) ≤
        7855 * 2 ^ 54 * (r0.toRat.2 * w0.toRat.2 * y1_0.toRat.2) := by
      have := Nat.mul_le_mul_right (y1_0.toRat.2 * 2 ^ 54) (Nat.le_of_lt hr0_sub_w0_lt1)
      calc
        _ = (r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)).natAbs * 10000 * (y1_0.toRat.2 * 2 ^ 54) := by ac_rfl
        _ ≤ 7855 * (r0.toRat.2 * w0.toRat.2) * (y1_0.toRat.2 * 2 ^ 54) := this
        _ = 7855 * 2 ^ 54 * (r0.toRat.2 * w0.toRat.2 * y1_0.toRat.2) := by ac_rfl
    have hc : 10000 + 7855 * 2 ^ 54 < 10000 * 2 ^ 54 := by decide
    have hpos_d : 0 < r0.toRat.2 * w0.toRat.2 * y1_0.toRat.2 :=
      Nat.mul_pos (Nat.mul_pos (den_pos r0 hr0_fin) (den_pos w0 hw0_fin)) (den_pos y1_0 hy1_0_fin)
    have hlt := Nat.mul_lt_mul_of_pos_right hc hpos_d
    rw [Nat.add_mul] at hlt
    rw [hL] at h1
    have hR : 10000 * 2 ^ 54 * (r0.toRat.2 * w0.toRat.2 * y1_0.toRat.2) =
        y1_0.toRat.2 * (r0.toRat.2 * w0.toRat.2 * (10000 * 2 ^ 54)) := by ac_rfl
    rw [hR] at hlt
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.add_le_add hA hB)) hlt)
  have hy1_0_exp_lt : y1_0.expField < 1023 := by
    apply expField_lt_of_rat_lt y1_0 1023 hy1_0_fin (by decide)
    change y1_0.toRat.1.natAbs * 2 ^ 0 < y1_0.toRat.2 * 2 ^ 0
    simpa only [Nat.pow_zero, Nat.mul_one] using hy1_0_lt1
  have hr0_exp_lt : r0.expField < 1023 := by
    apply expField_lt_of_rat_lt r0 1023 hr0_fin (by decide)
    change r0.toRat.1.natAbs * 2 ^ 0 < r0.toRat.2 * 2 ^ 0
    simp only [Nat.pow_zero, Nat.mul_one]
    have ha := congrArg Int.natAbs hr0_grid
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha
    have hlt : mr0.natAbs * r0.toRat.2 < 2 ^ 50 * r0.toRat.2 :=
      Nat.mul_lt_mul_of_pos_right (by omega) (den_pos r0 hr0_fin)
    rw [← ha] at hlt
    exact Nat.lt_of_mul_lt_mul_right (by simpa only [Nat.mul_comm] using hlt)
  -- Uniform finisher: once we have `(y1, y2)` with finiteness, zero-preservation, `|y2|*2^40 ≤ |y1|`, and `hacc`,
  -- `|y1| ≤ 7855/10000` follows immediately from `hacc` + `hx_sub_z_cw`!
  have finish_y1y2 : ∀ (y1 y2 : F64),
      y1.isfinite = true → y2.isfinite = true →
      (y1.toRat.1 = 0 → y2.toRat.1 = 0) →
      y2.toRat.1.natAbs * 2 ^ 40 * y1.toRat.2 ≤ y1.toRat.1.natAbs * y2.toRat.2 →
      ((y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) *
          ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
        (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) *
          ((y1.toRat.2 * y2.toRat.2 : Nat) : Int)).natAbs * 2 ^ 65 ≤
        x.toRat.2 * y1.toRat.2 * y2.toRat.2 * 2 ^ 156 →
      4 ≤ z.natAbs ∧ z.natAbs ≤ 2 ^ 20 ∧
      y1.isfinite = true ∧ y2.isfinite = true ∧
      y1.toRat.1.natAbs * 10000 ≤ 7855 * y1.toRat.2 ∧
      (y1.toRat.1 = 0 → y2.toRat.1 = 0) ∧
      y2.toRat.1.natAbs * 2 ^ 40 * y1.toRat.2 ≤ y1.toRat.1.natAbs * y2.toRat.2 ∧
      ((y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) *
          ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
        (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) *
          ((y1.toRat.2 * y2.toRat.2 : Nat) : Int)).natAbs * 2 ^ 65 ≤
        x.toRat.2 * y1.toRat.2 * y2.toRat.2 * 2 ^ 156 := by
    intro y1 y2 hy1f hy2f hy1z hy2r hacc
    have hy1_7855 : y1.toRat.1.natAbs * 10000 ≤ 7855 * y1.toRat.2 := by
      have htri1 := Int.natAbs_add_le
        ((y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
          (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int))
        ((x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int))
      simp only [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast] at htri1
      -- `|y1*y2.2 + y2*y1.2| * 2^40 ≥ (2^40 - 1) * |y1| * y2.2`
      have hsum_ge : (2 ^ 40 - 1) * y1.toRat.1.natAbs * y2.toRat.2 ≤
          (y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)).natAbs * 2 ^ 40 := by
        have htri2 := Int.natAbs_add_le
          (y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int))
          (-(y2.toRat.1 * (y1.toRat.2 : Int)))
        rw [show y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int) + -(y2.toRat.1 * (y1.toRat.2 : Int)) =
          y1.toRat.1 * (y2.toRat.2 : Int) by omega] at htri2
        simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] at htri2
        have h1 := Nat.mul_le_mul_right (2 ^ 40) htri2
        rw [Nat.add_mul] at h1
        have h2 : y2.toRat.1.natAbs * y1.toRat.2 * 2 ^ 40 ≤ y1.toRat.1.natAbs * y2.toRat.2 := by
          have : y2.toRat.1.natAbs * y1.toRat.2 * 2 ^ 40 = y2.toRat.1.natAbs * 2 ^ 40 * y1.toRat.2 := by ac_rfl
          rw [this]; exact hy2r
        have h3 : (2 ^ 40 - 1) * y1.toRat.1.natAbs * y2.toRat.2 + y1.toRat.1.natAbs * y2.toRat.2 =
            y1.toRat.1.natAbs * y2.toRat.2 * 2 ^ 40 := by
          rw [show (2 ^ 40 - 1) * y1.toRat.1.natAbs * y2.toRat.2 = (2 ^ 40 - 1) * (y1.toRat.1.natAbs * y2.toRat.2) by ac_rfl,
            ← Nat.succ_mul, Nat.succ_eq_add_one, show (2 ^ 40 - 1) + 1 = 2 ^ 40 by decide, Nat.mul_comm]
        omega
      have h1 := Nat.mul_le_mul_right (100000 * 2 ^ 65 * 2 ^ 40) htri1
      rw [Nat.add_mul] at h1
      have hL : (2 ^ 40 - 1) * (y1.toRat.1.natAbs * 10000) * (10 * (x.toRat.2 * y2.toRat.2 * 2 ^ 156 * 2 ^ 65)) ≤
          (y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)).natAbs * (x.toRat.2 * 2 ^ 156) *
            (100000 * 2 ^ 65 * 2 ^ 40) := by
        have := Nat.mul_le_mul_right (x.toRat.2 * 2 ^ 156 * 100000 * 2 ^ 65) hsum_ge
        calc
          _ = (2 ^ 40 - 1) * y1.toRat.1.natAbs * y2.toRat.2 * (x.toRat.2 * 2 ^ 156 * 100000 * 2 ^ 65) := by
              rw [show 100000 = 10000 * 10 by decide]; ac_rfl
          _ ≤ (y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)).natAbs * 2 ^ 40 *
                (x.toRat.2 * 2 ^ 156 * 100000 * 2 ^ 65) := this
          _ = _ := by ac_rfl
      have hA : ((y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
          (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int)).natAbs *
          (100000 * 2 ^ 65 * 2 ^ 40) ≤
          100000 * 2 ^ 40 * y1.toRat.2 * (x.toRat.2 * y2.toRat.2 * 2 ^ 156) := by
        have := Nat.mul_le_mul_right (100000 * 2 ^ 40) hacc
        calc
          _ = ((y1.toRat.1 * (y2.toRat.2 : Int) + y2.toRat.1 * (y1.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
                (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((y1.toRat.2 * y2.toRat.2 : Nat) : Int)).natAbs *
                2 ^ 65 * (100000 * 2 ^ 40) := by ac_rfl
          _ ≤ x.toRat.2 * y1.toRat.2 * y2.toRat.2 * 2 ^ 156 * (100000 * 2 ^ 40) := this
          _ = _ := by ac_rfl
      have hB : (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)).natAbs *
          (y1.toRat.2 * y2.toRat.2) * (100000 * 2 ^ 65 * 2 ^ 40) ≤
          78541 * 2 ^ 40 * y1.toRat.2 * (x.toRat.2 * y2.toRat.2 * 2 ^ 156 * 2 ^ 65) := by
        have := Nat.mul_le_mul_right (y1.toRat.2 * y2.toRat.2 * 2 ^ 65 * 2 ^ 40) hx_sub_z_cw
        calc
          _ = (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)).natAbs * 100000 *
                (y1.toRat.2 * y2.toRat.2 * 2 ^ 65 * 2 ^ 40) := by ac_rfl
          _ ≤ 78541 * (x.toRat.2 * 2 ^ 156) * (y1.toRat.2 * y2.toRat.2 * 2 ^ 65 * 2 ^ 40) := this
          _ = _ := by ac_rfl
      have hc : 100000 * 2 ^ 40 + 78541 * 2 ^ 40 * 2 ^ 65 ≤ (2 ^ 40 - 1) * 78550 * 2 ^ 65 := by decide
      have hcomb : (2 ^ 40 - 1) * (y1.toRat.1.natAbs * 10000) * (10 * (x.toRat.2 * y2.toRat.2 * 2 ^ 156 * 2 ^ 65)) ≤
          (2 ^ 40 - 1) * (7855 * y1.toRat.2) * (10 * (x.toRat.2 * y2.toRat.2 * 2 ^ 156 * 2 ^ 65)) := by
        have hC := Nat.mul_le_mul_right (y1.toRat.2 * (x.toRat.2 * y2.toRat.2 * 2 ^ 156)) hc
        rw [Nat.add_mul] at hC
        have hA' : 100000 * 2 ^ 40 * y1.toRat.2 * (x.toRat.2 * y2.toRat.2 * 2 ^ 156) =
            100000 * 2 ^ 40 * (y1.toRat.2 * (x.toRat.2 * y2.toRat.2 * 2 ^ 156)) := by ac_rfl
        have hB' : 78541 * 2 ^ 40 * y1.toRat.2 * (x.toRat.2 * y2.toRat.2 * 2 ^ 156 * 2 ^ 65) =
            78541 * 2 ^ 40 * 2 ^ 65 * (y1.toRat.2 * (x.toRat.2 * y2.toRat.2 * 2 ^ 156)) := by ac_rfl
        have hR' : (2 ^ 40 - 1) * 78550 * 2 ^ 65 * (y1.toRat.2 * (x.toRat.2 * y2.toRat.2 * 2 ^ 156)) =
            (2 ^ 40 - 1) * (7855 * y1.toRat.2) * (10 * (x.toRat.2 * y2.toRat.2 * 2 ^ 156 * 2 ^ 65)) := by
          rw [show 78550 = 7855 * 10 by decide]; ac_rfl
        rw [hA'] at hA; rw [hB'] at hB; rw [hR'] at hC
        exact Nat.le_trans hL (Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add hA hB) hC))
      have hpos_m : 0 < 10 * (x.toRat.2 * y2.toRat.2 * 2 ^ 156 * 2 ^ 65) :=
        Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (den_pos x hx) (den_pos y2 hy2f)) (by decide)) (by decide))
      have h2 := Nat.le_of_mul_le_mul_right hcomb hpos_m
      exact Nat.le_of_mul_le_mul_left h2 (by decide : 0 < 2 ^ 40 - 1)
    exact ⟨hz_lo, hz_hi, hy1f, hy2f, hy1_7855, hy1z, hy2r, hacc⟩
  -- Unfold `codyWaiteExtPio2` and split on `i0.val > 16`!
  unfold codyWaiteExtPio2
  dsimp only
  simp only [show (Fl.ofBits 0x3fe45f306dc9c883 : F64) = twoOverPi_c from rfl,
    show (Fl.ofBits 0x3ff921fb54400000 : F64) = pio2_1_c from rfl,
    show (Fl.ofBits 0x3dd0b4611a626331 : F64) = pio2_1t_c from rfl,
    show (Fl.ofBits 0x3dd0b4611a600000 : F64) = pio2_2_c from rfl,
    show (Fl.ofBits 0x3ba3198a2e037073 : F64) = pio2_2t_c from rfl,
    show (Fl.ofBits 0x3ba3198a2e000000 : F64) = pio2_3_c from rfl,
    show (Fl.ofBits 0x397b839a252049c1 : F64) = pio2_3t_c from rfl,
    hu_def, hfn_def, hr0_def, hw0_def, hy1_0_def]
  rw [htrunc]
  have hi0_val : (shr_Int (poshighword64 x) (JInt.lit .i64 20) -
      band (shr_Int (highword64 y1_0) (JInt.lit .i64 20)) (JInt.lit .u32 0x7ff)).val =
      (J : Int) - (y1_0.expField : Int) :=
    codyWaite_i_val x y1_0 (by omega)
  by_cases hi0 : (J : Int) - (y1_0.expField : Int) > 16
  · -- Path 2 or Path 3: `i0.val > 16`, so `y1_0.expField < J - 16`
    simp only [hi0_val, hi0, ite_true]
    clear hi0_val
    have hy1_0_exp_small : y1_0.expField < J - 16 := by omega
    have hy1_0_small : y1_0.toRat.1.natAbs * 2 ^ 14 < y1_0.toRat.2 * 2 ^ (J - 1025) := by
      have h := rat_lt_of_expField_lt y1_0 (J - 16) hy1_0_fin (by omega) hy1_0_exp_small
      have hp : (((J - 16 : Nat) : Int) - 1023).toNat - (1023 - ((J - 16 : Nat) : Int)).toNat = (J : Int) - 1039 := by omega
      have hexp : 14 + (((J - 16 : Nat) : Int) - 1023).toNat = (J - 1025) + (1023 - ((J - 16 : Nat) : Int)).toNat := by omega
      have h1 := Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos 14)
      have hpow : 2 ^ (((J - 16 : Nat) : Int) - 1023).toNat * 2 ^ 14 =
          2 ^ (J - 1025) * 2 ^ (1023 - ((J - 16 : Nat) : Int)).toNat := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have hL : y1_0.toRat.1.natAbs * 2 ^ (1023 - ((J - 16 : Nat) : Int)).toNat * 2 ^ 14 =
          (y1_0.toRat.1.natAbs * 2 ^ 14) * 2 ^ (1023 - ((J - 16 : Nat) : Int)).toNat := by ac_rfl
      have hR : y1_0.toRat.2 * 2 ^ (((J - 16 : Nat) : Int) - 1023).toNat * 2 ^ 14 =
          (y1_0.toRat.2 * 2 ^ (J - 1025)) * 2 ^ (1023 - ((J - 16 : Nat) : Int)).toNat := by
        calc
          _ = y1_0.toRat.2 * (2 ^ (((J - 16 : Nat) : Int) - 1023).toNat * 2 ^ 14) := by ac_rfl
          _ = y1_0.toRat.2 * (2 ^ (J - 1025) * 2 ^ (1023 - ((J - 16 : Nat) : Int)).toNat) := by rw [hpow]
          _ = _ := by ac_rfl
      rw [hL, hR] at h1
      exact Nat.lt_of_mul_lt_mul_right h1
    -- `w2 = mul_float fn pio2_2_c` is 100% EXACT on grid `2^(-65)`!
    generalize hw2_def : mul_float fn pio2_2_c = w2
    have hw2_ex := mul_exact_from_int fn pio2_2_c z 2242054355 65 hfn pio2_2_props.1 (by decide)
      hfn_val pio2_2_props.2.2 (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hz_hi) (by decide))
    rw [hw2_def] at hw2_ex
    have hw2_fin : w2.isfinite = true := hw2_ex.1
    have hw2_grid : w2.toRat.1 * (2 ^ 65 : Nat) = (z * 2242054355) * (w2.toRat.2 : Int) := hw2_ex.2
    have hw2_exp_ge : 991 ≤ w2.expField := by
      apply expField_ge_of_rat_ge w2 991 hw2_fin (by decide)
      change w2.toRat.2 * 1 ≤ w2.toRat.1.natAbs * 2 ^ 32
      rw [Nat.mul_one]
      have ha := congrArg Int.natAbs hw2_grid
      simp only [Int.natAbs_mul, Int.natAbs_natCast, show (2242054355 : Int).natAbs = 2242054355 by decide] at ha
      have h1 : 2 ^ 65 ≤ 4 * 2242054355 * 2 ^ 32 := by decide
      have h2 : 2 ^ 65 ≤ z.natAbs * 2242054355 * 2 ^ 32 :=
        Nat.le_trans h1 (by rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_right (2242054355 * 2 ^ 32) hz_lo)
      have h3 := Nat.mul_le_mul_right w2.toRat.2 h2
      have hL : z.natAbs * 2242054355 * 2 ^ 32 * w2.toRat.2 = (w2.toRat.1.natAbs * 2 ^ 32) * 2 ^ 65 := by
        calc
          _ = z.natAbs * 2242054355 * w2.toRat.2 * 2 ^ 32 := by ac_rfl
          _ = w2.toRat.1.natAbs * 2 ^ 65 * 2 ^ 32 := by rw [← ha]
          _ = (w2.toRat.1.natAbs * 2 ^ 32) * 2 ^ 65 := by ac_rfl
      rw [hL, Nat.mul_comm (2 ^ 65) w2.toRat.2] at h3
      exact Nat.le_of_mul_le_mul_right h3 (Nat.two_pow_pos 65)
    -- Bound `|r0 - w2| < 2^(J - 1038)`, i.e. `|r0 - w2| * 2^13 < 2^(J - 1025)`!
    have hr0_sub_w2_small : (r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)).natAbs * 2 ^ 13 <
        r0.toRat.2 * w2.toRat.2 * 2 ^ (J - 1025) := by
      have hr0_w0_bound : (r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)).natAbs * 2 ^ 54 <
          (2 ^ (J - 985) + 1) * (r0.toRat.2 * w0.toRat.2) := by
        have htri := Int.natAbs_add_le
          (y1_0.toRat.1 * ((r0.toRat.2 * w0.toRat.2 : Nat) : Int))
          ((r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)) * (y1_0.toRat.2 : Int) -
            y1_0.toRat.1 * ((r0.toRat.2 * w0.toRat.2 : Nat) : Int))
        rw [int_add_sub_cancel_left] at htri
        have hsym : ((r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)) * (y1_0.toRat.2 : Int) -
            y1_0.toRat.1 * ((r0.toRat.2 * w0.toRat.2 : Nat) : Int)).natAbs =
            (y1_0.toRat.1 * ((r0.toRat.2 * w0.toRat.2 : Nat) : Int) -
              (r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)) * (y1_0.toRat.2 : Int)).natAbs := by
          rw [show (r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)) * (y1_0.toRat.2 : Int) -
            y1_0.toRat.1 * ((r0.toRat.2 * w0.toRat.2 : Nat) : Int) =
            -(y1_0.toRat.1 * ((r0.toRat.2 * w0.toRat.2 : Nat) : Int) -
              (r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)) * (y1_0.toRat.2 : Int)) by omega,
            Int.natAbs_neg]
        simp only [Int.natAbs_mul, Int.natAbs_natCast, hsym] at htri
        have h1 := Nat.mul_le_mul_right (2 ^ 54) htri
        rw [Nat.add_mul] at h1
        have he := hy1_0_err.2
        simp only [show (54 - (0 : Int)).toNat = 54 by decide, show ((0 : Int) - 54).toNat = 0 by decide,
          Nat.pow_zero, Nat.mul_one] at he
        have hA : y1_0.toRat.1.natAbs * (r0.toRat.2 * w0.toRat.2) * 2 ^ 54 <
            2 ^ (J - 985) * (r0.toRat.2 * w0.toRat.2) * y1_0.toRat.2 := by
          have hpow1 : 2 ^ 54 = 2 ^ 14 * 2 ^ 40 := by decide
          have hpow2 : 2 ^ (J - 1025) * 2 ^ 40 = 2 ^ (J - 985) := by rw [← Nat.pow_add]; congr 1; omega
          rw [hpow1]
          have := Nat.mul_lt_mul_of_pos_right hy1_0_small
            (Nat.mul_pos (Nat.mul_pos (den_pos r0 hr0_fin) (den_pos w0 hw0_fin)) (by decide : 0 < 2 ^ 40))
          calc
            _ = y1_0.toRat.1.natAbs * 2 ^ 14 * (r0.toRat.2 * w0.toRat.2 * 2 ^ 40) := by ac_rfl
            _ < y1_0.toRat.2 * 2 ^ (J - 1025) * (r0.toRat.2 * w0.toRat.2 * 2 ^ 40) := this
            _ = (2 ^ (J - 1025) * 2 ^ 40) * (r0.toRat.2 * w0.toRat.2) * y1_0.toRat.2 := by ac_rfl
            _ = _ := by rw [hpow2]
        have hL : (r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)).natAbs * y1_0.toRat.2 * 2 ^ 54 =
            (r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)).natAbs * 2 ^ 54 * y1_0.toRat.2 := by ac_rfl
        rw [hL] at h1
        have hR : (2 ^ (J - 985) + 1) * (r0.toRat.2 * w0.toRat.2) * y1_0.toRat.2 =
            2 ^ (J - 985) * (r0.toRat.2 * w0.toRat.2) * y1_0.toRat.2 + r0.toRat.2 * w0.toRat.2 * y1_0.toRat.2 := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
        exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 (by rw [hR]; exact Nat.add_lt_add_of_lt_of_le hA he))
      have hrel : (r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)) * ((w0.toRat.2 * 2 ^ 86 : Nat) : Int) =
          (r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)) * ((w2.toRat.2 * 2 ^ 86 : Nat) : Int) +
          (w0.toRat.1 * (2 ^ 86 : Nat) - z * 4701928774853425 * (w0.toRat.2 : Int)) * ((r0.toRat.2 * w2.toRat.2 : Nat) : Int) +
          z * 156465 * ((r0.toRat.2 * w0.toRat.2 * w2.toRat.2 : Nat) : Int) := by
        have hw2_86 : w2.toRat.1 * (2 ^ 86 : Nat) = z * 4701928774696960 * (w2.toRat.2 : Int) := by
          rw [show (2 ^ 86 : Nat) = 2 ^ 65 * 2 ^ 21 by decide, Int.natCast_mul, ← Int.mul_assoc, hw2_grid]
          have : (2242054355 : Int) * (2 ^ 21 : Nat) = 4701928774696960 := by decide
          calc
            z * 2242054355 * (w2.toRat.2 : Int) * (2 ^ 21 : Nat) = z * (2242054355 * (2 ^ 21 : Nat)) * (w2.toRat.2 : Int) := by ac_rfl
            _ = z * 4701928774696960 * (w2.toRat.2 : Int) := by rw [this]
        simp only [Int.sub_mul, Int.natCast_mul]
        have s1 : r0.toRat.1 * (w2.toRat.2 : Int) * ((w0.toRat.2 : Int) * (2 ^ 86 : Nat)) =
            r0.toRat.1 * (w0.toRat.2 : Int) * ((w2.toRat.2 : Int) * (2 ^ 86 : Nat)) := by ac_rfl
        have s2 : w2.toRat.1 * (r0.toRat.2 : Int) * ((w0.toRat.2 : Int) * (2 ^ 86 : Nat)) =
            z * 4701928774696960 * ((r0.toRat.2 : Int) * (w0.toRat.2 : Int) * (w2.toRat.2 : Int)) := by
          calc
            _ = (w2.toRat.1 * (2 ^ 86 : Nat)) * ((r0.toRat.2 : Int) * (w0.toRat.2 : Int)) := by ac_rfl
            _ = z * 4701928774696960 * (w2.toRat.2 : Int) * ((r0.toRat.2 : Int) * (w0.toRat.2 : Int)) := by rw [hw2_86]
            _ = _ := by ac_rfl
        have s3 : w0.toRat.1 * (r0.toRat.2 : Int) * ((w2.toRat.2 : Int) * (2 ^ 86 : Nat)) =
            w0.toRat.1 * (2 ^ 86 : Nat) * ((r0.toRat.2 : Int) * (w2.toRat.2 : Int)) := by ac_rfl
        have s4 : z * 4701928774853425 * (w0.toRat.2 : Int) * ((r0.toRat.2 : Int) * (w2.toRat.2 : Int)) =
            z * 4701928774853425 * ((r0.toRat.2 : Int) * (w0.toRat.2 : Int) * (w2.toRat.2 : Int)) := by ac_rfl
        rw [s1, s2, s3, s4]
        have hc : (4701928774853425 : Int) - 4701928774696960 = 156465 := by decide
        have s5 : z * 4701928774853425 - z * 4701928774696960 = z * 156465 := by rw [← Int.mul_sub, hc]
        have s6 := congrArg (· * ((r0.toRat.2 : Int) * (w0.toRat.2 : Int) * (w2.toRat.2 : Int))) s5
        rw [Int.sub_mul] at s6; omega
      have htri1 := Int.natAbs_add_le
        ((r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)) * ((w2.toRat.2 * 2 ^ 86 : Nat) : Int) +
          (w0.toRat.1 * (2 ^ 86 : Nat) - z * 4701928774853425 * (w0.toRat.2 : Int)) * ((r0.toRat.2 * w2.toRat.2 : Nat) : Int))
        (z * 156465 * ((r0.toRat.2 * w0.toRat.2 * w2.toRat.2 : Nat) : Int))
      have htri2 := Int.natAbs_add_le
        ((r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)) * ((w2.toRat.2 * 2 ^ 86 : Nat) : Int))
        ((w0.toRat.1 * (2 ^ 86 : Nat) - z * 4701928774853425 * (w0.toRat.2 : Int)) * ((r0.toRat.2 * w2.toRat.2 : Nat) : Int))
      rw [← hrel] at htri1
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri1 htri2
      have htot := Nat.le_trans htri1 (Nat.add_le_add_right htri2 _)
      have h1 := Nat.mul_le_mul_right (2 ^ 13 * 2 ^ 54) htot
      rw [Nat.add_mul, Nat.add_mul] at h1
      -- Target: `< (r0.2 * w0.2 * w2.2) * 2^(J - 1025) * 2^86 * 2^54`
      have hT1 : (r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)).natAbs * (w2.toRat.2 * 2 ^ 86) *
          (2 ^ 13 * 2 ^ 54) < (2 ^ 53 + 2 ^ 13) * 2 ^ 86 * 2 ^ (J - 1025) * (r0.toRat.2 * w0.toRat.2 * w2.toRat.2) := by
        have hlt := Nat.mul_lt_mul_of_pos_right hr0_w0_bound
          (Nat.mul_pos (den_pos w2 hw2_fin) (by decide : 0 < 2 ^ 86 * 2 ^ 13))
        have hpow_j : 2 ^ (J - 985) * 2 ^ 13 = 2 ^ 53 * 2 ^ (J - 1025) := by
          rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        have hstep : (2 ^ (J - 985) + 1) * 2 ^ 13 ≤ (2 ^ 53 + 2 ^ 13) * 2 ^ (J - 1025) := by
          rw [Nat.add_mul, Nat.one_mul, hpow_j, Nat.add_mul]
          have := Nat.le_mul_of_pos_right (2 ^ 13) (Nat.two_pow_pos (J - 1025))
          omega
        calc
          _ = (r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)).natAbs * 2 ^ 54 *
                (w2.toRat.2 * (2 ^ 86 * 2 ^ 13)) := by ac_rfl
          _ < (2 ^ (J - 985) + 1) * (r0.toRat.2 * w0.toRat.2) * (w2.toRat.2 * (2 ^ 86 * 2 ^ 13)) := hlt
          _ = (2 ^ (J - 985) + 1) * 2 ^ 13 * (2 ^ 86 * (r0.toRat.2 * w0.toRat.2 * w2.toRat.2)) := by ac_rfl
          _ ≤ (2 ^ 53 + 2 ^ 13) * 2 ^ (J - 1025) * (2 ^ 86 * (r0.toRat.2 * w0.toRat.2 * w2.toRat.2)) :=
              Nat.mul_le_mul_right _ hstep
          _ = _ := by ac_rfl
      have hT2 : (w0.toRat.1 * (2 ^ 86 : Nat) - z * 4701928774853425 * (w0.toRat.2 : Int)).natAbs * (r0.toRat.2 * w2.toRat.2) *
          (2 ^ 13 * 2 ^ 54) ≤ 2 ^ 86 * 2 ^ (J - 1025) * (r0.toRat.2 * w0.toRat.2 * w2.toRat.2) := by
        -- `2^13 * 2^54 = 2^67`, while `1109 - J ≥ 66` -> `2^67 ≤ 2^(1109 - J) * 2^(J - 1025)` since `1109 - J + (J - 1025) = 84 ≥ 67`!
        have hpow_ge : 2 ^ 13 * 2 ^ 54 ≤ 2 ^ (1109 - J) * 2 ^ (J - 1025) := by
          rw [← Nat.pow_add, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h2 := Nat.mul_le_mul_right (2 ^ (J - 1025) * (r0.toRat.2 * w2.toRat.2)) hw0_err_s
        calc
          _ = (w0.toRat.1 * (2 ^ 86 : Nat) - z * 4701928774853425 * (w0.toRat.2 : Int)).natAbs *
                (2 ^ 13 * 2 ^ 54) * (r0.toRat.2 * w2.toRat.2) := by ac_rfl
          _ ≤ (w0.toRat.1 * (2 ^ 86 : Nat) - z * 4701928774853425 * (w0.toRat.2 : Int)).natAbs *
                (2 ^ (1109 - J) * 2 ^ (J - 1025)) * (r0.toRat.2 * w2.toRat.2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_ge)
          _ = (w0.toRat.1 * (2 ^ 86 : Nat) - z * 4701928774853425 * (w0.toRat.2 : Int)).natAbs *
                2 ^ (1109 - J) * (2 ^ (J - 1025) * (r0.toRat.2 * w2.toRat.2)) := by ac_rfl
          _ ≤ w0.toRat.2 * 2 ^ 86 * (2 ^ (J - 1025) * (r0.toRat.2 * w2.toRat.2)) := h2
          _ = _ := by ac_rfl
      have hT3 : z.natAbs * 156465 * (r0.toRat.2 * w0.toRat.2 * w2.toRat.2) * (2 ^ 13 * 2 ^ 54) ≤
          8 * 156465 * 2 ^ 67 * 2 ^ (J - 1025) * (r0.toRat.2 * w0.toRat.2 * w2.toRat.2) := by
        have hpow_z : 2 ^ (J - 1022) = 8 * 2 ^ (J - 1025) := by
          rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add]; congr 1; omega
        have := Nat.mul_le_mul_right (156465 * 2 ^ 67 * (r0.toRat.2 * w0.toRat.2 * w2.toRat.2)) hz_J
        calc
          _ = z.natAbs * (156465 * (2 ^ 13 * 2 ^ 54) * (r0.toRat.2 * w0.toRat.2 * w2.toRat.2)) := by ac_rfl
          _ = z.natAbs * (156465 * 2 ^ 67 * (r0.toRat.2 * w0.toRat.2 * w2.toRat.2)) := by
              rw [show 2 ^ 13 * 2 ^ 54 = 2 ^ 67 by decide]
          _ ≤ 2 ^ (J - 1022) * (156465 * 2 ^ 67 * (r0.toRat.2 * w0.toRat.2 * w2.toRat.2)) := this
          _ = _ := by rw [hpow_z]; ac_rfl
      have hc : (2 ^ 53 + 2 ^ 13) * 2 ^ 86 + 2 ^ 86 + 8 * 156465 * 2 ^ 67 ≤ 2 ^ 140 := by decide
      have hC := Nat.mul_le_mul_right (2 ^ (J - 1025) * (r0.toRat.2 * w0.toRat.2 * w2.toRat.2)) hc
      rw [Nat.add_mul, Nat.add_mul] at hC
      have hL : (r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)).natAbs * (w0.toRat.2 * 2 ^ 86) * (2 ^ 13 * 2 ^ 54) =
          ((r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)).natAbs * 2 ^ 13) * (w0.toRat.2 * 2 ^ 140) := by
        rw [show 2 ^ 140 = 2 ^ 86 * 2 ^ 54 by decide]; ac_rfl
      have hR : 2 ^ 140 * (2 ^ (J - 1025) * (r0.toRat.2 * w0.toRat.2 * w2.toRat.2)) =
          (r0.toRat.2 * w2.toRat.2 * 2 ^ (J - 1025)) * (w0.toRat.2 * 2 ^ 140) := by ac_rfl
      have h1_a : (2 ^ 53 + 2 ^ 13) * 2 ^ 86 * 2 ^ (J - 1025) * (r0.toRat.2 * w0.toRat.2 * w2.toRat.2) =
          (2 ^ 53 + 2 ^ 13) * 2 ^ 86 * (2 ^ (J - 1025) * (r0.toRat.2 * w0.toRat.2 * w2.toRat.2)) := by ac_rfl
      have h1_b : 2 ^ 86 * 2 ^ (J - 1025) * (r0.toRat.2 * w0.toRat.2 * w2.toRat.2) =
          2 ^ 86 * (2 ^ (J - 1025) * (r0.toRat.2 * w0.toRat.2 * w2.toRat.2)) := by ac_rfl
      have h1_c : 8 * 156465 * 2 ^ 67 * 2 ^ (J - 1025) * (r0.toRat.2 * w0.toRat.2 * w2.toRat.2) =
          8 * 156465 * 2 ^ 67 * (2 ^ (J - 1025) * (r0.toRat.2 * w0.toRat.2 * w2.toRat.2)) := by ac_rfl
      rw [hL] at h1; rw [hR] at hC; rw [h1_a] at hT1; rw [h1_b] at hT2; rw [h1_c] at hT3
      exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hT1 hT2) hT3) hC))
    -- Compute `r1 = sub_float r0 w2`, `e1 = sub_float (sub_float r0 r1) w2`, prove `r1 + e1 = r0 - w2` EXACT!
    generalize hr1_def : sub_float r0 w2 = r1
    generalize ht1_def : sub_float r0 r1 = t1
    generalize he1_def : sub_float t1 w2 = e1
    have hr1_rr : r1 = Fl.roundRat (r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int))
        (r0.toRat.2 * w2.toRat.2) (r0.signbit && !w2.signbit) := by
      rw [← hr1_def]; exact sub_float_eq r0 w2 hr0_fin hw2_fin
    have hr1_err := round64_err_int (r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int))
      (r0.toRat.2 * w2.toRat.2) (r0.signbit && !w2.signbit) ((J : Int) - 1038)
      (Nat.mul_pos (den_pos r0 hr0_fin) (den_pos w2 hw2_fin)) (by omega) (by omega)
      (by
        have hp : (((J : Int) - 1038).toNat : Int) - ((-((J : Int) - 1038)).toNat : Int) = (J : Int) - 1038 := by omega
        have hexp : (J - 1025) + (-((J : Int) - 1038)).toNat = 13 + ((J : Int) - 1038).toNat := by omega
        have h1 := Nat.mul_lt_mul_of_pos_right hr0_sub_w2_small (Nat.two_pow_pos (-((J : Int) - 1038)).toNat)
        have hpow : 2 ^ (J - 1025) * 2 ^ (-((J : Int) - 1038)).toNat = 2 ^ 13 * 2 ^ ((J : Int) - 1038).toNat := by
          rw [← Nat.pow_add, ← Nat.pow_add, hexp]
        have hL : (r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)).natAbs * 2 ^ 13 * 2 ^ (-((J : Int) - 1038)).toNat =
            ((r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)).natAbs * 2 ^ (-((J : Int) - 1038)).toNat) * 2 ^ 13 := by ac_rfl
        have hR : r0.toRat.2 * w2.toRat.2 * 2 ^ (J - 1025) * 2 ^ (-((J : Int) - 1038)).toNat =
            (r0.toRat.2 * w2.toRat.2 * 2 ^ ((J : Int) - 1038).toNat) * 2 ^ 13 := by
          calc
            _ = r0.toRat.2 * w2.toRat.2 * (2 ^ (J - 1025) * 2 ^ (-((J : Int) - 1038)).toNat) := by ac_rfl
            _ = r0.toRat.2 * w2.toRat.2 * (2 ^ 13 * 2 ^ ((J : Int) - 1038).toNat) := by rw [hpow]
            _ = _ := by ac_rfl
        rw [hL, hR] at h1
        exact Nat.lt_of_mul_lt_mul_right h1)
    rw [← hr1_rr] at hr1_err
    have hr1_fin : r1.isfinite = true := hr1_err.1
    have hr1_e1_exact : e1.isfinite = true ∧
        (r1.toRat.1 * (e1.toRat.2 : Int) + e1.toRat.1 * (r1.toRat.2 : Int)) * ((r0.toRat.2 * w2.toRat.2 : Nat) : Int) =
          (r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)) * ((r1.toRat.2 * e1.toRat.2 : Nat) : Int) := by
      by_cases hmag : w2.magnitude ≤ r0.magnitude
      · have hr0_exp_ge : 991 ≤ r0.expField := Nat.le_trans hw2_exp_ge (expField_le_of_mag_le w2 r0 hmag)
        have hnw2_fin : w2.neg.isfinite = true := by rw [DivisionZero.neg_finite .f64]; exact hw2_fin
        have hnw2_rat := RemainderSigned.neg_toRat .f64 w2 hw2_fin
        have hnw2_mag : w2.neg.magnitude = w2.magnitude := by
          rw [NaNEncoding.magnitude_parts, NaNEncoding.magnitude_parts,
            (DivisionZero.neg_fields .f64 w2).1, (DivisionZero.neg_fields .f64 w2).2.1]
        have hr1_add : r1 = add_float r0 w2.neg := by
          rw [← hr1_def]; unfold sub_float jlSubFloat floatSub add_float jlAddFloat
          simp only [DivisionZero.finite_not_nan r0 hr0_fin, DivisionZero.finite_not_nan w2 hw2_fin,
            Bool.false_eq_true, ite_false]
        have hfts := fastTwoSum_exact r0 w2.neg hr0_fin hnw2_fin (by omega) (by omega) (by rw [hnw2_mag]; exact hmag)
        dsimp only at hfts
        rw [← hr1_add, ht1_def] at hfts
        have ht1_fin : t1.isfinite = true := hfts.2.1
        have he1_add : e1 = add_float t1 w2.neg := by
          rw [← he1_def]; unfold sub_float jlSubFloat floatSub add_float jlAddFloat
          simp only [DivisionZero.finite_not_nan t1 ht1_fin, DivisionZero.finite_not_nan w2 hw2_fin,
            Bool.false_eq_true, ite_false]
        rw [← he1_add] at hfts
        refine ⟨hfts.2.2.1, ?_⟩
        have h5 := hfts.2.2.2.2
        rw [hnw2_rat] at h5
        simpa only [Int.neg_mul, ← Int.sub_eq_add_neg] using h5
      · have hr0_65 : r0.toRat.1 * (2 ^ 65 : Nat) = (mr0 * (2 ^ 15 : Nat)) * (r0.toRat.2 : Int) := by
          rw [show (2 ^ 65 : Nat) = 2 ^ 50 * 2 ^ 15 by decide, Int.natCast_mul, ← Int.mul_assoc, hr0_grid]; ac_rfl
        have hr0_le_w2 := JuliaLean.Proofs.base.special.exp.RoundBound.magnitude_rat_le .f64 r0 w2 hr0_fin hw2_fin (by omega)
        have hmr0_le : (mr0 * (2 ^ 15 : Nat)).natAbs ≤ z.natAbs * 2242054355 := by
          have ha1 := congrArg Int.natAbs hr0_65
          have ha2 := congrArg Int.natAbs hw2_grid
          simp only [Int.natAbs_mul, Int.natAbs_natCast, show (2242054355 : Int).natAbs = 2242054355 by decide] at ha1 ha2
          have h1 := Nat.mul_le_mul_right (2 ^ 65) hr0_le_w2
          have hL : r0.toRat.1.natAbs * w2.toRat.2 * 2 ^ 65 = (mr0.natAbs * 2 ^ 15) * (r0.toRat.2 * w2.toRat.2) := by
            calc
              _ = r0.toRat.1.natAbs * 2 ^ 65 * w2.toRat.2 := by ac_rfl
              _ = mr0.natAbs * 2 ^ 15 * r0.toRat.2 * w2.toRat.2 := by rw [ha1]
              _ = _ := by ac_rfl
          have hR : w2.toRat.1.natAbs * r0.toRat.2 * 2 ^ 65 = (z.natAbs * 2242054355) * (r0.toRat.2 * w2.toRat.2) := by
            calc
              _ = w2.toRat.1.natAbs * 2 ^ 65 * r0.toRat.2 := by ac_rfl
              _ = z.natAbs * 2242054355 * w2.toRat.2 * r0.toRat.2 := by rw [ha2]
              _ = _ := by ac_rfl
          rw [hL, hR] at h1
          have h2 := Nat.le_of_mul_le_mul_right h1 (Nat.mul_pos (den_pos r0 hr0_fin) (den_pos w2 hw2_fin))
          rw [Int.natAbs_mul, Int.natAbs_natCast]; exact h2
        have hdiff_lt : (mr0 * (2 ^ 15 : Nat) - z * 2242054355).natAbs < 2 ^ 53 := by
          have htri := Int.natAbs_sub_le (mr0 * (2 ^ 15 : Nat)) (z * 2242054355)
          rw [Int.natAbs_mul z 2242054355, show (2242054355 : Int).natAbs = 2242054355 by decide] at htri
          exact Nat.lt_of_le_of_lt htri (Nat.lt_of_le_of_lt (Nat.add_le_add_right hmr0_le _)
            (by rw [← Nat.mul_two]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right 2242054355 hz_hi)) (by decide)))
        have hr1_ex := sub_exact_from_grid r0 w2 65 (mr0 * (2 ^ 15 : Nat)) (z * 2242054355)
          hr0_fin hw2_fin (by decide) hr0_65 hw2_grid hdiff_lt
        rw [hr1_def] at hr1_ex
        have ht1_ex := sub_exact_from_grid r0 r1 65 (mr0 * (2 ^ 15 : Nat)) (mr0 * (2 ^ 15 : Nat) - z * 2242054355)
          hr0_fin hr1_ex.1 (by decide) hr0_65 hr1_ex.2.1
          (by rw [Int.sub_sub_self, Int.natAbs_mul, show (2242054355 : Int).natAbs = 2242054355 by decide]
              exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hz_hi) (by decide))
        rw [ht1_def] at ht1_ex
        have he1_ex := sub_exact_from_grid t1 w2 65 (mr0 * (2 ^ 15 : Nat) - (mr0 * (2 ^ 15 : Nat) - z * 2242054355))
          (z * 2242054355) ht1_ex.1 hw2_fin (by decide) ht1_ex.2.1 hw2_grid
          (by rw [Int.sub_sub_self, Int.sub_self]; decide)
        rw [he1_def] at he1_ex
        have he1_z : e1.toRat.1 = 0 := by
          have h := he1_ex.2.1
          rw [Int.sub_sub_self, Int.sub_self, Int.zero_mul] at h
          exact (Int.mul_eq_zero.mp h).resolve_right (by decide)
        refine ⟨he1_ex.1, ?_⟩
        rw [he1_z, Int.zero_mul, Int.add_zero]
        have h3 := hr1_ex.2.2
        have h4 := congrArg (· * (e1.toRat.2 : Int)) h3
        simpa only [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h4
    have he1_fin : e1.isfinite = true := hr1_e1_exact.1
    -- Bound `|e1| ≤ 2^(J - 1092)`!
    have he1_bound : e1.toRat.1.natAbs * 2 ^ (1092 - J) ≤ e1.toRat.2 := by
      have hid : e1.toRat.1 * ((r0.toRat.2 * w2.toRat.2 : Nat) : Int) * (r1.toRat.2 : Int) =
          ((r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)) * (r1.toRat.2 : Int) -
            r1.toRat.1 * ((r0.toRat.2 * w2.toRat.2 : Nat) : Int)) * (e1.toRat.2 : Int) := by
        have h := hr1_e1_exact.2
        rw [Int.add_mul] at h
        simp only [Int.natCast_mul] at h ⊢
        rw [Int.sub_mul]
        have s1 : r1.toRat.1 * (e1.toRat.2 : Int) * ((r0.toRat.2 : Int) * (w2.toRat.2 : Int)) =
            r1.toRat.1 * ((r0.toRat.2 : Int) * (w2.toRat.2 : Int)) * (e1.toRat.2 : Int) := by ac_rfl
        have s2 : e1.toRat.1 * (r1.toRat.2 : Int) * ((r0.toRat.2 : Int) * (w2.toRat.2 : Int)) =
            e1.toRat.1 * ((r0.toRat.2 : Int) * (w2.toRat.2 : Int)) * (r1.toRat.2 : Int) := by ac_rfl
        have s3 : (r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)) * ((r1.toRat.2 : Int) * (e1.toRat.2 : Int)) =
            (r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)) * (r1.toRat.2 : Int) * (e1.toRat.2 : Int) := by ac_rfl
        rw [s1, s2, s3] at h
        rw [Int.add_comm] at h
        exact int_eq_sub_of_add_eq h
      have habs := congrArg Int.natAbs hid
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
      have hsym : ((r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)) * (r1.toRat.2 : Int) -
          r1.toRat.1 * ((r0.toRat.2 * w2.toRat.2 : Nat) : Int)).natAbs =
          (r1.toRat.1 * ((r0.toRat.2 * w2.toRat.2 : Nat) : Int) -
            (r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)) * (r1.toRat.2 : Int)).natAbs := by
        rw [show (r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)) * (r1.toRat.2 : Int) -
          r1.toRat.1 * ((r0.toRat.2 * w2.toRat.2 : Nat) : Int) =
          -(r1.toRat.1 * ((r0.toRat.2 * w2.toRat.2 : Nat) : Int) -
            (r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)) * (r1.toRat.2 : Int)) by omega,
          Int.natAbs_neg]
      rw [hsym] at habs
      have h2 := hr1_err.2
      rw [show (54 - ((J : Int) - 1038)).toNat = 1092 - J by omega,
        show (((J : Int) - 1038) - 54).toNat = 0 by omega, Nat.pow_zero, Nat.mul_one] at h2
      have h3 := Nat.mul_le_mul_right e1.toRat.2 h2
      have hL : (r1.toRat.1 * ((r0.toRat.2 * w2.toRat.2 : Nat) : Int) -
          (r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)) * (r1.toRat.2 : Int)).natAbs *
          2 ^ (1092 - J) * e1.toRat.2 =
          (e1.toRat.1.natAbs * 2 ^ (1092 - J)) * (r0.toRat.2 * w2.toRat.2 * r1.toRat.2) := by
        calc
          _ = (r1.toRat.1 * ((r0.toRat.2 * w2.toRat.2 : Nat) : Int) -
                (r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)) * (r1.toRat.2 : Int)).natAbs *
                e1.toRat.2 * 2 ^ (1092 - J) := by ac_rfl
          _ = e1.toRat.1.natAbs * (r0.toRat.2 * w2.toRat.2) * r1.toRat.2 * 2 ^ (1092 - J) := by rw [← habs]
          _ = _ := by ac_rfl
      have hR : r0.toRat.2 * w2.toRat.2 * r1.toRat.2 * e1.toRat.2 =
          e1.toRat.2 * (r0.toRat.2 * w2.toRat.2 * r1.toRat.2) := by ac_rfl
      rw [hL, hR] at h3
      exact Nat.le_of_mul_le_mul_right h3 (Nat.mul_pos (Nat.mul_pos (den_pos r0 hr0_fin) (den_pos w2 hw2_fin)) (den_pos r1 hr1_fin))
    -- Compute `w1_new = muladd_float fn pio2_2t_c (neg_float e1)`!
    generalize hw1_def : muladd_float fn pio2_2t_c (neg_float e1) = w1_new
    have hne1_fin : e1.neg.isfinite = true := by rw [DivisionZero.neg_finite .f64]; exact he1_fin
    have hne1_rat := RemainderSigned.neg_toRat .f64 e1 he1_fin
    have hw1_rr : w1_new = Fl.roundRat
        (fn.toRat.1 * pio2_2t_c.toRat.1 * (e1.toRat.2 : Int) - e1.toRat.1 * ((fn.toRat.2 * pio2_2t_c.toRat.2 : Nat) : Int))
        (fn.toRat.2 * pio2_2t_c.toRat.2 * e1.toRat.2) ((fn.signbit ^^ pio2_2t_c.signbit) && e1.neg.signbit) := by
      rw [← hw1_def, neg_float_eq, muladd_float_eq fn pio2_2t_c e1.neg hfn pio2_2t_props.1 hne1_fin, hne1_rat]
      dsimp only; rw [Int.neg_mul, ← Int.sub_eq_add_neg]
    have hw1_cap : (fn.toRat.1 * pio2_2t_c.toRat.1 * (e1.toRat.2 : Int) -
        e1.toRat.1 * ((fn.toRat.2 * pio2_2t_c.toRat.2 : Nat) : Int)).natAbs * 2 ^ (-((J : Int) - 1089)).toNat <
        (fn.toRat.2 * pio2_2t_c.toRat.2 * e1.toRat.2) * 2 ^ ((J : Int) - 1089).toNat := by
      rw [show (-((J : Int) - 1089)).toNat = 1089 - J by omega,
        show ((J : Int) - 1089).toNat = 0 by omega, Nat.pow_zero, Nat.mul_one, hfn_val, pio2_2t_props.2]
      dsimp only
      have htri := Int.natAbs_sub_le (z * (fn.toRat.2 : Int) * 5376105825661043 * (e1.toRat.2 : Int))
        (e1.toRat.1 * ((fn.toRat.2 * 2 ^ 121 : Nat) : Int))
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
      have hm := Nat.mul_le_mul_right (2 ^ (1089 - J) * 8) htri
      rw [Nat.add_mul] at hm
      have hpow1 : 2 ^ (J - 1022) * 2 ^ (1089 - J) = 2 ^ 67 := by rw [← Nat.pow_add]; congr 1; omega
      have hpow2 : 2 ^ (1089 - J) * 8 = 2 ^ (1092 - J) := by
        rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add]; congr 1; omega
      have hA : z.natAbs * fn.toRat.2 * 5376105825661043 * e1.toRat.2 * (2 ^ (1089 - J) * 8) ≤
          2 ^ 67 * 5376105825661043 * 8 * (fn.toRat.2 * e1.toRat.2) := by
        have := Nat.mul_le_mul_right (5376105825661043 * 2 ^ (1089 - J) * 8 * (fn.toRat.2 * e1.toRat.2)) hz_J
        calc
          _ = z.natAbs * (5376105825661043 * 2 ^ (1089 - J) * 8 * (fn.toRat.2 * e1.toRat.2)) := by ac_rfl
          _ ≤ 2 ^ (J - 1022) * (5376105825661043 * 2 ^ (1089 - J) * 8 * (fn.toRat.2 * e1.toRat.2)) := this
          _ = (2 ^ (J - 1022) * 2 ^ (1089 - J)) * 5376105825661043 * 8 * (fn.toRat.2 * e1.toRat.2) := by ac_rfl
          _ = _ := by rw [hpow1]
      have hB : e1.toRat.1.natAbs * (fn.toRat.2 * 2 ^ 121) * (2 ^ (1089 - J) * 8) ≤
          2 ^ 121 * (fn.toRat.2 * e1.toRat.2) := by
        rw [hpow2]
        have := Nat.mul_le_mul_right (fn.toRat.2 * 2 ^ 121) he1_bound
        calc
          _ = e1.toRat.1.natAbs * 2 ^ (1092 - J) * (fn.toRat.2 * 2 ^ 121) := by ac_rfl
          _ ≤ e1.toRat.2 * (fn.toRat.2 * 2 ^ 121) := this
          _ = _ := by ac_rfl
      have hc : 2 ^ 67 * 5376105825661043 * 8 + 2 ^ 121 < 2 ^ 121 * 8 := by decide
      have hpos_d : 0 < fn.toRat.2 * e1.toRat.2 := Nat.mul_pos (den_pos fn hfn) (den_pos e1 he1_fin)
      have hlt := Nat.mul_lt_mul_of_pos_right hc hpos_d
      rw [Nat.add_mul] at hlt
      have hL : (z * (fn.toRat.2 : Int) * 5376105825661043 * (e1.toRat.2 : Int) -
          e1.toRat.1 * ((fn.toRat.2 * 2 ^ 121 : Nat) : Int)).natAbs * (2 ^ (1089 - J) * 8) =
          ((z * (fn.toRat.2 : Int) * 5376105825661043 * (e1.toRat.2 : Int) -
            e1.toRat.1 * ((fn.toRat.2 * 2 ^ 121 : Nat) : Int)).natAbs * 2 ^ (1089 - J)) * 8 := by ac_rfl
      have hR : 2 ^ 121 * 8 * (fn.toRat.2 * e1.toRat.2) = (fn.toRat.2 * 2 ^ 121 * e1.toRat.2) * 8 := by ac_rfl
      rw [hL] at hm; rw [hR] at hlt
      exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hm (Nat.lt_of_le_of_lt (Nat.add_le_add hA hB) hlt))
    have hw1_err := round64_err_int
      (fn.toRat.1 * pio2_2t_c.toRat.1 * (e1.toRat.2 : Int) - e1.toRat.1 * ((fn.toRat.2 * pio2_2t_c.toRat.2 : Nat) : Int))
      (fn.toRat.2 * pio2_2t_c.toRat.2 * e1.toRat.2) ((fn.signbit ^^ pio2_2t_c.signbit) && e1.neg.signbit)
      ((J : Int) - 1089)
      (Nat.mul_pos (Nat.mul_pos (den_pos fn hfn) (den_pos pio2_2t_c pio2_2t_props.1)) (den_pos e1 he1_fin))
      (by omega) (by omega) hw1_cap
    rw [← hw1_rr] at hw1_err
    have hw1_fin : w1_new.isfinite = true := hw1_err.1
    have hw1_err_s : (w1_new.toRat.1 * ((2 ^ 121 * e1.toRat.2 : Nat) : Int) -
        (z * 5376105825661043 * (e1.toRat.2 : Int) - e1.toRat.1 * (2 ^ 121 : Nat)) * (w1_new.toRat.2 : Int)).natAbs *
        2 ^ (1143 - J) ≤ 2 ^ 121 * e1.toRat.2 * w1_new.toRat.2 := by
      have h := hw1_err.2
      rw [hfn_val, pio2_2t_props.2] at h; dsimp only at h
      rw [show (54 - ((J : Int) - 1089)).toNat = 1143 - J by omega,
        show (((J : Int) - 1089) - 54).toNat = 0 by omega, Nat.pow_zero, Nat.mul_one] at h
      have hfac : w1_new.toRat.1 * ((fn.toRat.2 * 2 ^ 121 * e1.toRat.2 : Nat) : Int) -
          (z * (fn.toRat.2 : Int) * 5376105825661043 * (e1.toRat.2 : Int) - e1.toRat.1 * ((fn.toRat.2 * 2 ^ 121 : Nat) : Int)) *
            (w1_new.toRat.2 : Int) =
          (w1_new.toRat.1 * ((2 ^ 121 * e1.toRat.2 : Nat) : Int) -
            (z * 5376105825661043 * (e1.toRat.2 : Int) - e1.toRat.1 * (2 ^ 121 : Nat)) * (w1_new.toRat.2 : Int)) *
            (fn.toRat.2 : Int) := by
        simp only [Int.natCast_mul, Int.sub_mul]
        have s1 : w1_new.toRat.1 * ((fn.toRat.2 : Int) * (2 ^ 121 : Nat) * (e1.toRat.2 : Int)) =
            w1_new.toRat.1 * ((2 ^ 121 : Nat) * (e1.toRat.2 : Int)) * (fn.toRat.2 : Int) := by ac_rfl
        have s2 : z * (fn.toRat.2 : Int) * 5376105825661043 * (e1.toRat.2 : Int) * (w1_new.toRat.2 : Int) =
            z * 5376105825661043 * (e1.toRat.2 : Int) * (w1_new.toRat.2 : Int) * (fn.toRat.2 : Int) := by ac_rfl
        have s3 : e1.toRat.1 * ((fn.toRat.2 : Int) * (2 ^ 121 : Nat)) * (w1_new.toRat.2 : Int) =
            e1.toRat.1 * (2 ^ 121 : Nat) * (w1_new.toRat.2 : Int) * (fn.toRat.2 : Int) := by ac_rfl
        rw [s1, s2, s3]
      rw [hfac, Int.natAbs_mul, Int.natAbs_natCast] at h
      have hL : (w1_new.toRat.1 * ((2 ^ 121 * e1.toRat.2 : Nat) : Int) -
          (z * 5376105825661043 * (e1.toRat.2 : Int) - e1.toRat.1 * (2 ^ 121 : Nat)) * (w1_new.toRat.2 : Int)).natAbs *
          fn.toRat.2 * 2 ^ (1143 - J) =
          ((w1_new.toRat.1 * ((2 ^ 121 * e1.toRat.2 : Nat) : Int) -
            (z * 5376105825661043 * (e1.toRat.2 : Int) - e1.toRat.1 * (2 ^ 121 : Nat)) * (w1_new.toRat.2 : Int)).natAbs *
            2 ^ (1143 - J)) * fn.toRat.2 := by ac_rfl
      have hR : fn.toRat.2 * 2 ^ 121 * e1.toRat.2 * w1_new.toRat.2 = (2 ^ 121 * e1.toRat.2 * w1_new.toRat.2) * fn.toRat.2 := by ac_rfl
      rw [hL, hR] at h
      exact Nat.le_of_mul_le_mul_right h (den_pos fn hfn)
    have hw1_abs : w1_new.toRat.1.natAbs * 2 ^ (1088 - J) < w1_new.toRat.2 := by
      have htri := Int.natAbs_add_le
        (w1_new.toRat.1 * ((fn.toRat.2 * pio2_2t_c.toRat.2 * e1.toRat.2 : Nat) : Int) -
          (fn.toRat.1 * pio2_2t_c.toRat.1 * (e1.toRat.2 : Int) - e1.toRat.1 * ((fn.toRat.2 * pio2_2t_c.toRat.2 : Nat) : Int)) *
            (w1_new.toRat.2 : Int))
        ((fn.toRat.1 * pio2_2t_c.toRat.1 * (e1.toRat.2 : Int) - e1.toRat.1 * ((fn.toRat.2 * pio2_2t_c.toRat.2 : Nat) : Int)) *
          (w1_new.toRat.2 : Int))
      simp only [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast] at htri
      have h1 := Nat.mul_le_mul_right (2 ^ (1143 - J)) htri
      rw [Nat.add_mul] at h1
      have he := hw1_err.2
      rw [show (54 - ((J : Int) - 1089)).toNat = 1143 - J by omega,
        show (((J : Int) - 1089) - 54).toNat = 0 by omega, Nat.pow_zero, Nat.mul_one] at he
      have hcap' : (fn.toRat.1 * pio2_2t_c.toRat.1 * (e1.toRat.2 : Int) -
          e1.toRat.1 * ((fn.toRat.2 * pio2_2t_c.toRat.2 : Nat) : Int)).natAbs * 2 ^ (1089 - J) <
          fn.toRat.2 * pio2_2t_c.toRat.2 * e1.toRat.2 := by
        simpa [show (-((J : Int) - 1089)).toNat = 1089 - J by omega,
          show ((J : Int) - 1089).toNat = 0 by omega] using hw1_cap
      have hpowA : 2 ^ (1143 - J) = 2 ^ (1089 - J) * 2 ^ 54 := by rw [← Nat.pow_add]; congr 1; omega
      have hpowB : 2 ^ (1143 - J) = 2 ^ (1088 - J) * 2 ^ 55 := by rw [← Nat.pow_add]; congr 1; omega
      have hB : (fn.toRat.1 * pio2_2t_c.toRat.1 * (e1.toRat.2 : Int) -
          e1.toRat.1 * ((fn.toRat.2 * pio2_2t_c.toRat.2 : Nat) : Int)).natAbs * w1_new.toRat.2 * 2 ^ (1143 - J) <
          2 ^ 54 * (fn.toRat.2 * pio2_2t_c.toRat.2 * e1.toRat.2 * w1_new.toRat.2) := by
        rw [hpowA]
        have := Nat.mul_lt_mul_of_pos_right hcap' (Nat.mul_pos (den_pos w1_new hw1_fin) (by decide : 0 < 2 ^ 54))
        calc
          _ = (fn.toRat.1 * pio2_2t_c.toRat.1 * (e1.toRat.2 : Int) -
                e1.toRat.1 * ((fn.toRat.2 * pio2_2t_c.toRat.2 : Nat) : Int)).natAbs * 2 ^ (1089 - J) * (w1_new.toRat.2 * 2 ^ 54) := by ac_rfl
          _ < fn.toRat.2 * pio2_2t_c.toRat.2 * e1.toRat.2 * (w1_new.toRat.2 * 2 ^ 54) := this
          _ = _ := by ac_rfl
      have hc : 1 + 2 ^ 54 < 2 ^ 55 := by decide
      have hL : w1_new.toRat.1.natAbs * (fn.toRat.2 * pio2_2t_c.toRat.2 * e1.toRat.2) * 2 ^ (1143 - J) =
          (w1_new.toRat.1.natAbs * 2 ^ (1088 - J)) * (fn.toRat.2 * pio2_2t_c.toRat.2 * e1.toRat.2 * 2 ^ 55) := by
        rw [hpowB]; ac_rfl
      have hpos_d : 0 < fn.toRat.2 * pio2_2t_c.toRat.2 * e1.toRat.2 * w1_new.toRat.2 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (den_pos fn hfn) (den_pos pio2_2t_c pio2_2t_props.1)) (den_pos e1 he1_fin)) (den_pos w1_new hw1_fin)
      have hlt := Nat.mul_lt_mul_of_pos_right hc hpos_d
      rw [Nat.add_mul, Nat.one_mul] at hlt
      rw [hL] at h1
      have hR : 2 ^ 55 * (fn.toRat.2 * pio2_2t_c.toRat.2 * e1.toRat.2 * w1_new.toRat.2) =
          w1_new.toRat.2 * (fn.toRat.2 * pio2_2t_c.toRat.2 * e1.toRat.2 * 2 ^ 55) := by ac_rfl
      rw [hR] at hlt
      exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt he hB) (Nat.le_of_lt hlt)))
    -- Exact error of `r1 - w1_new` relative to `x - z * Pio2CW`: `≤ 2^(-90)`!
    have hr1_w1_acc : ((r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)) *
          ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
        (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) *
          ((r1.toRat.2 * w1_new.toRat.2 : Nat) : Int)).natAbs * 2 ^ 90 ≤
        x.toRat.2 * r1.toRat.2 * w1_new.toRat.2 * 2 ^ 156 := by
      -- Identity: `(r1 - w1_new) - (x - z * Pio2CW) = z * (Pio2CW - pio2_1 - pio2_2 - pio2_2t) - (w1_new - (z * pio2_2t - e1))`
      -- Multiply by `e1.2 * r0.2 * w2.2` to use `hr1_e1_exact.2` directly!
      have hid : ((r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
          (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((r1.toRat.2 * w1_new.toRat.2 : Nat) : Int)) *
          ((e1.toRat.2 * r0.toRat.2 * w2.toRat.2 : Nat) : Int) =
          z * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat) - 2242054355 * (2 ^ 91 : Nat) - 5376105825661043 * (2 ^ 35 : Nat)) *
            ((x.toRat.2 * r1.toRat.2 * w1_new.toRat.2 * e1.toRat.2 * r0.toRat.2 * w2.toRat.2 : Nat) : Int) -
          (w1_new.toRat.1 * ((2 ^ 121 * e1.toRat.2 : Nat) : Int) -
            (z * 5376105825661043 * (e1.toRat.2 : Int) - e1.toRat.1 * (2 ^ 121 : Nat)) * (w1_new.toRat.2 : Int)) *
            (2 ^ 35 : Nat) * ((x.toRat.2 * r1.toRat.2 * r0.toRat.2 * w2.toRat.2 : Nat) : Int) := by
        have hx_156 : x.toRat.1 * (2 ^ 156 : Nat) = mx * (2 ^ 106 : Nat) * (x.toRat.2 : Int) := by
          rw [show (2 ^ 156 : Nat) = 2 ^ 50 * 2 ^ 106 by decide, Int.natCast_mul, ← Int.mul_assoc, hmx]; ac_rfl
        have hr0_156 : r0.toRat.1 * (2 ^ 156 : Nat) = mr0 * (2 ^ 106 : Nat) * (r0.toRat.2 : Int) := by
          rw [show (2 ^ 156 : Nat) = 2 ^ 50 * 2 ^ 106 by decide, Int.natCast_mul, ← Int.mul_assoc, hr0_grid]; ac_rfl
        have hw2_156 : w2.toRat.1 * (2 ^ 156 : Nat) = z * (2242054355 * (2 ^ 91 : Nat)) * (w2.toRat.2 : Int) := by
          rw [show (2 ^ 156 : Nat) = 2 ^ 65 * 2 ^ 91 by decide, Int.natCast_mul, ← Int.mul_assoc, hw2_grid]; ac_rfl
        have hr1_e1_156 : (r1.toRat.1 * (e1.toRat.2 : Int) + e1.toRat.1 * (r1.toRat.2 : Int)) * ((r0.toRat.2 * w2.toRat.2 : Nat) : Int) * (2 ^ 156 : Nat) =
            (mr0 * (2 ^ 106 : Nat) - z * (2242054355 * (2 ^ 91 : Nat))) * ((r0.toRat.2 * w2.toRat.2 * r1.toRat.2 * e1.toRat.2 : Nat) : Int) := by
          rw [hr1_e1_exact.2]
          simp only [Int.sub_mul, Int.natCast_mul]
          calc
            r0.toRat.1 * (w2.toRat.2 : Int) * ((r1.toRat.2 : Int) * (e1.toRat.2 : Int)) * (2 ^ 156 : Nat) -
              w2.toRat.1 * (r0.toRat.2 : Int) * ((r1.toRat.2 : Int) * (e1.toRat.2 : Int)) * (2 ^ 156 : Nat) =
              (r0.toRat.1 * (2 ^ 156 : Nat)) * ((w2.toRat.2 : Int) * (r1.toRat.2 : Int) * (e1.toRat.2 : Int)) -
              (w2.toRat.1 * (2 ^ 156 : Nat)) * ((r0.toRat.2 : Int) * (r1.toRat.2 : Int) * (e1.toRat.2 : Int)) := by congr 1 <;> ac_rfl
            _ = mr0 * (2 ^ 106 : Nat) * ((r0.toRat.2 : Int) * (w2.toRat.2 : Int) * (r1.toRat.2 : Int) * (e1.toRat.2 : Int)) -
                z * (2242054355 * (2 ^ 91 : Nat)) * ((r0.toRat.2 : Int) * (w2.toRat.2 : Int) * (r1.toRat.2 : Int) * (e1.toRat.2 : Int)) := by
                rw [hr0_156, hw2_156]; congr 1 <;> ac_rfl
            _ = _ := by rw [← Int.sub_mul]
        have hmr0_106 : mr0 * (2 ^ 106 : Nat) = mx * (2 ^ 106 : Nat) - z * (1686629713 * (2 ^ 126 : Nat)) := by
          change (mx - z * 1686629713 * (2 ^ 20 : Nat)) * (2 ^ 106 : Nat) = _
          rw [Int.sub_mul]; congr 1
          rw [Int.mul_assoc, Int.mul_assoc, ← Int.natCast_mul, show 2 ^ 20 * 2 ^ 106 = 2 ^ 126 by decide]
        have hpow156 : ((2 ^ 121 : Nat) : Int) * (2 ^ 35 : Nat) = (2 ^ 156 : Nat) := by
          rw [← Int.natCast_mul]
        have hmul_r1e1 := congrArg (· * ((x.toRat.2 * w1_new.toRat.2 : Nat) : Int)) hr1_e1_156
        simp only [Int.add_mul, Int.sub_mul, Int.mul_sub, Int.natCast_mul] at hmul_r1e1 ⊢
        rw [hx_156]
        rw [hmr0_106, Int.sub_mul, Int.sub_mul] at hmul_r1e1
        -- Rearrange terms cleanly!
        have a1 : r1.toRat.1 * (w1_new.toRat.2 : Int) * ((x.toRat.2 : Int) * (2 ^ 156 : Nat)) *
            ((e1.toRat.2 : Int) * (r0.toRat.2 : Int) * (w2.toRat.2 : Int)) =
            r1.toRat.1 * (e1.toRat.2 : Int) * ((r0.toRat.2 : Int) * (w2.toRat.2 : Int)) * (2 ^ 156 : Nat) *
              ((x.toRat.2 : Int) * (w1_new.toRat.2 : Int)) := by ac_rfl
        have a2 : e1.toRat.1 * (2 ^ 121 : Nat) * (w1_new.toRat.2 : Int) * (2 ^ 35 : Nat) *
            ((x.toRat.2 : Int) * (r1.toRat.2 : Int) * (r0.toRat.2 : Int) * (w2.toRat.2 : Int)) =
            e1.toRat.1 * (r1.toRat.2 : Int) * ((r0.toRat.2 : Int) * (w2.toRat.2 : Int)) * (2 ^ 156 : Nat) *
              ((x.toRat.2 : Int) * (w1_new.toRat.2 : Int)) := by
          calc
            _ = e1.toRat.1 * (r1.toRat.2 : Int) * ((r0.toRat.2 : Int) * (w2.toRat.2 : Int)) * (((2 ^ 121 : Nat) : Int) * (2 ^ 35 : Nat)) *
                  ((x.toRat.2 : Int) * (w1_new.toRat.2 : Int)) := by ac_rfl
            _ = _ := by rw [hpow156]
        have a3 : w1_new.toRat.1 * (r1.toRat.2 : Int) * ((x.toRat.2 : Int) * (2 ^ 156 : Nat)) *
            ((e1.toRat.2 : Int) * (r0.toRat.2 : Int) * (w2.toRat.2 : Int)) =
            w1_new.toRat.1 * ((2 ^ 121 : Nat) * (e1.toRat.2 : Int)) * (2 ^ 35 : Nat) *
              ((x.toRat.2 : Int) * (r1.toRat.2 : Int) * (r0.toRat.2 : Int) * (w2.toRat.2 : Int)) := by
          calc
            _ = w1_new.toRat.1 * (e1.toRat.2 : Int) * (2 ^ 156 : Nat) *
                  ((x.toRat.2 : Int) * (r1.toRat.2 : Int) * (r0.toRat.2 : Int) * (w2.toRat.2 : Int)) := by ac_rfl
            _ = w1_new.toRat.1 * (e1.toRat.2 : Int) * (((2 ^ 121 : Nat) : Int) * (2 ^ 35 : Nat)) *
                  ((x.toRat.2 : Int) * (r1.toRat.2 : Int) * (r0.toRat.2 : Int) * (w2.toRat.2 : Int)) := by rw [← hpow156]
            _ = _ := by ac_rfl
        have a4 : mx * (2 ^ 106 : Nat) * (x.toRat.2 : Int) * ((r1.toRat.2 : Int) * (w1_new.toRat.2 : Int)) *
            ((e1.toRat.2 : Int) * (r0.toRat.2 : Int) * (w2.toRat.2 : Int)) =
            mx * (2 ^ 106 : Nat) * ((r0.toRat.2 : Int) * (w2.toRat.2 : Int) * (r1.toRat.2 : Int) * (e1.toRat.2 : Int)) *
              ((x.toRat.2 : Int) * (w1_new.toRat.2 : Int)) := by ac_rfl
        have a5 : z * (1686629713 * (2 ^ 126 : Nat)) *
            ((r0.toRat.2 : Int) * (w2.toRat.2 : Int) * (r1.toRat.2 : Int) * (e1.toRat.2 : Int)) *
            ((x.toRat.2 : Int) * (w1_new.toRat.2 : Int)) =
            z * (1686629713 * (2 ^ 126 : Nat)) *
              ((x.toRat.2 : Int) * (r1.toRat.2 : Int) * (w1_new.toRat.2 : Int) * (e1.toRat.2 : Int) * (r0.toRat.2 : Int) * (w2.toRat.2 : Int)) := by ac_rfl
        have a6 : z * (2242054355 * (2 ^ 91 : Nat)) *
            ((r0.toRat.2 : Int) * (w2.toRat.2 : Int) * (r1.toRat.2 : Int) * (e1.toRat.2 : Int)) *
            ((x.toRat.2 : Int) * (w1_new.toRat.2 : Int)) =
            z * (2242054355 * (2 ^ 91 : Nat)) *
              ((x.toRat.2 : Int) * (r1.toRat.2 : Int) * (w1_new.toRat.2 : Int) * (e1.toRat.2 : Int) * (r0.toRat.2 : Int) * (w2.toRat.2 : Int)) := by ac_rfl
        have a7 : z * 5376105825661043 * (e1.toRat.2 : Int) * (w1_new.toRat.2 : Int) * (2 ^ 35 : Nat) *
            ((x.toRat.2 : Int) * (r1.toRat.2 : Int) * (r0.toRat.2 : Int) * (w2.toRat.2 : Int)) =
            z * (5376105825661043 * (2 ^ 35 : Nat)) *
              ((x.toRat.2 : Int) * (r1.toRat.2 : Int) * (w1_new.toRat.2 : Int) * (e1.toRat.2 : Int) * (r0.toRat.2 : Int) * (w2.toRat.2 : Int)) := by ac_rfl
        have a8 : z * (Pio2CW_num : Int) * (x.toRat.2 : Int) * ((r1.toRat.2 : Int) * (w1_new.toRat.2 : Int)) *
            ((e1.toRat.2 : Int) * (r0.toRat.2 : Int) * (w2.toRat.2 : Int)) =
            z * (Pio2CW_num : Int) *
              ((x.toRat.2 : Int) * (r1.toRat.2 : Int) * (w1_new.toRat.2 : Int) * (e1.toRat.2 : Int) * (r0.toRat.2 : Int) * (w2.toRat.2 : Int)) := by ac_rfl
        rw [a1, a2, a3, a4, a7, a8]
        rw [a5, a6] at hmul_r1e1
        omega
      have htri := Int.natAbs_sub_le
        (z * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat) - 2242054355 * (2 ^ 91 : Nat) - 5376105825661043 * (2 ^ 35 : Nat)) *
          ((x.toRat.2 * r1.toRat.2 * w1_new.toRat.2 * e1.toRat.2 * r0.toRat.2 * w2.toRat.2 : Nat) : Int))
        ((w1_new.toRat.1 * ((2 ^ 121 * e1.toRat.2 : Nat) : Int) -
          (z * 5376105825661043 * (e1.toRat.2 : Int) - e1.toRat.1 * (2 ^ 121 : Nat)) * (w1_new.toRat.2 : Int)) *
          (2 ^ 35 : Nat) * ((x.toRat.2 * r1.toRat.2 * r0.toRat.2 * w2.toRat.2 : Nat) : Int))
      rw [← hid] at htri
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
      have h1 := Nat.mul_le_mul_right (2 ^ 90) htri
      rw [Nat.add_mul] at h1
      have hpow_100 : 2 ^ 90 ≤ 2 ^ (1143 - J) := Nat.pow_le_pow_right (by decide) (by omega)
      have hA : z.natAbs * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat) - 2242054355 * (2 ^ 91 : Nat) -
          5376105825661043 * (2 ^ 35 : Nat)).natAbs *
          (x.toRat.2 * r1.toRat.2 * w1_new.toRat.2 * e1.toRat.2 * r0.toRat.2 * w2.toRat.2) * 2 ^ 90 ≤
          2 ^ 20 * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat) - 2242054355 * (2 ^ 91 : Nat) -
            5376105825661043 * (2 ^ 35 : Nat)).natAbs * 2 ^ 90 *
            (x.toRat.2 * r1.toRat.2 * w1_new.toRat.2 * e1.toRat.2 * r0.toRat.2 * w2.toRat.2) := by
        have := Nat.mul_le_mul_right (((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat) - 2242054355 * (2 ^ 91 : Nat) -
          5376105825661043 * (2 ^ 35 : Nat)).natAbs * 2 ^ 90 *
          (x.toRat.2 * r1.toRat.2 * w1_new.toRat.2 * e1.toRat.2 * r0.toRat.2 * w2.toRat.2)) hz_hi
        calc
          _ = z.natAbs * (((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat) - 2242054355 * (2 ^ 91 : Nat) -
                5376105825661043 * (2 ^ 35 : Nat)).natAbs * 2 ^ 90 *
                (x.toRat.2 * r1.toRat.2 * w1_new.toRat.2 * e1.toRat.2 * r0.toRat.2 * w2.toRat.2)) := by ac_rfl
          _ ≤ _ := this
          _ = _ := by ac_rfl
      have hB : (w1_new.toRat.1 * ((2 ^ 121 * e1.toRat.2 : Nat) : Int) -
          (z * 5376105825661043 * (e1.toRat.2 : Int) - e1.toRat.1 * (2 ^ 121 : Nat)) * (w1_new.toRat.2 : Int)).natAbs *
          2 ^ 35 * (x.toRat.2 * r1.toRat.2 * r0.toRat.2 * w2.toRat.2) * 2 ^ 90 ≤
          2 ^ 146 * (x.toRat.2 * r1.toRat.2 * w1_new.toRat.2 * e1.toRat.2 * r0.toRat.2 * w2.toRat.2) := by
        -- Actually `2^90 * 2^10 = 2^100 ≤ 2^(1143 - J)`! Let's use `2^100 ≤ 2^(1143 - J)`!
        have hpow_100' : 2 ^ 90 * 2 ^ 10 ≤ 2 ^ (1143 - J) := by
          rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have hw1_100 : (w1_new.toRat.1 * ((2 ^ 121 * e1.toRat.2 : Nat) : Int) -
            (z * 5376105825661043 * (e1.toRat.2 : Int) - e1.toRat.1 * (2 ^ 121 : Nat)) * (w1_new.toRat.2 : Int)).natAbs *
            (2 ^ 90 * 2 ^ 10) ≤ 2 ^ 121 * e1.toRat.2 * w1_new.toRat.2 :=
          Nat.le_trans (Nat.mul_le_mul_left _ hpow_100') hw1_err_s
        have h2 := Nat.mul_le_mul_right (2 ^ 35 * (x.toRat.2 * r1.toRat.2 * r0.toRat.2 * w2.toRat.2)) hw1_100
        have hL2 : (w1_new.toRat.1 * ((2 ^ 121 * e1.toRat.2 : Nat) : Int) -
            (z * 5376105825661043 * (e1.toRat.2 : Int) - e1.toRat.1 * (2 ^ 121 : Nat)) * (w1_new.toRat.2 : Int)).natAbs *
            2 ^ 35 * (x.toRat.2 * r1.toRat.2 * r0.toRat.2 * w2.toRat.2) * 2 ^ 90 * 2 ^ 10 =
            (w1_new.toRat.1 * ((2 ^ 121 * e1.toRat.2 : Nat) : Int) -
              (z * 5376105825661043 * (e1.toRat.2 : Int) - e1.toRat.1 * (2 ^ 121 : Nat)) * (w1_new.toRat.2 : Int)).natAbs *
              (2 ^ 90 * 2 ^ 10) * (2 ^ 35 * (x.toRat.2 * r1.toRat.2 * r0.toRat.2 * w2.toRat.2)) := by ac_rfl
        have hR2 : 2 ^ 121 * e1.toRat.2 * w1_new.toRat.2 * (2 ^ 35 * (x.toRat.2 * r1.toRat.2 * r0.toRat.2 * w2.toRat.2)) =
            2 ^ 146 * (x.toRat.2 * r1.toRat.2 * w1_new.toRat.2 * e1.toRat.2 * r0.toRat.2 * w2.toRat.2) * 2 ^ 10 := by
          calc
            _ = (2 ^ 121 * 2 ^ 35) * (x.toRat.2 * r1.toRat.2 * w1_new.toRat.2 * e1.toRat.2 * r0.toRat.2 * w2.toRat.2) := by ac_rfl
            _ = (2 ^ 146 * 2 ^ 10) * (x.toRat.2 * r1.toRat.2 * w1_new.toRat.2 * e1.toRat.2 * r0.toRat.2 * w2.toRat.2) := by
                rw [show 2 ^ 121 * 2 ^ 35 = 2 ^ 146 * 2 ^ 10 by decide]
            _ = _ := by ac_rfl
        rw [← hL2, hR2] at h2
        exact Nat.le_of_mul_le_mul_right h2 (by decide)
      have hc : 2 ^ 20 * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat) - 2242054355 * (2 ^ 91 : Nat) -
          5376105825661043 * (2 ^ 35 : Nat)).natAbs * 2 ^ 90 + 2 ^ 146 ≤ 2 ^ 156 := by decide
      have hC := Nat.mul_le_mul_right (x.toRat.2 * r1.toRat.2 * w1_new.toRat.2 * e1.toRat.2 * r0.toRat.2 * w2.toRat.2) hc
      rw [Nat.add_mul] at hC
      have hL : ((r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
          (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((r1.toRat.2 * w1_new.toRat.2 : Nat) : Int)).natAbs *
          (e1.toRat.2 * r0.toRat.2 * w2.toRat.2) * 2 ^ 90 =
          (((r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
            (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((r1.toRat.2 * w1_new.toRat.2 : Nat) : Int)).natAbs * 2 ^ 90) *
            (e1.toRat.2 * r0.toRat.2 * w2.toRat.2) := by ac_rfl
      have hR : 2 ^ 156 * (x.toRat.2 * r1.toRat.2 * w1_new.toRat.2 * e1.toRat.2 * r0.toRat.2 * w2.toRat.2) =
          (x.toRat.2 * r1.toRat.2 * w1_new.toRat.2 * 2 ^ 156) * (e1.toRat.2 * r0.toRat.2 * w2.toRat.2) := by ac_rfl
      rw [hL] at h1; rw [hR] at hC
      have hpos_m : 0 < e1.toRat.2 * r0.toRat.2 * w2.toRat.2 :=
        Nat.mul_pos (Nat.mul_pos (den_pos e1 he1_fin) (den_pos r0 hr0_fin)) (den_pos w2 hw2_fin)
      exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add hA hB) hC)) hpos_m
    -- Now `|r1 - w1_new| < 0.7855 < 1` AND `|r1 - w1_new| < 2^(J - 1036)`!
    have hr1_w1_lt7855 : (r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)).natAbs * 10000 <
        7855 * (r1.toRat.2 * w1_new.toRat.2) := by
      have htri := Int.natAbs_add_le
        ((r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
          (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((r1.toRat.2 * w1_new.toRat.2 : Nat) : Int))
        ((x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((r1.toRat.2 * w1_new.toRat.2 : Nat) : Int))
      simp only [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast] at htri
      have h1 := Nat.mul_le_mul_right (100000 * 2 ^ 90) htri
      rw [Nat.add_mul] at h1
      have hA : ((r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
          (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((r1.toRat.2 * w1_new.toRat.2 : Nat) : Int)).natAbs *
          (100000 * 2 ^ 90) ≤ 100000 * 2 ^ 156 * (x.toRat.2 * r1.toRat.2 * w1_new.toRat.2) := by
        have := Nat.mul_le_mul_right 100000 hr1_w1_acc
        calc
          _ = ((r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
                (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((r1.toRat.2 * w1_new.toRat.2 : Nat) : Int)).natAbs *
                2 ^ 90 * 100000 := by ac_rfl
          _ ≤ x.toRat.2 * r1.toRat.2 * w1_new.toRat.2 * 2 ^ 156 * 100000 := this
          _ = _ := by ac_rfl
      have hB : (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)).natAbs *
          (r1.toRat.2 * w1_new.toRat.2) * (100000 * 2 ^ 90) ≤
          78541 * 2 ^ 156 * 2 ^ 90 * (x.toRat.2 * r1.toRat.2 * w1_new.toRat.2) := by
        have := Nat.mul_le_mul_right (r1.toRat.2 * w1_new.toRat.2 * 2 ^ 90) hx_sub_z_cw
        calc
          _ = (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)).natAbs * 100000 * (r1.toRat.2 * w1_new.toRat.2 * 2 ^ 90) := by ac_rfl
          _ ≤ 78541 * (x.toRat.2 * 2 ^ 156) * (r1.toRat.2 * w1_new.toRat.2 * 2 ^ 90) := this
          _ = _ := by ac_rfl
      have hc : 100000 * 2 ^ 156 + 78541 * 2 ^ 156 * 2 ^ 90 < 78550 * 2 ^ 156 * 2 ^ 90 := by decide
      have hpos_d : 0 < x.toRat.2 * r1.toRat.2 * w1_new.toRat.2 :=
        Nat.mul_pos (Nat.mul_pos (den_pos x hx) (den_pos r1 hr1_fin)) (den_pos w1_new hw1_fin)
      have hlt := Nat.mul_lt_mul_of_pos_right hc hpos_d
      rw [Nat.add_mul] at hlt
      have hL : (r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)).natAbs * (x.toRat.2 * 2 ^ 156) * (100000 * 2 ^ 90) =
          ((r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)).natAbs * 10000) * (10 * (x.toRat.2 * 2 ^ 156 * 2 ^ 90)) := by
        rw [show 100000 = 10000 * 10 by decide]; ac_rfl
      have hR : 78550 * 2 ^ 156 * 2 ^ 90 * (x.toRat.2 * r1.toRat.2 * w1_new.toRat.2) =
          (7855 * (r1.toRat.2 * w1_new.toRat.2)) * (10 * (x.toRat.2 * 2 ^ 156 * 2 ^ 90)) := by
        rw [show 78550 = 7855 * 10 by decide]; ac_rfl
      rw [hL] at h1; rw [hR] at hlt
      exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.add_le_add hA hB)) hlt)
    -- Also `|r1| * 2^12 < 2^(J - 1025)` and `|r1 - w1_new| * 2^11 < 2^(J - 1025)`
    have hr1_small : r1.toRat.1.natAbs * 2 ^ 12 < r1.toRat.2 * 2 ^ (J - 1025) := by
      have htri := Int.natAbs_add_le
        (r1.toRat.1 * ((r0.toRat.2 * w2.toRat.2 : Nat) : Int) -
          (r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)) * (r1.toRat.2 : Int))
        ((r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)) * (r1.toRat.2 : Int))
      simp only [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast] at htri
      have he := hr1_err.2
      rw [show (54 - ((J : Int) - 1038)).toNat = 1092 - J by omega,
        show (((J : Int) - 1038) - 54).toNat = 0 by omega, Nat.pow_zero, Nat.mul_one] at he
      have h1 := Nat.mul_le_mul_right (2 ^ 67) htri
      rw [Nat.add_mul] at h1
      have hpow_ge : 2 ^ 67 ≤ 2 ^ (1092 - J) * 2 ^ (J - 1025) := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hA : (r1.toRat.1 * ((r0.toRat.2 * w2.toRat.2 : Nat) : Int) -
          (r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)) * (r1.toRat.2 : Int)).natAbs * 2 ^ 67 ≤
          2 ^ (J - 1025) * (r0.toRat.2 * w2.toRat.2 * r1.toRat.2) := by
        have := Nat.mul_le_mul_right (2 ^ (J - 1025)) he
        calc
          _ ≤ (r1.toRat.1 * ((r0.toRat.2 * w2.toRat.2 : Nat) : Int) -
                (r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)) * (r1.toRat.2 : Int)).natAbs *
                (2 ^ (1092 - J) * 2 ^ (J - 1025)) := Nat.mul_le_mul_left _ hpow_ge
          _ = (r1.toRat.1 * ((r0.toRat.2 * w2.toRat.2 : Nat) : Int) -
                (r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)) * (r1.toRat.2 : Int)).natAbs *
                2 ^ (1092 - J) * 2 ^ (J - 1025) := by ac_rfl
          _ ≤ r0.toRat.2 * w2.toRat.2 * r1.toRat.2 * 2 ^ (J - 1025) := this
          _ = _ := by ac_rfl
      have hB : (r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)).natAbs * r1.toRat.2 * 2 ^ 67 <
          2 ^ 54 * 2 ^ (J - 1025) * (r0.toRat.2 * w2.toRat.2 * r1.toRat.2) := by
        have := Nat.mul_lt_mul_of_pos_right hr0_sub_w2_small (Nat.mul_pos (den_pos r1 hr1_fin) (by decide : 0 < 2 ^ 54))
        calc
          _ = (r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)).natAbs * 2 ^ 13 * (r1.toRat.2 * 2 ^ 54) := by
              rw [show (2 ^ 67 : Nat) = 2 ^ 13 * 2 ^ 54 by decide]; ac_rfl
          _ < r0.toRat.2 * w2.toRat.2 * 2 ^ (J - 1025) * (r1.toRat.2 * 2 ^ 54) := this
          _ = _ := by ac_rfl
      have hc : 1 + 2 ^ 54 < 2 ^ 55 := by decide
      have hpos_d : 0 < 2 ^ (J - 1025) * (r0.toRat.2 * w2.toRat.2 * r1.toRat.2) :=
        Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (Nat.mul_pos (den_pos r0 hr0_fin) (den_pos w2 hw2_fin)) (den_pos r1 hr1_fin))
      have hlt := Nat.mul_lt_mul_of_pos_right hc hpos_d
      rw [Nat.add_mul, Nat.one_mul] at hlt
      have hL : r1.toRat.1.natAbs * (r0.toRat.2 * w2.toRat.2) * 2 ^ 67 =
          (r1.toRat.1.natAbs * 2 ^ 12) * (r0.toRat.2 * w2.toRat.2 * 2 ^ 55) := by
        rw [show (2 ^ 67 : Nat) = 2 ^ 12 * 2 ^ 55 by decide]; ac_rfl
      have hR : 2 ^ 55 * (2 ^ (J - 1025) * (r0.toRat.2 * w2.toRat.2 * r1.toRat.2)) =
          (r1.toRat.2 * 2 ^ (J - 1025)) * (r0.toRat.2 * w2.toRat.2 * 2 ^ 55) := by ac_rfl
      have hB' : 2 ^ 54 * 2 ^ (J - 1025) * (r0.toRat.2 * w2.toRat.2 * r1.toRat.2) =
          2 ^ 54 * (2 ^ (J - 1025) * (r0.toRat.2 * w2.toRat.2 * r1.toRat.2)) := by ac_rfl
      rw [hL] at h1; rw [hR] at hlt; rw [hB'] at hB
      exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt hA hB) (Nat.le_of_lt hlt)))
    have hr1_exp_lt : r1.expField < 1023 := by
      -- `|r1| ≤ |r1 - w1_new| + |w1_new| < 0.7855 + 2^(-45) < 1`!
      apply expField_lt_of_rat_lt r1 1023 hr1_fin (by decide)
      change r1.toRat.1.natAbs * 2 ^ 0 < r1.toRat.2 * 2 ^ 0
      simp only [Nat.pow_zero, Nat.mul_one]
      have htri := Int.natAbs_add_le (r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int))
        (w1_new.toRat.1 * (r1.toRat.2 : Int))
      simp only [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast] at htri
      have h1 := Nat.mul_le_mul_right 10000 htri
      rw [Nat.add_mul] at h1
      have hw1_small : w1_new.toRat.1.natAbs * 10000 < 2000 * w1_new.toRat.2 := by
        have hpow : 5 ≤ 2 ^ (1088 - J) := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ 1088 - J by omega); omega
        have := Nat.mul_le_mul_left w1_new.toRat.1.natAbs hpow
        omega
      have hB : w1_new.toRat.1.natAbs * r1.toRat.2 * 10000 < 2000 * (r1.toRat.2 * w1_new.toRat.2) := by
        have := Nat.mul_lt_mul_of_pos_right hw1_small (den_pos r1 hr1_fin)
        calc
          _ = w1_new.toRat.1.natAbs * 10000 * r1.toRat.2 := by ac_rfl
          _ < 2000 * w1_new.toRat.2 * r1.toRat.2 := this
          _ = _ := by ac_rfl
      have hL : r1.toRat.1.natAbs * w1_new.toRat.2 * 10000 = r1.toRat.1.natAbs * (w1_new.toRat.2 * 10000) := by ac_rfl
      rw [hL] at h1
      have hlt : r1.toRat.1.natAbs * (w1_new.toRat.2 * 10000) < r1.toRat.2 * (w1_new.toRat.2 * 10000) := by
        have hR : r1.toRat.2 * (w1_new.toRat.2 * 10000) = 10000 * (r1.toRat.2 * w1_new.toRat.2) := by ac_rfl
        rw [hR]; omega
      exact Nat.lt_of_mul_lt_mul_right hlt
    -- Compute `y1_1 = sub_float r1 w1_new`
    generalize hy1_1_def : sub_float r1 w1_new = y1_1
    have hy1_1_rr : y1_1 = Fl.roundRat (r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int))
        (r1.toRat.2 * w1_new.toRat.2) (r1.signbit && !w1_new.signbit) := by
      rw [← hy1_1_def]; exact sub_float_eq r1 w1_new hr1_fin hw1_fin
    have hr1_w1_cap : (r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)).natAbs * 2 ^ 11 <
        r1.toRat.2 * w1_new.toRat.2 * 2 ^ (J - 1025) := by
      have htri := Int.natAbs_sub_le (r1.toRat.1 * (w1_new.toRat.2 : Int)) (w1_new.toRat.1 * (r1.toRat.2 : Int))
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
      have h1 := Nat.mul_le_mul_right (2 ^ 12) htri
      rw [Nat.add_mul] at h1
      have hA : r1.toRat.1.natAbs * w1_new.toRat.2 * 2 ^ 12 < r1.toRat.2 * w1_new.toRat.2 * 2 ^ (J - 1025) := by
        have := Nat.mul_lt_mul_of_pos_right hr1_small (den_pos w1_new hw1_fin)
        calc
          _ = r1.toRat.1.natAbs * 2 ^ 12 * w1_new.toRat.2 := by ac_rfl
          _ < r1.toRat.2 * 2 ^ (J - 1025) * w1_new.toRat.2 := this
          _ = _ := by ac_rfl
      have hB : w1_new.toRat.1.natAbs * r1.toRat.2 * 2 ^ 12 < r1.toRat.2 * w1_new.toRat.2 * 2 ^ (J - 1025) := by
        have hpow : 2 ^ 12 ≤ 2 ^ (1088 - J) := Nat.pow_le_pow_right (by decide) (by omega)
        have hstep : w1_new.toRat.1.natAbs * 2 ^ 12 < w1_new.toRat.2 :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow) hw1_abs
        have h2 := Nat.mul_lt_mul_of_pos_right hstep (den_pos r1 hr1_fin)
        have h3 := Nat.le_mul_of_pos_right (r1.toRat.2 * w1_new.toRat.2) (Nat.two_pow_pos (J - 1025))
        calc
          _ = w1_new.toRat.1.natAbs * 2 ^ 12 * r1.toRat.2 := by ac_rfl
          _ < w1_new.toRat.2 * r1.toRat.2 := h2
          _ = r1.toRat.2 * w1_new.toRat.2 := by ac_rfl
          _ ≤ _ := h3
      have hL : (r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)).natAbs * 2 ^ 12 =
          ((r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)).natAbs * 2 ^ 11) * 2 := by
        rw [show (2 ^ 12 : Nat) = 2 ^ 11 * 2 by decide]; ac_rfl
      rw [hL] at h1
      exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 (by rw [Nat.mul_two]; exact Nat.add_lt_add hA hB))
    have hy1_1_err0 := round64_err_int
      (r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int))
      (r1.toRat.2 * w1_new.toRat.2) (r1.signbit && !w1_new.signbit) 0
      (Nat.mul_pos (den_pos r1 hr1_fin) (den_pos w1_new hw1_fin)) (by decide) (by decide)
      (by simp only [show (-(0 : Int)).toNat = 0 by decide, show (0 : Int).toNat = 0 by decide, Nat.pow_zero, Nat.mul_one]; omega)
    rw [← hy1_1_rr] at hy1_1_err0
    have hy1_1_fin : y1_1.isfinite = true := hy1_1_err0.1
    have hy1_1_err := round64_err_int
      (r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int))
      (r1.toRat.2 * w1_new.toRat.2) (r1.signbit && !w1_new.signbit) ((J : Int) - 1036)
      (Nat.mul_pos (den_pos r1 hr1_fin) (den_pos w1_new hw1_fin)) (by omega) (by omega)
      (by
        have hexp : (J - 1025) + (-((J : Int) - 1036)).toNat = 11 + ((J : Int) - 1036).toNat := by omega
        have h1 := Nat.mul_lt_mul_of_pos_right hr1_w1_cap (Nat.two_pow_pos (-((J : Int) - 1036)).toNat)
        have hpow : 2 ^ (J - 1025) * 2 ^ (-((J : Int) - 1036)).toNat = 2 ^ 11 * 2 ^ ((J : Int) - 1036).toNat := by
          rw [← Nat.pow_add, ← Nat.pow_add, hexp]
        have hL : (r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)).natAbs * 2 ^ 11 *
            2 ^ (-((J : Int) - 1036)).toNat =
            ((r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)).natAbs *
              2 ^ (-((J : Int) - 1036)).toNat) * 2 ^ 11 := by ac_rfl
        have hR : r1.toRat.2 * w1_new.toRat.2 * 2 ^ (J - 1025) * 2 ^ (-((J : Int) - 1036)).toNat =
            (r1.toRat.2 * w1_new.toRat.2 * 2 ^ ((J : Int) - 1036).toNat) * 2 ^ 11 := by
          calc
            _ = r1.toRat.2 * w1_new.toRat.2 * (2 ^ (J - 1025) * 2 ^ (-((J : Int) - 1036)).toNat) := by ac_rfl
            _ = r1.toRat.2 * w1_new.toRat.2 * (2 ^ 11 * 2 ^ ((J : Int) - 1036).toNat) := by rw [hpow]
            _ = _ := by ac_rfl
        rw [hL, hR] at h1
        exact Nat.lt_of_mul_lt_mul_right h1)
    rw [← hy1_1_rr] at hy1_1_err
    have hy1_1_exp_lt : y1_1.expField < 1023 := by
      apply expField_lt_of_rat_lt y1_1 1023 hy1_1_fin (by decide)
      change y1_1.toRat.1.natAbs * 2 ^ 0 < y1_1.toRat.2 * 2 ^ 0
      simp only [Nat.pow_zero, Nat.mul_one]
      have htri := Int.natAbs_add_le
        (y1_1.toRat.1 * ((r1.toRat.2 * w1_new.toRat.2 : Nat) : Int) -
          (r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)) * (y1_1.toRat.2 : Int))
        ((r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)) * (y1_1.toRat.2 : Int))
      simp only [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast] at htri
      have he := hy1_1_err0.2
      simp only [show (54 - (0 : Int)).toNat = 54 by decide, show ((0 : Int) - 54).toNat = 0 by decide,
        Nat.pow_zero, Nat.mul_one] at he
      have h1 := Nat.mul_le_mul_right (10000 * 2 ^ 54) htri
      rw [Nat.add_mul] at h1
      have hA : (y1_1.toRat.1 * ((r1.toRat.2 * w1_new.toRat.2 : Nat) : Int) -
          (r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)) * (y1_1.toRat.2 : Int)).natAbs *
          (10000 * 2 ^ 54) ≤ 10000 * (r1.toRat.2 * w1_new.toRat.2 * y1_1.toRat.2) := by
        have := Nat.mul_le_mul_right 10000 he
        calc
          _ = (y1_1.toRat.1 * ((r1.toRat.2 * w1_new.toRat.2 : Nat) : Int) -
                (r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)) * (y1_1.toRat.2 : Int)).natAbs * 2 ^ 54 * 10000 := by ac_rfl
          _ ≤ r1.toRat.2 * w1_new.toRat.2 * y1_1.toRat.2 * 10000 := this
          _ = _ := by ac_rfl
      have hB : (r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)).natAbs * y1_1.toRat.2 * (10000 * 2 ^ 54) ≤
          7855 * 2 ^ 54 * (r1.toRat.2 * w1_new.toRat.2 * y1_1.toRat.2) := by
        have := Nat.mul_le_mul_right (y1_1.toRat.2 * 2 ^ 54) (Nat.le_of_lt hr1_w1_lt7855)
        calc
          _ = (r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)).natAbs * 10000 * (y1_1.toRat.2 * 2 ^ 54) := by ac_rfl
          _ ≤ 7855 * (r1.toRat.2 * w1_new.toRat.2) * (y1_1.toRat.2 * 2 ^ 54) := this
          _ = _ := by ac_rfl
      have hc : 10000 + 7855 * 2 ^ 54 < 10000 * 2 ^ 54 := by decide
      have hpos_d : 0 < r1.toRat.2 * w1_new.toRat.2 * y1_1.toRat.2 :=
        Nat.mul_pos (Nat.mul_pos (den_pos r1 hr1_fin) (den_pos w1_new hw1_fin)) (den_pos y1_1 hy1_1_fin)
      have hlt := Nat.mul_lt_mul_of_pos_right hc hpos_d
      rw [Nat.add_mul] at hlt
      have hL : y1_1.toRat.1.natAbs * (r1.toRat.2 * w1_new.toRat.2) * (10000 * 2 ^ 54) =
          y1_1.toRat.1.natAbs * (r1.toRat.2 * w1_new.toRat.2 * (10000 * 2 ^ 54)) := by ac_rfl
      have hR : 10000 * 2 ^ 54 * (r1.toRat.2 * w1_new.toRat.2 * y1_1.toRat.2) =
          y1_1.toRat.2 * (r1.toRat.2 * w1_new.toRat.2 * (10000 * 2 ^ 54)) := by ac_rfl
      rw [hL] at h1; rw [hR] at hlt
      exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 (Nat.lt_of_le_of_lt (Nat.add_le_add hA hB) hlt))
    -- Split on `i1.val > 49`!
    have hi1_val : (shr_Int (poshighword64 x) (JInt.lit .i64 20) -
        band (shr_Int (highword64 y1_1) (JInt.lit .i64 20)) (JInt.lit .u32 0x7ff)).val =
        (J : Int) - (y1_1.expField : Int) :=
      codyWaite_i_val x y1_1 (by omega)
    by_cases hi1 : (J : Int) - (y1_1.expField : Int) > 49
    · -- Path 3 (`i1.val > 49`): `y1_1.expField < J - 49`!
      simp only [hi1_val, hi1, ite_true]
      clear hi1_val
      have hy1_1_exp_small : y1_1.expField < J - 49 := by omega
      have hy1_1_small : y1_1.toRat.1.natAbs * 2 ^ (1072 - J) < y1_1.toRat.2 := by
        have h := rat_lt_of_expField_lt y1_1 (J - 49) hy1_1_fin (by omega) hy1_1_exp_small
        rw [show (1023 - ((J - 49 : Nat) : Int)).toNat = 1072 - J by omega,
          show (((J - 49 : Nat) : Int) - 1023).toNat = 0 by omega, Nat.pow_zero, Nat.mul_one] at h
        exact h
      -- Hence `|r1| < 2^(J - 1071) ≤ 2^(-28)`!
      have hr1_tiny : r1.toRat.1.natAbs * 2 ^ 28 < r1.toRat.2 := by
        -- `|r1| ≤ |y1_1| + |y1_1 - (r1 - w1_new)| + |w1_new| < 2^(J - 1072) + 2^(J - 1090) + 2^(J - 1088) < 2^(J - 1071) ≤ 2^(-28)`
        have htri1 := Int.natAbs_add_le
          (r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int))
          (w1_new.toRat.1 * (r1.toRat.2 : Int))
        simp only [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast] at htri1
        have htri2 := Int.natAbs_add_le
          (y1_1.toRat.1 * ((r1.toRat.2 * w1_new.toRat.2 : Nat) : Int))
          ((r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)) * (y1_1.toRat.2 : Int) -
            y1_1.toRat.1 * ((r1.toRat.2 * w1_new.toRat.2 : Nat) : Int))
        rw [int_add_sub_cancel_left] at htri2
        have hsym : ((r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)) * (y1_1.toRat.2 : Int) -
            y1_1.toRat.1 * ((r1.toRat.2 * w1_new.toRat.2 : Nat) : Int)).natAbs =
            (y1_1.toRat.1 * ((r1.toRat.2 * w1_new.toRat.2 : Nat) : Int) -
              (r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)) * (y1_1.toRat.2 : Int)).natAbs := by
          rw [show (r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)) * (y1_1.toRat.2 : Int) -
            y1_1.toRat.1 * ((r1.toRat.2 * w1_new.toRat.2 : Nat) : Int) =
            -(y1_1.toRat.1 * ((r1.toRat.2 * w1_new.toRat.2 : Nat) : Int) -
              (r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)) * (y1_1.toRat.2 : Int)) by omega,
            Int.natAbs_neg]
        simp only [Int.natAbs_mul, Int.natAbs_natCast, hsym] at htri2
        have h1 := Nat.mul_le_mul_right (y1_1.toRat.2 * 2 ^ (1090 - J)) htri1
        rw [Nat.add_mul] at h1
        have h2 := Nat.mul_le_mul_right (2 ^ (1090 - J)) htri2
        rw [Nat.add_mul] at h2
        have he := hy1_1_err.2
        rw [show (54 - ((J : Int) - 1036)).toNat = 1090 - J by omega,
          show (((J : Int) - 1036) - 54).toNat = 0 by omega, Nat.pow_zero, Nat.mul_one] at he
        have hpow_y : 2 ^ (1090 - J) = 2 ^ (1072 - J) * 2 ^ 18 := by rw [← Nat.pow_add]; congr 1; omega
        have hpow_w : 2 ^ (1090 - J) = 2 ^ (1088 - J) * 4 := by rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]; congr 1; omega
        have hA : y1_1.toRat.1.natAbs * (r1.toRat.2 * w1_new.toRat.2) * 2 ^ (1090 - J) <
            2 ^ 18 * (r1.toRat.2 * w1_new.toRat.2 * y1_1.toRat.2) := by
          rw [hpow_y]
          have := Nat.mul_lt_mul_of_pos_right hy1_1_small (Nat.mul_pos (Nat.mul_pos (den_pos r1 hr1_fin) (den_pos w1_new hw1_fin)) (by decide : 0 < 2 ^ 18))
          calc
            _ = y1_1.toRat.1.natAbs * 2 ^ (1072 - J) * (r1.toRat.2 * w1_new.toRat.2 * 2 ^ 18) := by ac_rfl
            _ < y1_1.toRat.2 * (r1.toRat.2 * w1_new.toRat.2 * 2 ^ 18) := this
            _ = _ := by ac_rfl
        have hB : w1_new.toRat.1.natAbs * r1.toRat.2 * (y1_1.toRat.2 * 2 ^ (1090 - J)) <
            4 * (r1.toRat.2 * w1_new.toRat.2 * y1_1.toRat.2) := by
          rw [hpow_w]
          have := Nat.mul_lt_mul_of_pos_right hw1_abs (Nat.mul_pos (Nat.mul_pos (den_pos r1 hr1_fin) (den_pos y1_1 hy1_1_fin)) (by decide : 0 < 4))
          calc
            _ = w1_new.toRat.1.natAbs * 2 ^ (1088 - J) * (r1.toRat.2 * y1_1.toRat.2 * 4) := by ac_rfl
            _ < w1_new.toRat.2 * (r1.toRat.2 * y1_1.toRat.2 * 4) := this
            _ = _ := by ac_rfl
        have hpow_28 : 2 ^ 18 + 1 + 4 < 2 ^ (1090 - J - 28) := by
          have : 2 ^ 19 ≤ 2 ^ (1090 - J - 28) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hpow_split : 2 ^ (1090 - J) = 2 ^ 28 * 2 ^ (1090 - J - 28) := by rw [← Nat.pow_add]; congr 1; omega
        have hpos_d : 0 < r1.toRat.2 * w1_new.toRat.2 * y1_1.toRat.2 :=
          Nat.mul_pos (Nat.mul_pos (den_pos r1 hr1_fin) (den_pos w1_new hw1_fin)) (den_pos y1_1 hy1_1_fin)
        have hlt := Nat.mul_lt_mul_of_pos_right hpow_28 hpos_d
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at hlt
        have hL : r1.toRat.1.natAbs * w1_new.toRat.2 * (y1_1.toRat.2 * 2 ^ (1090 - J)) =
            (r1.toRat.1.natAbs * 2 ^ 28) * (w1_new.toRat.2 * y1_1.toRat.2 * 2 ^ (1090 - J - 28)) := by rw [hpow_split]; ac_rfl
        have hR : 2 ^ (1090 - J - 28) * (r1.toRat.2 * w1_new.toRat.2 * y1_1.toRat.2) =
            r1.toRat.2 * (w1_new.toRat.2 * y1_1.toRat.2 * 2 ^ (1090 - J - 28)) := by ac_rfl
        have hmid : (r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)).natAbs *
            (y1_1.toRat.2 * 2 ^ (1090 - J)) =
            (r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)).natAbs * y1_1.toRat.2 * 2 ^ (1090 - J) := by ac_rfl
        rw [hL, hmid] at h1; rw [hR] at hlt
        exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 (Nat.lt_of_le_of_lt (Nat.add_le_add_right h2 _)
          (Nat.lt_of_lt_of_le (Nat.add_lt_add (Nat.add_lt_add_of_lt_of_le hA he) hB) (Nat.le_of_lt hlt))))
      -- Therefore `|r0 - w2| < 2^(-28) + 2^(-49) < 2^(-12) = 2^53 * 2^(-65)`, so `r1` IS 100% EXACT ON GRID `2^(-65)`!
      let mr1 : Int := mr0 * (2 ^ 15 : Nat) - z * 2242054355
      have hr0_65 : r0.toRat.1 * (2 ^ 65 : Nat) = (mr0 * (2 ^ 15 : Nat)) * (r0.toRat.2 : Int) := by
        rw [show (2 ^ 65 : Nat) = 2 ^ 50 * 2 ^ 15 by decide, Int.natCast_mul, ← Int.mul_assoc, hr0_grid]; ac_rfl
      have hmr1_lt : mr1.natAbs < 2 ^ 53 := by
        -- From `hr1_err.2` and `hr1_tiny`: `|r0 - w2| ≤ |r1| + 2^(J - 1092) < 2^(-28) + 2^(-49) < 2^(-12)`
        have hdiff_id : (r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)) * (2 ^ 65 : Nat) =
            mr1 * ((r0.toRat.2 * w2.toRat.2 : Nat) : Int) := by
          rw [Int.sub_mul, Int.natCast_mul]
          calc
            r0.toRat.1 * (w2.toRat.2 : Int) * (2 ^ 65 : Nat) - w2.toRat.1 * (r0.toRat.2 : Int) * (2 ^ 65 : Nat) =
              (r0.toRat.1 * (2 ^ 65 : Nat)) * (w2.toRat.2 : Int) - (w2.toRat.1 * (2 ^ 65 : Nat)) * (r0.toRat.2 : Int) := by congr 1 <;> ac_rfl
            _ = mr0 * (2 ^ 15 : Nat) * ((r0.toRat.2 : Int) * (w2.toRat.2 : Int)) -
                z * 2242054355 * ((r0.toRat.2 : Int) * (w2.toRat.2 : Int)) := by rw [hr0_65, hw2_grid]; congr 1 <;> ac_rfl
            _ = mr1 * ((r0.toRat.2 : Int) * (w2.toRat.2 : Int)) := by
                dsimp only [mr1]; exact (Int.sub_mul (mr0 * (2 ^ 15 : Nat)) (z * 2242054355) _).symm
        have htri := Int.natAbs_add_le
          (r1.toRat.1 * ((r0.toRat.2 * w2.toRat.2 : Nat) : Int))
          ((r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)) * (r1.toRat.2 : Int) -
            r1.toRat.1 * ((r0.toRat.2 * w2.toRat.2 : Nat) : Int))
        rw [int_add_sub_cancel_left] at htri
        have hsym : ((r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)) * (r1.toRat.2 : Int) -
            r1.toRat.1 * ((r0.toRat.2 * w2.toRat.2 : Nat) : Int)).natAbs =
            (r1.toRat.1 * ((r0.toRat.2 * w2.toRat.2 : Nat) : Int) -
              (r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)) * (r1.toRat.2 : Int)).natAbs := by
          rw [show (r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)) * (r1.toRat.2 : Int) -
            r1.toRat.1 * ((r0.toRat.2 * w2.toRat.2 : Nat) : Int) =
            -(r1.toRat.1 * ((r0.toRat.2 * w2.toRat.2 : Nat) : Int) -
              (r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)) * (r1.toRat.2 : Int)) by omega,
            Int.natAbs_neg]
        simp only [Int.natAbs_mul, Int.natAbs_natCast, hsym] at htri
        have h1 := Nat.mul_le_mul_right (2 ^ 65) htri
        rw [Nat.add_mul] at h1
        have he := hr1_err.2
        rw [show (54 - ((J : Int) - 1038)).toNat = 1092 - J by omega,
          show (((J : Int) - 1038) - 54).toNat = 0 by omega, Nat.pow_zero, Nat.mul_one] at he
        have hpow49 : 2 ^ 49 ≤ 2 ^ (1092 - J) := Nat.pow_le_pow_right (by decide) (by omega)
        have he49 := Nat.le_trans (Nat.mul_le_mul_left _ hpow49) he
        have hA : r1.toRat.1.natAbs * (r0.toRat.2 * w2.toRat.2) * 2 ^ 65 <
            2 ^ 37 * (r0.toRat.2 * w2.toRat.2 * r1.toRat.2) := by
          have := Nat.mul_lt_mul_of_pos_right hr1_tiny (Nat.mul_pos (Nat.mul_pos (den_pos r0 hr0_fin) (den_pos w2 hw2_fin)) (by decide : 0 < 2 ^ 37))
          calc
            _ = r1.toRat.1.natAbs * 2 ^ 28 * (r0.toRat.2 * w2.toRat.2 * 2 ^ 37) := by
                rw [show (2 ^ 65 : Nat) = 2 ^ 28 * 2 ^ 37 by decide]; ac_rfl
            _ < r1.toRat.2 * (r0.toRat.2 * w2.toRat.2 * 2 ^ 37) := this
            _ = _ := by ac_rfl
        have hB : (r1.toRat.1 * ((r0.toRat.2 * w2.toRat.2 : Nat) : Int) -
            (r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)) * (r1.toRat.2 : Int)).natAbs * 2 ^ 65 ≤
            2 ^ 16 * (r0.toRat.2 * w2.toRat.2 * r1.toRat.2) := by
          have := Nat.mul_le_mul_right (2 ^ 16) he49
          calc
            _ = (r1.toRat.1 * ((r0.toRat.2 * w2.toRat.2 : Nat) : Int) -
                  (r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)) * (r1.toRat.2 : Int)).natAbs * 2 ^ 49 * 2 ^ 16 := by
                rw [show (2 ^ 65 : Nat) = 2 ^ 49 * 2 ^ 16 by decide]; ac_rfl
            _ ≤ r0.toRat.2 * w2.toRat.2 * r1.toRat.2 * 2 ^ 16 := this
            _ = _ := by ac_rfl
        have habs_diff := congrArg Int.natAbs hdiff_id
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs_diff
        have hL : (r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)).natAbs * r1.toRat.2 * 2 ^ 65 =
            mr1.natAbs * (r0.toRat.2 * w2.toRat.2 * r1.toRat.2) := by
          calc
            _ = (r0.toRat.1 * (w2.toRat.2 : Int) - w2.toRat.1 * (r0.toRat.2 : Int)).natAbs * 2 ^ 65 * r1.toRat.2 := by ac_rfl
            _ = mr1.natAbs * (r0.toRat.2 * w2.toRat.2) * r1.toRat.2 := by rw [habs_diff]
            _ = _ := by ac_rfl
        have hc : 2 ^ 37 + 2 ^ 16 < 2 ^ 53 := by decide
        have hpos_d : 0 < r0.toRat.2 * w2.toRat.2 * r1.toRat.2 :=
          Nat.mul_pos (Nat.mul_pos (den_pos r0 hr0_fin) (den_pos w2 hw2_fin)) (den_pos r1 hr1_fin)
        have hlt := Nat.mul_lt_mul_of_pos_right hc hpos_d
        rw [Nat.add_mul] at hlt; rw [hL] at h1
        exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hA hB) (Nat.le_of_lt hlt)))
      have hr1_ex65 := sub_exact_from_grid r0 w2 65 (mr0 * (2 ^ 15 : Nat)) (z * 2242054355)
        hr0_fin hw2_fin (by decide) hr0_65 hw2_grid hmr1_lt
      rw [hr1_def] at hr1_ex65
      have hr1_grid : r1.toRat.1 * (2 ^ 65 : Nat) = mr1 * (r1.toRat.2 : Int) := hr1_ex65.2.1
      have hr1_96 : r1.toRat.1 * (2 ^ 96 : Nat) = (mr1 * (2 ^ 31 : Nat)) * (r1.toRat.2 : Int) := by
        rw [show (2 ^ 96 : Nat) = 2 ^ 65 * 2 ^ 31 by decide, Int.natCast_mul, ← Int.mul_assoc, hr1_grid]; ac_rfl
      -- Step 3: `w3 = mul_float fn pio2_3_c` is 100% EXACT on grid `2^(-96)`!
      generalize hw3_def : mul_float fn pio2_3_c = w3
      have hw3_ex := mul_exact_from_int fn pio2_3_c z 160220439 96 hfn pio2_3_props.1 (by decide)
        hfn_val pio2_3_props.2.2 (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hz_hi) (by decide))
      rw [hw3_def] at hw3_ex
      have hw3_fin : w3.isfinite = true := hw3_ex.1
      have hw3_grid : w3.toRat.1 * (2 ^ 96 : Nat) = (z * 160220439) * (w3.toRat.2 : Int) := hw3_ex.2
      have hw3_exp_ge : 956 ≤ w3.expField := by
        apply expField_ge_of_rat_ge w3 956 hw3_fin (by decide)
        change w3.toRat.2 * 1 ≤ w3.toRat.1.natAbs * 2 ^ 67
        rw [Nat.mul_one]
        have ha := congrArg Int.natAbs hw3_grid
        simp only [Int.natAbs_mul, Int.natAbs_natCast, show (160220439 : Int).natAbs = 160220439 by decide] at ha
        have h1 : 2 ^ 96 ≤ 4 * 160220439 * 2 ^ 67 := by decide
        have h2 : 2 ^ 96 ≤ z.natAbs * 160220439 * 2 ^ 67 :=
          Nat.le_trans h1 (by rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_right (160220439 * 2 ^ 67) hz_lo)
        have h3 := Nat.mul_le_mul_right w3.toRat.2 h2
        have hL : z.natAbs * 160220439 * 2 ^ 67 * w3.toRat.2 = (w3.toRat.1.natAbs * 2 ^ 67) * 2 ^ 96 := by
          calc
            _ = z.natAbs * 160220439 * w3.toRat.2 * 2 ^ 67 := by ac_rfl
            _ = w3.toRat.1.natAbs * 2 ^ 96 * 2 ^ 67 := by rw [← ha]
            _ = _ := by ac_rfl
        rw [hL, Nat.mul_comm (2 ^ 96) w3.toRat.2] at h3
        exact Nat.le_of_mul_le_mul_right h3 (Nat.two_pow_pos 96)
      have hw3_small : w3.toRat.1.natAbs * 2 ^ 48 < w3.toRat.2 := by
        have ha := congrArg Int.natAbs hw3_grid
        simp only [Int.natAbs_mul, Int.natAbs_natCast, show (160220439 : Int).natAbs = 160220439 by decide] at ha
        have h1 : z.natAbs * 160220439 * 2 ^ 48 < 2 ^ 96 := by
          rw [Nat.mul_assoc]
          exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (160220439 * 2 ^ 48) hz_hi) (by decide)
        have h2 := Nat.mul_lt_mul_of_pos_right h1 (den_pos w3 hw3_fin)
        have hL : z.natAbs * 160220439 * 2 ^ 48 * w3.toRat.2 = (w3.toRat.1.natAbs * 2 ^ 48) * 2 ^ 96 := by
          calc
            _ = z.natAbs * 160220439 * w3.toRat.2 * 2 ^ 48 := by ac_rfl
            _ = w3.toRat.1.natAbs * 2 ^ 96 * 2 ^ 48 := by rw [← ha]
            _ = _ := by ac_rfl
        rw [hL, Nat.mul_comm (2 ^ 96) w3.toRat.2] at h2
        exact Nat.lt_of_mul_lt_mul_right h2
      -- `r2 = sub_float r1 w3`, `e2 = sub_float (sub_float r1 r2) w3`
      generalize hr2_def : sub_float r1 w3 = r2
      generalize ht2_def : sub_float r1 r2 = t2
      generalize he2_def : sub_float t2 w3 = e2
      let mr2 : Int := mr1 * (2 ^ 31 : Nat) - z * 160220439
      have hr1_w3_grid : (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (2 ^ 96 : Nat) =
          mr2 * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int) := by
        rw [Int.sub_mul, Int.natCast_mul]
        calc
          r1.toRat.1 * (w3.toRat.2 : Int) * (2 ^ 96 : Nat) - w3.toRat.1 * (r1.toRat.2 : Int) * (2 ^ 96 : Nat) =
            (r1.toRat.1 * (2 ^ 96 : Nat)) * (w3.toRat.2 : Int) - (w3.toRat.1 * (2 ^ 96 : Nat)) * (r1.toRat.2 : Int) := by congr 1 <;> ac_rfl
          _ = mr1 * (2 ^ 31 : Nat) * ((r1.toRat.2 : Int) * (w3.toRat.2 : Int)) -
              z * 160220439 * ((r1.toRat.2 : Int) * (w3.toRat.2 : Int)) := by rw [hr1_96, hw3_grid]; congr 1 <;> ac_rfl
          _ = mr2 * ((r1.toRat.2 : Int) * (w3.toRat.2 : Int)) := by
              dsimp only [mr2]; exact (Int.sub_mul (mr1 * (2 ^ 31 : Nat)) (z * 160220439) _).symm
      have hr1_w3_lt27 : (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)).natAbs * 2 ^ 27 <
          r1.toRat.2 * w3.toRat.2 := by
        have htri := Int.natAbs_sub_le (r1.toRat.1 * (w3.toRat.2 : Int)) (w3.toRat.1 * (r1.toRat.2 : Int))
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
        have h1 := Nat.mul_le_mul_right (2 ^ 28) htri
        rw [Nat.add_mul] at h1
        have hA : r1.toRat.1.natAbs * w3.toRat.2 * 2 ^ 28 < r1.toRat.2 * w3.toRat.2 := by
          have := Nat.mul_lt_mul_of_pos_right hr1_tiny (den_pos w3 hw3_fin)
          simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
        have hB : w3.toRat.1.natAbs * r1.toRat.2 * 2 ^ 28 < r1.toRat.2 * w3.toRat.2 := by
          have hstep : w3.toRat.1.natAbs * 2 ^ 28 < w3.toRat.2 :=
            Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by decide : 2 ^ 28 ≤ 2 ^ 48)) hw3_small
          have := Nat.mul_lt_mul_of_pos_right hstep (den_pos r1 hr1_fin)
          simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
        have hL : (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)).natAbs * 2 ^ 28 =
            ((r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)).natAbs * 2 ^ 27) * 2 := by
          rw [show (2 ^ 28 : Nat) = 2 ^ 27 * 2 by decide]; ac_rfl
        rw [hL] at h1
        exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 (by rw [Nat.mul_two]; exact Nat.add_lt_add hA hB))
      have hr2_rr : r2 = Fl.roundRat (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int))
          (r1.toRat.2 * w3.toRat.2) (r1.signbit && !w3.signbit) := by
        rw [← hr2_def]; exact sub_float_eq r1 w3 hr1_fin hw3_fin
      have hr2_err := round64_err_int (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int))
        (r1.toRat.2 * w3.toRat.2) (r1.signbit && !w3.signbit) (-27)
        (Nat.mul_pos (den_pos r1 hr1_fin) (den_pos w3 hw3_fin)) (by decide) (by decide)
        (by simpa [show (-(-27 : Int)).toNat = 27 by decide, show (-27 : Int).toNat = 0 by decide] using hr1_w3_lt27)
      rw [← hr2_rr] at hr2_err
      have hr2_fin : r2.isfinite = true := hr2_err.1
      -- `r2 + e2 = r1 - w3` EXACT!
      have hr2_e2_exact : e2.isfinite = true ∧
          (r2.toRat.1 * (e2.toRat.2 : Int) + e2.toRat.1 * (r2.toRat.2 : Int)) * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int) =
            (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * ((r2.toRat.2 * e2.toRat.2 : Nat) : Int) := by
        by_cases hmag : w3.magnitude ≤ r1.magnitude
        · have hr1_exp_ge : 956 ≤ r1.expField := Nat.le_trans hw3_exp_ge (expField_le_of_mag_le w3 r1 hmag)
          have hnw3_fin : w3.neg.isfinite = true := by rw [DivisionZero.neg_finite .f64]; exact hw3_fin
          have hnw3_rat := RemainderSigned.neg_toRat .f64 w3 hw3_fin
          have hnw3_mag : w3.neg.magnitude = w3.magnitude := by
            rw [NaNEncoding.magnitude_parts, NaNEncoding.magnitude_parts,
              (DivisionZero.neg_fields .f64 w3).1, (DivisionZero.neg_fields .f64 w3).2.1]
          have hr2_add : r2 = add_float r1 w3.neg := by
            rw [← hr2_def]; unfold sub_float jlSubFloat floatSub add_float jlAddFloat
            simp only [DivisionZero.finite_not_nan r1 hr1_fin, DivisionZero.finite_not_nan w3 hw3_fin,
              Bool.false_eq_true, ite_false]
          have hfts := fastTwoSum_exact r1 w3.neg hr1_fin hnw3_fin (by omega) (by omega) (by rw [hnw3_mag]; exact hmag)
          dsimp only at hfts
          rw [← hr2_add, ht2_def] at hfts
          have ht2_fin : t2.isfinite = true := hfts.2.1
          have he2_add : e2 = add_float t2 w3.neg := by
            rw [← he2_def]; unfold sub_float jlSubFloat floatSub add_float jlAddFloat
            simp only [DivisionZero.finite_not_nan t2 ht2_fin, DivisionZero.finite_not_nan w3 hw3_fin,
              Bool.false_eq_true, ite_false]
          rw [← he2_add] at hfts
          refine ⟨hfts.2.2.1, ?_⟩
          have h5 := hfts.2.2.2.2
          rw [hnw3_rat] at h5
          simpa only [Int.neg_mul, ← Int.sub_eq_add_neg] using h5
        · have hr1_le_w3 := JuliaLean.Proofs.base.special.exp.RoundBound.magnitude_rat_le .f64 r1 w3 hr1_fin hw3_fin (by omega)
          have hmr1_le : (mr1 * (2 ^ 31 : Nat)).natAbs ≤ z.natAbs * 160220439 := by
            have ha1 := congrArg Int.natAbs hr1_96
            have ha2 := congrArg Int.natAbs hw3_grid
            simp only [Int.natAbs_mul, Int.natAbs_natCast, show (160220439 : Int).natAbs = 160220439 by decide] at ha1 ha2
            have h1 := Nat.mul_le_mul_right (2 ^ 96) hr1_le_w3
            have hL : r1.toRat.1.natAbs * w3.toRat.2 * 2 ^ 96 = (mr1.natAbs * 2 ^ 31) * (r1.toRat.2 * w3.toRat.2) := by
              calc
                _ = r1.toRat.1.natAbs * 2 ^ 96 * w3.toRat.2 := by ac_rfl
                _ = mr1.natAbs * 2 ^ 31 * r1.toRat.2 * w3.toRat.2 := by rw [ha1]
                _ = _ := by ac_rfl
            have hR : w3.toRat.1.natAbs * r1.toRat.2 * 2 ^ 96 = (z.natAbs * 160220439) * (r1.toRat.2 * w3.toRat.2) := by
              calc
                _ = w3.toRat.1.natAbs * 2 ^ 96 * r1.toRat.2 := by ac_rfl
                _ = z.natAbs * 160220439 * w3.toRat.2 * r1.toRat.2 := by rw [ha2]
                _ = _ := by ac_rfl
            rw [hL, hR] at h1
            have h2 := Nat.le_of_mul_le_mul_right h1 (Nat.mul_pos (den_pos r1 hr1_fin) (den_pos w3 hw3_fin))
            rw [Int.natAbs_mul, Int.natAbs_natCast]; exact h2
          have hmr2_lt : mr2.natAbs < 2 ^ 53 := by
            dsimp only [mr2]
            have htri := Int.natAbs_sub_le (mr1 * (2 ^ 31 : Nat)) (z * 160220439)
            rw [Int.natAbs_mul z 160220439, show (160220439 : Int).natAbs = 160220439 by decide] at htri
            exact Nat.lt_of_le_of_lt htri (Nat.lt_of_le_of_lt (Nat.add_le_add_right hmr1_le _)
              (by rw [← Nat.mul_two]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right 160220439 hz_hi)) (by decide)))
          have hr2_ex := sub_exact_from_grid r1 w3 96 (mr1 * (2 ^ 31 : Nat)) (z * 160220439)
            hr1_fin hw3_fin (by decide) hr1_96 hw3_grid hmr2_lt
          rw [hr2_def] at hr2_ex
          have ht2_ex := sub_exact_from_grid r1 r2 96 (mr1 * (2 ^ 31 : Nat)) mr2
            hr1_fin hr2_ex.1 (by decide) hr1_96 hr2_ex.2.1
            (by dsimp only [mr2]; rw [Int.sub_sub_self, Int.natAbs_mul, show (160220439 : Int).natAbs = 160220439 by decide]
                exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hz_hi) (by decide))
          rw [ht2_def] at ht2_ex
          have he2_ex := sub_exact_from_grid t2 w3 96 (mr1 * (2 ^ 31 : Nat) - mr2) (z * 160220439)
            ht2_ex.1 hw3_fin (by decide) ht2_ex.2.1 hw3_grid
            (by dsimp only [mr2]; rw [Int.sub_sub_self, Int.sub_self]; decide)
          rw [he2_def] at he2_ex
          have he2_z : e2.toRat.1 = 0 := by
            have h := he2_ex.2.1
            have hz0 : mr1 * (2 ^ 31 : Nat) - mr2 - z * 160220439 = 0 := by dsimp only [mr2]; rw [Int.sub_sub_self, Int.sub_self]
            rw [hz0, Int.zero_mul] at h
            exact (Int.mul_eq_zero.mp h).resolve_right (by decide)
          refine ⟨he2_ex.1, ?_⟩
          rw [he2_z, Int.zero_mul, Int.add_zero]
          have h3 := hr2_ex.2.2
          have h4 := congrArg (· * (e2.toRat.2 : Int)) h3
          simpa only [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h4
      have he2_fin : e2.isfinite = true := hr2_e2_exact.1
      -- Bound `|e2| ≤ 2^(-81)`!
      have he2_bound : e2.toRat.1.natAbs * 2 ^ 81 ≤ e2.toRat.2 := by
        have hid : e2.toRat.1 * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int) * (r2.toRat.2 : Int) =
            ((r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int) -
              r2.toRat.1 * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int)) * (e2.toRat.2 : Int) := by
          have h := hr2_e2_exact.2
          rw [Int.add_mul] at h
          simp only [Int.natCast_mul] at h ⊢
          rw [Int.sub_mul]
          have s1 : r2.toRat.1 * (e2.toRat.2 : Int) * ((r1.toRat.2 : Int) * (w3.toRat.2 : Int)) =
              r2.toRat.1 * ((r1.toRat.2 : Int) * (w3.toRat.2 : Int)) * (e2.toRat.2 : Int) := by ac_rfl
          have s2 : e2.toRat.1 * (r2.toRat.2 : Int) * ((r1.toRat.2 : Int) * (w3.toRat.2 : Int)) =
              e2.toRat.1 * ((r1.toRat.2 : Int) * (w3.toRat.2 : Int)) * (r2.toRat.2 : Int) := by ac_rfl
          have s3 : (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * ((r2.toRat.2 : Int) * (e2.toRat.2 : Int)) =
              (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int) * (e2.toRat.2 : Int) := by ac_rfl
          rw [s1, s2, s3] at h
          rw [Int.add_comm] at h
          exact int_eq_sub_of_add_eq h
        have habs := congrArg Int.natAbs hid
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
        have hsym : ((r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int) -
            r2.toRat.1 * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int)).natAbs =
            (r2.toRat.1 * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int) -
              (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int)).natAbs := by
          rw [show (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int) -
            r2.toRat.1 * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int) =
            -(r2.toRat.1 * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int) -
              (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int)) by omega,
            Int.natAbs_neg]
        rw [hsym] at habs
        have h2 := hr2_err.2
        simp only [show (54 - (-27 : Int)).toNat = 81 by decide, show ((-27 : Int) - 54).toNat = 0 by decide,
          Nat.pow_zero, Nat.mul_one] at h2
        have h3 := Nat.mul_le_mul_right e2.toRat.2 h2
        have hL : (r2.toRat.1 * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int) -
            (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int)).natAbs * 2 ^ 81 * e2.toRat.2 =
            (e2.toRat.1.natAbs * 2 ^ 81) * (r1.toRat.2 * w3.toRat.2 * r2.toRat.2) := by
          calc
            _ = (r2.toRat.1 * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int) -
                  (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int)).natAbs * e2.toRat.2 * 2 ^ 81 := by ac_rfl
            _ = e2.toRat.1.natAbs * (r1.toRat.2 * w3.toRat.2) * r2.toRat.2 * 2 ^ 81 := by rw [← habs]
            _ = _ := by ac_rfl
        have hR : r1.toRat.2 * w3.toRat.2 * r2.toRat.2 * e2.toRat.2 = e2.toRat.2 * (r1.toRat.2 * w3.toRat.2 * r2.toRat.2) := by ac_rfl
        rw [hL, hR] at h3
        exact Nat.le_of_mul_le_mul_right h3 (Nat.mul_pos (Nat.mul_pos (den_pos r1 hr1_fin) (den_pos w3 hw3_fin)) (den_pos r2 hr2_fin))
      -- Also `r2 = 0 ∨ (927 ≤ r2.expField ∧ r2.expField ≤ 2000)`!
      have hr2_exp_cases : r2.toRat.1 = 0 ∨ (927 ≤ r2.expField ∧ r2.expField ≤ 2000) := by
        have hr2_lt26 : r2.toRat.1.natAbs * 2 ^ 26 < r2.toRat.2 := by
          have htri := Int.natAbs_add_le
            (r2.toRat.1 * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int) -
              (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int))
            ((r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int))
          simp only [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast] at htri
          have he := hr2_err.2
          simp only [show (54 - (-27 : Int)).toNat = 81 by decide, show ((-27 : Int) - 54).toNat = 0 by decide,
            Nat.pow_zero, Nat.mul_one] at he
          have h1 := Nat.mul_le_mul_right (2 ^ 81) htri
          rw [Nat.add_mul] at h1
          have hB : (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)).natAbs * r2.toRat.2 * 2 ^ 81 <
              2 ^ 54 * (r1.toRat.2 * w3.toRat.2 * r2.toRat.2) := by
            have := Nat.mul_lt_mul_of_pos_right hr1_w3_lt27 (Nat.mul_pos (den_pos r2 hr2_fin) (by decide : 0 < 2 ^ 54))
            calc
              _ = (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)).natAbs * 2 ^ 27 * (r2.toRat.2 * 2 ^ 54) := by
                  rw [show (2 ^ 81 : Nat) = 2 ^ 27 * 2 ^ 54 by decide]; ac_rfl
              _ < r1.toRat.2 * w3.toRat.2 * (r2.toRat.2 * 2 ^ 54) := this
              _ = _ := by ac_rfl
          have hc : 1 + 2 ^ 54 < 2 ^ 55 := by decide
          have hpos_d : 0 < r1.toRat.2 * w3.toRat.2 * r2.toRat.2 :=
            Nat.mul_pos (Nat.mul_pos (den_pos r1 hr1_fin) (den_pos w3 hw3_fin)) (den_pos r2 hr2_fin)
          have hlt := Nat.mul_lt_mul_of_pos_right hc hpos_d
          rw [Nat.add_mul, Nat.one_mul] at hlt
          have hL : r2.toRat.1.natAbs * (r1.toRat.2 * w3.toRat.2) * 2 ^ 81 =
              (r2.toRat.1.natAbs * 2 ^ 26) * (r1.toRat.2 * w3.toRat.2 * 2 ^ 55) := by
            rw [show (2 ^ 81 : Nat) = 2 ^ 26 * 2 ^ 55 by decide]; ac_rfl
          have hR : 2 ^ 55 * (r1.toRat.2 * w3.toRat.2 * r2.toRat.2) = r2.toRat.2 * (r1.toRat.2 * w3.toRat.2 * 2 ^ 55) := by ac_rfl
          rw [hL] at h1; rw [hR] at hlt
          exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt he hB) (Nat.le_of_lt hlt)))
        have hr2_exp_hi : r2.expField ≤ 2000 := by
          have := expField_lt_of_rat_lt r2 997 hr2_fin (by decide)
            (by simpa [show (1023 - (997 : Int)).toNat = 26 by decide, show ((997 : Int) - 1023).toNat = 0 by decide] using hr2_lt26)
          omega
        by_cases hm0 : mr2 = 0
        · left
          have h0 : r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int) = 0 := by
            rw [hm0, Int.zero_mul] at hr1_w3_grid
            exact (Int.mul_eq_zero.mp hr1_w3_grid).resolve_right (by decide)
          rw [h0] at hr2_rr
          have : r2 = Fl.zero (r1.signbit && !w3.signbit) := by
            rw [hr2_rr]; simp [Fl.roundRat, Nat.ne_of_gt (Nat.mul_pos (den_pos r1 hr1_fin) (den_pos w3 hw3_fin))]
          rw [this]; exact DecodedPacking.zero_numerator _
        · right; refine ⟨?_, hr2_exp_hi⟩
          apply expField_ge_of_rat_ge r2 927 hr2_fin (by decide)
          change r2.toRat.2 * 1 ≤ r2.toRat.1.natAbs * 2 ^ 96
          rw [Nat.mul_one]
          by_cases hsm : mr2.natAbs < 2 ^ 53
          · have hr2_ex := sub_exact_from_grid r1 w3 96 (mr1 * (2 ^ 31 : Nat)) (z * 160220439)
              hr1_fin hw3_fin (by decide) hr1_96 hw3_grid hsm
            rw [hr2_def] at hr2_ex
            have ha := congrArg Int.natAbs hr2_ex.2.1
            simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha
            rw [ha]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hm0))
          · -- `mr2.natAbs ≥ 2^53`, so `|r1 - w3| ≥ 2^(-43)`, while `|r2 - (r1 - w3)| ≤ 2^(-81)` -> `|r2| ≥ 2^(-44) ≥ 2^(-96)`!
            have habs_diff := congrArg Int.natAbs hr1_w3_grid
            simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs_diff
            have htri := Int.natAbs_add_le
              (r2.toRat.1 * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int))
              ((r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int) -
                r2.toRat.1 * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int))
            rw [int_add_sub_cancel_left] at htri
            have hsym : ((r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int) -
                r2.toRat.1 * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int)).natAbs =
                (r2.toRat.1 * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int) -
                  (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int)).natAbs := by
              rw [show (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int) -
                r2.toRat.1 * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int) =
                -(r2.toRat.1 * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int) -
                  (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int)) by omega,
                Int.natAbs_neg]
            simp only [Int.natAbs_mul, Int.natAbs_natCast, hsym] at htri
            have h1 := Nat.mul_le_mul_right (2 ^ 96) htri
            rw [Nat.add_mul] at h1
            have he := hr2_err.2
            simp only [show (54 - (-27 : Int)).toNat = 81 by decide, show ((-27 : Int) - 54).toNat = 0 by decide,
              Nat.pow_zero, Nat.mul_one] at he
            have hB : (r2.toRat.1 * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int) -
                (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int)).natAbs * 2 ^ 96 ≤
                2 ^ 15 * (r1.toRat.2 * w3.toRat.2 * r2.toRat.2) := by
              have := Nat.mul_le_mul_right (2 ^ 15) he
              calc
                _ = (r2.toRat.1 * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int) -
                      (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int)).natAbs * 2 ^ 81 * 2 ^ 15 := by
                    rw [show (2 ^ 96 : Nat) = 2 ^ 81 * 2 ^ 15 by decide]; ac_rfl
                _ ≤ r1.toRat.2 * w3.toRat.2 * r2.toRat.2 * 2 ^ 15 := this
                _ = _ := by ac_rfl
            have hL : 2 ^ 53 * (r1.toRat.2 * w3.toRat.2 * r2.toRat.2) ≤
                (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)).natAbs * r2.toRat.2 * 2 ^ 96 := by
              calc
                _ ≤ mr2.natAbs * (r1.toRat.2 * w3.toRat.2 * r2.toRat.2) := Nat.mul_le_mul_right _ (Nat.not_lt.mp hsm)
                _ = mr2.natAbs * (r1.toRat.2 * w3.toRat.2) * r2.toRat.2 := by ac_rfl
                _ = (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)).natAbs * 2 ^ 96 * r2.toRat.2 := by rw [← habs_diff]
                _ = _ := by ac_rfl
            have hc : 1 + 2 ^ 15 ≤ 2 ^ 53 := by decide
            have hC := Nat.mul_le_mul_right (r1.toRat.2 * w3.toRat.2 * r2.toRat.2) hc
            rw [Nat.add_mul, Nat.one_mul] at hC
            have hR : r2.toRat.1.natAbs * (r1.toRat.2 * w3.toRat.2) * 2 ^ 96 =
                (r2.toRat.1.natAbs * 2 ^ 96) * (r1.toRat.2 * w3.toRat.2) := by ac_rfl
            rw [hR] at h1
            have htot := Nat.le_of_add_le_add_right (Nat.le_trans hC (Nat.le_trans hL (Nat.le_trans h1 (Nat.add_le_add_left hB _))))
            have hR2 : r1.toRat.2 * w3.toRat.2 * r2.toRat.2 = r2.toRat.2 * (r1.toRat.2 * w3.toRat.2) := by ac_rfl
            rw [hR2] at htot
            exact Nat.le_of_mul_le_mul_right htot (Nat.mul_pos (den_pos r1 hr1_fin) (den_pos w3 hw3_fin))
      -- Compute `w2_new = muladd_float fn pio2_3t_c (neg_float e2)`!
      generalize hw2_new_def : muladd_float fn pio2_3t_c (neg_float e2) = w2_new
      have hne2_fin : e2.neg.isfinite = true := by rw [DivisionZero.neg_finite .f64]; exact he2_fin
      have hne2_rat := RemainderSigned.neg_toRat .f64 e2 he2_fin
      have hw2_rr : w2_new = Fl.roundRat
          (fn.toRat.1 * pio2_3t_c.toRat.1 * (e2.toRat.2 : Int) - e2.toRat.1 * ((fn.toRat.2 * pio2_3t_c.toRat.2 : Nat) : Int))
          (fn.toRat.2 * pio2_3t_c.toRat.2 * e2.toRat.2) ((fn.signbit ^^ pio2_3t_c.signbit) && e2.neg.signbit) := by
        rw [← hw2_new_def, neg_float_eq, muladd_float_eq fn pio2_3t_c e2.neg hfn pio2_3t_props.1 hne2_fin, hne2_rat]
        dsimp only; rw [Int.neg_mul, ← Int.sub_eq_add_neg]
      have hw2_cap : (fn.toRat.1 * pio2_3t_c.toRat.1 * (e2.toRat.2 : Int) -
          e2.toRat.1 * ((fn.toRat.2 * pio2_3t_c.toRat.2 : Nat) : Int)).natAbs * 2 ^ (-(-80 : Int)).toNat <
          (fn.toRat.2 * pio2_3t_c.toRat.2 * e2.toRat.2) * 2 ^ (-80 : Int).toNat := by
        simp only [show (-(-80 : Int)).toNat = 80 by decide, show (-80 : Int).toNat = 0 by decide,
          Nat.pow_zero, Nat.mul_one]
        rw [hfn_val, pio2_3t_props.2]; dsimp only
        have htri := Int.natAbs_sub_le (z * (fn.toRat.2 : Int) * 7744522442262977 * (e2.toRat.2 : Int))
          (e2.toRat.1 * ((fn.toRat.2 * 2 ^ 156 : Nat) : Int))
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
        have hm := Nat.mul_le_mul_right (2 ^ 81) htri
        rw [Nat.add_mul] at hm
        have hA : z.natAbs * fn.toRat.2 * 7744522442262977 * e2.toRat.2 * 2 ^ 81 ≤
            2 ^ 20 * 7744522442262977 * 2 ^ 81 * (fn.toRat.2 * e2.toRat.2) := by
          have := Nat.mul_le_mul_right (7744522442262977 * 2 ^ 81 * (fn.toRat.2 * e2.toRat.2)) hz_hi
          calc
            _ = z.natAbs * (7744522442262977 * 2 ^ 81 * (fn.toRat.2 * e2.toRat.2)) := by ac_rfl
            _ ≤ _ := this
            _ = _ := by ac_rfl
        have hB : e2.toRat.1.natAbs * (fn.toRat.2 * 2 ^ 156) * 2 ^ 81 ≤ 2 ^ 156 * (fn.toRat.2 * e2.toRat.2) := by
          have := Nat.mul_le_mul_right (fn.toRat.2 * 2 ^ 156) he2_bound
          calc
            _ = e2.toRat.1.natAbs * 2 ^ 81 * (fn.toRat.2 * 2 ^ 156) := by ac_rfl
            _ ≤ e2.toRat.2 * (fn.toRat.2 * 2 ^ 156) := this
            _ = _ := by ac_rfl
        have hc : 2 ^ 20 * 7744522442262977 * 2 ^ 81 + 2 ^ 156 < 2 ^ 157 := by decide
        have hpos_d : 0 < fn.toRat.2 * e2.toRat.2 := Nat.mul_pos (den_pos fn hfn) (den_pos e2 he2_fin)
        have hlt := Nat.mul_lt_mul_of_pos_right hc hpos_d
        rw [Nat.add_mul] at hlt
        have hL : (z * (fn.toRat.2 : Int) * 7744522442262977 * (e2.toRat.2 : Int) -
            e2.toRat.1 * ((fn.toRat.2 * 2 ^ 156 : Nat) : Int)).natAbs * 2 ^ 81 =
            ((z * (fn.toRat.2 : Int) * 7744522442262977 * (e2.toRat.2 : Int) -
              e2.toRat.1 * ((fn.toRat.2 * 2 ^ 156 : Nat) : Int)).natAbs * 2 ^ 80) * 2 := by
          rw [show (2 ^ 81 : Nat) = 2 ^ 80 * 2 by decide]; ac_rfl
        have hR : 2 ^ 157 * (fn.toRat.2 * e2.toRat.2) = (fn.toRat.2 * 2 ^ 156 * e2.toRat.2) * 2 := by
          rw [show (2 ^ 157 : Nat) = 2 ^ 156 * 2 by decide]; ac_rfl
        rw [hL] at hm; rw [hR] at hlt
        exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hm (Nat.lt_of_le_of_lt (Nat.add_le_add hA hB) hlt))
      have hw2_err := round64_err_int
        (fn.toRat.1 * pio2_3t_c.toRat.1 * (e2.toRat.2 : Int) - e2.toRat.1 * ((fn.toRat.2 * pio2_3t_c.toRat.2 : Nat) : Int))
        (fn.toRat.2 * pio2_3t_c.toRat.2 * e2.toRat.2) ((fn.signbit ^^ pio2_3t_c.signbit) && e2.neg.signbit) (-80)
        (Nat.mul_pos (Nat.mul_pos (den_pos fn hfn) (den_pos pio2_3t_c pio2_3t_props.1)) (den_pos e2 he2_fin))
        (by decide) (by decide) hw2_cap
      rw [← hw2_rr] at hw2_err
      have hw2_fin : w2_new.isfinite = true := hw2_err.1
      have hw2_err_s : (w2_new.toRat.1 * ((2 ^ 156 * e2.toRat.2 : Nat) : Int) -
          (z * 7744522442262977 * (e2.toRat.2 : Int) - e2.toRat.1 * (2 ^ 156 : Nat)) * (w2_new.toRat.2 : Int)).natAbs *
          2 ^ 134 ≤ 2 ^ 156 * e2.toRat.2 * w2_new.toRat.2 := by
        have h := hw2_err.2
        rw [hfn_val, pio2_3t_props.2] at h; dsimp only at h
        simp only [show (54 - (-80 : Int)).toNat = 134 by decide, show ((-80 : Int) - 54).toNat = 0 by decide,
          Nat.pow_zero, Nat.mul_one] at h
        have hfac : w2_new.toRat.1 * ((fn.toRat.2 * 2 ^ 156 * e2.toRat.2 : Nat) : Int) -
            (z * (fn.toRat.2 : Int) * 7744522442262977 * (e2.toRat.2 : Int) - e2.toRat.1 * ((fn.toRat.2 * 2 ^ 156 : Nat) : Int)) *
              (w2_new.toRat.2 : Int) =
            (w2_new.toRat.1 * ((2 ^ 156 * e2.toRat.2 : Nat) : Int) -
              (z * 7744522442262977 * (e2.toRat.2 : Int) - e2.toRat.1 * (2 ^ 156 : Nat)) * (w2_new.toRat.2 : Int)) *
              (fn.toRat.2 : Int) := by
          simp only [Int.natCast_mul, Int.sub_mul]
          have s1 : w2_new.toRat.1 * ((fn.toRat.2 : Int) * (2 ^ 156 : Nat) * (e2.toRat.2 : Int)) =
              w2_new.toRat.1 * ((2 ^ 156 : Nat) * (e2.toRat.2 : Int)) * (fn.toRat.2 : Int) := by ac_rfl
          have s2 : z * (fn.toRat.2 : Int) * 7744522442262977 * (e2.toRat.2 : Int) * (w2_new.toRat.2 : Int) =
              z * 7744522442262977 * (e2.toRat.2 : Int) * (w2_new.toRat.2 : Int) * (fn.toRat.2 : Int) := by ac_rfl
          have s3 : e2.toRat.1 * ((fn.toRat.2 : Int) * (2 ^ 156 : Nat)) * (w2_new.toRat.2 : Int) =
              e2.toRat.1 * (2 ^ 156 : Nat) * (w2_new.toRat.2 : Int) * (fn.toRat.2 : Int) := by ac_rfl
          rw [s1, s2, s3]
        rw [hfac, Int.natAbs_mul, Int.natAbs_natCast] at h
        have hL : (w2_new.toRat.1 * ((2 ^ 156 * e2.toRat.2 : Nat) : Int) -
            (z * 7744522442262977 * (e2.toRat.2 : Int) - e2.toRat.1 * (2 ^ 156 : Nat)) * (w2_new.toRat.2 : Int)).natAbs *
            fn.toRat.2 * 2 ^ 134 =
            ((w2_new.toRat.1 * ((2 ^ 156 * e2.toRat.2 : Nat) : Int) -
              (z * 7744522442262977 * (e2.toRat.2 : Int) - e2.toRat.1 * (2 ^ 156 : Nat)) * (w2_new.toRat.2 : Int)).natAbs *
              2 ^ 134) * fn.toRat.2 := by ac_rfl
        have hR : fn.toRat.2 * 2 ^ 156 * e2.toRat.2 * w2_new.toRat.2 = (2 ^ 156 * e2.toRat.2 * w2_new.toRat.2) * fn.toRat.2 := by ac_rfl
        rw [hL, hR] at h
        exact Nat.le_of_mul_le_mul_right h (den_pos fn hfn)
      have hw2_abs : w2_new.toRat.1.natAbs * 2 ^ 79 < w2_new.toRat.2 := by
        have htri := Int.natAbs_add_le
          (w2_new.toRat.1 * ((fn.toRat.2 * pio2_3t_c.toRat.2 * e2.toRat.2 : Nat) : Int) -
            (fn.toRat.1 * pio2_3t_c.toRat.1 * (e2.toRat.2 : Int) - e2.toRat.1 * ((fn.toRat.2 * pio2_3t_c.toRat.2 : Nat) : Int)) *
              (w2_new.toRat.2 : Int))
          ((fn.toRat.1 * pio2_3t_c.toRat.1 * (e2.toRat.2 : Int) - e2.toRat.1 * ((fn.toRat.2 * pio2_3t_c.toRat.2 : Nat) : Int)) *
            (w2_new.toRat.2 : Int))
        simp only [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast] at htri
        have h1 := Nat.mul_le_mul_right (2 ^ 134) htri
        rw [Nat.add_mul] at h1
        have he := hw2_err.2
        simp only [show (54 - (-80 : Int)).toNat = 134 by decide, show ((-80 : Int) - 54).toNat = 0 by decide,
          Nat.pow_zero, Nat.mul_one] at he
        have hcap' : (fn.toRat.1 * pio2_3t_c.toRat.1 * (e2.toRat.2 : Int) -
            e2.toRat.1 * ((fn.toRat.2 * pio2_3t_c.toRat.2 : Nat) : Int)).natAbs * 2 ^ 80 <
            fn.toRat.2 * pio2_3t_c.toRat.2 * e2.toRat.2 := by
          simpa [show (-(-80 : Int)).toNat = 80 by decide, show (-80 : Int).toNat = 0 by decide] using hw2_cap
        have hB : (fn.toRat.1 * pio2_3t_c.toRat.1 * (e2.toRat.2 : Int) -
            e2.toRat.1 * ((fn.toRat.2 * pio2_3t_c.toRat.2 : Nat) : Int)).natAbs * w2_new.toRat.2 * 2 ^ 134 <
            2 ^ 54 * (fn.toRat.2 * pio2_3t_c.toRat.2 * e2.toRat.2 * w2_new.toRat.2) := by
          have := Nat.mul_lt_mul_of_pos_right hcap' (Nat.mul_pos (den_pos w2_new hw2_fin) (by decide : 0 < 2 ^ 54))
          calc
            _ = (fn.toRat.1 * pio2_3t_c.toRat.1 * (e2.toRat.2 : Int) -
                  e2.toRat.1 * ((fn.toRat.2 * pio2_3t_c.toRat.2 : Nat) : Int)).natAbs * 2 ^ 80 * (w2_new.toRat.2 * 2 ^ 54) := by
                rw [show (2 ^ 134 : Nat) = 2 ^ 80 * 2 ^ 54 by decide]; ac_rfl
            _ < fn.toRat.2 * pio2_3t_c.toRat.2 * e2.toRat.2 * (w2_new.toRat.2 * 2 ^ 54) := this
            _ = _ := by ac_rfl
        have hc : 1 + 2 ^ 54 < 2 ^ 55 := by decide
        have hpos_d : 0 < fn.toRat.2 * pio2_3t_c.toRat.2 * e2.toRat.2 * w2_new.toRat.2 :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (den_pos fn hfn) (den_pos pio2_3t_c pio2_3t_props.1)) (den_pos e2 he2_fin)) (den_pos w2_new hw2_fin)
        have hlt := Nat.mul_lt_mul_of_pos_right hc hpos_d
        rw [Nat.add_mul, Nat.one_mul] at hlt
        have hL : w2_new.toRat.1.natAbs * (fn.toRat.2 * pio2_3t_c.toRat.2 * e2.toRat.2) * 2 ^ 134 =
            (w2_new.toRat.1.natAbs * 2 ^ 79) * (fn.toRat.2 * pio2_3t_c.toRat.2 * e2.toRat.2 * 2 ^ 55) := by
          rw [show (2 ^ 134 : Nat) = 2 ^ 79 * 2 ^ 55 by decide]; ac_rfl
        have hR : 2 ^ 55 * (fn.toRat.2 * pio2_3t_c.toRat.2 * e2.toRat.2 * w2_new.toRat.2) =
            w2_new.toRat.2 * (fn.toRat.2 * pio2_3t_c.toRat.2 * e2.toRat.2 * 2 ^ 55) := by ac_rfl
        rw [hL] at h1; rw [hR] at hlt
        exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt he hB) (Nat.le_of_lt hlt)))
      -- Exact accuracy of `r2 - w2_new` vs `x - z * Pio2CW`: `≤ 2^(-134)`!
      have hr2_w2_acc : ((r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)) *
            ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
          (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) *
            ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int)).natAbs * 2 ^ 134 ≤
          x.toRat.2 * r2.toRat.2 * w2_new.toRat.2 * 2 ^ 156 := by
        have hcw_eq : (Pio2CW_num : Int) =
            1686629713 * (2 ^ 126 : Nat) + 2242054355 * (2 ^ 91 : Nat) +
            160220439 * (2 ^ 60 : Nat) + 7744522442262977 := by decide
        have hx_156 : x.toRat.1 * (2 ^ 156 : Nat) = mx * (2 ^ 106 : Nat) * (x.toRat.2 : Int) := by
          rw [show (2 ^ 156 : Nat) = 2 ^ 50 * 2 ^ 106 by decide, Int.natCast_mul, ← Int.mul_assoc, hmx]; ac_rfl
        have hr1_156 : r1.toRat.1 * (2 ^ 156 : Nat) = mr1 * (2 ^ 91 : Nat) * (r1.toRat.2 : Int) := by
          rw [show (2 ^ 156 : Nat) = 2 ^ 65 * 2 ^ 91 by decide, Int.natCast_mul, ← Int.mul_assoc, hr1_grid]; ac_rfl
        have hw3_156 : w3.toRat.1 * (2 ^ 156 : Nat) = z * (160220439 * (2 ^ 60 : Nat)) * (w3.toRat.2 : Int) := by
          rw [show (2 ^ 156 : Nat) = 2 ^ 96 * 2 ^ 60 by decide, Int.natCast_mul, ← Int.mul_assoc, hw3_grid]; ac_rfl
        have hr2_e2_156 : (r2.toRat.1 * (e2.toRat.2 : Int) + e2.toRat.1 * (r2.toRat.2 : Int)) * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int) * (2 ^ 156 : Nat) =
            (mr1 * (2 ^ 91 : Nat) - z * (160220439 * (2 ^ 60 : Nat))) * ((r1.toRat.2 * w3.toRat.2 * r2.toRat.2 * e2.toRat.2 : Nat) : Int) := by
          rw [hr2_e2_exact.2]; simp only [Int.sub_mul, Int.natCast_mul]
          calc
            r1.toRat.1 * (w3.toRat.2 : Int) * ((r2.toRat.2 : Int) * (e2.toRat.2 : Int)) * (2 ^ 156 : Nat) -
              w3.toRat.1 * (r1.toRat.2 : Int) * ((r2.toRat.2 : Int) * (e2.toRat.2 : Int)) * (2 ^ 156 : Nat) =
              (r1.toRat.1 * (2 ^ 156 : Nat)) * ((w3.toRat.2 : Int) * (r2.toRat.2 : Int) * (e2.toRat.2 : Int)) -
              (w3.toRat.1 * (2 ^ 156 : Nat)) * ((r1.toRat.2 : Int) * (r2.toRat.2 : Int) * (e2.toRat.2 : Int)) := by congr 1 <;> ac_rfl
            _ = mr1 * (2 ^ 91 : Nat) * ((r1.toRat.2 : Int) * (w3.toRat.2 : Int) * (r2.toRat.2 : Int) * (e2.toRat.2 : Int)) -
                z * (160220439 * (2 ^ 60 : Nat)) * ((r1.toRat.2 : Int) * (w3.toRat.2 : Int) * (r2.toRat.2 : Int) * (e2.toRat.2 : Int)) := by
                rw [hr1_156, hw3_156]; congr 1 <;> ac_rfl
            _ = _ := by rw [← Int.sub_mul]
        have hmr1_91 : mr1 * (2 ^ 91 : Nat) =
            mx * (2 ^ 106 : Nat) - z * (1686629713 * (2 ^ 126 : Nat)) - z * (2242054355 * (2 ^ 91 : Nat)) := by
          change ((mx - z * 1686629713 * (2 ^ 20 : Nat)) * (2 ^ 15 : Nat) - z * 2242054355) * (2 ^ 91 : Nat) = _
          simp only [Int.sub_mul]
          have s1 : mx * (2 ^ 15 : Nat) * (2 ^ 91 : Nat) = mx * (2 ^ 106 : Nat) := by
            rw [Int.mul_assoc, ← Int.natCast_mul, show 2 ^ 15 * 2 ^ 91 = 2 ^ 106 by decide]
          have s2 : z * 1686629713 * (2 ^ 20 : Nat) * (2 ^ 15 : Nat) * (2 ^ 91 : Nat) = z * (1686629713 * (2 ^ 126 : Nat)) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, ← Int.natCast_mul, ← Int.natCast_mul,
              show 2 ^ 20 * (2 ^ 15 * 2 ^ 91) = 2 ^ 126 by decide]
          have s3 : z * 2242054355 * (2 ^ 91 : Nat) = z * (2242054355 * (2 ^ 91 : Nat)) := by ac_rfl
          rw [s1, s2, s3]
        have hid : ((r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
            (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int)) *
            ((e2.toRat.2 * r1.toRat.2 * w3.toRat.2 : Nat) : Int) =
            -(w2_new.toRat.1 * ((2 ^ 156 * e2.toRat.2 : Nat) : Int) -
              (z * 7744522442262977 * (e2.toRat.2 : Int) - e2.toRat.1 * (2 ^ 156 : Nat)) * (w2_new.toRat.2 : Int)) *
              ((x.toRat.2 * r2.toRat.2 * r1.toRat.2 * w3.toRat.2 : Nat) : Int) := by
          have hmul := congrArg (· * ((x.toRat.2 * w2_new.toRat.2 : Nat) : Int)) hr2_e2_156
          rw [hmr1_91] at hmul
          rw [hx_156, hcw_eq]
          simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.neg_mul, Int.natCast_mul] at hmul ⊢
          have a1 : r2.toRat.1 * (w2_new.toRat.2 : Int) * ((x.toRat.2 : Int) * (2 ^ 156 : Nat)) *
              ((e2.toRat.2 : Int) * (r1.toRat.2 : Int) * (w3.toRat.2 : Int)) =
              r2.toRat.1 * (e2.toRat.2 : Int) * ((r1.toRat.2 : Int) * (w3.toRat.2 : Int)) * (2 ^ 156 : Nat) *
                ((x.toRat.2 : Int) * (w2_new.toRat.2 : Int)) := by ac_rfl
          have a2 : e2.toRat.1 * (2 ^ 156 : Nat) * (w2_new.toRat.2 : Int) *
              ((x.toRat.2 : Int) * (r2.toRat.2 : Int) * (r1.toRat.2 : Int) * (w3.toRat.2 : Int)) =
              e2.toRat.1 * (r2.toRat.2 : Int) * ((r1.toRat.2 : Int) * (w3.toRat.2 : Int)) * (2 ^ 156 : Nat) *
                ((x.toRat.2 : Int) * (w2_new.toRat.2 : Int)) := by ac_rfl
          have a3 : w2_new.toRat.1 * (r2.toRat.2 : Int) * ((x.toRat.2 : Int) * (2 ^ 156 : Nat)) *
              ((e2.toRat.2 : Int) * (r1.toRat.2 : Int) * (w3.toRat.2 : Int)) =
              w2_new.toRat.1 * ((2 ^ 156 : Nat) * (e2.toRat.2 : Int)) *
                ((x.toRat.2 : Int) * (r2.toRat.2 : Int) * (r1.toRat.2 : Int) * (w3.toRat.2 : Int)) := by ac_rfl
          have a4 : mx * (2 ^ 106 : Nat) * (x.toRat.2 : Int) * ((r2.toRat.2 : Int) * (w2_new.toRat.2 : Int)) *
              ((e2.toRat.2 : Int) * (r1.toRat.2 : Int) * (w3.toRat.2 : Int)) =
              mx * (2 ^ 106 : Nat) * ((r1.toRat.2 : Int) * (w3.toRat.2 : Int) * (r2.toRat.2 : Int) * (e2.toRat.2 : Int)) *
                ((x.toRat.2 : Int) * (w2_new.toRat.2 : Int)) := by ac_rfl
          have a5 : z * (1686629713 * (2 ^ 126 : Nat)) * (x.toRat.2 : Int) * ((r2.toRat.2 : Int) * (w2_new.toRat.2 : Int)) *
              ((e2.toRat.2 : Int) * (r1.toRat.2 : Int) * (w3.toRat.2 : Int)) =
              z * (1686629713 * (2 ^ 126 : Nat)) * ((r1.toRat.2 : Int) * (w3.toRat.2 : Int) * (r2.toRat.2 : Int) * (e2.toRat.2 : Int)) *
                ((x.toRat.2 : Int) * (w2_new.toRat.2 : Int)) := by ac_rfl
          have a6 : z * (2242054355 * (2 ^ 91 : Nat)) * (x.toRat.2 : Int) * ((r2.toRat.2 : Int) * (w2_new.toRat.2 : Int)) *
              ((e2.toRat.2 : Int) * (r1.toRat.2 : Int) * (w3.toRat.2 : Int)) =
              z * (2242054355 * (2 ^ 91 : Nat)) * ((r1.toRat.2 : Int) * (w3.toRat.2 : Int) * (r2.toRat.2 : Int) * (e2.toRat.2 : Int)) *
                ((x.toRat.2 : Int) * (w2_new.toRat.2 : Int)) := by ac_rfl
          have a7 : z * (160220439 * (2 ^ 60 : Nat)) * (x.toRat.2 : Int) * ((r2.toRat.2 : Int) * (w2_new.toRat.2 : Int)) *
              ((e2.toRat.2 : Int) * (r1.toRat.2 : Int) * (w3.toRat.2 : Int)) =
              z * (160220439 * (2 ^ 60 : Nat)) * ((r1.toRat.2 : Int) * (w3.toRat.2 : Int) * (r2.toRat.2 : Int) * (e2.toRat.2 : Int)) *
                ((x.toRat.2 : Int) * (w2_new.toRat.2 : Int)) := by ac_rfl
          have a8 : z * 7744522442262977 * (x.toRat.2 : Int) * ((r2.toRat.2 : Int) * (w2_new.toRat.2 : Int)) *
              ((e2.toRat.2 : Int) * (r1.toRat.2 : Int) * (w3.toRat.2 : Int)) =
              z * 7744522442262977 * (e2.toRat.2 : Int) * (w2_new.toRat.2 : Int) *
                ((x.toRat.2 : Int) * (r2.toRat.2 : Int) * (r1.toRat.2 : Int) * (w3.toRat.2 : Int)) := by ac_rfl
          rw [a1, a2, a3, a4, a5, a6, a7, a8]; omega
        have habs := congrArg Int.natAbs hid
        simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] at habs
        have h1 := Nat.mul_le_mul_right (x.toRat.2 * r2.toRat.2 * r1.toRat.2 * w3.toRat.2) hw2_err_s
        have hL : ((r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
            (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int)).natAbs *
            2 ^ 134 * (e2.toRat.2 * r1.toRat.2 * w3.toRat.2) =
            (w2_new.toRat.1 * ((2 ^ 156 * e2.toRat.2 : Nat) : Int) -
              (z * 7744522442262977 * (e2.toRat.2 : Int) - e2.toRat.1 * (2 ^ 156 : Nat)) * (w2_new.toRat.2 : Int)).natAbs *
              2 ^ 134 * (x.toRat.2 * r2.toRat.2 * r1.toRat.2 * w3.toRat.2) := by
          calc
            _ = ((r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
                  (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int)).natAbs *
                  (e2.toRat.2 * r1.toRat.2 * w3.toRat.2) * 2 ^ 134 := by ac_rfl
            _ = _ := by rw [habs]; ac_rfl
        have hR : 2 ^ 156 * e2.toRat.2 * w2_new.toRat.2 * (x.toRat.2 * r2.toRat.2 * r1.toRat.2 * w3.toRat.2) =
            (x.toRat.2 * r2.toRat.2 * w2_new.toRat.2 * 2 ^ 156) * (e2.toRat.2 * r1.toRat.2 * w3.toRat.2) := by ac_rfl
        rw [← hL, hR] at h1
        exact Nat.le_of_mul_le_mul_right h1 (Nat.mul_pos (Nat.mul_pos (den_pos e2 he2_fin) (den_pos r1 hr1_fin)) (den_pos w3 hw3_fin))
      -- Final step of Path 3: `y1_f = sub_float r2 w2_new`, `y2_f = sub_float (sub_float r2 y1_f) w2_new`!
      -- Split on `|r2| ≥ 2^(-78)` vs `|r2| < 2^(-78)`!
      generalize hy1_f_def : sub_float r2 w2_new = y1_f
      generalize hy2_f_def : sub_float (sub_float r2 y1_f) w2_new = y2_f
      by_cases hr2_big : r2.toRat.2 ≤ r2.toRat.1.natAbs * 2 ^ 78
      · -- Subcase 3a (`|r2| ≥ 2^(-78)`): `|w2_new| < 2^(-79) < |r2|`, `y1_f.expField ≥ 944 ≥ 100`!
        have hr2_exp_ge : 945 ≤ r2.expField :=
          expField_ge_of_rat_ge r2 945 hr2_fin (by decide)
            (by simpa [show ((945 : Int) - 1023).toNat = 0 by decide, show (1023 - (945 : Int)).toNat = 78 by decide] using hr2_big)
        have hr2_exp_le : r2.expField ≤ 2000 := by
          rcases hr2_exp_cases with h0 | ⟨_, hhi⟩
          · rw [h0] at hr2_big; simp at hr2_big; have := den_pos r2 hr2_fin; omega
          · exact hhi
        have hw2_lt_r2 : w2_new.toRat.1.natAbs * r2.toRat.2 < r2.toRat.1.natAbs * w2_new.toRat.2 := by
          have h1 := Nat.mul_lt_mul_of_pos_right hw2_abs (den_pos r2 hr2_fin)
          have h2 : r2.toRat.2 * w2_new.toRat.2 ≤ r2.toRat.1.natAbs * 2 ^ 78 * w2_new.toRat.2 :=
            Nat.mul_le_mul_right _ hr2_big
          have hL : w2_new.toRat.1.natAbs * 2 ^ 79 * r2.toRat.2 = (w2_new.toRat.1.natAbs * r2.toRat.2) * 2 ^ 79 := by ac_rfl
          have hR : r2.toRat.1.natAbs * 2 ^ 78 * w2_new.toRat.2 ≤ (r2.toRat.1.natAbs * w2_new.toRat.2) * 2 ^ 79 := by
            have : 2 ^ 78 ≤ 2 ^ 79 := by decide
            calc
              _ = r2.toRat.1.natAbs * w2_new.toRat.2 * 2 ^ 78 := by ac_rfl
              _ ≤ _ := Nat.mul_le_mul_left _ this
          have hM : w2_new.toRat.2 * r2.toRat.2 = r2.toRat.2 * w2_new.toRat.2 := by ac_rfl
          rw [hL, hM] at h1
          exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 hR))
        have hw2_mag_le : w2_new.magnitude ≤ r2.magnitude := mag_le_of_rat_lt w2_new r2 hw2_fin hr2_fin hw2_lt_r2
        have hy1_f_rr : y1_f = Fl.roundRat (r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int))
            (r2.toRat.2 * w2_new.toRat.2) (r2.signbit && !w2_new.signbit) := by
          rw [← hy1_f_def]; exact sub_float_eq r2 w2_new hr2_fin hw2_fin
        have hy1_f_err := round64_err_int (r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int))
          (r2.toRat.2 * w2_new.toRat.2) (r2.signbit && !w2_new.signbit) 0
          (Nat.mul_pos (den_pos r2 hr2_fin) (den_pos w2_new hw2_fin)) (by decide) (by decide)
          (by
            simp only [show (-(0 : Int)).toNat = 0 by decide, show (0 : Int).toNat = 0 by decide, Nat.pow_zero, Nat.mul_one]
            have htri := Int.natAbs_sub_le (r2.toRat.1 * (w2_new.toRat.2 : Int)) (w2_new.toRat.1 * (r2.toRat.2 : Int))
            simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
            -- `|r2| < 2^(-26)` and `|w2_new| < 2^(-79)` -> `|r2 - w2_new| < 1`
            have hr2_lt25 : r2.toRat.1.natAbs * 2 < r2.toRat.2 := by
              have := rat_lt_of_expField_lt r2 1022 hr2_fin (by decide) (by
                have hlt := expField_lt_of_rat_lt r2 1022 hr2_fin (by decide)
                have h25 := rat_lt_of_expField_lt r2 (r2.expField + 1) hr2_fin (by omega) (by omega)
                -- Wait: we know `r2.expField < 997`? Let's get `|r2| < 1/4` directly from `hr2_err` + `hr1_w3_lt27`!
                by_cases h : r2.expField < 1022
                · exact h
                · exfalso
                  have hge := rat_ge_of_expField_ge r2 1022 hr2_fin (by decide) (by omega)
                  have htri2 := Int.natAbs_add_le
                    (r2.toRat.1 * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int) -
                      (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int))
                    ((r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int))
                  simp only [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast] at htri2
                  have he := hr2_err.2
                  simp only [show (54 - (-27 : Int)).toNat = 81 by decide, show ((-27 : Int) - 54).toNat = 0 by decide,
                    Nat.pow_zero, Nat.mul_one] at he
                  have h1 := Nat.mul_le_mul_right (2 ^ 81) htri2
                  rw [Nat.add_mul] at h1
                  have hB : (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)).natAbs * r2.toRat.2 * 2 ^ 81 <
                      2 ^ 54 * (r1.toRat.2 * w3.toRat.2 * r2.toRat.2) := by
                    have := Nat.mul_lt_mul_of_pos_right hr1_w3_lt27 (Nat.mul_pos (den_pos r2 hr2_fin) (by decide : 0 < 2 ^ 54))
                    calc
                      _ = (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)).natAbs * 2 ^ 27 * (r2.toRat.2 * 2 ^ 54) := by
                          rw [show (2 ^ 81 : Nat) = 2 ^ 27 * 2 ^ 54 by decide]; ac_rfl
                      _ < r1.toRat.2 * w3.toRat.2 * (r2.toRat.2 * 2 ^ 54) := this
                      _ = _ := by ac_rfl
                  have hge' : r2.toRat.2 ≤ r2.toRat.1.natAbs * 2 := by
                    simpa [show ((1022 : Int) - 1023).toNat = 0 by decide, show (1023 - (1022 : Int)).toNat = 1 by decide] using hge
                  have hlo : 2 ^ 80 * (r1.toRat.2 * w3.toRat.2 * r2.toRat.2) ≤ r2.toRat.1.natAbs * (r1.toRat.2 * w3.toRat.2) * 2 ^ 81 := by
                    have := Nat.mul_le_mul_right (r1.toRat.2 * w3.toRat.2 * 2 ^ 80) hge'
                    calc
                      _ = r2.toRat.2 * (r1.toRat.2 * w3.toRat.2 * 2 ^ 80) := by ac_rfl
                      _ ≤ r2.toRat.1.natAbs * 2 * (r1.toRat.2 * w3.toRat.2 * 2 ^ 80) := this
                      _ = _ := by rw [show (2 ^ 81 : Nat) = 2 * 2 ^ 80 by decide]; ac_rfl
                  have hc : 1 + 2 ^ 54 < 2 ^ 80 := by decide
                  have hpos_d : 0 < r1.toRat.2 * w3.toRat.2 * r2.toRat.2 :=
                    Nat.mul_pos (Nat.mul_pos (den_pos r1 hr1_fin) (den_pos w3 hw3_fin)) (den_pos r2 hr2_fin)
                  have hlt2 := Nat.mul_lt_mul_of_pos_right hc hpos_d
                  rw [Nat.add_mul, Nat.one_mul] at hlt2
                  exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hlo h1)
                    (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt he hB) (Nat.le_of_lt hlt2))) (Nat.lt_irrefl _))
              simpa [show (1023 - (1022 : Int)).toNat = 1 by decide, show ((1022 : Int) - 1023).toNat = 0 by decide] using this
            have hA : r2.toRat.1.natAbs * w2_new.toRat.2 * 2 < r2.toRat.2 * w2_new.toRat.2 := by
              have := Nat.mul_lt_mul_of_pos_right hr2_lt25 (den_pos w2_new hw2_fin)
              simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
            have hB : w2_new.toRat.1.natAbs * r2.toRat.2 * 2 < r2.toRat.2 * w2_new.toRat.2 := by
              have hstep : w2_new.toRat.1.natAbs * 2 < w2_new.toRat.2 :=
                Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by decide : 2 ≤ 2 ^ 79)) hw2_abs
              have := Nat.mul_lt_mul_of_pos_right hstep (den_pos r2 hr2_fin)
              simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
            have h1 := Nat.mul_le_mul_right 2 htri
            rw [Nat.add_mul] at h1
            have h2 : (r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)).natAbs * 2 <
                (r2.toRat.2 * w2_new.toRat.2) * 2 := by
              rw [(show ∀ k : Nat, k * 2 = k + k from fun k => by omega) (r2.toRat.2 * w2_new.toRat.2)]
              exact Nat.lt_of_le_of_lt h1 (Nat.add_lt_add hA hB)
            exact Nat.lt_of_mul_lt_mul_right h2)
        rw [← hy1_f_rr] at hy1_f_err
        have hy1_f_exp_ge : 100 ≤ y1_f.expField := by
          -- `|r2 - w2_new| ≥ |r2| - |w2_new| > 2^(-78) - 2^(-79) = 2^(-79)`, and `|y1_f| = |round(r2 - w2_new)| ≥ 2^(-79)`!
          -- Wait: use `roundRat_half_spacing_abs` or simpler: if `y1_f.expField < 944`, then `|y1_f| < 2^(-79)`,
          -- wait `r2 - w2_new` has `|r2 - w2_new| > 2^(-79)` and `2^(-79)` is an exact float (`expField = 944`),
          -- so `|y1_f| ≥ 2^(-79)` -> `944 ≤ y1_f.expField`!
          -- Even simpler: prove `940 ≤ y1_f.expField` via `round64_err_int` at `e = -25`? No, `-25 - 54 = -79`!
          -- Wait: if `|r2 - w2_new| < 2^(-25)`, `round64_err_int` gives `|y1_f - (r2 - w2_new)| ≤ 2^(-79)`, wait that's tight at `2^(-79)`!
          -- Use `e = -26`? `|r2| < 2^(-26)`? No, `-26 - 54 = -80`!!
          -- Wait: `|r2| ≤ |r1 - w3| + 2^(-81) < 2^(-27) + 2^(-81)` -> `|r2 - w2_new| < 2^(-26)`!
          -- Let's check: `-26 - 54 = -80`! `2^(-78) - 2^(-79) - 2^(-80) = 2^(-80) > 0`, so `|y1_f| ≥ 2^(-80)` -> `943 ≤ y1_f.expField`!!
          -- YES!! Let's prove `|r2 - w2_new| < 2^(-26)` (from `|r2| < 2^(-27) + 2^(-81)` and `|w2_new| < 2^(-79)`) -> `err ≤ 2^(-80)` -> `|y1_f| > 2^(-80)` -> `943 ≤ y1_f.expField`!
          have hr2_w2_lt26 : (r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)).natAbs * 2 ^ 26 <
              r2.toRat.2 * w2_new.toRat.2 := by
            -- `|r2| * 2^81 < (2^54 + 1) * r2.2` -> `|r2| * 2^27 < 2 * r2.2` -> wait: `2^54 + 1 < 2^55`, so `|r2| * 2^26 < r2.2`!
            -- Better: `|r2| * 2^81 ≤ (2^54 + 1) * r2.2`, and `|w2_new| * 2^79 < w2_new.2`,
            -- so `(|r2| + |w2_new|) * 2^81 < (2^54 + 1 + 4) * r2.2 * w2_new.2 < 2^55 * r2.2 * w2_new.2` -> `|r2 - w2_new| * 2^26 < r2.2 * w2_new.2`!
            have hr2_81 : r2.toRat.1.natAbs * 2 ^ 81 < (2 ^ 54 + 1) * r2.toRat.2 := by
              have htri := Int.natAbs_add_le
                (r2.toRat.1 * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int) -
                  (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int))
                ((r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int))
              simp only [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast] at htri
              have he := hr2_err.2
              simp only [show (54 - (-27 : Int)).toNat = 81 by decide, show ((-27 : Int) - 54).toNat = 0 by decide,
                Nat.pow_zero, Nat.mul_one] at he
              have h1 := Nat.mul_le_mul_right (2 ^ 81) htri
              rw [Nat.add_mul] at h1
              have hB : (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)).natAbs * r2.toRat.2 * 2 ^ 81 <
                  2 ^ 54 * (r1.toRat.2 * w3.toRat.2 * r2.toRat.2) := by
                have := Nat.mul_lt_mul_of_pos_right hr1_w3_lt27 (Nat.mul_pos (den_pos r2 hr2_fin) (by decide : 0 < 2 ^ 54))
                calc
                  _ = (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)).natAbs * 2 ^ 27 * (r2.toRat.2 * 2 ^ 54) := by
                      rw [show (2 ^ 81 : Nat) = 2 ^ 27 * 2 ^ 54 by decide]; ac_rfl
                  _ < r1.toRat.2 * w3.toRat.2 * (r2.toRat.2 * 2 ^ 54) := this
                  _ = _ := by ac_rfl
              have hL : r2.toRat.1.natAbs * (r1.toRat.2 * w3.toRat.2) * 2 ^ 81 =
                  (r2.toRat.1.natAbs * 2 ^ 81) * (r1.toRat.2 * w3.toRat.2) := by ac_rfl
              have hR : (2 ^ 54 + 1) * r2.toRat.2 * (r1.toRat.2 * w3.toRat.2) =
                  2 ^ 54 * (r1.toRat.2 * w3.toRat.2 * r2.toRat.2) + r1.toRat.2 * w3.toRat.2 * r2.toRat.2 := by
                rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]; congr 1 <;> ac_rfl
              rw [hL] at h1
              exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 (by rw [hR, Nat.add_comm (2 ^ 54 * _)]; exact Nat.add_lt_add_of_le_of_lt he hB))
            have htri := Int.natAbs_sub_le (r2.toRat.1 * (w2_new.toRat.2 : Int)) (w2_new.toRat.1 * (r2.toRat.2 : Int))
            simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
            have h1 := Nat.mul_le_mul_right (2 ^ 81) htri
            rw [Nat.add_mul] at h1
            have hA : r2.toRat.1.natAbs * w2_new.toRat.2 * 2 ^ 81 < (2 ^ 54 + 1) * (r2.toRat.2 * w2_new.toRat.2) := by
              have := Nat.mul_lt_mul_of_pos_right hr2_81 (den_pos w2_new hw2_fin)
              calc
                _ = r2.toRat.1.natAbs * 2 ^ 81 * w2_new.toRat.2 := by ac_rfl
                _ < (2 ^ 54 + 1) * r2.toRat.2 * w2_new.toRat.2 := this
                _ = _ := by ac_rfl
            have hB : w2_new.toRat.1.natAbs * r2.toRat.2 * 2 ^ 81 < 4 * (r2.toRat.2 * w2_new.toRat.2) := by
              have := Nat.mul_lt_mul_of_pos_right hw2_abs (Nat.mul_pos (den_pos r2 hr2_fin) (by decide : 0 < 4))
              calc
                _ = w2_new.toRat.1.natAbs * 2 ^ 79 * (r2.toRat.2 * 4) := by
                    rw [show (2 ^ 81 : Nat) = 2 ^ 79 * 4 by decide]; ac_rfl
                _ < w2_new.toRat.2 * (r2.toRat.2 * 4) := this
                _ = _ := by ac_rfl
            have hc : (2 ^ 54 + 1) + 4 ≤ 2 ^ 55 := by decide
            have hC := Nat.mul_le_mul_right (r2.toRat.2 * w2_new.toRat.2) hc
            rw [Nat.add_mul] at hC
            have hL : (r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)).natAbs * 2 ^ 81 =
                ((r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)).natAbs * 2 ^ 26) * 2 ^ 55 := by
              rw [show (2 ^ 81 : Nat) = 2 ^ 26 * 2 ^ 55 by decide]; ac_rfl
            have hR : 2 ^ 55 * (r2.toRat.2 * w2_new.toRat.2) = (r2.toRat.2 * w2_new.toRat.2) * 2 ^ 55 := by ac_rfl
            rw [hL] at h1; rw [hR] at hC
            exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le (Nat.add_lt_add hA hB) hC))
          have hy1_f_err80 := round64_err_int
            (r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int))
            (r2.toRat.2 * w2_new.toRat.2) (r2.signbit && !w2_new.signbit) (-26)
            (Nat.mul_pos (den_pos r2 hr2_fin) (den_pos w2_new hw2_fin)) (by decide) (by decide)
            (by simpa [show (-(-26 : Int)).toNat = 26 by decide, show (-26 : Int).toNat = 0 by decide] using hr2_w2_lt26)
          rw [← hy1_f_rr] at hy1_f_err80
          have hy1_f_ge80 : y1_f.toRat.2 ≤ y1_f.toRat.1.natAbs * 2 ^ 80 := by
            have htri1 := Int.natAbs_add_le
              (r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int))
              (w2_new.toRat.1 * (r2.toRat.2 : Int))
            simp only [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast] at htri1
            have htri2 := Int.natAbs_add_le
              (y1_f.toRat.1 * ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int))
              ((r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)) * (y1_f.toRat.2 : Int) -
                y1_f.toRat.1 * ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int))
            rw [int_add_sub_cancel_left] at htri2
            have hsym : ((r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)) * (y1_f.toRat.2 : Int) -
                y1_f.toRat.1 * ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int)).natAbs =
                (y1_f.toRat.1 * ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int) -
                  (r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)) * (y1_f.toRat.2 : Int)).natAbs := by
              rw [show (r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)) * (y1_f.toRat.2 : Int) -
                y1_f.toRat.1 * ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int) =
                -(y1_f.toRat.1 * ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int) -
                  (r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)) * (y1_f.toRat.2 : Int)) by omega,
                Int.natAbs_neg]
            simp only [Int.natAbs_mul, Int.natAbs_natCast, hsym] at htri2
            have he := hy1_f_err80.2
            simp only [show (54 - (-26 : Int)).toNat = 80 by decide, show ((-26 : Int) - 54).toNat = 0 by decide,
              Nat.pow_zero, Nat.mul_one] at he
            have h1 := Nat.mul_le_mul_right (y1_f.toRat.2 * 2 ^ 80) htri1
            rw [Nat.add_mul] at h1
            have h2 := Nat.mul_le_mul_right (2 ^ 80) htri2
            rw [Nat.add_mul] at h2
            have hL : 4 * (r2.toRat.2 * w2_new.toRat.2 * y1_f.toRat.2) ≤
                r2.toRat.1.natAbs * w2_new.toRat.2 * (y1_f.toRat.2 * 2 ^ 80) := by
              have := Nat.mul_le_mul_right (w2_new.toRat.2 * y1_f.toRat.2 * 4) hr2_big
              calc
                _ = r2.toRat.2 * (w2_new.toRat.2 * y1_f.toRat.2 * 4) := by ac_rfl
                _ ≤ r2.toRat.1.natAbs * 2 ^ 78 * (w2_new.toRat.2 * y1_f.toRat.2 * 4) := this
                _ = _ := by rw [show (2 ^ 80 : Nat) = 2 ^ 78 * 4 by decide]; ac_rfl
            have hW : w2_new.toRat.1.natAbs * r2.toRat.2 * (y1_f.toRat.2 * 2 ^ 80) <
                2 * (r2.toRat.2 * w2_new.toRat.2 * y1_f.toRat.2) := by
              have := Nat.mul_lt_mul_of_pos_right hw2_abs (Nat.mul_pos (Nat.mul_pos (den_pos r2 hr2_fin) (den_pos y1_f hy1_f_err.1)) (by decide : 0 < 2))
              calc
                _ = w2_new.toRat.1.natAbs * 2 ^ 79 * (r2.toRat.2 * y1_f.toRat.2 * 2) := by
                    rw [show (2 ^ 80 : Nat) = 2 ^ 79 * 2 by decide]; ac_rfl
                _ < w2_new.toRat.2 * (r2.toRat.2 * y1_f.toRat.2 * 2) := this
                _ = _ := by ac_rfl
            have hmid : (r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)).natAbs * (y1_f.toRat.2 * 2 ^ 80) =
                (r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)).natAbs * y1_f.toRat.2 * 2 ^ 80 := by ac_rfl
            rw [hmid] at h1
            have hR : r2.toRat.2 * w2_new.toRat.2 * y1_f.toRat.2 ≤ y1_f.toRat.1.natAbs * (r2.toRat.2 * w2_new.toRat.2) * 2 ^ 80 := by
              have h4 : r2.toRat.2 * w2_new.toRat.2 * y1_f.toRat.2 + (r2.toRat.2 * w2_new.toRat.2 * y1_f.toRat.2 + 2 * (r2.toRat.2 * w2_new.toRat.2 * y1_f.toRat.2)) =
                  4 * (r2.toRat.2 * w2_new.toRat.2 * y1_f.toRat.2) :=
                (show ∀ k : Nat, k + (k + 2 * k) = 4 * k from fun k => by omega) _
              have htot : r2.toRat.2 * w2_new.toRat.2 * y1_f.toRat.2 + (r2.toRat.2 * w2_new.toRat.2 * y1_f.toRat.2 + 2 * (r2.toRat.2 * w2_new.toRat.2 * y1_f.toRat.2)) ≤
                  y1_f.toRat.1.natAbs * (r2.toRat.2 * w2_new.toRat.2) * 2 ^ 80 + (r2.toRat.2 * w2_new.toRat.2 * y1_f.toRat.2 + 2 * (r2.toRat.2 * w2_new.toRat.2 * y1_f.toRat.2)) := by
                rw [h4]
                exact Nat.le_trans hL (Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add h2 (Nat.le_of_lt hW))
                  (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.add_le_add_right he _) _)))
              exact Nat.le_of_add_le_add_right htot
            have hA : r2.toRat.2 * w2_new.toRat.2 * y1_f.toRat.2 = y1_f.toRat.2 * (r2.toRat.2 * w2_new.toRat.2) := by ac_rfl
            have hB : y1_f.toRat.1.natAbs * (r2.toRat.2 * w2_new.toRat.2) * 2 ^ 80 =
                (y1_f.toRat.1.natAbs * 2 ^ 80) * (r2.toRat.2 * w2_new.toRat.2) := by ac_rfl
            rw [hA, hB] at hR
            exact Nat.le_of_mul_le_mul_right hR (Nat.mul_pos (den_pos r2 hr2_fin) (den_pos w2_new hw2_fin))
          have h943 := expField_ge_of_rat_ge y1_f 943 hy1_f_err.1 (by decide)
            (by simpa [show ((943 : Int) - 1023).toNat = 0 by decide, show (1023 - (943 : Int)).toNat = 80 by decide] using hy1_f_ge80)
          exact Nat.le_trans (by decide : 100 ≤ 943) h943
        have hfts := fastTwoSum_sub_exact_and_ratio r2 w2_new hr2_fin hw2_fin (Nat.le_trans (by decide : 100 ≤ 945) hr2_exp_ge) hr2_exp_le hw2_mag_le (by rw [hy1_f_def]; exact hy1_f_exp_ge)
        dsimp only at hfts; rw [hy1_f_def, hy2_f_def] at hfts
        apply finish_y1y2 y1_f y2_f hfts.1 hfts.2.1 (fun h0 => absurd h0 hfts.2.2.1) hfts.2.2.2.1
        -- `y1_f + y2_f = r2 - w2_new` EXACT, so `hr2_w2_acc` gives `≤ 2^(-134) ≤ 2^(-65)`!
        have hex := hfts.2.2.2.2
        have hmul_eq : ((y1_f.toRat.1 * (y2_f.toRat.2 : Int) + y2_f.toRat.1 * (y1_f.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
            (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((y1_f.toRat.2 * y2_f.toRat.2 : Nat) : Int)) *
            ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int) =
            ((r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
              (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int)) *
            ((y1_f.toRat.2 * y2_f.toRat.2 : Nat) : Int) := by
          rw [Int.sub_mul ((y1_f.toRat.1 * (y2_f.toRat.2 : Int) + y2_f.toRat.1 * (y1_f.toRat.2 : Int)) * _),
            Int.sub_mul ((r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)) * _)]
          have s1 : (y1_f.toRat.1 * (y2_f.toRat.2 : Int) + y2_f.toRat.1 * (y1_f.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) *
              ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int) =
              ((y1_f.toRat.1 * (y2_f.toRat.2 : Int) + y2_f.toRat.1 * (y1_f.toRat.2 : Int)) * ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int)) *
                ((x.toRat.2 * 2 ^ 156 : Nat) : Int) := by ac_rfl
          rw [s1, hex]; congr 1 <;> ac_rfl
        have habs := congrArg Int.natAbs hmul_eq
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
        have hpow65 : 2 ^ 65 ≤ 2 ^ 134 := by decide
        have hstep := Nat.le_trans (Nat.mul_le_mul_left _ hpow65) hr2_w2_acc
        have h1 := Nat.mul_le_mul_right (y1_f.toRat.2 * y2_f.toRat.2) hstep
        have hL : ((y1_f.toRat.1 * (y2_f.toRat.2 : Int) + y2_f.toRat.1 * (y1_f.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
            (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((y1_f.toRat.2 * y2_f.toRat.2 : Nat) : Int)).natAbs *
            2 ^ 65 * (r2.toRat.2 * w2_new.toRat.2) =
            ((r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
              (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int)).natAbs *
              2 ^ 65 * (y1_f.toRat.2 * y2_f.toRat.2) := by
          calc
            _ = ((y1_f.toRat.1 * (y2_f.toRat.2 : Int) + y2_f.toRat.1 * (y1_f.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
                  (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((y1_f.toRat.2 * y2_f.toRat.2 : Nat) : Int)).natAbs *
                  (r2.toRat.2 * w2_new.toRat.2) * 2 ^ 65 := by ac_rfl
            _ = _ := by rw [habs]; ac_rfl
        have hR : x.toRat.2 * r2.toRat.2 * w2_new.toRat.2 * 2 ^ 156 * (y1_f.toRat.2 * y2_f.toRat.2) =
            (x.toRat.2 * y1_f.toRat.2 * y2_f.toRat.2 * 2 ^ 156) * (r2.toRat.2 * w2_new.toRat.2) := by ac_rfl
        rw [← hL, hR] at h1
        exact Nat.le_of_mul_le_mul_right h1 (Nat.mul_pos (den_pos r2 hr2_fin) (den_pos w2_new hw2_fin))
      · -- Subcase 3b (`|r2| < 2^(-78)`): `|r1 - w3| < 2^(-77) < 2^(-43)` -> `r2 = r1 - w3` EXACT & `e2 = 0`!
        -- Therefore `w2_new = fl(z * pio2_3t)` has `921 ≤ w2_new.expField ≤ 2000`, so `twoSub_spec r2 w2_new` applies!
        have hr2_lt78 : r2.toRat.1.natAbs * 2 ^ 78 < r2.toRat.2 := Nat.lt_of_not_ge hr2_big
        have hmr2_lt : mr2.natAbs < 2 ^ 53 := by
          have htri := Int.natAbs_add_le
            (r2.toRat.1 * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int))
            ((r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int) -
              r2.toRat.1 * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int))
          rw [int_add_sub_cancel_left] at htri
          have hsym : ((r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int) -
              r2.toRat.1 * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int)).natAbs =
              (r2.toRat.1 * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int) -
                (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int)).natAbs := by
            rw [show (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int) -
              r2.toRat.1 * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int) =
              -(r2.toRat.1 * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int) -
                (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int)) by omega,
              Int.natAbs_neg]
          simp only [Int.natAbs_mul, Int.natAbs_natCast, hsym] at htri
          have he := hr2_err.2
          simp only [show (54 - (-27 : Int)).toNat = 81 by decide, show ((-27 : Int) - 54).toNat = 0 by decide,
            Nat.pow_zero, Nat.mul_one] at he
          have h1 := Nat.mul_le_mul_right (2 ^ 96) htri
          rw [Nat.add_mul] at h1
          have hA : r2.toRat.1.natAbs * (r1.toRat.2 * w3.toRat.2) * 2 ^ 96 < 2 ^ 18 * (r1.toRat.2 * w3.toRat.2 * r2.toRat.2) := by
            have := Nat.mul_lt_mul_of_pos_right hr2_lt78 (Nat.mul_pos (Nat.mul_pos (den_pos r1 hr1_fin) (den_pos w3 hw3_fin)) (by decide : 0 < 2 ^ 18))
            calc
              _ = r2.toRat.1.natAbs * 2 ^ 78 * (r1.toRat.2 * w3.toRat.2 * 2 ^ 18) := by
                  rw [show (2 ^ 96 : Nat) = 2 ^ 78 * 2 ^ 18 by decide]; ac_rfl
              _ < r2.toRat.2 * (r1.toRat.2 * w3.toRat.2 * 2 ^ 18) := this
              _ = _ := by ac_rfl
          have hB : (r2.toRat.1 * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int) -
              (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int)).natAbs * 2 ^ 96 ≤
              2 ^ 15 * (r1.toRat.2 * w3.toRat.2 * r2.toRat.2) := by
            have := Nat.mul_le_mul_right (2 ^ 15) he
            calc
              _ = (r2.toRat.1 * ((r1.toRat.2 * w3.toRat.2 : Nat) : Int) -
                    (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int)).natAbs * 2 ^ 81 * 2 ^ 15 := by
                  rw [show (2 ^ 96 : Nat) = 2 ^ 81 * 2 ^ 15 by decide]; ac_rfl
              _ ≤ r1.toRat.2 * w3.toRat.2 * r2.toRat.2 * 2 ^ 15 := this
              _ = _ := by ac_rfl
          have habs_diff := congrArg Int.natAbs hr1_w3_grid
          simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs_diff
          have hL : (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)).natAbs * r2.toRat.2 * 2 ^ 96 =
              mr2.natAbs * (r1.toRat.2 * w3.toRat.2 * r2.toRat.2) := by
            calc
              _ = (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)).natAbs * 2 ^ 96 * r2.toRat.2 := by ac_rfl
              _ = mr2.natAbs * (r1.toRat.2 * w3.toRat.2) * r2.toRat.2 := by rw [habs_diff]
              _ = _ := by ac_rfl
          have hc : 2 ^ 18 + 2 ^ 15 < 2 ^ 53 := by decide
          have hpos_d : 0 < r1.toRat.2 * w3.toRat.2 * r2.toRat.2 :=
            Nat.mul_pos (Nat.mul_pos (den_pos r1 hr1_fin) (den_pos w3 hw3_fin)) (den_pos r2 hr2_fin)
          have hlt := Nat.mul_lt_mul_of_pos_right hc hpos_d
          rw [Nat.add_mul] at hlt; rw [hL] at h1
          exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hA hB) (Nat.le_of_lt hlt)))
        have hr2_ex := sub_exact_from_grid r1 w3 96 (mr1 * (2 ^ 31 : Nat)) (z * 160220439)
          hr1_fin hw3_fin (by decide) hr1_96 hw3_grid hmr2_lt
        rw [hr2_def] at hr2_ex
        have he2_z : e2.toRat.1 = 0 := by
          have h := hr2_e2_exact.2
          have h3 := congrArg (· * (e2.toRat.2 : Int)) hr2_ex.2.2
          simp only [Int.add_mul, Int.natCast_mul] at h h3
          have h1 : r2.toRat.1 * (e2.toRat.2 : Int) * ((r1.toRat.2 : Int) * (w3.toRat.2 : Int)) =
              (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * ((r2.toRat.2 : Int) * (e2.toRat.2 : Int)) := by
            calc
              _ = r2.toRat.1 * ((r1.toRat.2 : Int) * (w3.toRat.2 : Int)) * (e2.toRat.2 : Int) := by ac_rfl
              _ = (r1.toRat.1 * (w3.toRat.2 : Int) - w3.toRat.1 * (r1.toRat.2 : Int)) * (r2.toRat.2 : Int) * (e2.toRat.2 : Int) := h3
              _ = _ := by ac_rfl
          have h2 : e2.toRat.1 * ((r2.toRat.2 : Int) * (r1.toRat.2 : Int) * (w3.toRat.2 : Int)) = 0 := by
            have : e2.toRat.1 * (r2.toRat.2 : Int) * ((r1.toRat.2 : Int) * (w3.toRat.2 : Int)) =
                e2.toRat.1 * ((r2.toRat.2 : Int) * (r1.toRat.2 : Int) * (w3.toRat.2 : Int)) := by ac_rfl
            omega
          exact (Int.mul_eq_zero.mp h2).resolve_right (by
            have := Nat.mul_pos (Nat.mul_pos (den_pos r2 hr2_fin) (den_pos r1 hr1_fin)) (den_pos w3 hw3_fin)
            have : ((r2.toRat.2 * r1.toRat.2 * w3.toRat.2 : Nat) : Int) = (r2.toRat.2 : Int) * (r1.toRat.2 : Int) * (w3.toRat.2 : Int) := by
              simp only [Int.natCast_mul]
            omega)
        -- Since `e2 = 0`, `|w2_new| ≥ 4 * pio2_3t - 2^(-134) > 2^(-102)`, so `921 ≤ w2_new.expField ≤ 944 ≤ 2000`!
        have hw2_exp_bounds : 921 ≤ w2_new.expField ∧ w2_new.expField ≤ 2000 := by
          have hw2_hi : w2_new.expField < 944 :=
            expField_lt_of_rat_lt w2_new 944 hw2_fin (by decide)
              (by simpa [show (1023 - (944 : Int)).toNat = 79 by decide, show ((944 : Int) - 1023).toNat = 0 by decide] using hw2_abs)
          refine ⟨?_, Nat.le_trans (Nat.le_of_lt hw2_hi) (by decide)⟩
          apply expField_ge_of_rat_ge w2_new 921 hw2_fin (by decide)
          change w2_new.toRat.2 * 1 ≤ w2_new.toRat.1.natAbs * 2 ^ 102
          rw [Nat.mul_one]
          have hw2_e := hw2_err_s
          rw [he2_z, Int.zero_mul, Int.sub_zero] at hw2_e
          have htri := Int.natAbs_add_le
            (w2_new.toRat.1 * ((2 ^ 156 * e2.toRat.2 : Nat) : Int))
            (z * 7744522442262977 * (e2.toRat.2 : Int) * (w2_new.toRat.2 : Int) -
              w2_new.toRat.1 * ((2 ^ 156 * e2.toRat.2 : Nat) : Int))
          rw [int_add_sub_cancel_left] at htri
          have hsym : (z * 7744522442262977 * (e2.toRat.2 : Int) * (w2_new.toRat.2 : Int) -
              w2_new.toRat.1 * ((2 ^ 156 * e2.toRat.2 : Nat) : Int)).natAbs =
              (w2_new.toRat.1 * ((2 ^ 156 * e2.toRat.2 : Nat) : Int) -
                z * 7744522442262977 * (e2.toRat.2 : Int) * (w2_new.toRat.2 : Int)).natAbs := by
            rw [show z * 7744522442262977 * (e2.toRat.2 : Int) * (w2_new.toRat.2 : Int) -
              w2_new.toRat.1 * ((2 ^ 156 * e2.toRat.2 : Nat) : Int) =
              -(w2_new.toRat.1 * ((2 ^ 156 * e2.toRat.2 : Nat) : Int) -
                z * 7744522442262977 * (e2.toRat.2 : Int) * (w2_new.toRat.2 : Int)) by omega,
              Int.natAbs_neg]
          simp only [Int.natAbs_mul, Int.natAbs_natCast, show (7744522442262977 : Int).natAbs = 7744522442262977 by decide, hsym] at htri
          have h1 := Nat.mul_le_mul_right (2 ^ 134) htri
          rw [Nat.add_mul] at h1
          have hL : 4 * 7744522442262977 * 2 ^ 134 * (e2.toRat.2 * w2_new.toRat.2) ≤
              z.natAbs * 7744522442262977 * e2.toRat.2 * w2_new.toRat.2 * 2 ^ 134 := by
            have := Nat.mul_le_mul_right (7744522442262977 * 2 ^ 134 * (e2.toRat.2 * w2_new.toRat.2)) hz_lo
            calc
              _ = 4 * (7744522442262977 * 2 ^ 134 * (e2.toRat.2 * w2_new.toRat.2)) := by ac_rfl
              _ ≤ z.natAbs * (7744522442262977 * 2 ^ 134 * (e2.toRat.2 * w2_new.toRat.2)) := this
              _ = _ := by ac_rfl
          have hc : 2 ^ 156 + 2 ^ 188 ≤ 4 * 7744522442262977 * 2 ^ 134 := by decide
          have hC := Nat.mul_le_mul_right (e2.toRat.2 * w2_new.toRat.2) hc
          rw [Nat.add_mul] at hC
          have hR : w2_new.toRat.1.natAbs * (2 ^ 156 * e2.toRat.2) * 2 ^ 134 =
              (w2_new.toRat.1.natAbs * 2 ^ 102) * (2 ^ 188 * e2.toRat.2) := by
            calc
              w2_new.toRat.1.natAbs * (2 ^ 156 * e2.toRat.2) * 2 ^ 134
                  = w2_new.toRat.1.natAbs * (2 ^ 156 * 2 ^ 134) * e2.toRat.2 := by ac_rfl
              _ = w2_new.toRat.1.natAbs * (2 ^ 102 * 2 ^ 188) * e2.toRat.2 := by
                  rw [show (2 ^ 156 * 2 ^ 134 : Nat) = 2 ^ 102 * 2 ^ 188 by decide]
              _ = (w2_new.toRat.1.natAbs * 2 ^ 102) * (2 ^ 188 * e2.toRat.2) := by ac_rfl
          have hR2 : 2 ^ 188 * (e2.toRat.2 * w2_new.toRat.2) = w2_new.toRat.2 * (2 ^ 188 * e2.toRat.2) := by ac_rfl
          have hE' : 2 ^ 156 * e2.toRat.2 * w2_new.toRat.2 = 2 ^ 156 * (e2.toRat.2 * w2_new.toRat.2) := by ac_rfl
          rw [hR] at h1; rw [hR2] at hC; rw [hE'] at hw2_e
          have htot : w2_new.toRat.2 * (2 ^ 188 * e2.toRat.2) + 2 ^ 156 * (e2.toRat.2 * w2_new.toRat.2) ≤
              (w2_new.toRat.1.natAbs * 2 ^ 102) * (2 ^ 188 * e2.toRat.2) + 2 ^ 156 * (e2.toRat.2 * w2_new.toRat.2) := by
            rw [Nat.add_comm (w2_new.toRat.2 * _)]
            exact Nat.le_trans hC (Nat.le_trans hL (Nat.le_trans h1 (Nat.add_le_add_left hw2_e _)))
          exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right htot) (Nat.mul_pos (by decide) (den_pos e2 he2_fin))
        -- Apply `twoSub_spec r2 w2_new`!
        have hts := twoSub_spec r2 w2_new hr2_fin hw2_fin
          (hr2_exp_cases.imp id (fun ⟨h1, h2⟩ => ⟨Nat.le_trans (by decide : 100 ≤ 927) h1, h2⟩))
          (Or.inr ⟨Nat.le_trans (by decide : 100 ≤ 921) hw2_exp_bounds.1, hw2_exp_bounds.2⟩)
        dsimp only at hts; rw [hy1_f_def, hy2_f_def] at hts
        have hy2_r40 : y2_f.toRat.1.natAbs * 2 ^ 40 * y1_f.toRat.2 ≤ y1_f.toRat.1.natAbs * y2_f.toRat.2 := by
          have h48 := hts.2.2.2.1
          have hpow : 2 ^ 40 ≤ 2 ^ 48 := by decide
          calc
            y2_f.toRat.1.natAbs * 2 ^ 40 * y1_f.toRat.2 ≤ y2_f.toRat.1.natAbs * 2 ^ 48 * y1_f.toRat.2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
            _ ≤ _ := h48
        apply finish_y1y2 y1_f y2_f hts.1 hts.2.1 hts.2.2.1 hy2_r40
        -- Accuracy: `|(y1_f + y2_f) - (r2 - w2_new)| ≤ 4 * 2^(decodedScale w2_new) ≤ 2^(-129)` and `|(r2 - w2_new) - (x - z*Pio2CW)| ≤ 2^(-134)`!
        have hw2_sc_le : decodedScale w2_new ≤ -132 := by
          have hw2_hi : w2_new.expField < 944 :=
            expField_lt_of_rat_lt w2_new 944 hw2_fin (by decide)
              (by simpa [show (1023 - (944 : Int)).toNat = 79 by decide, show ((944 : Int) - 1023).toNat = 0 by decide] using hw2_abs)
          change (if w2_new.expField = 0 then 1 else (w2_new.expField : Int)) - 1023 - 52 ≤ -132
          split <;> omega
        have hts_e := hts.2.2.2.2.2
        have hts_130 : ((y1_f.toRat.1 * (y2_f.toRat.2 : Int) + y2_f.toRat.1 * (y1_f.toRat.2 : Int)) * ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int) -
            (r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)) * ((y1_f.toRat.2 * y2_f.toRat.2 : Nat) : Int)).natAbs *
            2 ^ 130 ≤ r2.toRat.2 * w2_new.toRat.2 * y1_f.toRat.2 * y2_f.toRat.2 := by
          have hsc_neg : (decodedScale w2_new).toNat = 0 := by omega
          have hsc_pos : 132 ≤ (-decodedScale w2_new).toNat := by omega
          rw [hsc_neg, Nat.pow_zero, Nat.mul_one] at hts_e
          have hpow : 4 * 2 ^ 130 ≤ 2 ^ (-decodedScale w2_new).toNat := by
            rw [show 4 * 2 ^ 130 = 2 ^ 132 by decide]; exact Nat.pow_le_pow_right (by decide) hsc_pos
          have h1 := Nat.le_trans (Nat.mul_le_mul_left _ hpow) hts_e
          have hL : ((y1_f.toRat.1 * (y2_f.toRat.2 : Int) + y2_f.toRat.1 * (y1_f.toRat.2 : Int)) * ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int) -
              (r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)) * ((y1_f.toRat.2 * y2_f.toRat.2 : Nat) : Int)).natAbs *
              (4 * 2 ^ 130) =
              (((y1_f.toRat.1 * (y2_f.toRat.2 : Int) + y2_f.toRat.1 * (y1_f.toRat.2 : Int)) * ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int) -
                (r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)) * ((y1_f.toRat.2 * y2_f.toRat.2 : Nat) : Int)).natAbs *
                2 ^ 130) * 4 := by ac_rfl
          rw [hL] at h1
          exact Nat.le_of_mul_le_mul_right h1 (by decide)
        -- Combine `hts_130` (`≤ 2^(-130)`) and `hr2_w2_acc` (`≤ 2^(-134)`) into `≤ 2^(-65)`!
        have htri := Int.natAbs_add_le
          (((y1_f.toRat.1 * (y2_f.toRat.2 : Int) + y2_f.toRat.1 * (y1_f.toRat.2 : Int)) * ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int) -
            (r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)) * ((y1_f.toRat.2 * y2_f.toRat.2 : Nat) : Int)) *
            ((x.toRat.2 * 2 ^ 156 : Nat) : Int))
          (((r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
            (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int)) *
            ((y1_f.toRat.2 * y2_f.toRat.2 : Nat) : Int))
        have hsum_id : ((y1_f.toRat.1 * (y2_f.toRat.2 : Int) + y2_f.toRat.1 * (y1_f.toRat.2 : Int)) * ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int) -
            (r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)) * ((y1_f.toRat.2 * y2_f.toRat.2 : Nat) : Int)) *
            ((x.toRat.2 * 2 ^ 156 : Nat) : Int) +
            ((r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
            (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int)) *
            ((y1_f.toRat.2 * y2_f.toRat.2 : Nat) : Int) =
            ((y1_f.toRat.1 * (y2_f.toRat.2 : Int) + y2_f.toRat.1 * (y1_f.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
              (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((y1_f.toRat.2 * y2_f.toRat.2 : Nat) : Int)) *
            ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int) := by
          rw [Int.sub_mul ((y1_f.toRat.1 * (y2_f.toRat.2 : Int) + y2_f.toRat.1 * (y1_f.toRat.2 : Int)) * ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int)),
            Int.sub_mul ((r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int)),
            Int.sub_mul ((y1_f.toRat.1 * (y2_f.toRat.2 : Int) + y2_f.toRat.1 * (y1_f.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int))]
          have s1 : (y1_f.toRat.1 * (y2_f.toRat.2 : Int) + y2_f.toRat.1 * (y1_f.toRat.2 : Int)) * ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int) *
              ((x.toRat.2 * 2 ^ 156 : Nat) : Int) =
              (y1_f.toRat.1 * (y2_f.toRat.2 : Int) + y2_f.toRat.1 * (y1_f.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) *
              ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int) := by ac_rfl
          have s2 : (r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)) * ((y1_f.toRat.2 * y2_f.toRat.2 : Nat) : Int) *
              ((x.toRat.2 * 2 ^ 156 : Nat) : Int) =
              (r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) *
              ((y1_f.toRat.2 * y2_f.toRat.2 : Nat) : Int) := by ac_rfl
          have s3 : (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int) *
              ((y1_f.toRat.2 * y2_f.toRat.2 : Nat) : Int) =
              (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((y1_f.toRat.2 * y2_f.toRat.2 : Nat) : Int) *
              ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int) := by ac_rfl
          rw [s1, s2, s3]; omega
        rw [hsum_id] at htri
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
        have h1 := Nat.mul_le_mul_right (2 ^ 134) htri
        rw [Nat.add_mul] at h1
        have hA : ((y1_f.toRat.1 * (y2_f.toRat.2 : Int) + y2_f.toRat.1 * (y1_f.toRat.2 : Int)) * ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int) -
            (r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)) * ((y1_f.toRat.2 * y2_f.toRat.2 : Nat) : Int)).natAbs *
            (x.toRat.2 * 2 ^ 156) * 2 ^ 134 ≤ 16 * (x.toRat.2 * y1_f.toRat.2 * y2_f.toRat.2 * 2 ^ 156 * (r2.toRat.2 * w2_new.toRat.2)) := by
          have := Nat.mul_le_mul_right (x.toRat.2 * 2 ^ 156 * 16) hts_130
          calc
            _ = ((y1_f.toRat.1 * (y2_f.toRat.2 : Int) + y2_f.toRat.1 * (y1_f.toRat.2 : Int)) * ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int) -
                  (r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)) * ((y1_f.toRat.2 * y2_f.toRat.2 : Nat) : Int)).natAbs *
                  2 ^ 130 * (x.toRat.2 * 2 ^ 156 * 16) := by
                rw [show (2 ^ 134 : Nat) = 2 ^ 130 * 16 by decide]; ac_rfl
            _ ≤ r2.toRat.2 * w2_new.toRat.2 * y1_f.toRat.2 * y2_f.toRat.2 * (x.toRat.2 * 2 ^ 156 * 16) := this
            _ = _ := by ac_rfl
        have hB : ((r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
            (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int)).natAbs *
            (y1_f.toRat.2 * y2_f.toRat.2) * 2 ^ 134 ≤ x.toRat.2 * y1_f.toRat.2 * y2_f.toRat.2 * 2 ^ 156 * (r2.toRat.2 * w2_new.toRat.2) := by
          have := Nat.mul_le_mul_right (y1_f.toRat.2 * y2_f.toRat.2) hr2_w2_acc
          calc
            _ = ((r2.toRat.1 * (w2_new.toRat.2 : Int) - w2_new.toRat.1 * (r2.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
                  (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((r2.toRat.2 * w2_new.toRat.2 : Nat) : Int)).natAbs *
                  2 ^ 134 * (y1_f.toRat.2 * y2_f.toRat.2) := by ac_rfl
            _ ≤ x.toRat.2 * r2.toRat.2 * w2_new.toRat.2 * 2 ^ 156 * (y1_f.toRat.2 * y2_f.toRat.2) := this
            _ = _ := by ac_rfl
        have hc : 16 + 1 ≤ 2 ^ 69 := by decide
        have hC := Nat.mul_le_mul_right (x.toRat.2 * y1_f.toRat.2 * y2_f.toRat.2 * 2 ^ 156 * (r2.toRat.2 * w2_new.toRat.2)) hc
        rw [Nat.add_mul, Nat.one_mul] at hC
        have hL : ((y1_f.toRat.1 * (y2_f.toRat.2 : Int) + y2_f.toRat.1 * (y1_f.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
            (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((y1_f.toRat.2 * y2_f.toRat.2 : Nat) : Int)).natAbs *
            (r2.toRat.2 * w2_new.toRat.2) * 2 ^ 134 =
            (((y1_f.toRat.1 * (y2_f.toRat.2 : Int) + y2_f.toRat.1 * (y1_f.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
              (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((y1_f.toRat.2 * y2_f.toRat.2 : Nat) : Int)).natAbs * 2 ^ 65) *
              (2 ^ 69 * (r2.toRat.2 * w2_new.toRat.2)) := by
          rw [show (2 ^ 134 : Nat) = 2 ^ 65 * 2 ^ 69 by decide]; ac_rfl
        have hR : 2 ^ 69 * (x.toRat.2 * y1_f.toRat.2 * y2_f.toRat.2 * 2 ^ 156 * (r2.toRat.2 * w2_new.toRat.2)) =
            (x.toRat.2 * y1_f.toRat.2 * y2_f.toRat.2 * 2 ^ 156) * (2 ^ 69 * (r2.toRat.2 * w2_new.toRat.2)) := by ac_rfl
        rw [hL] at h1; rw [hR] at hC
        exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add hA hB) hC)) (Nat.mul_pos (by decide) (Nat.mul_pos (den_pos r2 hr2_fin) (den_pos w2_new hw2_fin)))
    · -- Path 2 (`i1.val ≤ 49`): `J - 49 ≤ y1_1.expField`, so `|y1_1| ≥ 2^(J - 1072)` >> `|w1_new| < 2^(J - 1088)`!
      simp only [hi1_val, hi1, ite_false]
      clear hi1_val
      have hy1_1_exp_ge : J - 49 ≤ y1_1.expField := by omega
      have hy1_1_ge : y1_1.toRat.2 ≤ y1_1.toRat.1.natAbs * 2 ^ (1072 - J) := by
        have h := rat_ge_of_expField_ge y1_1 (J - 49) hy1_1_fin (by omega) hy1_1_exp_ge
        rw [show (((J - 49 : Nat) : Int) - 1023).toNat = 0 by omega,
          show (1023 - ((J - 49 : Nat) : Int)).toNat = 1072 - J by omega, Nat.pow_zero, Nat.mul_one] at h
        exact h
      -- Show `|r1| > 2^(J - 1073) > |w1_new|` -> `r1.expField ≥ J - 50 ≥ 975 ≥ 100` & `w1_new.mag ≤ r1.mag`!
      have hr1_ge : r1.toRat.2 ≤ r1.toRat.1.natAbs * 2 ^ (1073 - J) := by
        have htri1 := Int.natAbs_add_le
          (r1.toRat.1 * (w1_new.toRat.2 : Int))
          (-(w1_new.toRat.1 * (r1.toRat.2 : Int)))
        simp only [← Int.sub_eq_add_neg, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] at htri1
        have htri2 := Int.natAbs_add_le
          (y1_1.toRat.1 * ((r1.toRat.2 * w1_new.toRat.2 : Nat) : Int) -
            (r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)) * (y1_1.toRat.2 : Int))
          ((r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)) * (y1_1.toRat.2 : Int))
        simp only [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast] at htri2
        have he := hy1_1_err.2
        rw [show (54 - ((J : Int) - 1036)).toNat = 1090 - J by omega,
          show (((J : Int) - 1036) - 54).toNat = 0 by omega, Nat.pow_zero, Nat.mul_one] at he
        have h1 := Nat.mul_le_mul_right (2 ^ (1090 - J)) htri2
        rw [Nat.add_mul] at h1
        have h2 := Nat.mul_le_mul_right (y1_1.toRat.2 * 2 ^ (1090 - J)) htri1
        rw [Nat.add_mul] at h2
        have hpow_y : 2 ^ (1090 - J) = 2 ^ (1072 - J) * 2 ^ 18 := by rw [← Nat.pow_add]; congr 1; omega
        have hpow_w : 2 ^ (1090 - J) = 2 ^ (1088 - J) * 4 := by rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]; congr 1; omega
        have hpow_r : 2 ^ (1090 - J) = 2 ^ (1073 - J) * 2 ^ 17 := by rw [← Nat.pow_add]; congr 1; omega
        have hL : 2 ^ 18 * (r1.toRat.2 * w1_new.toRat.2 * y1_1.toRat.2) ≤
            y1_1.toRat.1.natAbs * (r1.toRat.2 * w1_new.toRat.2) * 2 ^ (1090 - J) := by
          rw [hpow_y]
          have := Nat.mul_le_mul_right (r1.toRat.2 * w1_new.toRat.2 * 2 ^ 18) hy1_1_ge
          calc
            _ = y1_1.toRat.2 * (r1.toRat.2 * w1_new.toRat.2 * 2 ^ 18) := by ac_rfl
            _ ≤ y1_1.toRat.1.natAbs * 2 ^ (1072 - J) * (r1.toRat.2 * w1_new.toRat.2 * 2 ^ 18) := this
            _ = _ := by ac_rfl
        have hW : w1_new.toRat.1.natAbs * r1.toRat.2 * (y1_1.toRat.2 * 2 ^ (1090 - J)) <
            4 * (r1.toRat.2 * w1_new.toRat.2 * y1_1.toRat.2) := by
          rw [hpow_w]
          have := Nat.mul_lt_mul_of_pos_right hw1_abs (Nat.mul_pos (Nat.mul_pos (den_pos r1 hr1_fin) (den_pos y1_1 hy1_1_fin)) (by decide : 0 < 4))
          calc
            _ = w1_new.toRat.1.natAbs * 2 ^ (1088 - J) * (r1.toRat.2 * y1_1.toRat.2 * 4) := by ac_rfl
            _ < w1_new.toRat.2 * (r1.toRat.2 * y1_1.toRat.2 * 4) := this
            _ = _ := by ac_rfl
        have hmid : (r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)).natAbs * (y1_1.toRat.2 * 2 ^ (1090 - J)) =
            (r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)).natAbs * y1_1.toRat.2 * 2 ^ (1090 - J) := by ac_rfl
        rw [hmid] at h2
        have hc : 1 + 4 + 2 ^ 17 ≤ 2 ^ 18 := by decide
        have hC := Nat.mul_le_mul_right (r1.toRat.2 * w1_new.toRat.2 * y1_1.toRat.2) hc
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at hC
        have hR : 2 ^ 17 * (r1.toRat.2 * w1_new.toRat.2 * y1_1.toRat.2) ≤
            r1.toRat.1.natAbs * w1_new.toRat.2 * (y1_1.toRat.2 * 2 ^ (1090 - J)) := by
          have htot : (r1.toRat.2 * w1_new.toRat.2 * y1_1.toRat.2 + 4 * (r1.toRat.2 * w1_new.toRat.2 * y1_1.toRat.2)) +
              2 ^ 17 * (r1.toRat.2 * w1_new.toRat.2 * y1_1.toRat.2) ≤
              (r1.toRat.2 * w1_new.toRat.2 * y1_1.toRat.2 + 4 * (r1.toRat.2 * w1_new.toRat.2 * y1_1.toRat.2)) +
              r1.toRat.1.natAbs * w1_new.toRat.2 * (y1_1.toRat.2 * 2 ^ (1090 - J)) := by
            have hstep := Nat.le_trans hC (Nat.le_trans hL (Nat.le_trans h1 (Nat.add_le_add he (Nat.le_trans h2 (Nat.add_le_add_left (Nat.le_of_lt hW) _)))))
            rw [Nat.add_comm (r1.toRat.1.natAbs * w1_new.toRat.2 * _), ← Nat.add_assoc] at hstep
            exact hstep
          exact Nat.le_of_add_le_add_left htot
        have hR1 : 2 ^ 17 * (r1.toRat.2 * w1_new.toRat.2 * y1_1.toRat.2) =
            r1.toRat.2 * (w1_new.toRat.2 * y1_1.toRat.2 * 2 ^ 17) := by ac_rfl
        have hR2 : r1.toRat.1.natAbs * w1_new.toRat.2 * (y1_1.toRat.2 * 2 ^ (1090 - J)) =
            (r1.toRat.1.natAbs * 2 ^ (1073 - J)) * (w1_new.toRat.2 * y1_1.toRat.2 * 2 ^ 17) := by rw [hpow_r]; ac_rfl
        rw [hR1, hR2] at hR
        exact Nat.le_of_mul_le_mul_right hR (Nat.mul_pos (Nat.mul_pos (den_pos w1_new hw1_fin) (den_pos y1_1 hy1_1_fin)) (by decide))
      have hr1_exp_ge : 100 ≤ r1.expField := by
        have h := expField_ge_of_rat_ge r1 (J - 50) hr1_fin (by omega)
          (by simpa [show (((J - 50 : Nat) : Int) - 1023).toNat = 0 by omega,
            show (1023 - ((J - 50 : Nat) : Int)).toNat = 1073 - J by omega] using hr1_ge)
        omega
      have hw1_mag_le : w1_new.magnitude ≤ r1.magnitude := by
        apply mag_le_of_rat_lt w1_new r1 hw1_fin hr1_fin
        have h1 := Nat.mul_lt_mul_of_pos_right hw1_abs (den_pos r1 hr1_fin)
        have hpow : 2 ^ (1073 - J) ≤ 2 ^ (1088 - J) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 := Nat.mul_le_mul_right w1_new.toRat.2 hr1_ge
        have h3 : r1.toRat.1.natAbs * 2 ^ (1073 - J) * w1_new.toRat.2 ≤
            (r1.toRat.1.natAbs * w1_new.toRat.2) * 2 ^ (1088 - J) := by
          calc
            _ = r1.toRat.1.natAbs * w1_new.toRat.2 * 2 ^ (1073 - J) := by ac_rfl
            _ ≤ _ := Nat.mul_le_mul_left _ hpow
        have hL : w1_new.toRat.1.natAbs * 2 ^ (1088 - J) * r1.toRat.2 = (w1_new.toRat.1.natAbs * r1.toRat.2) * 2 ^ (1088 - J) := by ac_rfl
        have hM : w1_new.toRat.2 * r1.toRat.2 = r1.toRat.2 * w1_new.toRat.2 := by ac_rfl
        rw [hL, hM] at h1
        exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 h3))
      generalize hy2_1_def : sub_float (sub_float r1 y1_1) w1_new = y2_1
      have hfts := fastTwoSum_sub_exact_and_ratio r1 w1_new hr1_fin hw1_fin hr1_exp_ge (by omega) hw1_mag_le (by rw [hy1_1_def]; omega)
      dsimp only at hfts; rw [hy1_1_def, hy2_1_def] at hfts
      apply finish_y1y2 y1_1 y2_1 hfts.1 hfts.2.1 (fun h0 => absurd h0 hfts.2.2.1) hfts.2.2.2.1
      have hex := hfts.2.2.2.2
      have hmul_eq : ((y1_1.toRat.1 * (y2_1.toRat.2 : Int) + y2_1.toRat.1 * (y1_1.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
          (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((y1_1.toRat.2 * y2_1.toRat.2 : Nat) : Int)) *
          ((r1.toRat.2 * w1_new.toRat.2 : Nat) : Int) =
          ((r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
            (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((r1.toRat.2 * w1_new.toRat.2 : Nat) : Int)) *
          ((y1_1.toRat.2 * y2_1.toRat.2 : Nat) : Int) := by
        rw [Int.sub_mul ((y1_1.toRat.1 * (y2_1.toRat.2 : Int) + y2_1.toRat.1 * (y1_1.toRat.2 : Int)) * _),
          Int.sub_mul ((r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)) * _)]
        have s1 : (y1_1.toRat.1 * (y2_1.toRat.2 : Int) + y2_1.toRat.1 * (y1_1.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) *
            ((r1.toRat.2 * w1_new.toRat.2 : Nat) : Int) =
            ((y1_1.toRat.1 * (y2_1.toRat.2 : Int) + y2_1.toRat.1 * (y1_1.toRat.2 : Int)) * ((r1.toRat.2 * w1_new.toRat.2 : Nat) : Int)) *
              ((x.toRat.2 * 2 ^ 156 : Nat) : Int) := by ac_rfl
        rw [s1, hex]; congr 1 <;> ac_rfl
      have habs := congrArg Int.natAbs hmul_eq
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
      have hpow65 : 2 ^ 65 ≤ 2 ^ 90 := by decide
      have hstep := Nat.le_trans (Nat.mul_le_mul_left _ hpow65) hr1_w1_acc
      have h1 := Nat.mul_le_mul_right (y1_1.toRat.2 * y2_1.toRat.2) hstep
      have hL : ((y1_1.toRat.1 * (y2_1.toRat.2 : Int) + y2_1.toRat.1 * (y1_1.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
          (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((y1_1.toRat.2 * y2_1.toRat.2 : Nat) : Int)).natAbs *
          2 ^ 65 * (r1.toRat.2 * w1_new.toRat.2) =
          ((r1.toRat.1 * (w1_new.toRat.2 : Int) - w1_new.toRat.1 * (r1.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
            (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((r1.toRat.2 * w1_new.toRat.2 : Nat) : Int)).natAbs *
            2 ^ 65 * (y1_1.toRat.2 * y2_1.toRat.2) := by
        calc
          _ = ((y1_1.toRat.1 * (y2_1.toRat.2 : Int) + y2_1.toRat.1 * (y1_1.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
                (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((y1_1.toRat.2 * y2_1.toRat.2 : Nat) : Int)).natAbs *
                (r1.toRat.2 * w1_new.toRat.2) * 2 ^ 65 := by ac_rfl
          _ = _ := by rw [habs]; ac_rfl
      have hR : x.toRat.2 * r1.toRat.2 * w1_new.toRat.2 * 2 ^ 156 * (y1_1.toRat.2 * y2_1.toRat.2) =
          (x.toRat.2 * y1_1.toRat.2 * y2_1.toRat.2 * 2 ^ 156) * (r1.toRat.2 * w1_new.toRat.2) := by ac_rfl
      rw [← hL, hR] at h1
      exact Nat.le_of_mul_le_mul_right h1 (Nat.mul_pos (den_pos r1 hr1_fin) (den_pos w1_new hw1_fin))
  · -- Path 1 (`i0.val ≤ 16`): `J - 16 ≤ y1_0.expField ≤ 1022` -> `J ≤ 1038`, `1039 - J ≥ 1`!
    simp only [hi0_val, hi0, ite_false]
    clear hi0_val
    have hy1_0_exp_ge : J - 16 ≤ y1_0.expField := by omega
    have hJ_le_1038 : J ≤ 1038 := by omega
    have hy1_0_ge : y1_0.toRat.2 ≤ y1_0.toRat.1.natAbs * 2 ^ (1039 - J) := by
      have h := rat_ge_of_expField_ge y1_0 (J - 16) hy1_0_fin (by omega) hy1_0_exp_ge
      rw [show (((J - 16 : Nat) : Int) - 1023).toNat = 0 by omega,
        show (1023 - ((J - 16 : Nat) : Int)).toNat = 1039 - J by omega, Nat.pow_zero, Nat.mul_one] at h
      exact h
    -- Show `|r0| ≥ 2^(J - 1040) > |w0|` -> `r0.expField ≥ J - 17 ≥ 1008 ≥ 100` and `w0.magnitude ≤ r0.magnitude`!
    have hr0_ge : r0.toRat.2 ≤ r0.toRat.1.natAbs * 2 ^ (1040 - J) := by
      have htri1 := Int.natAbs_add_le (r0.toRat.1 * (w0.toRat.2 : Int)) (-(w0.toRat.1 * (r0.toRat.2 : Int)))
      simp only [← Int.sub_eq_add_neg, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] at htri1
      have htri2 := Int.natAbs_add_le
        (y1_0.toRat.1 * ((r0.toRat.2 * w0.toRat.2 : Nat) : Int) -
          (r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)) * (y1_0.toRat.2 : Int))
        ((r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)) * (y1_0.toRat.2 : Int))
      simp only [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast] at htri2
      have he := hy1_0_err.2
      simp only [show (54 - (0 : Int)).toNat = 54 by decide, show ((0 : Int) - 54).toNat = 0 by decide,
        Nat.pow_zero, Nat.mul_one] at he
      have h1 := Nat.mul_le_mul_right (2 ^ 54) htri2
      rw [Nat.add_mul] at h1
      have h2 := Nat.mul_le_mul_right (y1_0.toRat.2 * 2 ^ 54) htri1
      rw [Nat.add_mul] at h2
      have hpow_y : 2 ^ 54 = 2 ^ (1039 - J) * 2 ^ (J - 985) := by rw [← Nat.pow_add]; congr 1; omega
      have hpow_w : 2 ^ 54 = 2 ^ (1055 - J) * 2 ^ (J - 1001) := by rw [← Nat.pow_add]; congr 1; omega
      have hpow_r : 2 ^ 54 = 2 ^ (1040 - J) * 2 ^ (J - 986) := by rw [← Nat.pow_add]; congr 1; omega
      have hL : 2 ^ (J - 985) * (r0.toRat.2 * w0.toRat.2 * y1_0.toRat.2) ≤
          y1_0.toRat.1.natAbs * (r0.toRat.2 * w0.toRat.2) * 2 ^ 54 := by
        rw [hpow_y]
        have := Nat.mul_le_mul_right (r0.toRat.2 * w0.toRat.2 * 2 ^ (J - 985)) hy1_0_ge
        calc
          _ = y1_0.toRat.2 * (r0.toRat.2 * w0.toRat.2 * 2 ^ (J - 985)) := by ac_rfl
          _ ≤ y1_0.toRat.1.natAbs * 2 ^ (1039 - J) * (r0.toRat.2 * w0.toRat.2 * 2 ^ (J - 985)) := this
          _ = _ := by ac_rfl
      have hW : w0.toRat.1.natAbs * r0.toRat.2 * (y1_0.toRat.2 * 2 ^ 54) ≤
          2 ^ (J - 1001) * (r0.toRat.2 * w0.toRat.2 * y1_0.toRat.2) := by
        rw [hpow_w]
        have := Nat.mul_le_mul_right (r0.toRat.2 * y1_0.toRat.2 * 2 ^ (J - 1001)) hw0_abs_J
        calc
          _ = w0.toRat.1.natAbs * 2 ^ (1055 - J) * (r0.toRat.2 * y1_0.toRat.2 * 2 ^ (J - 1001)) := by ac_rfl
          _ ≤ w0.toRat.2 * (r0.toRat.2 * y1_0.toRat.2 * 2 ^ (J - 1001)) := this
          _ = _ := by ac_rfl
      have hmid : (r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)).natAbs * (y1_0.toRat.2 * 2 ^ 54) =
          (r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)).natAbs * y1_0.toRat.2 * 2 ^ 54 := by ac_rfl
      rw [hmid] at h2
      have hgap : 1 + 2 ^ (J - 1001) + 2 ^ (J - 986) ≤ 2 ^ (J - 985) := by
        have h1 : 2 ^ (J - 985) = 2 * 2 ^ (J - 986) := by
          rw [show J - 985 = (J - 986) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        have h2 : 2 ^ (J - 1001) * 2 ^ 15 = 2 ^ (J - 986) := by rw [← Nat.pow_add]; congr 1; omega
        have h3 : 1 ≤ 2 ^ (J - 1001) := Nat.two_pow_pos _
        omega
      have hC := Nat.mul_le_mul_right (r0.toRat.2 * w0.toRat.2 * y1_0.toRat.2) hgap
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at hC
      have hR : 2 ^ (J - 986) * (r0.toRat.2 * w0.toRat.2 * y1_0.toRat.2) ≤
          r0.toRat.1.natAbs * w0.toRat.2 * (y1_0.toRat.2 * 2 ^ 54) := by
        have htot : (r0.toRat.2 * w0.toRat.2 * y1_0.toRat.2 + 2 ^ (J - 1001) * (r0.toRat.2 * w0.toRat.2 * y1_0.toRat.2)) +
            2 ^ (J - 986) * (r0.toRat.2 * w0.toRat.2 * y1_0.toRat.2) ≤
            (r0.toRat.2 * w0.toRat.2 * y1_0.toRat.2 + 2 ^ (J - 1001) * (r0.toRat.2 * w0.toRat.2 * y1_0.toRat.2)) +
            r0.toRat.1.natAbs * w0.toRat.2 * (y1_0.toRat.2 * 2 ^ 54) := by
          have hstep := Nat.le_trans hC (Nat.le_trans hL (Nat.le_trans h1 (Nat.add_le_add he (Nat.le_trans h2 (Nat.add_le_add_left hW _)))))
          rw [Nat.add_comm (r0.toRat.1.natAbs * w0.toRat.2 * _), ← Nat.add_assoc] at hstep
          exact hstep
        exact Nat.le_of_add_le_add_left htot
      have hR1 : 2 ^ (J - 986) * (r0.toRat.2 * w0.toRat.2 * y1_0.toRat.2) =
          r0.toRat.2 * (w0.toRat.2 * y1_0.toRat.2 * 2 ^ (J - 986)) := by ac_rfl
      have hR2 : r0.toRat.1.natAbs * w0.toRat.2 * (y1_0.toRat.2 * 2 ^ 54) =
          (r0.toRat.1.natAbs * 2 ^ (1040 - J)) * (w0.toRat.2 * y1_0.toRat.2 * 2 ^ (J - 986)) := by rw [hpow_r]; ac_rfl
      rw [hR1, hR2] at hR
      exact Nat.le_of_mul_le_mul_right hR (Nat.mul_pos (Nat.mul_pos (den_pos w0 hw0_fin) (den_pos y1_0 hy1_0_fin)) (Nat.two_pow_pos _))
    have hr0_exp_ge : 100 ≤ r0.expField := by
      have h := expField_ge_of_rat_ge r0 (J - 17) hr0_fin (by omega)
        (by simpa [show (((J - 17 : Nat) : Int) - 1023).toNat = 0 by omega,
          show (1023 - ((J - 17 : Nat) : Int)).toNat = 1040 - J by omega] using hr0_ge)
      omega
    have hw0_mag_le : w0.magnitude ≤ r0.magnitude := by
      apply mag_le_of_rat_lt w0 r0 hw0_fin hr0_fin
      have h1 := Nat.mul_le_mul_right r0.toRat.2 hw0_abs_J
      have h2 := Nat.mul_le_mul_right w0.toRat.2 hr0_ge
      have hpow : 2 ^ (1040 - J) < 2 ^ (1055 - J) := Nat.pow_lt_pow_right (by decide) (by omega)
      have hpos_r0 : 0 < r0.toRat.1.natAbs := by
        by_cases h : 0 < r0.toRat.1.natAbs
        · exact h
        · exfalso; have h0 : r0.toRat.1.natAbs = 0 := by omega
          rw [h0] at hr0_ge; simp at hr0_ge; have := den_pos r0 hr0_fin; omega
      have h3 : r0.toRat.1.natAbs * 2 ^ (1040 - J) * w0.toRat.2 <
          (r0.toRat.1.natAbs * w0.toRat.2) * 2 ^ (1055 - J) := by
        have := Nat.mul_lt_mul_of_pos_left hpow (Nat.mul_pos hpos_r0 (den_pos w0 hw0_fin))
        simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
      have hL : w0.toRat.1.natAbs * 2 ^ (1055 - J) * r0.toRat.2 = (w0.toRat.1.natAbs * r0.toRat.2) * 2 ^ (1055 - J) := by ac_rfl
      have hM : w0.toRat.2 * r0.toRat.2 = r0.toRat.2 * w0.toRat.2 := by ac_rfl
      rw [hL, hM] at h1
      exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 (Nat.lt_of_le_of_lt h2 h3))
    generalize hy2_0_def : sub_float (sub_float r0 y1_0) w0 = y2_0
    have hfts := fastTwoSum_sub_exact_and_ratio r0 w0 hr0_fin hw0_fin hr0_exp_ge (by omega) hw0_mag_le (by rw [hy1_0_def]; omega)
    dsimp only at hfts; rw [hy1_0_def, hy2_0_def] at hfts
    apply finish_y1y2 y1_0 y2_0 hfts.1 hfts.2.1 (fun h0 => absurd h0 hfts.2.2.1) hfts.2.2.2.1
    -- `y1_0 + y2_0 = r0 - w0` EXACT! Error vs `x - z * Pio2CW`:
    -- `|z * (Pio2CW - pio2_1 - pio2_1t)| + |w0 - z * pio2_1t| ≤ 2^20 * 321672844298539761664 / 2^156 + 2^(-66) < 2^(-65)`!
    have hex := hfts.2.2.2.2
    have hdiff_r0w0 : (r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
        (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((r0.toRat.2 * w0.toRat.2 : Nat) : Int) =
        z * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat) - 4701928774853425 * (2 ^ 70 : Nat)) *
          ((x.toRat.2 * r0.toRat.2 * w0.toRat.2 : Nat) : Int) -
        (w0.toRat.1 * (2 ^ 86 : Nat) - z * 4701928774853425 * (w0.toRat.2 : Int)) * (2 ^ 70 : Nat) *
          ((x.toRat.2 * r0.toRat.2 : Nat) : Int) := by
      have hx_156 : x.toRat.1 * (2 ^ 156 : Nat) = mx * (2 ^ 106 : Nat) * (x.toRat.2 : Int) := by
        rw [show (2 ^ 156 : Nat) = 2 ^ 50 * 2 ^ 106 by decide, Int.natCast_mul, ← Int.mul_assoc, hmx]; ac_rfl
      have hr0_156 : r0.toRat.1 * (2 ^ 156 : Nat) = mr0 * (2 ^ 106 : Nat) * (r0.toRat.2 : Int) := by
        rw [show (2 ^ 156 : Nat) = 2 ^ 50 * 2 ^ 106 by decide, Int.natCast_mul, ← Int.mul_assoc, hr0_grid]; ac_rfl
      simp only [Int.sub_mul, Int.natCast_mul]
      have t1 : r0.toRat.1 * (w0.toRat.2 : Int) * ((x.toRat.2 : Int) * (2 ^ 156 : Nat)) =
          mr0 * (2 ^ 106 : Nat) * ((x.toRat.2 : Int) * (r0.toRat.2 : Int) * (w0.toRat.2 : Int)) := by
        calc
          _ = (r0.toRat.1 * (2 ^ 156 : Nat)) * ((x.toRat.2 : Int) * (w0.toRat.2 : Int)) := by ac_rfl
          _ = mr0 * (2 ^ 106 : Nat) * (r0.toRat.2 : Int) * ((x.toRat.2 : Int) * (w0.toRat.2 : Int)) := by rw [hr0_156]
          _ = _ := by ac_rfl
      have t2 : w0.toRat.1 * (r0.toRat.2 : Int) * ((x.toRat.2 : Int) * (2 ^ 156 : Nat)) =
          w0.toRat.1 * (2 ^ 86 : Nat) * (2 ^ 70 : Nat) * ((x.toRat.2 : Int) * (r0.toRat.2 : Int)) := by
        rw [show (2 ^ 156 : Nat) = 2 ^ 86 * 2 ^ 70 by decide, Int.natCast_mul]; ac_rfl
      have t3 : x.toRat.1 * (2 ^ 156 : Nat) * ((r0.toRat.2 : Int) * (w0.toRat.2 : Int)) =
          mx * (2 ^ 106 : Nat) * ((x.toRat.2 : Int) * (r0.toRat.2 : Int) * (w0.toRat.2 : Int)) := by
        calc
          _ = (x.toRat.1 * (2 ^ 156 : Nat)) * ((r0.toRat.2 : Int) * (w0.toRat.2 : Int)) := by ac_rfl
          _ = mx * (2 ^ 106 : Nat) * (x.toRat.2 : Int) * ((r0.toRat.2 : Int) * (w0.toRat.2 : Int)) := by rw [hx_156]
          _ = _ := by ac_rfl
      have t3b : z * (Pio2CW_num : Int) * (x.toRat.2 : Int) * ((r0.toRat.2 : Int) * (w0.toRat.2 : Int)) =
          z * (Pio2CW_num : Int) * ((x.toRat.2 : Int) * (r0.toRat.2 : Int) * (w0.toRat.2 : Int)) := by ac_rfl
      have t4 : z * 4701928774853425 * (w0.toRat.2 : Int) * (2 ^ 70 : Nat) * ((x.toRat.2 : Int) * (r0.toRat.2 : Int)) =
          z * (4701928774853425 * (2 ^ 70 : Nat)) * ((x.toRat.2 : Int) * (r0.toRat.2 : Int) * (w0.toRat.2 : Int)) := by ac_rfl
      have t5 : mr0 * (2 ^ 106 : Nat) = mx * (2 ^ 106 : Nat) - z * (1686629713 * (2 ^ 126 : Nat)) := by
        change (mx - z * 1686629713 * (2 ^ 20 : Nat)) * (2 ^ 106 : Nat) = _
        rw [Int.sub_mul]; congr 1
        rw [Int.mul_assoc, Int.mul_assoc, ← Int.natCast_mul, show 2 ^ 20 * 2 ^ 106 = 2 ^ 126 by decide]
      rw [t1, t2, t3, t3b, t5]; simp only [Int.sub_mul, Int.mul_sub, t4]; omega
    have hr0w0_acc : ((r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
        (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((r0.toRat.2 * w0.toRat.2 : Nat) : Int)).natAbs *
        2 ^ 65 ≤ x.toRat.2 * r0.toRat.2 * w0.toRat.2 * 2 ^ 156 := by
      have htri := Int.natAbs_sub_le
        (z * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat) - 4701928774853425 * (2 ^ 70 : Nat)) *
          ((x.toRat.2 * r0.toRat.2 * w0.toRat.2 : Nat) : Int))
        ((w0.toRat.1 * (2 ^ 86 : Nat) - z * 4701928774853425 * (w0.toRat.2 : Int)) * (2 ^ 70 : Nat) *
          ((x.toRat.2 * r0.toRat.2 : Nat) : Int))
      rw [← hdiff_r0w0] at htri
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
      have h1 := Nat.mul_le_mul_right (2 ^ 65 * 2) htri
      rw [Nat.add_mul] at h1
      have hpow66 : 2 ^ 65 * 2 ≤ 2 ^ (1109 - J) := by
        rw [show 2 ^ 65 * 2 = 2 ^ 66 by decide]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hA : z.natAbs * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat) - 4701928774853425 * (2 ^ 70 : Nat)).natAbs *
          (x.toRat.2 * r0.toRat.2 * w0.toRat.2) * (2 ^ 65 * 2) ≤
          2 ^ 20 * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat) - 4701928774853425 * (2 ^ 70 : Nat)).natAbs * (2 ^ 65 * 2) *
            (x.toRat.2 * r0.toRat.2 * w0.toRat.2) := by
        have := Nat.mul_le_mul_right (((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat) - 4701928774853425 * (2 ^ 70 : Nat)).natAbs *
          (2 ^ 65 * 2) * (x.toRat.2 * r0.toRat.2 * w0.toRat.2)) hz_hi
        calc
          _ = z.natAbs * (((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat) - 4701928774853425 * (2 ^ 70 : Nat)).natAbs *
                (2 ^ 65 * 2) * (x.toRat.2 * r0.toRat.2 * w0.toRat.2)) := by ac_rfl
          _ ≤ _ := this
          _ = _ := by ac_rfl
      have hB : (w0.toRat.1 * (2 ^ 86 : Nat) - z * 4701928774853425 * (w0.toRat.2 : Int)).natAbs * 2 ^ 70 *
          (x.toRat.2 * r0.toRat.2) * (2 ^ 65 * 2) ≤ 2 ^ 156 * (x.toRat.2 * r0.toRat.2 * w0.toRat.2) := by
        have hw66 := Nat.le_trans (Nat.mul_le_mul_left _ hpow66) hw0_err_s
        have := Nat.mul_le_mul_right (2 ^ 70 * (x.toRat.2 * r0.toRat.2)) hw66
        calc
          _ = (w0.toRat.1 * (2 ^ 86 : Nat) - z * 4701928774853425 * (w0.toRat.2 : Int)).natAbs * (2 ^ 65 * 2) *
                (2 ^ 70 * (x.toRat.2 * r0.toRat.2)) := by ac_rfl
          _ ≤ w0.toRat.2 * 2 ^ 86 * (2 ^ 70 * (x.toRat.2 * r0.toRat.2)) := this
          _ = _ := by rw [show (2 ^ 156 : Nat) = 2 ^ 86 * 2 ^ 70 by decide]; ac_rfl
      have hc : 2 ^ 20 * ((Pio2CW_num : Int) - 1686629713 * (2 ^ 126 : Nat) - 4701928774853425 * (2 ^ 70 : Nat)).natAbs *
          (2 ^ 65 * 2) + 2 ^ 156 ≤ 2 ^ 156 * 2 := by decide
      have hC := Nat.mul_le_mul_right (x.toRat.2 * r0.toRat.2 * w0.toRat.2) hc
      rw [Nat.add_mul] at hC
      have hL : ((r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
          (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((r0.toRat.2 * w0.toRat.2 : Nat) : Int)).natAbs *
          (2 ^ 65 * 2) =
          (((r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
            (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((r0.toRat.2 * w0.toRat.2 : Nat) : Int)).natAbs *
            2 ^ 65) * 2 := by ac_rfl
      have hR : 2 ^ 156 * 2 * (x.toRat.2 * r0.toRat.2 * w0.toRat.2) =
          (x.toRat.2 * r0.toRat.2 * w0.toRat.2 * 2 ^ 156) * 2 := by ac_rfl
      rw [hL] at h1; rw [hR] at hC
      exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add hA hB) hC)) (by decide)
    have hmul_eq : ((y1_0.toRat.1 * (y2_0.toRat.2 : Int) + y2_0.toRat.1 * (y1_0.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
        (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((y1_0.toRat.2 * y2_0.toRat.2 : Nat) : Int)) *
        ((r0.toRat.2 * w0.toRat.2 : Nat) : Int) =
        ((r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
          (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((r0.toRat.2 * w0.toRat.2 : Nat) : Int)) *
        ((y1_0.toRat.2 * y2_0.toRat.2 : Nat) : Int) := by
      rw [Int.sub_mul ((y1_0.toRat.1 * (y2_0.toRat.2 : Int) + y2_0.toRat.1 * (y1_0.toRat.2 : Int)) * _),
        Int.sub_mul ((r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)) * _)]
      have s1 : (y1_0.toRat.1 * (y2_0.toRat.2 : Int) + y2_0.toRat.1 * (y1_0.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) *
          ((r0.toRat.2 * w0.toRat.2 : Nat) : Int) =
          ((y1_0.toRat.1 * (y2_0.toRat.2 : Int) + y2_0.toRat.1 * (y1_0.toRat.2 : Int)) * ((r0.toRat.2 * w0.toRat.2 : Nat) : Int)) *
            ((x.toRat.2 * 2 ^ 156 : Nat) : Int) := by ac_rfl
      rw [s1, hex]; congr 1 <;> ac_rfl
    have habs := congrArg Int.natAbs hmul_eq
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
    have h1 := Nat.mul_le_mul_right (y1_0.toRat.2 * y2_0.toRat.2) hr0w0_acc
    have hL : ((y1_0.toRat.1 * (y2_0.toRat.2 : Int) + y2_0.toRat.1 * (y1_0.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
        (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((y1_0.toRat.2 * y2_0.toRat.2 : Nat) : Int)).natAbs *
        2 ^ 65 * (r0.toRat.2 * w0.toRat.2) =
        ((r0.toRat.1 * (w0.toRat.2 : Int) - w0.toRat.1 * (r0.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
          (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((r0.toRat.2 * w0.toRat.2 : Nat) : Int)).natAbs *
          2 ^ 65 * (y1_0.toRat.2 * y2_0.toRat.2) := by
      calc
        _ = ((y1_0.toRat.1 * (y2_0.toRat.2 : Int) + y2_0.toRat.1 * (y1_0.toRat.2 : Int)) * ((x.toRat.2 * 2 ^ 156 : Nat) : Int) -
              (x.toRat.1 * (2 ^ 156 : Nat) - z * (Pio2CW_num : Int) * (x.toRat.2 : Int)) * ((y1_0.toRat.2 * y2_0.toRat.2 : Nat) : Int)).natAbs *
              (r0.toRat.2 * w0.toRat.2) * 2 ^ 65 := by ac_rfl
        _ = _ := by rw [habs]; ac_rfl
    have hR : x.toRat.2 * r0.toRat.2 * w0.toRat.2 * 2 ^ 156 * (y1_0.toRat.2 * y2_0.toRat.2) =
        (x.toRat.2 * y1_0.toRat.2 * y2_0.toRat.2 * 2 ^ 156) * (r0.toRat.2 * w0.toRat.2) := by ac_rfl
    rw [← hL, hR] at h1
    exact Nat.le_of_mul_le_mul_right h1 (Nat.mul_pos (den_pos r0 hr0_fin) (den_pos w0 hw0_fin))

end JuliaLean.Proofs.base.special.rem2pi.CodyWaite
