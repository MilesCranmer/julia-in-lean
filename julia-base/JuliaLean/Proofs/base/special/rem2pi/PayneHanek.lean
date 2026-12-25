import JuliaLean.base.special.rem_pio2
import JuliaLean.Proofs.base.special.rem2pi.FloatArith

/-!
# Payne-Hanek and `fromfraction` specification for `rem_pio2`

Proves exact range and accuracy invariants for `fromfraction` and `paynehanek`
in `JuliaLean.base.special.rem_pio2`, supplying both the range bounds needed for
`rem2pi` (`RoundDown`/`RoundUp`) and the rational approximation bounds needed for
high-precision remainder accuracy.
-/

namespace JuliaLean.Proofs.base.special.rem2pi.PayneHanek

open JuliaLean JuliaLean.C JuliaLean.Promotion
open JuliaLean.base.float JuliaLean.base.int JuliaLean.base.special.rem_pio2
open JuliaLean.Proofs.RemainingGaps
open JuliaLean.Proofs.RemainingGaps.DecodedPacking
open JuliaLean.Proofs.RemainingGaps.RoundTrip
open JuliaLean.Proofs.base.special.rem2pi.FloatArith

set_option maxRecDepth 262144
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2048

/-! ## `JInt` bit-operation helpers -/

private theorem u64_val_bounds (x : JInt .u64) : 0 ≤ x.val ∧ x.val < 2 ^ 64 := by
  have h := x.property
  simp only [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, Bool.false_eq_true, ite_false] at h
  omega

private theorem u128_val_bounds (x : JInt .u128) : 0 ≤ x.val ∧ x.val < 2 ^ 128 := by
  have h := x.property
  simp only [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, Bool.false_eq_true, ite_false] at h
  omega

private theorem i128_val_bounds (x : JInt .i128) : -(2 ^ 127) ≤ x.val ∧ x.val < 2 ^ 127 := by
  have h := x.property
  simp only [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, ite_true] at h
  omega

private theorem fromJInt_u_toNat {t : IntTy} (ht : t.signed = false) (x : JInt t) :
    (fromJInt x).toNat = x.val.toNat := by
  have hr := x.property
  simp only [IntTy.min, IntTy.max, ht, Bool.false_eq_true, ite_false] at hr
  have hpow : (2 : Int) ^ t.bits = ((2 ^ t.bits : Nat) : Int) := by cases t <;> decide
  unfold fromJInt
  rw [BitVec.toNat_ofInt]
  have h1 : x.val % (2 ^ t.bits : Nat) = x.val := Int.emod_eq_of_lt hr.1 (by omega)
  rw [h1]

private theorem fromJInt_nonneg_toNat {t : IntTy} (x : JInt t) (hx : 0 ≤ x.val) :
    (fromJInt x).toNat = x.val.toNat := by
  have hr := x.property
  have hpow : (2 : Int) ^ t.bits = ((2 ^ t.bits : Nat) : Int) := by cases t <;> decide
  have hlt : x.val < (2 ^ t.bits : Nat) := by
    unfold IntTy.max at hr
    cases hs : t.signed
    · simp only [hs, Bool.false_eq_true, ite_false] at hr; omega
    · simp only [hs, ite_true] at hr
      have hp : (2 : Int) ^ (t.bits - 1) ≤ (2 : Int) ^ t.bits := by cases t <;> decide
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

private theorem lor_two_pow63_add (b : Nat) (hb : b < 2 ^ 63) :
    Nat.lor (2 ^ 63) b = 2 ^ 63 + b := by
  have hbv : (BitVec.ofNat 64 (2 ^ 63) ||| BitVec.ofNat 64 b).toNat = (2 ^ 63 + b) % 2 ^ 64 := by
    have hdisj : (BitVec.ofNat 64 (2 ^ 63) &&& BitVec.ofNat 64 b) = 0 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
        show (BitVec.toNat (0 : BitVec 64)) = 0 by decide,
        Nat.mod_eq_of_lt (by decide : 2 ^ 63 < 2 ^ 64),
        Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide : 2 ^ 63 < 2 ^ 64))]
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hk : 63 = k
      · subst hk; rw [Nat.testBit_lt_two_pow hb, Bool.and_false]
      · simp only [decide_eq_false hk, Bool.false_and]
    have hadd := BitVec.add_eq_or_of_and_eq_zero _ _ hdisj
    rw [← hadd, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 2 ^ 63 < 2 ^ 64),
      Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide : 2 ^ 63 < 2 ^ 64))]
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 2 ^ 63 < 2 ^ 64),
    Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide : 2 ^ 63 < 2 ^ 64)),
    Nat.mod_eq_of_lt (by omega)] at hbv
  exact hbv

private theorem okOf_of_eq {α : Type} {r : IntrinsicResult α} {a : α}
    {h : ∀ e, r ≠ Except.error e} (heq : r = Except.ok a) :
    okOf r h = a := by
  subst heq; rfl

private theorem top_set_bit_u128_val (x : JInt .u128) (hx : x.val ≠ 0) :
    (top_set_bit x).val = ((x.val.toNat.log2 + 1 : Nat) : Int) := by
  have hxb := u128_val_bounds x
  have hxn : x.val.toNat ≠ 0 := by omega
  have hlog : x.val.toNat.log2 < 128 := (Nat.log2_lt hxn).mpr (by omega)
  have hctlz : (ctlz_int x).val = ((128 - x.val.toNat.log2 - 1 : Nat) : Int) := by
    unfold ctlz_int
    rw [toJInt_u_val rfl]
    unfold jlCtlzInt
    rw [fromJInt_u_toNat rfl x]
    have hne : (x.val.toNat == 0) = false := beq_eq_false_iff_ne.mpr hxn
    simp only [hne, Bool.false_eq_true, ite_false, BitVec.toNat_ofNat, IntTy.bits,
      Nat.mod_eq_of_lt (by omega : 128 - x.val.toNat.log2 - 1 < 2 ^ 128)]
  have hlz : (leading_zeros x).val = ((128 - x.val.toNat.log2 - 1 : Nat) : Int) := by
    unfold leading_zeros remT
    rw [dif_neg (by decide : IntTy.u128 ≠ IntTy.i64)]
    unfold rem_BitInteger_Type
    rw [dif_pos (by decide : sizeofT .i64 < sizeofT .u128)]
    simp only [Generated.rem_trunc, trunc_int]
    rw [toJInt_s_val rfl]
    rw [okOf_of_eq (by unfold jlTruncInt; rw [if_neg (by decide : ¬ IntTy.i64.bits ≥ IntTy.u128.bits)]; rfl)]
    rw [fromJInt_u_toNat rfl (ctlz_int x), hctlz, Int.toNat_natCast, BitVec.toInt_ofInt]
    simp only [IntTy.bits]; unfold Int.bmod; dsimp only; split <;> omega
  unfold top_set_bit
  have h128 : (mul (lit .i64 8) (sizeof x)).val = 128 := by unfold sizeof; decide
  have hsub (a b : JInt .i64) : (sub a b).val = wrapInt .i64 (a.val - b.val) := by
    rw [JuliaLean.base.int.sub, JuliaLean.Proofs.base.int.sub_int_val]
  rw [hsub, h128, hlz]
  unfold wrapInt
  simp only [IntTy.signed, IntTy.bits, ite_true]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

private theorem unsigned_i64_nonneg_val (y : JInt .i64) (hy : 0 ≤ y.val) :
    (unsigned y).val = y.val := by
  unfold unsigned
  simp only [IntTy.signed, ite_true, unsigned_BitSigned, Generic.unsigned_BitSigned, bitcast]
  rw [toJInt_u_val rfl, BitVec.toNat_cast]
  unfold jlBitcast
  rw [fromJInt_nonneg_toNat y hy]
  omega

private theorem shl_u64_val (x : JInt .u64) (k : Nat) (hk : k < 64) :
    (shl_Int x (JInt.lit .i64 (k : Int))).val = (((x.val.toNat * 2 ^ k) % 2 ^ 64 : Nat) : Int) := by
  have hxb := u64_val_bounds x
  have hk_lit : (JInt.lit .i64 (k : Int)).val = (k : Int) := by
    change wrapInt .i64 (k : Int) = (k : Int)
    unfold wrapInt; simp only [IntTy.signed, IntTy.bits, ite_true]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have hle : le_BitSigned (lit .i64 0) (JInt.lit .i64 (k : Int)) = true := by
    unfold le_BitSigned sle_int jlSleInt
    rw [fromJInt_signed_toInt rfl, fromJInt_signed_toInt rfl, hk_lit]
    exact decide_eq_true (by change 0 ≤ (k : Int); omega)
  have hu : (unsigned (JInt.lit .i64 (k : Int))).val = (k : Int) := by
    rw [unsigned_i64_nonneg_val _ (by rw [hk_lit]; omega), hk_lit]
  unfold shl_Int ifelse
  rw [hle]; simp only [ite_true, shl_BitInteger_BitUnsigned, shl_int]
  rw [toJInt_u_val rfl]
  unfold jlShlInt
  rw [fromJInt_u_toNat rfl x, fromJInt_u_toNat rfl (unsigned _), hu, Int.toNat_natCast]
  simp only [IntTy.bits, show ¬ k ≥ 64 by omega, ite_false, BitVec.toNat_ofNat]

private theorem shr_u128_nonneg_val (x : JInt .u128) (y : JInt .i64)
    (hyL : 0 ≤ y.val) (hyU : y.val < 128) :
    (shr_Int x y).val = ((x.val.toNat / 2 ^ y.val.toNat : Nat) : Int) := by
  have hxb := u128_val_bounds x
  have hle : le_BitSigned (lit .i64 0) y = true := by
    unfold le_BitSigned sle_int jlSleInt
    rw [fromJInt_signed_toInt rfl, fromJInt_signed_toInt rfl]
    exact decide_eq_true (by change 0 ≤ y.val; omega)
  have hu : (unsigned y).val = y.val := unsigned_i64_nonneg_val y hyL
  unfold shr_Int ifelse
  rw [hle]; simp only [ite_true, shrU, IntTy.signed, Bool.false_eq_true, ite_false,
    shr_BitUnsigned_BitUnsigned, lshr_int]
  rw [toJInt_u_val rfl]
  unfold jlLshrInt
  rw [fromJInt_u_toNat rfl x, fromJInt_u_toNat rfl (unsigned y), hu]
  simp only [IntTy.bits, show ¬ y.val.toNat ≥ 128 by omega, ite_false, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega : x.val.toNat < 2 ^ 128))]

private theorem shr_u128_neg_val (x : JInt .u128) (y : JInt .i64)
    (hyL : -127 ≤ y.val) (hyU : y.val < 0) :
    (shr_Int x y).val = (((x.val.toNat * 2 ^ (-y.val).toNat) % 2 ^ 128 : Nat) : Int) := by
  have hxb := u128_val_bounds x
  have hle : le_BitSigned (lit .i64 0) y = false := by
    unfold le_BitSigned sle_int jlSleInt
    rw [fromJInt_signed_toInt rfl, fromJInt_signed_toInt rfl]
    exact decide_eq_false (by change ¬ (0 ≤ y.val); omega)
  have hny : (neg y).val = -y.val := by
    unfold neg neg_int
    rw [toJInt_s_val rfl]
    unfold jlNegInt
    rw [BitVec.toInt_neg, fromJInt_signed_toInt rfl y]
    simp only [IntTy.bits]; unfold Int.bmod; dsimp only; split <;> omega
  have hu : (unsigned (neg y)).val = -y.val := by
    rw [unsigned_i64_nonneg_val (neg y) (by omega), hny]
  unfold shr_Int ifelse
  rw [hle]; simp only [Bool.false_eq_true, ite_false, shl_BitInteger_BitUnsigned, shl_int]
  rw [toJInt_u_val rfl]
  unfold jlShlInt
  rw [fromJInt_u_toNat rfl x, fromJInt_u_toNat rfl (unsigned (neg y)), hu]
  simp only [IntTy.bits, show ¬ (-y.val).toNat ≥ 128 by omega, ite_false, BitVec.toNat_ofNat]

private theorem shl_u128_nonneg_val (x : JInt .u128) (y : JInt .i64)
    (hyL : 0 ≤ y.val) (hyU : y.val < 128) :
    (shl_Int x y).val = (((x.val.toNat * 2 ^ y.val.toNat) % 2 ^ 128 : Nat) : Int) := by
  have hxb := u128_val_bounds x
  have hle : le_BitSigned (lit .i64 0) y = true := by
    unfold le_BitSigned sle_int jlSleInt
    rw [fromJInt_signed_toInt rfl, fromJInt_signed_toInt rfl]
    exact decide_eq_true (by change 0 ≤ y.val; omega)
  have hu : (unsigned y).val = y.val := unsigned_i64_nonneg_val y hyL
  unfold shl_Int ifelse
  rw [hle]; simp only [ite_true, shl_BitInteger_BitUnsigned, shl_int]
  rw [toJInt_u_val rfl]
  unfold jlShlInt
  rw [fromJInt_u_toNat rfl x, fromJInt_u_toNat rfl (unsigned y), hu]
  simp only [IntTy.bits, show ¬ y.val.toNat ≥ 128 by omega, ite_false, BitVec.toNat_ofNat]

private theorem shl_u128_neg_val (x : JInt .u128) (y : JInt .i64)
    (hyL : -127 ≤ y.val) (hyU : y.val < 0) :
    (shl_Int x y).val = ((x.val.toNat / 2 ^ (-y.val).toNat : Nat) : Int) := by
  have hxb := u128_val_bounds x
  have hle : le_BitSigned (lit .i64 0) y = false := by
    unfold le_BitSigned sle_int jlSleInt
    rw [fromJInt_signed_toInt rfl, fromJInt_signed_toInt rfl]
    exact decide_eq_false (by change ¬ (0 ≤ y.val); omega)
  have hny : (neg y).val = -y.val := by
    unfold neg neg_int
    rw [toJInt_s_val rfl]
    unfold jlNegInt
    rw [BitVec.toInt_neg, fromJInt_signed_toInt rfl y]
    simp only [IntTy.bits]; unfold Int.bmod; dsimp only; split <;> omega
  have hu : (unsigned (neg y)).val = -y.val := by
    rw [unsigned_i64_nonneg_val (neg y) (by omega), hny]
  unfold shl_Int ifelse
  rw [hle]; simp only [Bool.false_eq_true, ite_false, shrU, IntTy.signed, Bool.false_eq_true,
    shr_BitUnsigned_BitUnsigned, lshr_int]
  rw [toJInt_u_val rfl]
  unfold jlLshrInt
  rw [fromJInt_u_toNat rfl x, fromJInt_u_toNat rfl (unsigned (neg y)), hu]
  simp only [IntTy.bits, show ¬ (-y.val).toNat ≥ 128 by omega, ite_false, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega : x.val.toNat < 2 ^ 128))]

private theorem remT_u64_of_u128_val (x : JInt .u128) (hx : x.val < 2 ^ 64) :
    (remT .u64 x).val = x.val := by
  have hxb := u128_val_bounds x
  unfold remT
  rw [dif_neg (by decide : IntTy.u128 ≠ IntTy.u64)]
  unfold rem_BitInteger_Type
  rw [dif_pos (by decide : sizeofT .u64 < sizeofT .u128)]
  simp only [Generated.rem_trunc, trunc_int]
  rw [toJInt_u_val rfl]
  rw [okOf_of_eq (by unfold jlTruncInt; rw [if_neg (by decide : ¬ IntTy.u64.bits ≥ IntTy.u128.bits)]; rfl)]
  rw [fromJInt_u_toNat rfl x, BitVec.toNat_ofInt]
  simp only [IntTy.bits]
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
  omega

private theorem remT_u64_of_i64_nonneg_val (x : JInt .i64) (hx : 0 ≤ x.val) :
    (remT .u64 x).val = x.val := by
  unfold remT
  rw [dif_neg (by decide : IntTy.i64 ≠ IntTy.u64)]
  unfold rem_BitInteger_Type
  rw [dif_neg (by decide : ¬ sizeofT .u64 < sizeofT .i64),
    dif_neg (by decide : ¬ sizeofT .i64 < sizeofT .u64)]
  simp only [Generated.rem_bitcast, bitcast]
  rw [toJInt_u_val rfl, BitVec.toNat_cast]
  unfold jlBitcast
  rw [fromJInt_nonneg_toNat x hx]
  omega

private theorem remT_i128_of_u128_val (x : JInt .u128) :
    (remT .i128 x).val = if x.val < 2 ^ 127 then x.val else x.val - 2 ^ 128 := by
  have hxb := u128_val_bounds x
  unfold remT
  rw [dif_neg (by decide : IntTy.u128 ≠ IntTy.i128)]
  unfold rem_BitInteger_Type
  rw [dif_neg (by decide : ¬ sizeofT .i128 < sizeofT .u128),
    dif_neg (by decide : ¬ sizeofT .u128 < sizeofT .i128)]
  simp only [Generated.rem_bitcast, bitcast]
  rw [toJInt_s_val rfl, BitVec.toInt_eq_toNat_cond, BitVec.toNat_cast]
  unfold jlBitcast
  rw [fromJInt_u_toNat rfl x]
  simp only [IntTy.bits]
  by_cases h : x.val < 2 ^ 127
  · have h2 : 2 * x.val.toNat < 2 ^ 128 := by omega
    simp only [h, h2, ite_true]; omega
  · have h2 : ¬ 2 * x.val.toNat < 2 ^ 128 := by omega
    simp only [h, h2, ite_false]; omega

private theorem remT_i64_of_u128_small_val (x : JInt .u128) (hx : x.val < 2 ^ 63) :
    (remT .i64 x).val = x.val := by
  have hxb := u128_val_bounds x
  unfold remT
  rw [dif_neg (by decide : IntTy.u128 ≠ IntTy.i64)]
  unfold rem_BitInteger_Type
  rw [dif_pos (by decide : sizeofT .i64 < sizeofT .u128)]
  simp only [Generated.rem_trunc, trunc_int]
  rw [toJInt_s_val rfl]
  rw [okOf_of_eq (by unfold jlTruncInt; rw [if_neg (by decide : ¬ IntTy.i64.bits ≥ IntTy.u128.bits)]; rfl)]
  rw [fromJInt_u_toNat rfl x, BitVec.toInt_ofInt]
  simp only [IntTy.bits]; unfold Int.bmod; dsimp only; split <;> omega

private theorem shr_i64_small_val (x : JInt .i64) (hxL : 0 ≤ x.val) (hxU : x.val < 100) :
    (shr_Int x (JInt.lit .i64 1)).val = x.val / 2 := by
  have hle : le_BitSigned (lit .i64 0) (JInt.lit .i64 1) = true := by decide
  have hu : (unsigned (JInt.lit .i64 1)).val = 1 := by decide
  unfold shr_Int ifelse
  rw [hle]; simp only [ite_true, shrU, IntTy.signed, shr_BitSigned_BitUnsigned, ashr_int]
  rw [toJInt_s_val rfl]
  unfold jlAshrInt
  rw [fromJInt_u_toNat rfl (unsigned _), hu, fromJInt_signed_toInt rfl x]
  simp only [IntTy.bits, show ¬ (1 : Int).toNat ≥ 64 by decide, ite_false, show (1 : Int).toNat = 1 by decide,
    Nat.pow_one]
  rw [BitVec.toInt_ofInt]
  unfold Int.bmod; dsimp only; split <;> omega

private theorem bitcast_f64_bits (u : JInt .u64) :
    (bitcast_to_float .f64 u).toBits = u.val.toNat := by
  have hub := u64_val_bounds u
  unfold bitcast_to_float jlBitcast
  rw [fromJInt_u_toNat rfl u]
  change u.val.toNat % 2 ^ 64 = u.val.toNat
  exact Nat.mod_eq_of_lt (by omega)

/-! ## Exact specification of `fromfraction` -/

set_option maxRecDepth 16384 in
private theorem fromfraction_z1_props (s : Bool) (N1 q1 : Nat) (z1 : F64)
    (hN1_lo : 1 ≤ N1) (hN1_hi : N1 ≤ 128) (hq1_lo : 2 ^ 25 ≤ q1) (hq1_hi : q1 < 2 ^ 26)
    (hz1_bits : z1.toBits =
      (if s then 2 ^ 63 else 0) + ((N1 + 894) * 2 ^ 52 + (q1 - 2 ^ 25) * 2 ^ 27)) :
    z1.isfinite = true ∧ z1.signbit = s ∧ z1.expField = N1 + 894 ∧
    z1.toRat.1 * (2 ^ (154 - N1) : Nat) = signedMantissa s q1 * (z1.toRat.2 : Int) := by
  have hfr_lt : (q1 - 2 ^ 25) * 2 ^ 27 < 2 ^ 52 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.sub_lt_left_of_lt_add hq1_lo (Nat.lt_of_lt_of_le hq1_hi (by decide : 2 ^ 26 ≤ 2 ^ 25 + 2 ^ 25))) (by decide : 0 < 2 ^ 27)) (by decide : 2 ^ 25 * 2 ^ 27 ≤ 2 ^ 52)
  have hdm1_lt : (N1 + 894) * 2 ^ 52 + (q1 - 2 ^ 25) * 2 ^ 27 < 2 ^ 63 := by
    have hN : N1 + 894 ≤ 1022 := Nat.add_le_add_right hN1_hi 894
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right (2 ^ 52) hN) hfr_lt) (by decide)
  have hf63 : 2 ^ (base.float.FTy.f64.fmt.eb + base.float.FTy.f64.fmt.sb) = 2 ^ 63 := rfl
  have hf52 : 2 ^ base.float.FTy.f64.fmt.sb = 2 ^ 52 := rfl
  have hf11 : 2 ^ base.float.FTy.f64.fmt.eb = 2048 := rfl
  have hfemax : base.float.FTy.f64.fmt.emax = 2047 := rfl
  have hfbias : (base.float.FTy.f64.fmt.bias : Int) = 1023 := rfl
  have hfsb : (base.float.FTy.f64.fmt.sb : Int) = 52 := rfl
  have hz1_sign : z1.signbit = s := by
    unfold Fl.signbit; rw [hz1_bits, hf63]
    cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false, Nat.zero_add]
    · exact decide_eq_false (Nat.not_le.mpr hdm1_lt)
    · exact decide_eq_true (Nat.le_add_right _ _)
  have hz1_exp : z1.expField = N1 + 894 := by
    unfold Fl.expField; rw [hz1_bits, hf52, hf11]
    cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 52),
        Nat.div_eq_of_lt hfr_lt, Nat.zero_add,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right hN1_hi 894) (by decide))]
    · have : 2 ^ 63 + ((N1 + 894) * 2 ^ 52 + (q1 - 2 ^ 25) * 2 ^ 27) =
          (q1 - 2 ^ 25) * 2 ^ 27 + (2048 + (N1 + 894)) * 2 ^ 52 := by
        rw [Nat.add_mul 2048 (N1 + 894) (2 ^ 52), show 2048 * 2 ^ 52 = 2 ^ 63 by decide,
          ← Nat.add_assoc (2 ^ 63), Nat.add_comm]
      rw [this, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 52),
        Nat.div_eq_of_lt hfr_lt, Nat.zero_add, Nat.add_mod_left,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right hN1_hi 894) (by decide))]
  have hz1_frac : z1.frac = (q1 - 2 ^ 25) * 2 ^ 27 := by
    unfold Fl.frac; rw [hz1_bits, hf52]
    cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hfr_lt]
    · have : 2 ^ 63 + ((N1 + 894) * 2 ^ 52 + (q1 - 2 ^ 25) * 2 ^ 27) =
          (q1 - 2 ^ 25) * 2 ^ 27 + (2048 + (N1 + 894)) * 2 ^ 52 := by
        rw [Nat.add_mul 2048 (N1 + 894) (2 ^ 52), show 2048 * 2 ^ 52 = 2 ^ 63 by decide,
          ← Nat.add_assoc (2 ^ 63), Nat.add_comm]
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hfr_lt]
  have hz1_fin : z1.isfinite = true := by
    unfold Fl.isfinite; rw [hz1_exp, hfemax]
    exact bne_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right hN1_hi 894) (by decide)))
  have hz1_sig : decodedSignificand z1 = q1 * 2 ^ 27 := by
    unfold decodedSignificand
    rw [hz1_exp, hz1_frac, ite_eq_right (fun h => absurd h (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 894) (Nat.le_add_left 894 N1)))), hf52]
    rw [Nat.add_comm, show (2 ^ 52 : Nat) = 2 ^ 25 * 2 ^ 27 by decide, ← Nat.add_mul, Nat.add_sub_of_le hq1_lo]
  have hz1_sc : decodedScale z1 = (N1 : Int) - 181 := by
    unfold decodedScale; rw [hz1_exp, ite_eq_right (fun h => absurd h (by omega : N1 + 894 ≠ 0)), hfbias, hfsb]; omega
  have hz1_rat_q1 : z1.toRat.1 * (2 ^ (154 - N1) : Nat) = signedMantissa s q1 * (z1.toRat.2 : Int) := by
    have hts := toRat_scaled z1 hz1_fin
    rw [hz1_sc, hz1_sig, hz1_sign] at hts
    have hto0 : ((N1 : Int) - 181).toNat = 0 := by omega
    have htoN : (-((N1 : Int) - 181)).toNat = 181 - N1 := by omega
    rw [hto0, htoN, Nat.pow_zero, Int.natCast_one, Int.mul_one] at hts
    have hpow : (2 : Nat) ^ (181 - N1) = 2 ^ (154 - N1) * 2 ^ 27 := by
      rw [← Nat.pow_add]; congr 1; omega
    have hsm : signedMantissa s (q1 * 2 ^ 27) = signedMantissa s q1 * (2 ^ 27 : Nat) := by
      cases s <;> simp [signedMantissa, Int.natCast_mul, Int.neg_mul]
    rw [hpow, hsm, Int.natCast_mul] at hts
    have h1 : z1.toRat.1 * ((2 ^ (154 - N1) : Nat) * (2 ^ 27 : Nat)) =
        (z1.toRat.1 * (2 ^ (154 - N1) : Nat)) * (2 ^ 27 : Nat) := by ac_rfl
    have h2 : signedMantissa s q1 * (2 ^ 27 : Nat) * (z1.toRat.2 : Int) =
        (signedMantissa s q1 * (z1.toRat.2 : Int)) * (2 ^ 27 : Nat) := by ac_rfl
    rw [h1, h2] at hts
    exact Int.eq_of_mul_eq_mul_right (by decide : ((2 ^ 27 : Nat) : Int) ≠ 0) hts
  exact ⟨hz1_fin, hz1_sign, hz1_exp, hz1_rat_q1⟩

set_option maxRecDepth 16384 in
private theorem fromfraction_z2_props (s : Bool) (N2 q2 : Nat) (z2 : F64)
    (hN2_lo : 1 ≤ N2) (hN2_le101 : N2 ≤ 101) (hq2_lo : 2 ^ 52 ≤ q2) (hq2_hi : q2 < 2 ^ 53)
    (hz2_bits : z2.toBits =
      (if s then 2 ^ 63 else 0) + ((N2 + 894) * 2 ^ 52 + (q2 - 2 ^ 52))) :
    z2.isfinite = true ∧ z2.signbit = s ∧
    z2.toRat.1 * (2 ^ (181 - N2) : Nat) = signedMantissa s q2 * (z2.toRat.2 : Int) := by
  have hfr_lt : q2 - 2 ^ 52 < 2 ^ 52 := Nat.sub_lt_left_of_lt_add hq2_lo (Nat.lt_of_lt_of_le hq2_hi (by decide))
  have hdm2_lt : (N2 + 894) * 2 ^ 52 + (q2 - 2 ^ 52) < 2 ^ 63 := by
    have hN : N2 + 894 ≤ 995 := Nat.add_le_add_right hN2_le101 894
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right (2 ^ 52) hN) hfr_lt) (by decide)
  have hf63 : 2 ^ (base.float.FTy.f64.fmt.eb + base.float.FTy.f64.fmt.sb) = 2 ^ 63 := rfl
  have hf52 : 2 ^ base.float.FTy.f64.fmt.sb = 2 ^ 52 := rfl
  have hf11 : 2 ^ base.float.FTy.f64.fmt.eb = 2048 := rfl
  have hfemax : base.float.FTy.f64.fmt.emax = 2047 := rfl
  have hfbias : (base.float.FTy.f64.fmt.bias : Int) = 1023 := rfl
  have hfsb : (base.float.FTy.f64.fmt.sb : Int) = 52 := rfl
  have hz2_sign : z2.signbit = s := by
    unfold Fl.signbit; rw [hz2_bits, hf63]
    cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false, Nat.zero_add]
    · exact decide_eq_false (Nat.not_le.mpr hdm2_lt)
    · exact decide_eq_true (Nat.le_add_right _ _)
  have hz2_exp : z2.expField = N2 + 894 := by
    unfold Fl.expField; rw [hz2_bits, hf52, hf11]
    cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 52),
        Nat.div_eq_of_lt hfr_lt, Nat.zero_add,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right hN2_le101 894) (by decide))]
    · have : 2 ^ 63 + ((N2 + 894) * 2 ^ 52 + (q2 - 2 ^ 52)) =
          (q2 - 2 ^ 52) + (2048 + (N2 + 894)) * 2 ^ 52 := by
        rw [Nat.add_mul 2048 (N2 + 894) (2 ^ 52), show 2048 * 2 ^ 52 = 2 ^ 63 by decide,
          ← Nat.add_assoc (2 ^ 63), Nat.add_comm]
      rw [this, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 52),
        Nat.div_eq_of_lt hfr_lt, Nat.zero_add, Nat.add_mod_left,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right hN2_le101 894) (by decide))]
  have hz2_frac : z2.frac = q2 - 2 ^ 52 := by
    unfold Fl.frac; rw [hz2_bits, hf52]
    cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hfr_lt]
    · have : 2 ^ 63 + ((N2 + 894) * 2 ^ 52 + (q2 - 2 ^ 52)) =
          (q2 - 2 ^ 52) + (2048 + (N2 + 894)) * 2 ^ 52 := by
        rw [Nat.add_mul 2048 (N2 + 894) (2 ^ 52), show 2048 * 2 ^ 52 = 2 ^ 63 by decide,
          ← Nat.add_assoc (2 ^ 63), Nat.add_comm]
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hfr_lt]
  have hz2_fin : z2.isfinite = true := by
    unfold Fl.isfinite; rw [hz2_exp, hfemax]
    exact bne_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right hN2_le101 894) (by decide)))
  have hz2_sig : decodedSignificand z2 = q2 := by
    unfold decodedSignificand
    rw [hz2_exp, hz2_frac, ite_eq_right (fun h => absurd h (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 894) (Nat.le_add_left 894 N2)))), hf52]
    exact Nat.sub_add_cancel hq2_lo
  have hz2_sc : decodedScale z2 = (N2 : Int) - 181 := by
    unfold decodedScale; rw [hz2_exp, ite_eq_right (fun h => absurd h (by omega : N2 + 894 ≠ 0)), hfbias, hfsb]; omega
  have hz2_rat : z2.toRat.1 * (2 ^ (181 - N2) : Nat) = signedMantissa s q2 * (z2.toRat.2 : Int) := by
    have hts := toRat_scaled z2 hz2_fin
    rw [hz2_sc, hz2_sig, hz2_sign] at hts
    have hto0 : ((N2 : Int) - 181).toNat = 0 := by omega
    have htoN : (-((N2 : Int) - 181)).toNat = 181 - N2 := by omega
    rw [hto0, htoN, Nat.pow_zero, Int.natCast_one, Int.mul_one] at hts
    exact hts
  exact ⟨hz2_fin, hz2_sign, hz2_rat⟩

set_option maxRecDepth 16384 in
private theorem fromfraction_pair_bounds
    (fval : Int) (s : Bool) (a N1 q1 sub1 a2 N2 q2 sub2 : Nat) (z1 z2 : F64)
    (hz1_fin : z1.isfinite = true) (hz2_fin : z2.isfinite = true)
    (hz1_rat128 : z1.toRat.1 * (2 ^ 128 : Nat) = signedMantissa s sub1 * (z1.toRat.2 : Int))
    (hz2_rat128 : z2.toRat.1 * (2 ^ 128 : Nat) = signedMantissa s sub2 * (z2.toRat.2 : Int))
    (hf_sm : fval = signedMantissa s a)
    (ha_le : a ≤ 2 ^ 127) (ha_ge_N1 : 2 ^ (N1 - 1) ≤ a) (ha_lt_N1 : a < 2 ^ N1)
    (hN1_gt26 : 26 < N1) (hN1_hi : N1 ≤ 128) (hq1_lo : 2 ^ 25 ≤ q1)
    (hsub1_eq : sub1 = q1 * 2 ^ (N1 - 26)) (hsub1_le : sub1 ≤ a)
    (ha2_eq : a2 = a - sub1) (ha2_lt : a2 < 2 ^ (N1 - 26)) (hN2_hi : N2 ≤ N1 - 26)
    (hq2_def : q2 = if N2 ≥ 53 then a2 / 2 ^ (N2 - 53) else a2 * 2 ^ (53 - N2))
    (hsub2_def : sub2 = if N2 ≥ 53 then q2 * 2 ^ (N2 - 53) else a2)
    (hsub2_le : sub2 ≤ a2) :
    z2.toRat.1.natAbs * 2 ^ 25 * z1.toRat.2 ≤ z1.toRat.1.natAbs * z2.toRat.2 ∧
    (z1.toRat.1 * (z2.toRat.2 : Int) + z2.toRat.1 * (z1.toRat.2 : Int)).natAbs * 2 ≤
      z1.toRat.2 * z2.toRat.2 ∧
    (z1.toRat.1 * (z2.toRat.2 : Int) + z2.toRat.1 * (z1.toRat.2 : Int)).natAbs * 2 ^ (128 - N1) <
      z1.toRat.2 * z2.toRat.2 ∧
    ((z1.toRat.1 * (z2.toRat.2 : Int) + z2.toRat.1 * (z1.toRat.2 : Int)) * (2 ^ 128 : Nat) -
      fval * ((z1.toRat.2 * z2.toRat.2 : Nat) : Int)).natAbs * 2 ^ 78 ≤
      fval.natAbs * (z1.toRat.2 * z2.toRat.2) := by
  have hsum128 : (z1.toRat.1 * (z2.toRat.2 : Int) + z2.toRat.1 * (z1.toRat.2 : Int)) * (2 ^ 128 : Nat) =
      signedMantissa s (sub1 + sub2) * ((z1.toRat.2 * z2.toRat.2 : Nat) : Int) := by
    rw [Int.add_mul, Int.natCast_mul]
    have h1 : z1.toRat.1 * (z2.toRat.2 : Int) * (2 ^ 128 : Nat) =
        (z1.toRat.1 * (2 ^ 128 : Nat)) * (z2.toRat.2 : Int) := by ac_rfl
    have h2 : z2.toRat.1 * (z1.toRat.2 : Int) * (2 ^ 128 : Nat) =
        (z2.toRat.1 * (2 ^ 128 : Nat)) * (z1.toRat.2 : Int) := by ac_rfl
    rw [h1, h2, hz1_rat128, hz2_rat128]
    have hsm : signedMantissa s (sub1 + sub2) = signedMantissa s sub1 + signedMantissa s sub2 := by
      cases s <;> simp [signedMantissa, Int.natCast_add]; omega
    rw [hsm, Int.add_mul]; congr 1 <;> ac_rfl
  have hsum_le_a : sub1 + sub2 ≤ a :=
    Nat.le_trans (Nat.add_le_add_left (ha2_eq ▸ hsub2_le) sub1) (Nat.le_of_eq (Nat.add_sub_of_le hsub1_le))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := congrArg Int.natAbs hz1_rat128
    have h2 := congrArg Int.natAbs hz2_rat128
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1 h2
    have hsm1 : (signedMantissa s sub1).natAbs = sub1 := by cases s <;> simp [signedMantissa]
    have hsm2 : (signedMantissa s sub2).natAbs = sub2 := by cases s <;> simp [signedMantissa]
    rw [hsm1] at h1; rw [hsm2] at h2
    have hsub2_lt : sub2 * 2 ^ 25 ≤ sub1 := by
      have hexp25 : 25 + (N1 - 26) = N1 - 1 := by omega
      have hge1 : 2 ^ (N1 - 1) ≤ sub1 := by
        rw [hsub1_eq]
        calc
          2 ^ (N1 - 1) = 2 ^ 25 * 2 ^ (N1 - 26) := by rw [← Nat.pow_add, hexp25]
          _ ≤ q1 * 2 ^ (N1 - 26) := Nat.mul_le_mul_right _ hq1_lo
      have hlt2 : sub2 * 2 ^ 25 ≤ 2 ^ (N1 - 1) := by
        calc
          sub2 * 2 ^ 25 ≤ a2 * 2 ^ 25 := Nat.mul_le_mul_right _ hsub2_le
          _ ≤ 2 ^ (N1 - 26) * 2 ^ 25 := Nat.mul_le_mul_right _ (Nat.le_of_lt ha2_lt)
          _ = 2 ^ (N1 - 1) := by rw [← Nat.pow_add, Nat.add_comm, hexp25]
      exact Nat.le_trans hlt2 hge1
    have hm := Nat.mul_le_mul_right (z1.toRat.2 * z2.toRat.2) hsub2_lt
    have hL : z2.toRat.1.natAbs * 2 ^ 25 * z1.toRat.2 * 2 ^ 128 =
        sub2 * 2 ^ 25 * (z1.toRat.2 * z2.toRat.2) := by
      calc
        _ = (z2.toRat.1.natAbs * 2 ^ 128) * (2 ^ 25 * z1.toRat.2) := by ac_rfl
        _ = (sub2 * z2.toRat.2) * (2 ^ 25 * z1.toRat.2) := by rw [h2]
        _ = _ := by ac_rfl
    have hR : z1.toRat.1.natAbs * z2.toRat.2 * 2 ^ 128 =
        sub1 * (z1.toRat.2 * z2.toRat.2) := by
      calc
        _ = (z1.toRat.1.natAbs * 2 ^ 128) * z2.toRat.2 := by ac_rfl
        _ = (sub1 * z1.toRat.2) * z2.toRat.2 := by rw [h1]
        _ = _ := by ac_rfl
    exact Nat.le_of_mul_le_mul_right (by rw [hL, hR]; exact hm) (Nat.two_pow_pos 128)
  · have h1 := congrArg Int.natAbs hsum128
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
    have hsm : (signedMantissa s (sub1 + sub2)).natAbs = sub1 + sub2 := by
      cases s <;> simp only [signedMantissa, Bool.false_eq_true, ite_true, ite_false, Int.natAbs_neg, Int.natAbs_natCast]
    rw [hsm] at h1
    have hle_a : sub1 + sub2 ≤ 2 ^ 127 := Nat.le_trans hsum_le_a ha_le
    have hL : (z1.toRat.1 * (z2.toRat.2 : Int) + z2.toRat.1 * (z1.toRat.2 : Int)).natAbs * 2 * 2 ^ 127 =
        (sub1 + sub2) * (z1.toRat.2 * z2.toRat.2) := by
      rw [Nat.mul_assoc, show 2 * 2 ^ 127 = 2 ^ 128 by decide]; exact h1
    have hR : (z1.toRat.2 * z2.toRat.2) * 2 ^ 127 = 2 ^ 127 * (z1.toRat.2 * z2.toRat.2) := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right (by rw [hL, hR]; exact Nat.mul_le_mul_right _ hle_a) (Nat.two_pow_pos 127)
  · have h1 := congrArg Int.natAbs hsum128
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
    have hsm : (signedMantissa s (sub1 + sub2)).natAbs = sub1 + sub2 := by
      cases s <;> simp only [signedMantissa, Bool.false_eq_true, ite_true, ite_false, Int.natAbs_neg, Int.natAbs_natCast]
    rw [hsm] at h1
    have hlt_N1 : sub1 + sub2 < 2 ^ N1 := Nat.lt_of_le_of_lt hsum_le_a ha_lt_N1
    have hL : (z1.toRat.1 * (z2.toRat.2 : Int) + z2.toRat.1 * (z1.toRat.2 : Int)).natAbs * 2 ^ (128 - N1) * 2 ^ N1 =
        (sub1 + sub2) * (z1.toRat.2 * z2.toRat.2) := by
      rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hN1_hi]; exact h1
    have hR : (z1.toRat.2 * z2.toRat.2) * 2 ^ N1 = 2 ^ N1 * (z1.toRat.2 * z2.toRat.2) := Nat.mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_right (by
      rw [hL, hR]
      exact Nat.mul_lt_mul_of_pos_right hlt_N1 (Nat.mul_pos (den_pos z1 hz1_fin) (den_pos z2 hz2_fin)))
  · rw [hsum128, hf_sm, ← Int.sub_mul, Int.natAbs_mul, Int.natAbs_natCast]
    have hdiff_nat : (signedMantissa s (sub1 + sub2) - signedMantissa s a).natAbs = a - (sub1 + sub2) := by
      cases s <;> simp only [signedMantissa, Bool.false_eq_true, ite_false, ite_true]
      · rw [← Int.natAbs_neg, Int.neg_sub, ← Int.ofNat_sub hsum_le_a, Int.natAbs_natCast]
      · rw [show -((sub1 + sub2 : Nat) : Int) - -(a : Int) = (a : Int) - ((sub1 + sub2 : Nat) : Int) from by
          rw [Int.sub_eq_add_neg, Int.neg_neg, Int.add_comm, ← Int.sub_eq_add_neg],
          ← Int.ofNat_sub hsum_le_a, Int.natAbs_natCast]
    rw [hdiff_nat]
    have hrem_le : (a - (sub1 + sub2)) * 2 ^ 78 ≤ a := by
      have hrem2 : a - (sub1 + sub2) = a2 - sub2 := by rw [ha2_eq]; exact Nat.sub_add_eq a sub1 sub2
      rw [hrem2]
      by_cases h53 : N2 ≥ 53
      · have hlt_rem : a2 - sub2 < 2 ^ (N2 - 53) := by
          have hsub : sub2 = (a2 / 2 ^ (N2 - 53)) * 2 ^ (N2 - 53) := by
            rw [hsub2_def, hq2_def]; simp only [h53, ite_true]
          have hmod := Nat.div_add_mod a2 (2 ^ (N2 - 53))
          rw [Nat.mul_comm] at hmod
          have hsub_eq : a2 - sub2 = a2 % 2 ^ (N2 - 53) := by
            calc
              a2 - sub2 = ((a2 / 2 ^ (N2 - 53)) * 2 ^ (N2 - 53) + a2 % 2 ^ (N2 - 53)) -
                  (a2 / 2 ^ (N2 - 53)) * 2 ^ (N2 - 53) := by rw [hsub, hmod]
              _ = a2 % 2 ^ (N2 - 53) := Nat.add_sub_cancel_left _ _
          rw [hsub_eq]
          exact Nat.mod_lt a2 (Nat.two_pow_pos (N2 - 53))
        have hexp_eq : N2 - 53 + 78 = N2 + 25 := by omega
        have hexp_le : N2 + 25 ≤ N1 - 1 := by omega
        calc
          (a2 - sub2) * 2 ^ 78 ≤ 2 ^ (N2 - 53) * 2 ^ 78 := Nat.mul_le_mul_right _ (Nat.le_of_lt hlt_rem)
          _ = 2 ^ (N2 + 25) := by rw [← Nat.pow_add, hexp_eq]
          _ ≤ 2 ^ (N1 - 1) := Nat.pow_le_pow_right (by decide) hexp_le
          _ ≤ a := ha_ge_N1
      · have hsub : sub2 = a2 := by rw [hsub2_def]; simp only [h53, ite_false]
        rw [hsub, Nat.sub_self, Nat.zero_mul]; exact Nat.zero_le _
    have hsm_a : (signedMantissa s a).natAbs = a := by
      cases s <;> simp only [signedMantissa, Bool.false_eq_true, ite_true, ite_false, Int.natAbs_neg, Int.natAbs_natCast]
    rw [hsm_a]
    calc
      (a - (sub1 + sub2)) * (z1.toRat.2 * z2.toRat.2) * 2 ^ 78 =
          ((a - (sub1 + sub2)) * 2 ^ 78) * (z1.toRat.2 * z2.toRat.2) := by ac_rfl
      _ ≤ a * (z1.toRat.2 * z2.toRat.2) := Nat.mul_le_mul_right _ hrem_le

private theorem jint_i64_lit_val (k : Int) (hlo : -(2 ^ 63) ≤ k) (hhi : k < 2 ^ 63) :
    (JInt.lit .i64 k).val = k := by
  change wrapInt .i64 k = k
  unfold wrapInt; simp only [IntTy.signed, IntTy.bits, ite_true]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

private theorem jint_u64_lit_val (k : Int) (hlo : 0 ≤ k) (hhi : k < 2 ^ 64) :
    (JInt.lit .u64 k).val = k := by
  change wrapInt .u64 k = k
  unfold wrapInt; simp only [IntTy.signed, IntTy.bits, Bool.false_eq_true, ite_false]
  exact Int.emod_eq_of_lt hlo hhi

set_option maxRecDepth 16384 in
private theorem fromfraction_jint_z1 (f : JInt .i128) (a N1 q1 sub1 : Nat) (s : Bool)
    (ha_def : a = f.val.natAbs) (hs_def : s = decide (f.val < 0))
    (ha_pos : 1 ≤ a) (ha_le : a ≤ 2 ^ 127)
    (hN1_def : N1 = a.log2 + 1) (hN1_lo : 1 ≤ N1) (hN1_hi : N1 ≤ 128)
    (hq1_def : q1 = if N1 ≥ 26 then a / 2 ^ (N1 - 26) else a * 2 ^ (26 - N1))
    (hq1_lo : 2 ^ 25 ≤ q1) (hq1_hi : q1 < 2 ^ 26)
    (hsub1_def : sub1 = if N1 ≥ 26 then q1 * 2 ^ (N1 - 26) else a)
    (hsub1_le : sub1 ≤ a) :
    let sj : JInt .u64 := shl_Int (JInt.lit .u64 (if f.val < 0 then 1 else 0)) (JInt.lit .i64 63)
    let xj : JInt .u128 := JInt.wrap .u128 (Int.ofNat f.val.natAbs)
    let n1j := top_set_bit xj
    let m1j := shl_Int (remT .u64 (shr_Int xj (n1j - JInt.lit .i64 26))) (JInt.lit .i64 27)
    let d1j := shl_Int (remT .u64 (n1j - JInt.lit .i64 128 + JInt.lit .i64 1021)) (JInt.lit .i64 52)
    let z1 := bitcast_to_float .f64 (or_int sj (add_int d1j m1j))
    let x2j := xj - shl_Int (widenTo .u128 m1j) (n1j - JInt.lit .i64 53)
    sj.val = (if f.val < 0 then 2 ^ 63 else 0) ∧
    z1.toBits = (if s then 2 ^ 63 else 0) + ((N1 + 894) * 2 ^ 52 + (q1 - 2 ^ 25) * 2 ^ 27) ∧
    x2j.val = ((a - sub1 : Nat) : Int) := by
  dsimp only
  generalize hsj_def : shl_Int (JInt.lit .u64 (if f.val < 0 then 1 else 0)) (JInt.lit .i64 63) = sj
  generalize hxj_def : JInt.wrap .u128 (Int.ofNat f.val.natAbs) = xj
  generalize hn1j_def : top_set_bit xj = n1j
  generalize hm1j_def : shl_Int (remT .u64 (shr_Int xj (n1j - JInt.lit .i64 26))) (JInt.lit .i64 27) = m1j
  generalize hd1j_def : shl_Int (remT .u64 (n1j - JInt.lit .i64 128 + JInt.lit .i64 1021)) (JInt.lit .i64 52) = d1j
  generalize hz1_def : bitcast_to_float .f64 (or_int sj (add_int d1j m1j)) = z1
  generalize hx2j_def : xj - shl_Int (widenTo .u128 m1j) (n1j - JInt.lit .i64 53) = x2j
  have hsj_val : sj.val = if f.val < 0 then 2 ^ 63 else 0 := by
    rw [← hsj_def]
    by_cases h : f.val < 0
    · simp only [h, ite_true]
      have h1 : (JInt.lit .u64 1).val = 1 := jint_u64_lit_val 1 (by decide) (by decide)
      change (shl_Int (JInt.lit .u64 1) (JInt.lit .i64 ((63 : Nat) : Int))).val = _
      rw [shl_u64_val _ 63 (by decide), h1]; decide
    · simp only [h, ite_false]
      have h0 : (JInt.lit .u64 0).val = 0 := jint_u64_lit_val 0 (by decide) (by decide)
      change (shl_Int (JInt.lit .u64 0) (JInt.lit .i64 ((63 : Nat) : Int))).val = _
      rw [shl_u64_val _ 63 (by decide), h0]; decide
  have hxj_val : xj.val = (a : Int) := by
    rw [← hxj_def, ← ha_def]; unfold JInt.wrap wrapInt
    simp only [IntTy.signed, IntTy.bits, Bool.false_eq_true, ite_false]
    change (a : Int) % 2 ^ 128 = (a : Int)
    exact Int.emod_eq_of_lt (Int.natCast_nonneg a) (by omega)
  have hn1j_val : n1j.val = (N1 : Int) := by
    rw [← hn1j_def]
    have h := top_set_bit_u128_val xj (by rw [hxj_val]; omega)
    rw [hxj_val, Int.toNat_natCast, ← hN1_def] at h; exact h
  have hn1_sub26 : (n1j - JInt.lit .i64 26).val = (N1 : Int) - 26 := by
    change wrapInt .i64 (n1j.val - (JInt.lit .i64 26).val) = _
    rw [hn1j_val, jint_i64_lit_val 26 (by decide) (by decide)]
    unfold wrapInt; simp only [IntTy.signed, IntTy.bits, ite_true]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have hshr1_val : (shr_Int xj (n1j - JInt.lit .i64 26)).val = (q1 : Int) := by
    by_cases h26 : N1 ≥ 26
    · rw [shr_u128_nonneg_val xj _ (by rw [hn1_sub26]; omega) (by rw [hn1_sub26]; omega),
        hxj_val, Int.toNat_natCast, hn1_sub26, hq1_def]
      simp only [h26, ite_true, show ((N1 : Int) - 26).toNat = N1 - 26 by omega]
    · rw [shr_u128_neg_val xj _ (by rw [hn1_sub26]; omega) (by rw [hn1_sub26]; omega),
        hxj_val, Int.toNat_natCast, hn1_sub26]
      have hq_eq : q1 = a * 2 ^ (26 - N1) := by rw [hq1_def]; simp only [h26, ite_false]
      have hq_lt : a * 2 ^ (26 - N1) < 2 ^ 128 := by omega
      rw [show (-((N1 : Int) - 26)).toNat = 26 - N1 by omega, Nat.mod_eq_of_lt hq_lt, hq_eq]
  have hm1j_val : m1j.val = ((q1 * 2 ^ 27 : Nat) : Int) := by
    rw [← hm1j_def]
    change (shl_Int _ (JInt.lit .i64 ((27 : Nat) : Int))).val = _
    rw [shl_u64_val _ 27 (by decide), remT_u64_of_u128_val _ (by rw [hshr1_val]; omega),
      hshr1_val, Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]
  have hd1_arg : (n1j - JInt.lit .i64 128 + JInt.lit .i64 1021).val = ((N1 + 893 : Nat) : Int) := by
    have hsub : (n1j - JInt.lit .i64 128).val = (N1 : Int) - 128 := by
      change wrapInt .i64 (n1j.val - (JInt.lit .i64 128).val) = _
      rw [hn1j_val, jint_i64_lit_val 128 (by decide) (by decide)]
      unfold wrapInt; simp only [IntTy.signed, IntTy.bits, ite_true]
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    change wrapInt .i64 ((n1j - JInt.lit .i64 128).val + (JInt.lit .i64 1021).val) = _
    rw [hsub, jint_i64_lit_val 1021 (by decide) (by decide)]
    unfold wrapInt; simp only [IntTy.signed, IntTy.bits, ite_true]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have hd1j_val : d1j.val = (((N1 + 893) * 2 ^ 52 : Nat) : Int) := by
    rw [← hd1j_def]
    change (shl_Int _ (JInt.lit .i64 ((52 : Nat) : Int))).val = _
    rw [shl_u64_val _ 52 (by decide), remT_u64_of_i64_nonneg_val _ (by rw [hd1_arg]; omega),
      hd1_arg, Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]
  have hdm1_eq : (N1 + 893) * 2 ^ 52 + q1 * 2 ^ 27 = (N1 + 894) * 2 ^ 52 + (q1 - 2 ^ 25) * 2 ^ 27 := by
    have h1 : q1 * 2 ^ 27 = 2 ^ 52 + (q1 - 2 ^ 25) * 2 ^ 27 := by
      have hq : q1 * 2 ^ 27 = (2 ^ 25 + (q1 - 2 ^ 25)) * 2 ^ 27 := by rw [Nat.add_sub_of_le hq1_lo]
      rw [hq, Nat.add_mul, show 2 ^ 25 * 2 ^ 27 = 2 ^ 52 by decide]
    rw [h1, show N1 + 894 = (N1 + 893) + 1 from (Nat.add_assoc N1 893 1).symm,
      Nat.add_mul (N1 + 893) 1 (2 ^ 52), Nat.one_mul]
    exact (Nat.add_assoc _ _ _).symm
  have hdm1_lt : (N1 + 894) * 2 ^ 52 + (q1 - 2 ^ 25) * 2 ^ 27 < 2 ^ 63 := by
    have hfr : (q1 - 2 ^ 25) * 2 ^ 27 < 2 ^ 52 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.sub_lt_left_of_lt_add hq1_lo (Nat.lt_of_lt_of_le hq1_hi (by decide : 2 ^ 26 ≤ 2 ^ 25 + 2 ^ 25))) (by decide : 0 < 2 ^ 27)) (by decide : 2 ^ 25 * 2 ^ 27 ≤ 2 ^ 52)
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right (2 ^ 52) (Nat.add_le_add_right hN1_hi 894)) hfr) (by decide)
  have hadd1_val : (add_int d1j m1j).val = (((N1 + 894) * 2 ^ 52 + (q1 - 2 ^ 25) * 2 ^ 27 : Nat) : Int) := by
    unfold add_int; rw [toJInt_u_val rfl]; unfold jlAddInt
    rw [BitVec.toNat_add, fromJInt_u_toNat rfl d1j, fromJInt_u_toNat rfl m1j,
      hd1j_val, hm1j_val, Int.toNat_natCast, Int.toNat_natCast, hdm1_eq,
      Nat.mod_eq_of_lt (Nat.lt_trans hdm1_lt (by decide))]
  have hz1_bits : z1.toBits =
      (if s then 2 ^ 63 else 0) + ((N1 + 894) * 2 ^ 52 + (q1 - 2 ^ 25) * 2 ^ 27) := by
    rw [← hz1_def, bitcast_f64_bits]
    unfold or_int; rw [toJInt_u_val rfl]; unfold jlOrInt
    rw [Int.toNat_natCast, BitVec.toNat_or, fromJInt_u_toNat rfl sj, fromJInt_u_toNat rfl (add_int d1j m1j),
      hsj_val, hadd1_val, Int.toNat_natCast]
    by_cases hneg : f.val < 0
    · have hs_t : s = true := hs_def.trans (decide_eq_true hneg)
      simp only [hneg, hs_t, ite_true, show (2 ^ 63 : Int).toNat = 2 ^ 63 by decide]
      exact lor_two_pow63_add _ hdm1_lt
    · have hs_f : s = false := hs_def.trans (decide_eq_false hneg)
      simp only [hneg, hs_f, Bool.false_eq_true, ite_false, Int.toNat_zero, Nat.zero_add]
      exact Nat.zero_or _
  have hshift_sub1 : (shl_Int (widenTo .u128 m1j) (n1j - JInt.lit .i64 53)).val = (sub1 : Int) := by
    have hw : (widenTo .u128 m1j).val = ((q1 * 2 ^ 27 : Nat) : Int) := by
      unfold widenTo; change wrapInt .u128 m1j.val = _
      rw [hm1j_val]; unfold wrapInt; simp only [IntTy.signed, IntTy.bits, Bool.false_eq_true, ite_false]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
    have hn53 : (n1j - JInt.lit .i64 53).val = (N1 : Int) - 53 := by
      change wrapInt .i64 (n1j.val - (JInt.lit .i64 53).val) = _
      rw [hn1j_val, jint_i64_lit_val 53 (by decide) (by decide)]
      unfold wrapInt; simp only [IntTy.signed, IntTy.bits, ite_true]
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    by_cases h53 : N1 ≥ 53
    · rw [shl_u128_nonneg_val _ _ (by rw [hn53]; omega) (by rw [hn53]; omega),
        hw, Int.toNat_natCast, hn53, show ((N1 : Int) - 53).toNat = N1 - 53 by omega]
      have hmul : q1 * 2 ^ 27 * 2 ^ (N1 - 53) = sub1 := by
        have h26 : N1 ≥ 26 := by omega
        rw [hsub1_def]; simp only [h26, ite_true, Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      rw [hmul, Nat.mod_eq_of_lt (by omega)]
    · rw [shl_u128_neg_val _ _ (by rw [hn53]; omega) (by rw [hn53]; omega),
        hw, Int.toNat_natCast, hn53, show (-((N1 : Int) - 53)).toNat = 53 - N1 by omega]
      by_cases h26 : N1 ≥ 26
      · have hdiv : q1 * 2 ^ 27 / 2 ^ (53 - N1) = sub1 := by
          rw [hsub1_def]; simp only [h26, ite_true]
          rw [show (27 : Nat) = (N1 - 26) + (53 - N1) by omega, Nat.pow_add, ← Nat.mul_assoc,
            Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
        rw [hdiv]
      · have hdiv : q1 * 2 ^ 27 / 2 ^ (53 - N1) = sub1 := by
          rw [hsub1_def, hq1_def]; simp only [h26, ite_false]
          rw [Nat.mul_assoc, ← Nat.pow_add, show (26 - N1) + 27 = 53 - N1 by omega,
            Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
        rw [hdiv]
  have hx2j_val : x2j.val = ((a - sub1 : Nat) : Int) := by
    rw [← hx2j_def]
    change wrapInt .u128 (xj.val - (shl_Int (widenTo .u128 m1j) (n1j - JInt.lit .i64 53)).val) = _
    rw [hxj_val, hshift_sub1]
    unfold wrapInt; simp only [IntTy.signed, IntTy.bits, Bool.false_eq_true, ite_false]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  exact ⟨hsj_val, hz1_bits, hx2j_val⟩

set_option maxRecDepth 16384 in
private theorem fromfraction_jint_z2 (f : JInt .i128) (sj : JInt .u64) (x2j : JInt .u128)
    (s : Bool) (a2 N2 q2 : Nat)
    (hs_def : s = decide (f.val < 0))
    (hsj_val : sj.val = if f.val < 0 then 2 ^ 63 else 0)
    (hx20 : x2j.val ≠ 0) (hx2j_val : x2j.val = (a2 : Int))
    (hN2_def : N2 = a2.log2 + 1) (hN2_lo : 1 ≤ N2) (hN2_le101 : N2 ≤ 101)
    (hq2_def : q2 = if N2 ≥ 53 then a2 / 2 ^ (N2 - 53) else a2 * 2 ^ (53 - N2))
    (hq2_lo : 2 ^ 52 ≤ q2) (hq2_hi : q2 < 2 ^ 53) :
    let n2j := top_set_bit x2j
    let m2j := remT .u64 (shr_Int x2j (n2j - JInt.lit .i64 53))
    let d2j := shl_Int (remT .u64 (n2j - JInt.lit .i64 128 + JInt.lit .i64 1021)) (JInt.lit .i64 52)
    let z2 := bitcast_to_float .f64 (or_int sj (add_int d2j m2j))
    z2.toBits = (if s then 2 ^ 63 else 0) + ((N2 + 894) * 2 ^ 52 + (q2 - 2 ^ 52)) := by
  dsimp only
  generalize hn2j_def : top_set_bit x2j = n2j
  generalize hm2j_def : remT .u64 (shr_Int x2j (n2j - JInt.lit .i64 53)) = m2j
  generalize hd2j_def : shl_Int (remT .u64 (n2j - JInt.lit .i64 128 + JInt.lit .i64 1021)) (JInt.lit .i64 52) = d2j
  generalize hz2_def : bitcast_to_float .f64 (or_int sj (add_int d2j m2j)) = z2
  have hn2j_val : n2j.val = (N2 : Int) := by
    rw [← hn2j_def]
    have h := top_set_bit_u128_val x2j hx20
    rw [hx2j_val, Int.toNat_natCast, ← hN2_def] at h; exact h
  have hn2_sub53 : (n2j - JInt.lit .i64 53).val = (N2 : Int) - 53 := by
    change wrapInt .i64 (n2j.val - (JInt.lit .i64 53).val) = _
    rw [hn2j_val, jint_i64_lit_val 53 (by decide) (by decide)]
    unfold wrapInt; simp only [IntTy.signed, IntTy.bits, ite_true]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have hshr2_val : (shr_Int x2j (n2j - JInt.lit .i64 53)).val = (q2 : Int) := by
    by_cases h53 : N2 ≥ 53
    · rw [shr_u128_nonneg_val x2j _ (by rw [hn2_sub53]; omega) (by rw [hn2_sub53]; omega),
        hx2j_val, Int.toNat_natCast, hn2_sub53, hq2_def]
      simp only [h53, ite_true, show ((N2 : Int) - 53).toNat = N2 - 53 by omega]
    · rw [shr_u128_neg_val x2j _ (by rw [hn2_sub53]; omega) (by rw [hn2_sub53]; omega),
        hx2j_val, Int.toNat_natCast, hn2_sub53]
      have hq_eq : q2 = a2 * 2 ^ (53 - N2) := by rw [hq2_def]; simp only [h53, ite_false]
      have hq_lt : a2 * 2 ^ (53 - N2) < 2 ^ 128 := by rw [← hq_eq]; exact Nat.lt_trans hq2_hi (by decide)
      rw [show (-((N2 : Int) - 53)).toNat = 53 - N2 by omega, Nat.mod_eq_of_lt hq_lt, hq_eq]
  have hm2j_val : m2j.val = (q2 : Int) := by
    rw [← hm2j_def]
    exact (remT_u64_of_u128_val _ (by rw [hshr2_val]; exact Int.ofNat_lt.mpr (Nat.lt_trans hq2_hi (by decide)))).trans hshr2_val
  have hd2_arg : (n2j - JInt.lit .i64 128 + JInt.lit .i64 1021).val = ((N2 + 893 : Nat) : Int) := by
    have hsub : (n2j - JInt.lit .i64 128).val = (N2 : Int) - 128 := by
      change wrapInt .i64 (n2j.val - (JInt.lit .i64 128).val) = _
      rw [hn2j_val, jint_i64_lit_val 128 (by decide) (by decide)]
      unfold wrapInt; simp only [IntTy.signed, IntTy.bits, ite_true]
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    change wrapInt .i64 ((n2j - JInt.lit .i64 128).val + (JInt.lit .i64 1021).val) = _
    rw [hsub, jint_i64_lit_val 1021 (by decide) (by decide)]
    unfold wrapInt; simp only [IntTy.signed, IntTy.bits, ite_true]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have hd2j_val : d2j.val = (((N2 + 893) * 2 ^ 52 : Nat) : Int) := by
    rw [← hd2j_def]
    change (shl_Int _ (JInt.lit .i64 ((52 : Nat) : Int))).val = _
    have hlt64 : (N2 + 893) * 2 ^ 52 < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt (Nat.add_le_add_right hN2_le101 893) (by decide : 101 + 893 < 2048)) (by decide : 0 < 2 ^ 52)) (by decide)
    rw [shl_u64_val _ 52 (by decide), remT_u64_of_i64_nonneg_val _ (by rw [hd2_arg]; exact Int.natCast_nonneg _),
      hd2_arg, Int.toNat_natCast, Nat.mod_eq_of_lt hlt64]
  have hdm2_eq : (N2 + 893) * 2 ^ 52 + q2 = (N2 + 894) * 2 ^ 52 + (q2 - 2 ^ 52) := by
    rw [show N2 + 894 = (N2 + 893) + 1 from (Nat.add_assoc N2 893 1).symm,
      Nat.add_mul (N2 + 893) 1 (2 ^ 52), Nat.one_mul, Nat.add_assoc ((N2 + 893) * 2 ^ 52), Nat.add_sub_of_le hq2_lo]
  have hdm2_lt : (N2 + 894) * 2 ^ 52 + (q2 - 2 ^ 52) < 2 ^ 63 := by
    have hN : N2 + 894 ≤ 995 := Nat.add_le_add_right hN2_le101 894
    have hq : q2 - 2 ^ 52 < 2 ^ 52 := Nat.sub_lt_left_of_lt_add hq2_lo (Nat.lt_of_lt_of_le hq2_hi (by decide))
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right (2 ^ 52) hN) hq) (by decide)
  have hadd2_val : (add_int d2j m2j).val = (((N2 + 894) * 2 ^ 52 + (q2 - 2 ^ 52) : Nat) : Int) := by
    unfold add_int; rw [toJInt_u_val rfl]; unfold jlAddInt
    rw [BitVec.toNat_add, fromJInt_u_toNat rfl d2j, fromJInt_u_toNat rfl m2j,
      hd2j_val, hm2j_val, Int.toNat_natCast, Int.toNat_natCast, hdm2_eq,
      Nat.mod_eq_of_lt (Nat.lt_trans hdm2_lt (by decide))]
  rw [← hz2_def, bitcast_f64_bits]
  unfold or_int; rw [toJInt_u_val rfl]; unfold jlOrInt
  rw [Int.toNat_natCast, BitVec.toNat_or, fromJInt_u_toNat rfl sj, fromJInt_u_toNat rfl (add_int d2j m2j),
    hsj_val, hadd2_val, Int.toNat_natCast]
  by_cases hneg : f.val < 0
  · have hs_t : s = true := hs_def.trans (decide_eq_true hneg)
    simp only [hneg, hs_t, ite_true, show (2 ^ 63 : Int).toNat = 2 ^ 63 by decide]
    exact lor_two_pow63_add _ hdm2_lt
  · have hs_f : s = false := hs_def.trans (decide_eq_false hneg)
    simp only [hneg, hs_f, Bool.false_eq_true, ite_false, Int.toNat_zero, Nat.zero_add]
    exact Nat.zero_or _

set_option maxRecDepth 16384 in
private theorem fromfraction_zero_x2_bounds (fval : Int) (s : Bool) (a N1 sub1 : Nat) (z1 : F64)
    (hz1_fin : z1.isfinite = true)
    (hz1_rat128 : z1.toRat.1 * (2 ^ 128 : Nat) = signedMantissa s sub1 * (z1.toRat.2 : Int))
    (ha_def : a = fval.natAbs) (hsf_eq : signedMantissa s sub1 = fval)
    (ha_le : a ≤ 2 ^ 127) (ha_lt_N1 : a < 2 ^ N1) (hN1_hi : N1 ≤ 128) :
    let z0 := zero_float .f64
    z0.toRat.1.natAbs * 2 ^ 25 * z1.toRat.2 ≤ z1.toRat.1.natAbs * z0.toRat.2 ∧
    (z1.toRat.1 * (z0.toRat.2 : Int) + z0.toRat.1 * (z1.toRat.2 : Int)).natAbs * 2 ≤
      z1.toRat.2 * z0.toRat.2 ∧
    (z1.toRat.1 * (z0.toRat.2 : Int) + z0.toRat.1 * (z1.toRat.2 : Int)).natAbs * 2 ^ (128 - N1) <
      z1.toRat.2 * z0.toRat.2 ∧
    ((z1.toRat.1 * (z0.toRat.2 : Int) + z0.toRat.1 * (z1.toRat.2 : Int)) * (2 ^ 128 : Nat) -
      fval * ((z1.toRat.2 * z0.toRat.2 : Nat) : Int)).natAbs * 2 ^ 78 ≤
      fval.natAbs * (z1.toRat.2 * z0.toRat.2) := by
  dsimp only
  have hz0_eq : zero_float .f64 = Fl.zero false := rfl
  have hz0_fin : (zero_float .f64).isfinite = true := by rw [hz0_eq]; exact DivisionZero.zero_finite .f64 false
  have hz0_r1 : (zero_float .f64).toRat.1 = 0 := by rw [hz0_eq]; exact DecodedPacking.zero_numerator false
  have hz0_r2 : 0 < (zero_float .f64).toRat.2 := den_pos _ hz0_fin
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hz0_r1]; simp
  · rw [hz0_r1, Int.zero_mul, Int.add_zero, Int.natAbs_mul, Int.natAbs_natCast]
    have h1 := congrArg Int.natAbs hz1_rat128
    simp only [Int.natAbs_mul, Int.natAbs_natCast, hsf_eq, ← ha_def] at h1
    have h2 : z1.toRat.1.natAbs * 2 * 2 ^ 127 = a * z1.toRat.2 := by
      rw [Nat.mul_assoc, show 2 * 2 ^ 127 = 2 ^ 128 by decide]; exact h1
    have h3 : a * z1.toRat.2 ≤ 2 ^ 127 * z1.toRat.2 := Nat.mul_le_mul_right _ ha_le
    rw [Nat.mul_comm (2 ^ 127)] at h3
    have hbase : z1.toRat.1.natAbs * 2 ≤ z1.toRat.2 :=
      Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_of_eq h2) h3) (Nat.two_pow_pos 127)
    calc
      z1.toRat.1.natAbs * (zero_float .f64).toRat.2 * 2 =
          z1.toRat.1.natAbs * 2 * (zero_float .f64).toRat.2 := by ac_rfl
      _ ≤ z1.toRat.2 * (zero_float .f64).toRat.2 := Nat.mul_le_mul_right _ hbase
  · rw [hz0_r1, Int.zero_mul, Int.add_zero, Int.natAbs_mul, Int.natAbs_natCast]
    have h1 := congrArg Int.natAbs hz1_rat128
    simp only [Int.natAbs_mul, Int.natAbs_natCast, hsf_eq, ← ha_def] at h1
    have h2 : z1.toRat.1.natAbs * 2 ^ (128 - N1) * 2 ^ N1 = a * z1.toRat.2 := by
      rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hN1_hi]; exact h1
    have h3 : a * z1.toRat.2 < 2 ^ N1 * z1.toRat.2 := Nat.mul_lt_mul_of_pos_right ha_lt_N1 (den_pos z1 hz1_fin)
    rw [Nat.mul_comm (2 ^ N1)] at h3
    have hbase : z1.toRat.1.natAbs * 2 ^ (128 - N1) < z1.toRat.2 :=
      Nat.lt_of_mul_lt_mul_right (h2.symm ▸ h3)
    calc
      z1.toRat.1.natAbs * (zero_float .f64).toRat.2 * 2 ^ (128 - N1) =
          z1.toRat.1.natAbs * 2 ^ (128 - N1) * (zero_float .f64).toRat.2 := by ac_rfl
      _ < z1.toRat.2 * (zero_float .f64).toRat.2 := Nat.mul_lt_mul_of_pos_right hbase hz0_r2
  · rw [hz0_r1, Int.zero_mul, Int.add_zero]
    have hzero : z1.toRat.1 * ((zero_float .f64).toRat.2 : Int) * (2 ^ 128 : Nat) =
        fval * ((z1.toRat.2 * (zero_float .f64).toRat.2 : Nat) : Int) := by
      calc
        z1.toRat.1 * ((zero_float .f64).toRat.2 : Int) * (2 ^ 128 : Nat) =
            (z1.toRat.1 * (2 ^ 128 : Nat)) * ((zero_float .f64).toRat.2 : Int) := by ac_rfl
        _ = (fval * (z1.toRat.2 : Int)) * ((zero_float .f64).toRat.2 : Int) := by rw [hz1_rat128, hsf_eq]
        _ = fval * ((z1.toRat.2 * (zero_float .f64).toRat.2 : Nat) : Int) := by rw [Int.natCast_mul]; ac_rfl
    rw [hzero, Int.sub_self, Int.natAbs_zero, Nat.zero_mul]
    exact Nat.zero_le _

set_option maxRecDepth 16384 in
/-- Exact rational and structural specification of `fromfraction f`:
when `f = 0`, returns `(0, 0)`; when `f ≠ 0`, returns normal `z1` (with 27 trailing zeros,
`895 ≤ z1.expField ≤ 1022`) and `z2` (zero or normal with `895 ≤ z2.expField ≤ 995`),
both having the sign of `f`, `|z2| * 2^25 ≤ |z1|`, `|z1 + z2| = |z1| + |z2| ≤ 1/2`,
`z1 = signedMantissa s q1 / 2^(154 - N1)` with `q1 < 2^26`, and
`|z1 + z2 - f / 2^128| * 2^78 ≤ |f| / 2^128` (and `≤ 2^(-79)`). -/
theorem fromfraction_spec (f : JInt .i128) :
    let (z1, z2) := fromfraction f
    z1.isfinite = true ∧ z2.isfinite = true ∧
    (f.val = 0 → z1 = zero_float .f64 ∧ z2 = zero_float .f64) ∧
    (f.val ≠ 0 →
      let s := decide (f.val < 0)
      let N1 := f.val.natAbs.log2 + 1
      let q1 := if N1 ≥ 26 then f.val.natAbs / 2 ^ (N1 - 26) else f.val.natAbs * 2 ^ (26 - N1)
      1 ≤ N1 ∧ N1 ≤ 128 ∧ 2 ^ 25 ≤ q1 ∧ q1 < 2 ^ 26 ∧
      z1.signbit = s ∧ z1.expField = N1 + 894 ∧
      z1.toRat.1 * (2 ^ (154 - N1) : Nat) = signedMantissa s q1 * (z1.toRat.2 : Int) ∧
      (0 ≤ f.val → 0 ≤ z1.toRat.1 ∧ 0 ≤ z2.toRat.1) ∧
      (f.val < 0 → z1.toRat.1 ≤ 0 ∧ z2.toRat.1 ≤ 0) ∧
      z2.toRat.1.natAbs * 2 ^ 25 * z1.toRat.2 ≤ z1.toRat.1.natAbs * z2.toRat.2 ∧
      (z1.toRat.1 * (z2.toRat.2 : Int) + z2.toRat.1 * (z1.toRat.2 : Int)).natAbs * 2 ≤
        z1.toRat.2 * z2.toRat.2 ∧
      (z1.toRat.1 * (z2.toRat.2 : Int) + z2.toRat.1 * (z1.toRat.2 : Int)).natAbs * 2 ^ (128 - N1) <
        z1.toRat.2 * z2.toRat.2 ∧
      ((z1.toRat.1 * (z2.toRat.2 : Int) + z2.toRat.1 * (z1.toRat.2 : Int)) * (2 ^ 128 : Nat) -
        f.val * ((z1.toRat.2 * z2.toRat.2 : Nat) : Int)).natAbs * 2 ^ 78 ≤
        f.val.natAbs * (z1.toRat.2 * z2.toRat.2)) := by
  have hz0_eq : zero_float .f64 = Fl.zero false := rfl
  have hz0_fin : (zero_float .f64).isfinite = true := by rw [hz0_eq]; exact DivisionZero.zero_finite .f64 false
  by_cases hf0 : f.val = 0
  · have hff : fromfraction f = (zero_float .f64, zero_float .f64) := by
      unfold fromfraction
      simp only [hf0, ite_true]
    rw [hff]
    exact ⟨hz0_fin, hz0_fin, fun _ => ⟨rfl, rfl⟩, fun h => absurd hf0 h⟩
  · have hfb := i128_val_bounds f
    let a : Nat := f.val.natAbs
    have ha_pos : 1 ≤ a := by dsimp [a]; omega
    have ha_le : a ≤ 2 ^ 127 := by dsimp [a]; omega
    let s : Bool := decide (f.val < 0)
    let N1 : Nat := a.log2 + 1
    have hN1_lo : 1 ≤ N1 := by omega
    have hN1_hi : N1 ≤ 128 := by
      have : a.log2 < 128 := (Nat.log2_lt (by omega : a ≠ 0)).mpr (by omega : a < 2 ^ 128)
      omega
    have ha_ge_N1 : 2 ^ (N1 - 1) ≤ a := by
      have := (Nat.le_log2 (by omega : a ≠ 0)).mp (Nat.le_refl a.log2)
      simpa only [N1, Nat.add_sub_cancel] using this
    have ha_lt_N1 : a < 2 ^ N1 := (Nat.log2_lt (by omega : a ≠ 0)).mp (Nat.lt_succ_self a.log2)
    let q1 : Nat := if N1 ≥ 26 then a / 2 ^ (N1 - 26) else a * 2 ^ (26 - N1)
    have hq1_lo : 2 ^ 25 ≤ q1 := by
      dsimp only [q1]; split
      · rename_i h26
        rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← Nat.pow_add,
          show 25 + (N1 - 26) = N1 - 1 by omega]
        exact ha_ge_N1
      · rename_i h26
        calc
          2 ^ 25 = 2 ^ (N1 - 1) * 2 ^ (26 - N1) := by rw [← Nat.pow_add]; congr 1; omega
          _ ≤ a * 2 ^ (26 - N1) := Nat.mul_le_mul_right _ ha_ge_N1
    have hq1_hi : q1 < 2 ^ 26 := by
      dsimp only [q1]; split
      · rename_i h26
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
          show 26 + (N1 - 26) = N1 by omega]
        exact ha_lt_N1
      · rename_i h26
        calc
          a * 2 ^ (26 - N1) < 2 ^ N1 * 2 ^ (26 - N1) := Nat.mul_lt_mul_of_pos_right ha_lt_N1 (Nat.two_pow_pos _)
          _ = 2 ^ 26 := by rw [← Nat.pow_add]; congr 1; omega
    let sub1 : Nat := if N1 ≥ 26 then q1 * 2 ^ (N1 - 26) else a
    have hsub1_le : sub1 ≤ a := by
      dsimp only [sub1, q1]; split
      · exact Nat.div_mul_le_self a _
      · exact Nat.le_refl a
    have ⟨hsj_val, hz1_bits, hx2j_val⟩ := fromfraction_jint_z1 f a N1 q1 sub1 s
      rfl rfl ha_pos ha_le rfl hN1_lo hN1_hi rfl hq1_lo hq1_hi rfl hsub1_le
    unfold fromfraction
    simp only [hf0, ite_false]
    generalize hsj_def : shl_Int (JInt.lit .u64 (if f.val < 0 then 1 else 0)) (JInt.lit .i64 63) = sj at hsj_val hz1_bits ⊢
    generalize hxj_def : JInt.wrap .u128 (Int.ofNat f.val.natAbs) = xj at hz1_bits hx2j_val ⊢
    generalize hn1j_def : top_set_bit xj = n1j at hz1_bits hx2j_val ⊢
    generalize hm1j_def : shl_Int (remT .u64 (shr_Int xj (n1j - JInt.lit .i64 26))) (JInt.lit .i64 27) = m1j at hz1_bits hx2j_val ⊢
    generalize hd1j_def : shl_Int (remT .u64 (n1j - JInt.lit .i64 128 + JInt.lit .i64 1021)) (JInt.lit .i64 52) = d1j at hz1_bits ⊢
    generalize hz1_def : bitcast_to_float .f64 (or_int sj (add_int d1j m1j)) = z1 at hz1_bits ⊢
    generalize hx2j_def : xj - shl_Int (widenTo .u128 m1j) (n1j - JInt.lit .i64 53) = x2j at hx2j_val ⊢
    have ⟨hz1_fin, hz1_sign, hz1_exp, hz1_rat_q1⟩ :=
      fromfraction_z1_props s N1 q1 z1 hN1_lo hN1_hi hq1_lo hq1_hi hz1_bits
    have hz1_rat128 : z1.toRat.1 * (2 ^ 128 : Nat) = signedMantissa s sub1 * (z1.toRat.2 : Int) := by
      by_cases h26 : N1 ≥ 26
      · have hsub : sub1 = q1 * 2 ^ (N1 - 26) := by simp [sub1, h26]
        rw [hsub]
        have hpow : (2 : Nat) ^ 128 = 2 ^ (154 - N1) * 2 ^ (N1 - 26) := by rw [← Nat.pow_add]; congr 1; omega
        have hsm : signedMantissa s (q1 * 2 ^ (N1 - 26)) = signedMantissa s q1 * (2 ^ (N1 - 26) : Nat) := by
          cases s <;> simp [signedMantissa, Int.natCast_mul, Int.neg_mul]
        rw [hpow, hsm, Int.natCast_mul, ← Int.mul_assoc, hz1_rat_q1]; ac_rfl
      · have hsub : sub1 = a := by simp [sub1, h26]
        have hq : q1 = a * 2 ^ (26 - N1) := by simp [q1, h26]
        rw [hsub]
        have hpow : (2 : Nat) ^ (154 - N1) = 2 ^ 128 * 2 ^ (26 - N1) := by rw [← Nat.pow_add]; congr 1; omega
        have hsm : signedMantissa s q1 = signedMantissa s a * (2 ^ (26 - N1) : Nat) := by
          rw [hq]; cases s <;> simp [signedMantissa, Int.natCast_mul, Int.neg_mul]
        rw [hpow, hsm, Int.natCast_mul] at hz1_rat_q1
        have h1 : z1.toRat.1 * ((2 ^ 128 : Nat) * (2 ^ (26 - N1) : Nat)) =
            (z1.toRat.1 * (2 ^ 128 : Nat)) * (2 ^ (26 - N1) : Nat) := by ac_rfl
        have h2 : signedMantissa s a * (2 ^ (26 - N1) : Nat) * (z1.toRat.2 : Int) =
            (signedMantissa s a * (z1.toRat.2 : Int)) * (2 ^ (26 - N1) : Nat) := by ac_rfl
        rw [h1, h2] at hz1_rat_q1
        exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos _))) hz1_rat_q1
    have hz1_sgn_nn : 0 ≤ f.val → 0 ≤ z1.toRat.1 := fun h =>
      (finite_numerator_sign z1 hz1_fin).1 (by rw [hz1_sign]; exact decide_eq_false (by omega))
    have hz1_sgn_np : f.val < 0 → z1.toRat.1 ≤ 0 := fun h =>
      (finite_numerator_sign z1 hz1_fin).2 (by rw [hz1_sign]; exact decide_eq_true h)
    by_cases hx20 : x2j.val = 0
    · simp only [hx20, ite_true]
      have ha_eq_sub1 : a = sub1 := by omega
      have hsf_eq : signedMantissa s sub1 = f.val := by
        rw [← ha_eq_sub1]; dsimp [s, a]
        by_cases hneg : f.val < 0 <;> simp only [decide_eq_true_eq, hneg, ite_true, ite_false, signedMantissa] <;> omega
      have hz0_r1 : (zero_float .f64).toRat.1 = 0 := by rw [hz0_eq]; exact DecodedPacking.zero_numerator false
      have ⟨hb1, hb2, hb3, hb4⟩ := fromfraction_zero_x2_bounds f.val s a N1 sub1 z1
        hz1_fin hz1_rat128 rfl hsf_eq ha_le ha_lt_N1 hN1_hi
      exact ⟨hz1_fin, hz0_fin, False.elim, fun _ =>
        ⟨hN1_lo, hN1_hi, hq1_lo, hq1_hi, hz1_sign, hz1_exp, hz1_rat_q1,
          fun h => ⟨hz1_sgn_nn h, by rw [hz0_r1]; exact Int.le_refl 0⟩,
          fun h => ⟨hz1_sgn_np h, by rw [hz0_r1]; exact Int.le_refl 0⟩,
          hb1, hb2, hb3, hb4⟩⟩
    · simp only [hx20, ite_false]
      let a2 : Nat := a - sub1
      have ha2_pos : 1 ≤ a2 := by omega
      have hN1_gt26 : 26 < N1 := by
        by_cases h : N1 ≥ 26
        · by_cases h26 : N1 = 26
          · exfalso; have : sub1 = a := by simp [sub1, q1, h26]
            omega
          · omega
        · exfalso; have : sub1 = a := by simp [sub1, h]
          omega
      have hN1_lt128 : N1 ≤ 127 := by
        by_cases h : N1 = 128
        · exfalso
          have ha_eq : a = 2 ^ 127 := by have h1 := ha_ge_N1; rw [h] at h1; omega
          have hsub : sub1 = 2 ^ 127 := by
            have h1 : sub1 = (a / 2 ^ (N1 - 26)) * 2 ^ (N1 - 26) := by
              simp only [sub1, q1, show N1 ≥ 26 by omega, ite_true]
            rw [h1, h, ha_eq, show (128 - 26 : Nat) = 102 by decide,
              show (2 ^ 127 : Nat) = 2 ^ 25 * 2 ^ 102 by decide,
              Nat.mul_div_cancel _ (Nat.two_pow_pos 102)]
          omega
        · omega
      have hsub1_eq : sub1 = q1 * 2 ^ (N1 - 26) := by simp only [sub1, show N1 ≥ 26 by omega, ite_true]
      have ha2_lt : a2 < 2 ^ (N1 - 26) := by
        have hsub : sub1 = (a / 2 ^ (N1 - 26)) * 2 ^ (N1 - 26) := by
          simp only [sub1, q1, show N1 ≥ 26 by omega, ite_true]
        have hmod := Nat.div_add_mod a (2 ^ (N1 - 26))
        rw [Nat.mul_comm] at hmod
        have hlt := Nat.mod_lt a (Nat.two_pow_pos (N1 - 26))
        dsimp only [a2]; omega
      let N2 : Nat := a2.log2 + 1
      have hN2_lo : 1 ≤ N2 := by omega
      have hN2_hi : N2 ≤ N1 - 26 := by
        have := (Nat.log2_lt (by omega : a2 ≠ 0)).mpr ha2_lt; omega
      have hN2_le101 : N2 ≤ 101 := Nat.le_trans hN2_hi (Nat.sub_le_sub_right hN1_lt128 26)
      have ha2_ge_N2 : 2 ^ (N2 - 1) ≤ a2 := by
        have := (Nat.le_log2 (by omega : a2 ≠ 0)).mp (Nat.le_refl a2.log2)
        simpa only [N2, Nat.add_sub_cancel] using this
      have ha2_lt_N2 : a2 < 2 ^ N2 := (Nat.log2_lt (by omega : a2 ≠ 0)).mp (Nat.lt_succ_self a2.log2)
      let q2 : Nat := if N2 ≥ 53 then a2 / 2 ^ (N2 - 53) else a2 * 2 ^ (53 - N2)
      have hq2_lo : 2 ^ 52 ≤ q2 := by
        dsimp only [q2]; split
        · rename_i h53
          rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← Nat.pow_add,
            show 52 + (N2 - 53) = N2 - 1 by omega]
          exact ha2_ge_N2
        · rename_i h53
          calc
            2 ^ 52 = 2 ^ (N2 - 1) * 2 ^ (53 - N2) := by rw [← Nat.pow_add]; congr 1; omega
            _ ≤ a2 * 2 ^ (53 - N2) := Nat.mul_le_mul_right _ ha2_ge_N2
      have hq2_hi : q2 < 2 ^ 53 := by
        dsimp only [q2]; split
        · rename_i h53
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
            show 53 + (N2 - 53) = N2 by omega]
          exact ha2_lt_N2
        · rename_i h53
          calc
            a2 * 2 ^ (53 - N2) < 2 ^ N2 * 2 ^ (53 - N2) := Nat.mul_lt_mul_of_pos_right ha2_lt_N2 (Nat.two_pow_pos _)
            _ = 2 ^ 53 := by rw [← Nat.pow_add]; congr 1; omega
      have hz2_bits := fromfraction_jint_z2 f sj x2j s a2 N2 q2 rfl hsj_val hx20 hx2j_val rfl hN2_lo hN2_le101 rfl hq2_lo hq2_hi
      dsimp only at hz2_bits
      generalize hn2j_def : top_set_bit x2j = n2j at hz2_bits ⊢
      generalize hm2j_def : remT .u64 (shr_Int x2j (n2j - JInt.lit .i64 53)) = m2j at hz2_bits ⊢
      generalize hd2j_def : shl_Int (remT .u64 (n2j - JInt.lit .i64 128 + JInt.lit .i64 1021)) (JInt.lit .i64 52) = d2j at hz2_bits ⊢
      generalize hz2_def : bitcast_to_float .f64 (or_int sj (add_int d2j m2j)) = z2 at hz2_bits ⊢
      have ⟨hz2_fin, hz2_sign, hz2_rat_q2⟩ :=
        fromfraction_z2_props s N2 q2 z2 hN2_lo hN2_le101 hq2_lo hq2_hi hz2_bits
      let sub2 : Nat := if N2 ≥ 53 then q2 * 2 ^ (N2 - 53) else a2
      have hsub2_le : sub2 ≤ a2 := by
        dsimp only [sub2, q2]; split
        · exact Nat.div_mul_le_self a2 _
        · exact Nat.le_refl a2
      have hz2_rat128 : z2.toRat.1 * (2 ^ 128 : Nat) = signedMantissa s sub2 * (z2.toRat.2 : Int) := by
        by_cases h53 : N2 ≥ 53
        · have hsub : sub2 = q2 * 2 ^ (N2 - 53) := by simp [sub2, h53]
          rw [hsub]
          have hpow : (2 : Nat) ^ 128 = 2 ^ (181 - N2) * 2 ^ (N2 - 53) := by rw [← Nat.pow_add]; congr 1; omega
          have hsm : signedMantissa s (q2 * 2 ^ (N2 - 53)) = signedMantissa s q2 * (2 ^ (N2 - 53) : Nat) := by
            cases s <;> simp [signedMantissa, Int.natCast_mul, Int.neg_mul]
          rw [hpow, hsm, Int.natCast_mul, ← Int.mul_assoc, hz2_rat_q2]; ac_rfl
        · have hsub : sub2 = a2 := by simp [sub2, h53]
          have hq : q2 = a2 * 2 ^ (53 - N2) := by simp [q2, h53]
          rw [hsub]
          have hpow : (2 : Nat) ^ (181 - N2) = 2 ^ 128 * 2 ^ (53 - N2) := by rw [← Nat.pow_add]; congr 1; omega
          have hsm : signedMantissa s q2 = signedMantissa s a2 * (2 ^ (53 - N2) : Nat) := by
            rw [hq]; cases s <;> simp [signedMantissa, Int.natCast_mul, Int.neg_mul]
          rw [hpow, hsm, Int.natCast_mul] at hz2_rat_q2
          have h1 : z2.toRat.1 * ((2 ^ 128 : Nat) * (2 ^ (53 - N2) : Nat)) =
              (z2.toRat.1 * (2 ^ 128 : Nat)) * (2 ^ (53 - N2) : Nat) := by ac_rfl
          have h2 : signedMantissa s a2 * (2 ^ (53 - N2) : Nat) * (z2.toRat.2 : Int) =
              (signedMantissa s a2 * (z2.toRat.2 : Int)) * (2 ^ (53 - N2) : Nat) := by ac_rfl
          rw [h1, h2] at hz2_rat_q2
          exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos _))) hz2_rat_q2
      have hz2_sgn_nn : 0 ≤ f.val → 0 ≤ z2.toRat.1 := fun h =>
        (finite_numerator_sign z2 hz2_fin).1 (by rw [hz2_sign]; exact decide_eq_false (by omega))
      have hz2_sgn_np : f.val < 0 → z2.toRat.1 ≤ 0 := fun h =>
        (finite_numerator_sign z2 hz2_fin).2 (by rw [hz2_sign]; exact decide_eq_true h)
      have hf_sm : f.val = signedMantissa s a := by
        dsimp [s, a]
        by_cases hneg : f.val < 0
        · simp only [decide_eq_true hneg, signedMantissa, ite_true]
          rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hneg), Int.neg_neg]
        · simp only [decide_eq_false hneg, signedMantissa, Bool.false_eq_true, ite_false]
          exact (Int.ofNat_natAbs_of_nonneg (Int.not_lt.mp hneg)).symm
      have ⟨hb1, hb2, hb3, hb4⟩ := fromfraction_pair_bounds f.val s a N1 q1 sub1 a2 N2 q2 sub2 z1 z2
        hz1_fin hz2_fin hz1_rat128 hz2_rat128 hf_sm ha_le ha_ge_N1 ha_lt_N1 hN1_gt26 hN1_hi hq1_lo
        hsub1_eq hsub1_le rfl ha2_lt hN2_hi rfl rfl hsub2_le
      exact ⟨hz1_fin, hz2_fin, False.elim, fun _ =>
        ⟨hN1_lo, hN1_hi, hq1_lo, hq1_hi, hz1_sign, hz1_exp, hz1_rat_q1,
          fun h => ⟨hz1_sgn_nn h, hz2_sgn_nn h⟩, fun h => ⟨hz1_sgn_np h, hz2_sgn_np h⟩,
          hb1, hb2, hb3, hb4⟩⟩

/-! ## Constants and `paynehanek` reduction specification -/

private def pio2PH : F64 := Fl.ofBits 0x3ff921fb54442d18
private def pio2HiPH : F64 := Fl.ofBits 0x3ff921fb58000000
private def pio2LoPH : F64 := Fl.ofBits 0xbe4dde973dcb3b3a

private theorem pio2PH_props :
    pio2PH.isfinite = true ∧ pio2PH.signbit = false ∧
    pio2PH.toRat = (7074237752028440, 2 ^ 52) := by decide

private theorem pio2HiPH_props :
    pio2HiPH.isfinite = true ∧ pio2HiPH.signbit = false ∧
    pio2HiPH.toRat = (7074237814669312, 2 ^ 52) := by decide

private theorem pio2LoPH_props :
    pio2LoPH.isfinite = true ∧ pio2LoPH.signbit = true ∧
    pio2LoPH.toRat = (-8407515482766138, 2 ^ 79) := by decide

private def halfPH : F64 := Fl.ofBits 0x3fe0000000000000
private def nhalfPH : F64 := Fl.ofBits 0xbfe0000000000000

private theorem halfPH_props :
    halfPH.isfinite = true ∧ halfPH.signbit = false ∧ halfPH.expField = 1022 ∧
    decodedScale halfPH = -53 ∧ halfPH.toRat = (4503599627370496, 2 ^ 53) := by decide

private theorem nhalfPH_props :
    nhalfPH.isfinite = true ∧ nhalfPH.signbit = true ∧ nhalfPH.expField = 1022 ∧
    decodedScale nhalfPH = -53 ∧ nhalfPH.toRat = (-4503599627370496, 2 ^ 53) := by decide

/-- Exact rational arithmetic for the final step of `paynehanek`:
given `f : JInt .i128` and `(zHi, zLo) = fromfraction f`, the computed `(yHi, yLo)` satisfies:
- both finite, `|yHi| ≤ 7855 / 10000`, `yHi = 0 → yLo = 0`, `|yLo| * 2^40 ≤ |yHi|`,
- `|(yHi + yLo) - (f / 2^128) * (pio2Hi + pio2Lo)| ≤ 2^(-74)`. -/
theorem paynehanek_mul_spec (f : JInt .i128) :
    let (zHi, zLo) := fromfraction f
    let yHi := mul_float (add_float zHi zLo) pio2PH
    let yLo := add_float
      (add_float
        (add_float
          (sub_float (mul_float zHi pio2HiPH) yHi)
          (mul_float zHi pio2LoPH))
        (mul_float zLo pio2HiPH))
      (mul_float zLo pio2LoPH)
    yHi.isfinite = true ∧ yLo.isfinite = true ∧
    yHi.toRat.1.natAbs * 10000 ≤ 7855 * yHi.toRat.2 ∧
    (yHi.toRat.1 = 0 → yLo.toRat.1 = 0) ∧
    yLo.toRat.1.natAbs * 2 ^ 40 * yHi.toRat.2 ≤ yHi.toRat.1.natAbs * yLo.toRat.2 ∧
    ((yHi.toRat.1 * (yLo.toRat.2 : Int) + yLo.toRat.1 * (yHi.toRat.2 : Int)) * (2 ^ 207 : Nat) -
      f.val * 949488118409084645196998 * ((yHi.toRat.2 * yLo.toRat.2 : Nat) : Int)).natAbs *
      2 ^ 74 ≤ (yHi.toRat.2 * yLo.toRat.2) * 2 ^ 207 := by
  have hff := fromfraction_spec f
  generalize hzp : fromfraction f = zp at hff ⊢
  rcases zp with ⟨zHi, zLo⟩
  dsimp only at hff ⊢
  have hzHi_fin : zHi.isfinite = true := hff.1
  have hzLo_fin : zLo.isfinite = true := hff.2.1
  by_cases hf0 : f.val = 0
  · have hz0 := hff.2.2.1 hf0
    have h1 : zHi = zero_float .f64 := hz0.1
    have h2 : zLo = zero_float .f64 := hz0.2
    rw [h1, h2, hf0]
    decide +kernel
  · have hnz := hff.2.2.2 hf0
    let s := decide (f.val < 0)
    let N1 := f.val.natAbs.log2 + 1
    let q1 := if N1 ≥ 26 then f.val.natAbs / 2 ^ (N1 - 26) else f.val.natAbs * 2 ^ (26 - N1)
    obtain ⟨hN1_lo, hN1_hi, hq1_lo, hq1_hi, hzHi_s, hzHi_exp, hzHi_q1,
      hsgn_nn, hsgn_np, hzLo_ratio, hsum_le_half, hsum_lt_N1, hff_err⟩ := hnz
    have hdz1 := den_pos zHi hzHi_fin
    have hdz2 := den_pos zLo hzLo_fin
    have hdz12 := Nat.mul_pos hdz1 hdz2
    let ez : Int := (N1 : Int) - 129
    have hez_lo : -128 ≤ ez := by dsimp [ez]; omega
    have hez_hi : ez ≤ -1 := by dsimp [ez]; omega
    have hzHi_abs_eq : zHi.toRat.1.natAbs * 2 ^ (154 - N1) = q1 * zHi.toRat.2 := by
      have h := congrArg Int.natAbs hzHi_q1
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
      have hsm : (signedMantissa s q1).natAbs = q1 := by cases s <;> simp [signedMantissa]
      rwa [hsm] at h
    have hzHi_lo : zHi.toRat.2 ≤ zHi.toRat.1.natAbs * 2 ^ (129 - N1) := by
      have h1 : zHi.toRat.2 * 2 ^ 25 ≤ q1 * zHi.toRat.2 := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hq1_lo
      rw [← hzHi_abs_eq] at h1
      have h2 : zHi.toRat.1.natAbs * 2 ^ (154 - N1) = (zHi.toRat.1.natAbs * 2 ^ (129 - N1)) * 2 ^ 25 := by
        rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      rw [h2] at h1
      exact Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos 25)
    have hzHi_hi : zHi.toRat.1.natAbs * 2 ^ (128 - N1) < zHi.toRat.2 := by
      have h1 : q1 * zHi.toRat.2 < 2 ^ 26 * zHi.toRat.2 := Nat.mul_lt_mul_of_pos_right hq1_hi hdz1
      rw [← hzHi_abs_eq] at h1
      have h2 : zHi.toRat.1.natAbs * 2 ^ (154 - N1) = (zHi.toRat.1.natAbs * 2 ^ (128 - N1)) * 2 ^ 26 := by
        rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      rw [h2, Nat.mul_comm (2 ^ 26)] at h1
      exact Nat.lt_of_mul_lt_mul_right h1
    have hzLo_hi : zLo.toRat.1.natAbs * 2 ^ (153 - N1) < zLo.toRat.2 := by
      have hp : (153 - N1 : Nat) = (128 - N1) + 25 := by omega
      rw [hp, Nat.pow_add]
      have h1 := Nat.mul_le_mul_right (2 ^ (128 - N1)) hzLo_ratio
      have h2 := Nat.mul_lt_mul_of_pos_right hzHi_hi hdz2
      have hL : zLo.toRat.1.natAbs * (2 ^ (128 - N1) * 2 ^ 25) * zHi.toRat.2 =
          zLo.toRat.1.natAbs * 2 ^ 25 * zHi.toRat.2 * 2 ^ (128 - N1) := by ac_rfl
      have hM : zHi.toRat.1.natAbs * zLo.toRat.2 * 2 ^ (128 - N1) =
          zHi.toRat.1.natAbs * 2 ^ (128 - N1) * zLo.toRat.2 := by ac_rfl
      rw [hM] at h1
      have hlt := Nat.lt_of_le_of_lt h1 h2
      rw [← hL, Nat.mul_comm zHi.toRat.2] at hlt
      exact Nat.lt_of_mul_lt_mul_right hlt
    have hz_samesign : (0 ≤ zHi.toRat.1 ∧ 0 ≤ zLo.toRat.1) ∨ (zHi.toRat.1 ≤ 0 ∧ zLo.toRat.1 ≤ 0) := by
      by_cases h : 0 ≤ f.val
      · exact Or.inl (hsgn_nn h)
      · exact Or.inr (hsgn_np (by omega))
    have hsum_abs_eq : (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)).natAbs =
        zHi.toRat.1.natAbs * zLo.toRat.2 + zLo.toRat.1.natAbs * zHi.toRat.2 := by
      rcases hz_samesign with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have a1 : 0 ≤ zHi.toRat.1 * (zLo.toRat.2 : Int) := Int.mul_nonneg h1 (Int.natCast_nonneg _)
        have a2 : 0 ≤ zLo.toRat.1 * (zHi.toRat.2 : Int) := Int.mul_nonneg h2 (Int.natCast_nonneg _)
        apply Int.natCast_inj.mp
        rw [Int.ofNat_natAbs_of_nonneg (Int.add_nonneg a1 a2), Int.natCast_add, Int.natCast_mul, Int.natCast_mul,
          Int.ofNat_natAbs_of_nonneg h1, Int.ofNat_natAbs_of_nonneg h2]
      · have a1 : zHi.toRat.1 * (zLo.toRat.2 : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg h1 (Int.natCast_nonneg _)
        have a2 : zLo.toRat.1 * (zHi.toRat.2 : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg h2 (Int.natCast_nonneg _)
        apply Int.natCast_inj.mp
        rw [Int.ofNat_natAbs_of_nonpos (Int.add_nonpos a1 a2), Int.natCast_add, Int.natCast_mul, Int.natCast_mul,
          Int.ofNat_natAbs_of_nonpos h1, Int.ofNat_natAbs_of_nonpos h2, Int.neg_mul, Int.neg_mul, Int.neg_add]
    -- Step 1: `sz = add_float zHi zLo`
    let sz := add_float zHi zLo
    have hsz_rr : sz = Fl.roundRat (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int))
        (zHi.toRat.2 * zLo.toRat.2) (zHi.signbit && zLo.signbit) := add_float_eq zHi zLo hzHi_fin hzLo_fin
    have hsz_err := round64_err_int _ (zHi.toRat.2 * zLo.toRat.2) (zHi.signbit && zLo.signbit)
      (ez + 1) hdz12 (by omega) (by omega) (by
        have h1 : (-(ez + 1)).toNat = 128 - N1 := by dsimp [ez]; omega
        have h2 : (ez + 1).toNat = 0 := by dsimp [ez]; omega
        rw [h1, h2, Nat.pow_zero, Nat.mul_one]; exact hsum_lt_N1)
    rw [← hsz_rr] at hsz_err
    have hsz_fin : sz.isfinite = true := hsz_err.1
    have hdsz := den_pos sz hsz_fin
    have hsz_diff : (sz.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 : Nat) : Int) -
        (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * (sz.toRat.2 : Int)).natAbs *
        2 ^ (182 - N1) ≤ zHi.toRat.2 * zLo.toRat.2 * sz.toRat.2 := by
      have h := hsz_err.2
      have h1 : (54 - (ez + 1)).toNat = 182 - N1 := by dsimp [ez]; omega
      have h2 : (ez + 1 - 54).toNat = 0 := by dsimp [ez]; omega
      rw [h1, h2, Nat.pow_zero, Nat.mul_one] at h; exact h
    -- `|sz| ≤ 1/2` by rounding monotonicity against `±0.5`!
    have hsz_le_half : sz.toRat.1.natAbs * 2 ≤ sz.toRat.2 := by
      have hcap0 : (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)).natAbs * 2 ^ 0 <
          zHi.toRat.2 * zLo.toRat.2 * 2 ^ 0 := by
        rw [Nat.pow_zero, Nat.mul_one, Nat.mul_one]; omega
      have hupper := round64_le_of_rat_le
        (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int))
        (zHi.toRat.2 * zLo.toRat.2) (zHi.signbit && zLo.signbit) halfPH
        hdz12 halfPH_props.1 halfPH_props.2.1 (by rw [halfPH_props.2.2.1]; decide) (by rw [halfPH_props.2.2.1]; decide)
        (by rw [halfPH_props.2.2.2.1]; simpa only [show (-((-53 : Int) + 53)).toNat = 0 by decide,
          show ((-53 : Int) + 53).toNat = 0 by decide] using hcap0)
        (by
          rw [halfPH_props.2.2.2.2]; dsimp only
          have h1 : (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 2 ≤
              ((zHi.toRat.2 * zLo.toRat.2 : Nat) : Int) := by omega
          have h2 := Int.mul_le_mul_of_nonneg_right h1 (by decide : (0 : Int) ≤ 4503599627370496)
          have hL : (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 2 * 4503599627370496 =
              (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * (2 ^ 53 : Nat) := by
            rw [Int.mul_assoc]; rfl
          rw [hL, Int.mul_comm ((zHi.toRat.2 * zLo.toRat.2 : Nat) : Int) 4503599627370496] at h2; exact h2)
      have hlower := round64_ge_of_rat_ge
        (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int))
        (zHi.toRat.2 * zLo.toRat.2) (zHi.signbit && zLo.signbit) nhalfPH
        hdz12 nhalfPH_props.1 nhalfPH_props.2.1 (by rw [nhalfPH_props.2.2.1]; decide) (by rw [nhalfPH_props.2.2.1]; decide)
        (by rw [nhalfPH_props.2.2.2.1]; simpa only [show (-((-53 : Int) + 53)).toNat = 0 by decide,
          show ((-53 : Int) + 53).toNat = 0 by decide] using hcap0)
        (by
          rw [nhalfPH_props.2.2.2.2]; dsimp only
          have h1 : -((zHi.toRat.2 * zLo.toRat.2 : Nat) : Int) ≤
              (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 2 := by omega
          have h2 := Int.mul_le_mul_of_nonneg_right h1 (by decide : (0 : Int) ≤ 4503599627370496)
          have hR : (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 2 * 4503599627370496 =
              (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * (2 ^ 53 : Nat) := by
            rw [Int.mul_assoc]; rfl
          have hL : -((zHi.toRat.2 * zLo.toRat.2 : Nat) : Int) * 4503599627370496 =
              -4503599627370496 * ((zHi.toRat.2 * zLo.toRat.2 : Nat) : Int) := by omega
          rw [hL, hR] at h2; exact h2)
      rw [← hsz_rr] at hupper hlower
      have hu := hupper.2; have hl := hlower.2
      rw [halfPH_props.2.2.2.2] at hu; rw [nhalfPH_props.2.2.2.2] at hl; dsimp only at hu hl
      have hu2 : sz.toRat.1 * 2 ≤ (sz.toRat.2 : Int) := by omega
      have hl2 : -(sz.toRat.2 : Int) ≤ sz.toRat.1 * 2 := by omega
      omega
    -- `|sz| ≤ 2^(N1 - 128)`: `|sz| ≤ |zHi + zLo| + 2^(N1 - 182) < 2^(N1 - 128) + 2^(N1 - 182) < 2 * 2^(N1 - 128)`
    have hsz_lt_2N1 : sz.toRat.1.natAbs * 2 ^ (128 - N1) < 2 * sz.toRat.2 := by
      have htri := Int.natAbs_add_le
        (sz.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 : Nat) : Int) -
          (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * (sz.toRat.2 : Int))
        ((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * (sz.toRat.2 : Int))
      rw [Int.sub_add_cancel] at htri
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
      have h1 := Nat.mul_le_mul_right (2 ^ (128 - N1)) htri
      rw [Nat.add_mul] at h1
      have ha : (sz.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 : Nat) : Int) -
          (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * (sz.toRat.2 : Int)).natAbs *
          2 ^ (128 - N1) ≤ zHi.toRat.2 * zLo.toRat.2 * sz.toRat.2 :=
        Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : 128 - N1 ≤ 182 - N1))) hsz_diff
      have hb : (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)).natAbs * sz.toRat.2 * 2 ^ (128 - N1) <
          zHi.toRat.2 * zLo.toRat.2 * sz.toRat.2 := by
        have : (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)).natAbs * sz.toRat.2 * 2 ^ (128 - N1) =
            ((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)).natAbs * 2 ^ (128 - N1)) * sz.toRat.2 := by ac_rfl
        rw [this]; exact Nat.mul_lt_mul_of_pos_right hsum_lt_N1 hdsz
      have hL : sz.toRat.1.natAbs * (zHi.toRat.2 * zLo.toRat.2) * 2 ^ (128 - N1) =
          (sz.toRat.1.natAbs * 2 ^ (128 - N1)) * (zHi.toRat.2 * zLo.toRat.2) := by ac_rfl
      have hR : 2 * sz.toRat.2 * (zHi.toRat.2 * zLo.toRat.2) =
          zHi.toRat.2 * zLo.toRat.2 * sz.toRat.2 + zHi.toRat.2 * zLo.toRat.2 * sz.toRat.2 := by
        rw [Nat.two_mul, Nat.add_mul]; ac_rfl
      exact Nat.lt_of_mul_lt_mul_right (by rw [← hL, hR]; exact Nat.lt_of_le_of_lt h1 (Nat.add_lt_add_of_le_of_lt ha hb))
    -- Step 2: `yHi = mul_float sz pio2PH`
    let yHi := mul_float sz pio2PH
    have hyHi_rr : yHi = Fl.roundRat (sz.toRat.1 * pio2PH.toRat.1) (sz.toRat.2 * pio2PH.toRat.2)
        (sz.signbit != pio2PH.signbit) := mul_float_eq sz pio2PH hsz_fin pio2PH_props.1
    -- `|sz * pio2PH| < 2 * 2^(N1 - 128) * 2 = 2^(ez + 3)`!
    have hszp_lt : (sz.toRat.1 * pio2PH.toRat.1).natAbs * 2 ^ (-(ez + 3)).toNat <
        (sz.toRat.2 * pio2PH.toRat.2) * 2 ^ (ez + 3).toNat := by
      rw [pio2PH_props.2.2]; dsimp only
      rw [Int.natAbs_mul, show (7074237752028440 : Int).natAbs = 7074237752028440 by decide]
      have hmul := Nat.mul_lt_mul_of_pos_right hsz_lt_2N1 (by decide : 0 < 7074237752028440)
      have hp1 : 7074237752028440 < 2 * 2 ^ 52 := by decide
      have hstep : sz.toRat.1.natAbs * 7074237752028440 * 2 ^ (128 - N1) < (sz.toRat.2 * 2 ^ 52) * 4 := by
        have hA : sz.toRat.1.natAbs * 7074237752028440 * 2 ^ (128 - N1) =
            sz.toRat.1.natAbs * 2 ^ (128 - N1) * 7074237752028440 := by ac_rfl
        have hB : 2 * sz.toRat.2 * 7074237752028440 ≤ (sz.toRat.2 * 2 ^ 52) * 4 := by
          calc
            2 * sz.toRat.2 * 7074237752028440 = sz.toRat.2 * (2 * 7074237752028440) := by ac_rfl
            _ ≤ sz.toRat.2 * (2 ^ 52 * 4) := Nat.mul_le_mul_left _ (by decide)
            _ = (sz.toRat.2 * 2 ^ 52) * 4 := by ac_rfl
        rw [hA]; exact Nat.lt_of_lt_of_le hmul hB
      have hexp : (-(ez + 3)).toNat + 2 = (128 - N1) + (ez + 3).toNat := by dsimp [ez]; omega
      have hmul2 := Nat.mul_lt_mul_of_pos_right hstep (Nat.two_pow_pos (-(ez + 3)).toNat)
      have hL : sz.toRat.1.natAbs * 7074237752028440 * 2 ^ (128 - N1) * 2 ^ (-(ez + 3)).toNat =
          (sz.toRat.1.natAbs * 7074237752028440 * 2 ^ (-(ez + 3)).toNat) * 2 ^ (128 - N1) := by ac_rfl
      have hR : sz.toRat.2 * 2 ^ 52 * 4 * 2 ^ (-(ez + 3)).toNat =
          (sz.toRat.2 * 2 ^ 52 * 2 ^ (ez + 3).toNat) * 2 ^ (128 - N1) := by
        have h4 : (4 : Nat) * 2 ^ (-(ez + 3)).toNat = 2 ^ (ez + 3).toNat * 2 ^ (128 - N1) := by
          rw [show (4 : Nat) = 2 ^ 2 by decide, Nat.mul_comm, ← Nat.pow_add, hexp, Nat.pow_add, Nat.mul_comm]
        calc
          sz.toRat.2 * 2 ^ 52 * 4 * 2 ^ (-(ez + 3)).toNat =
              sz.toRat.2 * 2 ^ 52 * (4 * 2 ^ (-(ez + 3)).toNat) := by ac_rfl
          _ = sz.toRat.2 * 2 ^ 52 * (2 ^ (ez + 3).toNat * 2 ^ (128 - N1)) := by rw [h4]
          _ = _ := by ac_rfl
      rw [hL, hR] at hmul2
      exact Nat.lt_of_mul_lt_mul_right hmul2
    have hyHi_err := round64_err_int _ (sz.toRat.2 * pio2PH.toRat.2) (sz.signbit != pio2PH.signbit)
      (ez + 3) (Nat.mul_pos hdsz (den_pos pio2PH pio2PH_props.1)) (by omega) (by omega) hszp_lt
    rw [← hyHi_rr] at hyHi_err
    have hyHi_fin : yHi.isfinite = true := hyHi_err.1
    have hdyHi := den_pos yHi hyHi_fin
    have hyHi_diff_sz : (yHi.toRat.1 * ((sz.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
        (sz.toRat.1 * pio2PH.toRat.1) * (yHi.toRat.2 : Int)).natAbs * 2 ^ (180 - N1) ≤
        sz.toRat.2 * pio2PH.toRat.2 * yHi.toRat.2 := by
      have h := hyHi_err.2
      have h1 : (54 - (ez + 3)).toNat = 180 - N1 := by dsimp [ez]; omega
      have h2 : (ez + 3 - 54).toNat = 0 := by dsimp [ez]; omega
      rw [h1, h2, Nat.pow_zero, Nat.mul_one] at h; exact h
    -- Combine `|yHi - sz * pio2PH| ≤ 2^(N1 - 180)` and `|sz - (zHi + zLo)| ≤ 2^(N1 - 182)` (`* pio2PH < 2^(N1 - 181)`):
    -- `|yHi - (zHi + zLo) * pio2PH| ≤ 2^(N1 - 179)`!
    have hyHi_diff_z : (yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
        (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int)).natAbs *
        2 ^ (179 - N1) ≤ zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 * yHi.toRat.2 := by
      have hid : (yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
          (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int)) *
          (sz.toRat.2 : Int) =
          (yHi.toRat.1 * ((sz.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
            (sz.toRat.1 * pio2PH.toRat.1) * (yHi.toRat.2 : Int)) * ((zHi.toRat.2 * zLo.toRat.2 : Nat) : Int) +
          (sz.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 : Nat) : Int) -
            (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * (sz.toRat.2 : Int)) *
            (pio2PH.toRat.1 * (yHi.toRat.2 : Int)) := by
        simp only [Int.natCast_mul, Int.sub_mul]
        have t1 : yHi.toRat.1 * ((zHi.toRat.2 : Int) * (zLo.toRat.2 : Int) * (pio2PH.toRat.2 : Int)) * (sz.toRat.2 : Int) =
            yHi.toRat.1 * ((sz.toRat.2 : Int) * (pio2PH.toRat.2 : Int)) * ((zHi.toRat.2 : Int) * (zLo.toRat.2 : Int)) := by ac_rfl
        have t2 : sz.toRat.1 * pio2PH.toRat.1 * (yHi.toRat.2 : Int) * ((zHi.toRat.2 : Int) * (zLo.toRat.2 : Int)) =
            sz.toRat.1 * ((zHi.toRat.2 : Int) * (zLo.toRat.2 : Int)) * (pio2PH.toRat.1 * (yHi.toRat.2 : Int)) := by ac_rfl
        have t3 : (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int) * (sz.toRat.2 : Int) =
            (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * (sz.toRat.2 : Int) * (pio2PH.toRat.1 * (yHi.toRat.2 : Int)) := by ac_rfl
        rw [t1, t2, t3]; omega
      have htri := Int.natAbs_add_le
        ((yHi.toRat.1 * ((sz.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
          (sz.toRat.1 * pio2PH.toRat.1) * (yHi.toRat.2 : Int)) * ((zHi.toRat.2 * zLo.toRat.2 : Nat) : Int))
        ((sz.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 : Nat) : Int) -
          (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * (sz.toRat.2 : Int)) *
          (pio2PH.toRat.1 * (yHi.toRat.2 : Int)))
      rw [← hid] at htri
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
      have h1 := Nat.mul_le_mul_right (2 ^ (180 - N1)) htri
      rw [Nat.add_mul] at h1
      have ha : (yHi.toRat.1 * ((sz.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
          (sz.toRat.1 * pio2PH.toRat.1) * (yHi.toRat.2 : Int)).natAbs * (zHi.toRat.2 * zLo.toRat.2) * 2 ^ (180 - N1) ≤
          (zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 * yHi.toRat.2) * sz.toRat.2 := by
        have h := Nat.mul_le_mul_right (zHi.toRat.2 * zLo.toRat.2) hyHi_diff_sz
        have hL : (yHi.toRat.1 * ((sz.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
            (sz.toRat.1 * pio2PH.toRat.1) * (yHi.toRat.2 : Int)).natAbs * (zHi.toRat.2 * zLo.toRat.2) * 2 ^ (180 - N1) =
            (yHi.toRat.1 * ((sz.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
            (sz.toRat.1 * pio2PH.toRat.1) * (yHi.toRat.2 : Int)).natAbs * 2 ^ (180 - N1) * (zHi.toRat.2 * zLo.toRat.2) := by ac_rfl
        have hR : sz.toRat.2 * pio2PH.toRat.2 * yHi.toRat.2 * (zHi.toRat.2 * zLo.toRat.2) =
            (zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 * yHi.toRat.2) * sz.toRat.2 := by ac_rfl
        rw [hL, ← hR]; exact h
      have hb : (sz.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 : Nat) : Int) -
          (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * (sz.toRat.2 : Int)).natAbs *
          (pio2PH.toRat.1.natAbs * yHi.toRat.2) * 2 ^ (180 - N1) ≤
          (zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 * yHi.toRat.2) * sz.toRat.2 := by
        have hp_le : pio2PH.toRat.1.natAbs ≤ 2 * pio2PH.toRat.2 := by rw [pio2PH_props.2.2]; decide
        have hmul := Nat.mul_le_mul_right (2 * pio2PH.toRat.2 * yHi.toRat.2) hsz_diff
        have hstep : (sz.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 : Nat) : Int) -
            (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * (sz.toRat.2 : Int)).natAbs *
            (pio2PH.toRat.1.natAbs * yHi.toRat.2) * 2 ^ (180 - N1) * 4 ≤
            (sz.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 : Nat) : Int) -
            (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * (sz.toRat.2 : Int)).natAbs *
            2 ^ (182 - N1) * (2 * pio2PH.toRat.2 * yHi.toRat.2) := by
          have hpow : 2 ^ (180 - N1) * 4 = 2 ^ (182 - N1) := by
            rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]; congr 1; omega
          have hA : (sz.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 : Nat) : Int) -
              (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * (sz.toRat.2 : Int)).natAbs *
              (pio2PH.toRat.1.natAbs * yHi.toRat.2) * 2 ^ (180 - N1) * 4 =
              pio2PH.toRat.1.natAbs * ((sz.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 : Nat) : Int) -
              (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * (sz.toRat.2 : Int)).natAbs *
              2 ^ (182 - N1) * yHi.toRat.2) := by rw [← hpow]; ac_rfl
          have hB : (sz.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 : Nat) : Int) -
              (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * (sz.toRat.2 : Int)).natAbs *
              2 ^ (182 - N1) * (2 * pio2PH.toRat.2 * yHi.toRat.2) =
              (2 * pio2PH.toRat.2) * ((sz.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 : Nat) : Int) -
              (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * (sz.toRat.2 : Int)).natAbs *
              2 ^ (182 - N1) * yHi.toRat.2) := by ac_rfl
          rw [hA, hB]; exact Nat.mul_le_mul_right _ hp_le
        have htot := Nat.le_trans hstep hmul
        have hR : zHi.toRat.2 * zLo.toRat.2 * sz.toRat.2 * (2 * pio2PH.toRat.2 * yHi.toRat.2) =
            (zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 * yHi.toRat.2) * sz.toRat.2 * 2 := by ac_rfl
        rw [hR] at htot; omega
      have hL : (yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
          (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int)).natAbs *
          sz.toRat.2 * 2 ^ (180 - N1) =
          ((yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
          (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int)).natAbs *
          2 ^ (179 - N1)) * (2 * sz.toRat.2) := by
        have hpow : 2 ^ (180 - N1) = 2 ^ (179 - N1) * 2 := by
          rw [← Nat.pow_succ]; congr 1; omega
        rw [hpow]; ac_rfl
      have hR : (zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 * yHi.toRat.2) * (2 * sz.toRat.2) =
          (zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 * yHi.toRat.2) * sz.toRat.2 +
          (zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 * yHi.toRat.2) * sz.toRat.2 := by
        rw [Nat.two_mul, Nat.mul_add]
      exact Nat.le_of_mul_le_mul_right (by rw [← hL, hR]; exact Nat.le_trans h1 (Nat.add_le_add ha hb)) (Nat.mul_pos (by decide) hdsz)
    -- Bound `|yHi| ≤ 7855 / 10000`
    have hyHi_le_7855 : yHi.toRat.1.natAbs * 10000 ≤ 7855 * yHi.toRat.2 := by
      have htri := Int.natAbs_add_le
        (yHi.toRat.1 * ((sz.toRat.2 * pio2PH.toRat.2 : Nat) : Int) - (sz.toRat.1 * pio2PH.toRat.1) * (yHi.toRat.2 : Int))
        ((sz.toRat.1 * pio2PH.toRat.1) * (yHi.toRat.2 : Int))
      rw [Int.sub_add_cancel] at htri
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
      rw [pio2PH_props.2.2] at htri hyHi_diff_sz; dsimp only at htri hyHi_diff_sz
      rw [show (7074237752028440 : Int).natAbs = 7074237752028440 by decide] at htri
      have he1 : (yHi.toRat.1 * ((sz.toRat.2 * 2 ^ 52 : Nat) : Int) -
          sz.toRat.1 * 7074237752028440 * (yHi.toRat.2 : Int)).natAbs * 10000 ≤ sz.toRat.2 * 2 ^ 52 * yHi.toRat.2 := by
        have hpow : 10000 ≤ 2 ^ (180 - N1) := Nat.le_trans (by decide : 10000 ≤ 2 ^ 52)
          (Nat.pow_le_pow_right (by decide) (by omega))
        exact Nat.le_trans (Nat.mul_le_mul_left _ hpow) hyHi_diff_sz
      have hszp : sz.toRat.1.natAbs * 7074237752028440 * yHi.toRat.2 * 10000 ≤ 7854 * (sz.toRat.2 * 2 ^ 52 * yHi.toRat.2) := by
        have h1 := Nat.mul_le_mul_right (7074237752028440 * 5000 * yHi.toRat.2) hsz_le_half
        have hL : sz.toRat.1.natAbs * 7074237752028440 * yHi.toRat.2 * 10000 =
            sz.toRat.1.natAbs * 2 * (7074237752028440 * 5000 * yHi.toRat.2) := by
          rw [show (10000 : Nat) = 2 * 5000 by decide]; ac_rfl
        have hR : sz.toRat.2 * (7074237752028440 * 5000 * yHi.toRat.2) ≤ 7854 * (sz.toRat.2 * 2 ^ 52 * yHi.toRat.2) := by
          have hnum : 7074237752028440 * 5000 ≤ 7854 * 2 ^ 52 := by decide
          have := Nat.mul_le_mul_right (sz.toRat.2 * yHi.toRat.2) hnum
          have hA : 7074237752028440 * 5000 * (sz.toRat.2 * yHi.toRat.2) =
              sz.toRat.2 * (7074237752028440 * 5000 * yHi.toRat.2) := by ac_rfl
          have hB : 7854 * 2 ^ 52 * (sz.toRat.2 * yHi.toRat.2) = 7854 * (sz.toRat.2 * 2 ^ 52 * yHi.toRat.2) := by ac_rfl
          rw [← hA, ← hB]; exact this
        rw [hL]; exact Nat.le_trans h1 hR
      have hm := Nat.mul_le_mul_right 10000 htri
      rw [Nat.add_mul] at hm
      have hL : yHi.toRat.1.natAbs * (sz.toRat.2 * 2 ^ 52) * 10000 =
          (yHi.toRat.1.natAbs * 10000) * (sz.toRat.2 * 2 ^ 52) := by ac_rfl
      have hR : (7855 * yHi.toRat.2) * (sz.toRat.2 * 2 ^ 52) =
          sz.toRat.2 * 2 ^ 52 * yHi.toRat.2 + 7854 * (sz.toRat.2 * 2 ^ 52 * yHi.toRat.2) := by
        rw [show (7855 : Nat) = 1 + 7854 by decide, Nat.add_mul, Nat.one_mul, Nat.add_mul]; ac_rfl
      exact Nat.le_of_mul_le_mul_right (by rw [← hL, hR]; exact Nat.le_trans hm (Nat.add_le_add he1 hszp)) (Nat.mul_pos hdsz (by decide))
    -- Lower bound `|yHi| ≥ 2^(N1 - 129)` AND same sign as `zHi`!
    have hyHi_lo_and_sgn : yHi.toRat.2 ≤ yHi.toRat.1.natAbs * 2 ^ (129 - N1) ∧
        ((0 ≤ zHi.toRat.1 ∧ 0 ≤ yHi.toRat.1) ∨ (zHi.toRat.1 ≤ 0 ∧ yHi.toRat.1 ≤ 0)) := by
      -- Since `|zHi + zLo| ≥ |zHi| ≥ 2^(N1 - 129)` and `pio2PH > 3/2`, `|(zHi + zLo)*pio2PH| ≥ (3/2)*2^(N1 - 129)`,
      -- while `|yHi - (zHi + zLo)*pio2PH| ≤ 2^(N1 - 179) ≤ (1/2) * 2^(N1 - 129)`!
      have hsum_lo : zHi.toRat.2 * zLo.toRat.2 ≤
          (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)).natAbs * 2 ^ (129 - N1) := by
        rw [hsum_abs_eq, Nat.add_mul]
        have h1 := Nat.mul_le_mul_right zLo.toRat.2 hzHi_lo
        have hA : zHi.toRat.1.natAbs * 2 ^ (129 - N1) * zLo.toRat.2 =
            zHi.toRat.1.natAbs * zLo.toRat.2 * 2 ^ (129 - N1) := by ac_rfl
        rw [hA] at h1; omega
      have hterm_lo : 3 * (zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 * yHi.toRat.2) ≤
          2 * ((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)).natAbs *
            pio2PH.toRat.1.natAbs * yHi.toRat.2 * 2 ^ (129 - N1)) := by
        have hp32 : 3 * pio2PH.toRat.2 ≤ 2 * pio2PH.toRat.1.natAbs := by rw [pio2PH_props.2.2]; decide
        have h1 := Nat.mul_le_mul hsum_lo hp32
        have h2 := Nat.mul_le_mul_right yHi.toRat.2 h1
        have hL : zHi.toRat.2 * zLo.toRat.2 * (3 * pio2PH.toRat.2) * yHi.toRat.2 =
            3 * (zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 * yHi.toRat.2) := by ac_rfl
        have hR : (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)).natAbs *
            2 ^ (129 - N1) * (2 * pio2PH.toRat.1.natAbs) * yHi.toRat.2 =
            2 * ((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)).natAbs *
            pio2PH.toRat.1.natAbs * yHi.toRat.2 * 2 ^ (129 - N1)) := by ac_rfl
        rw [hL, hR] at h2; exact h2
      have herr_small : 2 * ((yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
          (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int)).natAbs *
          2 ^ (129 - N1)) ≤ zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 * yHi.toRat.2 := by
        have hpow : 2 * 2 ^ (129 - N1) ≤ 2 ^ (179 - N1) := by
          rw [show (2 : Nat) * 2 ^ (129 - N1) = 2 ^ (130 - N1) by
            rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        have h1 := Nat.mul_le_mul_left (yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
          (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int)).natAbs hpow
        have hA : 2 * ((yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
            (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int)).natAbs *
            2 ^ (129 - N1)) =
            (yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
            (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int)).natAbs *
            (2 * 2 ^ (129 - N1)) := by ac_rfl
        rw [hA]; exact Nat.le_trans h1 hyHi_diff_z
      have hpos_den := Nat.mul_pos hdz12 (den_pos pio2PH pio2PH_props.1)
      have hpio_pos : 0 < pio2PH.toRat.1 := by rw [pio2PH_props.2.2]; decide
      constructor
      · have htri := Int.natAbs_add_le
          (yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int))
          (-((yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
            (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int))))
        rw [show yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) +
          -(yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
            (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int)) =
          (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int) by omega] at htri
        rw [Int.natAbs_neg] at htri
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
        have hm := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (2 ^ (129 - N1)) htri)
        rw [Nat.add_mul, Nat.mul_add] at hm
        have hL : yHi.toRat.2 * (zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2) =
            zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 * yHi.toRat.2 := by ac_rfl
        have hR : (yHi.toRat.1.natAbs * 2 ^ (129 - N1)) * (zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2) =
            yHi.toRat.1.natAbs * (zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2) * 2 ^ (129 - N1) := by ac_rfl
        exact Nat.le_of_mul_le_mul_right (by rw [hL, hR]; omega) hpos_den
      · rcases hz_samesign with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine Or.inl ⟨h1, ?_⟩
          have hsum_nn : 0 ≤ (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int) :=
            Int.mul_nonneg (Int.mul_nonneg (Int.add_nonneg (Int.mul_nonneg h1 (Int.natCast_nonneg _))
              (Int.mul_nonneg h2 (Int.natCast_nonneg _))) (Int.le_of_lt hpio_pos)) (Int.natCast_nonneg _)
          have hI1 := Int.ofNat_le.mpr hterm_lo
          have hI2 := Int.ofNat_le.mpr herr_small
          simp only [Int.natCast_mul] at hI1 hI2
          have habs1 : ((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)).natAbs : Int) *
              (pio2PH.toRat.1.natAbs : Int) * (yHi.toRat.2 : Int) =
              (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int) := by
            rw [Int.ofNat_natAbs_of_nonneg (Int.add_nonneg (Int.mul_nonneg h1 (Int.natCast_nonneg _))
              (Int.mul_nonneg h2 (Int.natCast_nonneg _))), Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hpio_pos)]
          rw [habs1] at hI1
          have hy_pos : 0 ≤ yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) * (2 ^ (129 - N1) : Nat) := by
            have hdiff_le : ((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int) -
                yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int)) * (2 ^ (129 - N1) : Nat) ≤
                ((yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
                (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int)).natAbs : Int) *
                (2 ^ (129 - N1) : Nat) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
            rw [Int.sub_mul] at hdiff_le
            simp only [Int.natCast_mul] at hdiff_le ⊢
            have : (0 : Int) ≤ (zHi.toRat.2 : Int) * (zLo.toRat.2 : Int) * (pio2PH.toRat.2 : Int) * (yHi.toRat.2 : Int) :=
              Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
            omega
          by_cases hy0 : 0 ≤ yHi.toRat.1
          · exact hy0
          · exfalso
            have hp : (0 : Int) < ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) * (2 ^ (129 - N1) : Nat) :=
              Int.mul_pos (Int.natCast_pos.mpr hpos_den) (Int.natCast_pos.mpr (Nat.two_pow_pos _))
            have := Int.mul_neg_of_neg_of_pos (show yHi.toRat.1 < 0 by omega) hp
            rw [← Int.mul_assoc] at this; omega
        · refine Or.inr ⟨h1, ?_⟩
          have hI1 := Int.ofNat_le.mpr hterm_lo
          have hI2 := Int.ofNat_le.mpr herr_small
          simp only [Int.natCast_mul] at hI1 hI2
          have habs1 : ((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)).natAbs : Int) *
              (pio2PH.toRat.1.natAbs : Int) * (yHi.toRat.2 : Int) =
              -((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int)) := by
            have hnp : zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int) ≤ 0 :=
              Int.add_nonpos (Int.mul_nonpos_of_nonpos_of_nonneg h1 (Int.natCast_nonneg _))
                (Int.mul_nonpos_of_nonpos_of_nonneg h2 (Int.natCast_nonneg _))
            rw [Int.ofNat_natAbs_of_nonpos hnp, Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hpio_pos)]
            simp only [Int.neg_mul]
          rw [habs1] at hI1
          simp only [Int.neg_mul, Int.mul_neg] at hI1
          have hy_np : yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) * (2 ^ (129 - N1) : Nat) ≤ 0 := by
            have hdiff_le : (yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
                (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int)) *
                (2 ^ (129 - N1) : Nat) ≤
                ((yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
                (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int)).natAbs : Int) *
                (2 ^ (129 - N1) : Nat) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
            rw [Int.sub_mul] at hdiff_le
            simp only [Int.natCast_mul] at hdiff_le ⊢
            have : (0 : Int) ≤ (zHi.toRat.2 : Int) * (zLo.toRat.2 : Int) * (pio2PH.toRat.2 : Int) * (yHi.toRat.2 : Int) :=
              Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
            omega
          by_cases hy0 : yHi.toRat.1 ≤ 0
          · exact hy0
          · exfalso
            have hp : (0 : Int) < ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) * (2 ^ (129 - N1) : Nat) :=
              Int.mul_pos (Int.natCast_pos.mpr hpos_den) (Int.natCast_pos.mpr (Nat.two_pow_pos _))
            have := Int.mul_pos (show 0 < yHi.toRat.1 by omega) hp
            rw [← Int.mul_assoc] at this; omega
    have hyHi_ne0 : yHi.toRat.1 ≠ 0 := by
      intro h0; have h := hyHi_lo_and_sgn.1; rw [h0] at h; simp at h; omega
    -- Step 3: `p1 = mul_float zHi pio2HiPH` is 100% EXACT (`q1 * 52707179 < 2^52`)!
    let p1 := mul_float zHi pio2HiPH
    have hp1_exact : p1.isfinite = true ∧
        p1.toRat.1 * ((zHi.toRat.2 * pio2HiPH.toRat.2 : Nat) : Int) =
          (zHi.toRat.1 * pio2HiPH.toRat.1) * (p1.toRat.2 : Int) := by
      rw [show p1 = Fl.roundRat (zHi.toRat.1 * pio2HiPH.toRat.1) (zHi.toRat.2 * pio2HiPH.toRat.2)
          (zHi.signbit != pio2HiPH.signbit) from mul_float_eq zHi pio2HiPH hzHi_fin pio2HiPH_props.1]
      have hm_lt : q1 * 52707179 < 2 ^ 53 :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hq1_hi (by decide)) (by decide)
      apply round64_dyadic_exact _ _ _ s (q1 * 52707179) ((N1 : Int) - 179)
        (Nat.mul_pos hdz1 (den_pos pio2HiPH pio2HiPH_props.1)) hm_lt (by omega) (by omega)
      have hto0 : ((N1 : Int) - 179).toNat = 0 := by omega
      have htoN : (-((N1 : Int) - 179)).toNat = 179 - N1 := by omega
      rw [hto0, htoN, Nat.pow_zero, Int.natCast_one, Int.mul_one, pio2HiPH_props.2.2]
      dsimp only
      have hpow : (2 : Nat) ^ (179 - N1) = 2 ^ (154 - N1) * 2 ^ 25 := by
        rw [← Nat.pow_add]; congr 1; omega
      have hhi : (7074237814669312 : Int) = 52707179 * (2 ^ 27 : Nat) := by decide
      have hsm : signedMantissa s (q1 * 52707179) = signedMantissa s q1 * 52707179 := by
        cases s <;> simp [signedMantissa, Int.natCast_mul, Int.neg_mul]
      rw [hpow, hhi, hsm, Int.natCast_mul, Int.natCast_mul]
      calc
        zHi.toRat.1 * (52707179 * (2 ^ 27 : Nat)) * ((2 ^ (154 - N1) : Nat) * (2 ^ 25 : Nat)) =
            (zHi.toRat.1 * (2 ^ (154 - N1) : Nat)) * (52707179 * ((2 ^ 27 : Nat) * (2 ^ 25 : Nat))) := by ac_rfl
        _ = (signedMantissa s q1 * (zHi.toRat.2 : Int)) * (52707179 * (2 ^ 52 : Nat)) := by
            rw [hzHi_q1, show ((2 ^ 27 : Nat) : Int) * (2 ^ 25 : Nat) = (2 ^ 52 : Nat) by decide]
        _ = signedMantissa s q1 * 52707179 * ((zHi.toRat.2 : Int) * (2 ^ 52 : Nat)) := by ac_rfl
    have hp1_fin := hp1_exact.1
    have hdp1 := den_pos p1 hp1_fin
    -- Step 4: `d1 = sub_float p1 yHi` is 100% EXACT by Sterbenz (`|p1 - yHi| < 2^(N1 - 151) < |p1|/2, |yHi|/2`)!
    -- First bound `|p1 - yHi| < 2^(N1 - 151)`:
    have hp1_yHi_diff : (p1.toRat.1 * (yHi.toRat.2 : Int) - yHi.toRat.1 * (p1.toRat.2 : Int)).natAbs *
        2 ^ (151 - N1) < p1.toRat.2 * yHi.toRat.2 := by
      -- `p1 - yHi = zHi * (pio2Hi - pio2) - zLo * pio2 + ((zHi + zLo)*pio2 - yHi)`
      -- `|zHi * (pio2Hi - pio2)| < 2^(N1 - 128) * 2^(-26) = 2^(N1 - 154)`
      -- `|zLo * pio2| < 2^(N1 - 153) * 2 = 2^(N1 - 152)`
      -- `|(zHi + zLo)*pio2 - yHi| ≤ 2^(N1 - 179)`
      -- Total `< 2^(N1 - 154) + 2^(N1 - 152) + 2^(N1 - 179) < 2^(N1 - 151)`!
      have hid : (p1.toRat.1 * (yHi.toRat.2 : Int) - yHi.toRat.1 * (p1.toRat.2 : Int)) *
          ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) =
          (zHi.toRat.1 * (pio2HiPH.toRat.1 - pio2PH.toRat.1) * ((zLo.toRat.2 * yHi.toRat.2 : Nat) : Int) -
            zLo.toRat.1 * pio2PH.toRat.1 * ((zHi.toRat.2 * yHi.toRat.2 : Nat) : Int) -
            (yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
              (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int))) *
            (p1.toRat.2 : Int) := by
        have hden_eq : pio2HiPH.toRat.2 = pio2PH.toRat.2 := by rw [pio2HiPH_props.2.2, pio2PH_props.2.2]
        have hp1e := hp1_exact.2
        rw [hden_eq] at hp1e
        simp only [Int.natCast_mul] at hp1e ⊢
        have hmul := congrArg (fun v => v * ((zLo.toRat.2 : Int) * (yHi.toRat.2 : Int))) hp1e
        simp only [Int.sub_mul, Int.mul_sub, Int.add_mul] at hmul ⊢
        have a1 : p1.toRat.1 * (yHi.toRat.2 : Int) * ((zHi.toRat.2 : Int) * (zLo.toRat.2 : Int) * (pio2PH.toRat.2 : Int)) =
            p1.toRat.1 * ((zHi.toRat.2 : Int) * (pio2PH.toRat.2 : Int)) * ((zLo.toRat.2 : Int) * (yHi.toRat.2 : Int)) := by ac_rfl
        have a2 : zHi.toRat.1 * pio2HiPH.toRat.1 * (p1.toRat.2 : Int) * ((zLo.toRat.2 : Int) * (yHi.toRat.2 : Int)) =
            zHi.toRat.1 * pio2HiPH.toRat.1 * ((zLo.toRat.2 : Int) * (yHi.toRat.2 : Int)) * (p1.toRat.2 : Int) := by ac_rfl
        have a3 : zHi.toRat.1 * pio2PH.toRat.1 * ((zLo.toRat.2 : Int) * (yHi.toRat.2 : Int)) * (p1.toRat.2 : Int) =
            zHi.toRat.1 * (zLo.toRat.2 : Int) * pio2PH.toRat.1 * (yHi.toRat.2 : Int) * (p1.toRat.2 : Int) := by ac_rfl
        have a4 : zLo.toRat.1 * pio2PH.toRat.1 * ((zHi.toRat.2 : Int) * (yHi.toRat.2 : Int)) * (p1.toRat.2 : Int) =
            zLo.toRat.1 * (zHi.toRat.2 : Int) * pio2PH.toRat.1 * (yHi.toRat.2 : Int) * (p1.toRat.2 : Int) := by ac_rfl
        have a5 : yHi.toRat.1 * (p1.toRat.2 : Int) * ((zHi.toRat.2 : Int) * (zLo.toRat.2 : Int) * (pio2PH.toRat.2 : Int)) =
            yHi.toRat.1 * ((zHi.toRat.2 : Int) * (zLo.toRat.2 : Int) * (pio2PH.toRat.2 : Int)) * (p1.toRat.2 : Int) := by ac_rfl
        rw [a1, hmul, a2, a3, a4, a5]; omega
      have htri1 := Int.natAbs_sub_le
        (zHi.toRat.1 * (pio2HiPH.toRat.1 - pio2PH.toRat.1) * ((zLo.toRat.2 * yHi.toRat.2 : Nat) : Int) -
          zLo.toRat.1 * pio2PH.toRat.1 * ((zHi.toRat.2 * yHi.toRat.2 : Nat) : Int))
        (yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
          (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int))
      have htri2 := Int.natAbs_sub_le
        (zHi.toRat.1 * (pio2HiPH.toRat.1 - pio2PH.toRat.1) * ((zLo.toRat.2 * yHi.toRat.2 : Nat) : Int))
        (zLo.toRat.1 * pio2PH.toRat.1 * ((zHi.toRat.2 * yHi.toRat.2 : Nat) : Int))
      have htri := Nat.le_trans htri1 (Nat.add_le_add_right htri2 _)
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
      have hha := congrArg Int.natAbs hid
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at hha
      -- Bound each of the 3 terms times `2^(151 - N1)` as `< (1/4 + 1/2 + 1/4) * D`!
      have ht1 : zHi.toRat.1.natAbs * (pio2HiPH.toRat.1 - pio2PH.toRat.1).natAbs * (zLo.toRat.2 * yHi.toRat.2) *
          2 ^ (151 - N1) * 4 < zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 * yHi.toRat.2 := by
        have hd_lt : (pio2HiPH.toRat.1 - pio2PH.toRat.1).natAbs * 2 ^ 25 < pio2PH.toRat.2 := by
          rw [pio2HiPH_props.2.2, pio2PH_props.2.2]; decide
        have h1 := Nat.mul_lt_mul_of_pos_right hzHi_hi (Nat.mul_pos hdz2 hdyHi)
        have h2 := Nat.mul_lt_mul_of_pos_right hd_lt (Nat.mul_pos hdz1 (Nat.mul_pos hdz2 hdyHi))
        have hstep : zHi.toRat.1.natAbs * (pio2HiPH.toRat.1 - pio2PH.toRat.1).natAbs * (zLo.toRat.2 * yHi.toRat.2) *
            2 ^ (151 - N1) * 4 ≤
            (zHi.toRat.1.natAbs * 2 ^ (128 - N1)) * ((pio2HiPH.toRat.1 - pio2PH.toRat.1).natAbs * 2 ^ 25) * (zLo.toRat.2 * yHi.toRat.2) := by
          have hpow : 2 ^ (151 - N1) * 4 = 2 ^ (128 - N1) * 2 ^ 25 := by
            rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
          have : zHi.toRat.1.natAbs * (pio2HiPH.toRat.1 - pio2PH.toRat.1).natAbs * (zLo.toRat.2 * yHi.toRat.2) *
              (2 ^ (151 - N1) * 4) =
              (zHi.toRat.1.natAbs * 2 ^ (128 - N1)) * ((pio2HiPH.toRat.1 - pio2PH.toRat.1).natAbs * 2 ^ 25) * (zLo.toRat.2 * yHi.toRat.2) := by
            rw [hpow]; ac_rfl
          rw [Nat.mul_assoc, this]; exact Nat.le_refl _
        have h3 : (zHi.toRat.1.natAbs * 2 ^ (128 - N1)) * ((pio2HiPH.toRat.1 - pio2PH.toRat.1).natAbs * 2 ^ 25) <
            zHi.toRat.2 * pio2PH.toRat.2 :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hzHi_hi))
            (Nat.mul_lt_mul_of_pos_left hd_lt hdz1)
        have h4 := Nat.mul_lt_mul_of_pos_right h3 (Nat.mul_pos hdz2 hdyHi)
        have hR : zHi.toRat.2 * pio2PH.toRat.2 * (zLo.toRat.2 * yHi.toRat.2) =
            zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 * yHi.toRat.2 := by ac_rfl
        rw [hR] at h4; exact Nat.lt_of_le_of_lt hstep h4
      have ht2 : zLo.toRat.1.natAbs * pio2PH.toRat.1.natAbs * (zHi.toRat.2 * yHi.toRat.2) *
          2 ^ (151 - N1) * 2 < zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 * yHi.toRat.2 := by
        have hp_le : pio2PH.toRat.1.natAbs ≤ 2 * pio2PH.toRat.2 := by rw [pio2PH_props.2.2]; decide
        have hpow : 2 ^ (151 - N1) * 2 * 2 = 2 ^ (153 - N1) := by
          rw [Nat.mul_assoc, show (2 : Nat) * 2 = 2 ^ 2 by decide, ← Nat.pow_add]; congr 1; omega
        have hstep := Nat.mul_lt_mul_of_pos_right hzLo_hi (Nat.mul_pos (den_pos pio2PH pio2PH_props.1) (Nat.mul_pos hdz1 hdyHi))
        have h1 : zLo.toRat.1.natAbs * pio2PH.toRat.1.natAbs * (zHi.toRat.2 * yHi.toRat.2) * 2 ^ (151 - N1) * 2 ≤
            zLo.toRat.1.natAbs * 2 ^ (153 - N1) * (pio2PH.toRat.2 * (zHi.toRat.2 * yHi.toRat.2)) := by
          have hA : zLo.toRat.1.natAbs * pio2PH.toRat.1.natAbs * (zHi.toRat.2 * yHi.toRat.2) * 2 ^ (151 - N1) * 2 =
              pio2PH.toRat.1.natAbs * (zLo.toRat.1.natAbs * (zHi.toRat.2 * yHi.toRat.2) * 2 ^ (151 - N1) * 2) := by ac_rfl
          have hB : zLo.toRat.1.natAbs * 2 ^ (153 - N1) * (pio2PH.toRat.2 * (zHi.toRat.2 * yHi.toRat.2)) =
              (2 * pio2PH.toRat.2) * (zLo.toRat.1.natAbs * (zHi.toRat.2 * yHi.toRat.2) * 2 ^ (151 - N1) * 2) := by
            rw [← hpow]; ac_rfl
          rw [hA, hB]; exact Nat.mul_le_mul_right _ hp_le
        have hR : zLo.toRat.2 * (pio2PH.toRat.2 * (zHi.toRat.2 * yHi.toRat.2)) =
            zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 * yHi.toRat.2 := by ac_rfl
        rw [hR] at hstep; exact Nat.lt_of_le_of_lt h1 hstep
      have ht3 : (yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
          (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int)).natAbs *
          2 ^ (151 - N1) * 4 ≤ zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 * yHi.toRat.2 := by
        have hpow : 2 ^ (151 - N1) * 4 ≤ 2 ^ (179 - N1) := by
          rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.mul_assoc]; exact Nat.le_trans (Nat.mul_le_mul_left _ hpow) hyHi_diff_z
      have hm := Nat.mul_le_mul_right (2 ^ (151 - N1) * 4) htri
      rw [Nat.add_mul, Nat.add_mul] at hm
      have hcomb : (zHi.toRat.1 * (pio2HiPH.toRat.1 - pio2PH.toRat.1) * ((zLo.toRat.2 * yHi.toRat.2 : Nat) : Int) -
          zLo.toRat.1 * pio2PH.toRat.1 * ((zHi.toRat.2 * yHi.toRat.2 : Nat) : Int) -
          (yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
            (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int))).natAbs *
          2 ^ (151 - N1) < zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 * yHi.toRat.2 := by
        have hlt4 : (zHi.toRat.1 * (pio2HiPH.toRat.1 - pio2PH.toRat.1) * ((zLo.toRat.2 * yHi.toRat.2 : Nat) : Int) -
            zLo.toRat.1 * pio2PH.toRat.1 * ((zHi.toRat.2 * yHi.toRat.2 : Nat) : Int) -
            (yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
              (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int))).natAbs *
            2 ^ (151 - N1) * 4 < (zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 * yHi.toRat.2) * 4 := by
          rw [← Nat.mul_assoc _ (2 ^ (151 - N1)) 4, ← Nat.mul_assoc _ (2 ^ (151 - N1)) 4,
            ← Nat.mul_assoc _ (2 ^ (151 - N1)) 4, ← Nat.mul_assoc _ (2 ^ (151 - N1)) 4] at hm
          have ht2' : zLo.toRat.1.natAbs * pio2PH.toRat.1.natAbs * (zHi.toRat.2 * yHi.toRat.2) * 2 ^ (151 - N1) * 4 <
              (zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 * yHi.toRat.2) * 2 := by
            have := Nat.mul_lt_mul_of_pos_right ht2 (by decide : 0 < 2)
            rw [Nat.mul_assoc _ 2 2, show (2 : Nat) * 2 = 4 by decide] at this; exact this
          omega
        exact Nat.lt_of_mul_lt_mul_right hlt4
      have hm2 := Nat.mul_lt_mul_of_pos_right hcomb hdp1
      have hL : (p1.toRat.1 * (yHi.toRat.2 : Int) - yHi.toRat.1 * (p1.toRat.2 : Int)).natAbs * 2 ^ (151 - N1) *
          (zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2) =
          (zHi.toRat.1 * (pio2HiPH.toRat.1 - pio2PH.toRat.1) * ((zLo.toRat.2 * yHi.toRat.2 : Nat) : Int) -
            zLo.toRat.1 * pio2PH.toRat.1 * ((zHi.toRat.2 * yHi.toRat.2 : Nat) : Int) -
            (yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
              (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int))).natAbs *
            2 ^ (151 - N1) * p1.toRat.2 := by
        calc
          _ = ((p1.toRat.1 * (yHi.toRat.2 : Int) - yHi.toRat.1 * (p1.toRat.2 : Int)).natAbs *
              (zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2)) * 2 ^ (151 - N1) := by ac_rfl
          _ = _ := by rw [hha]; ac_rfl
      have hR : p1.toRat.2 * yHi.toRat.2 * (zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2) =
          zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 * yHi.toRat.2 * p1.toRat.2 := by ac_rfl
      exact Nat.lt_of_mul_lt_mul_right (by rw [hL, hR]; exact hm2)
    -- Apply `sterbenz_sub_exact` to `d1 = sub_float p1 yHi`!
    let d1 := sub_float p1 yHi
    have hd1_exact : d1.isfinite = true ∧
        d1.toRat.1 * ((p1.toRat.2 * yHi.toRat.2 : Nat) : Int) =
          (p1.toRat.1 * (yHi.toRat.2 : Int) - yHi.toRat.1 * (p1.toRat.2 : Int)) * (d1.toRat.2 : Int) := by
      have hp1_sgn : (0 ≤ zHi.toRat.1 → 0 ≤ p1.toRat.1) ∧ (zHi.toRat.1 ≤ 0 → p1.toRat.1 ≤ 0) := by
        have hpos_d := Int.natCast_pos.mpr (Nat.mul_pos hdz1 (den_pos pio2HiPH pio2HiPH_props.1))
        have hpos_p : 0 < pio2HiPH.toRat.1 := by rw [pio2HiPH_props.2.2]; decide
        constructor <;> intro hz
        · have h1 : 0 ≤ (zHi.toRat.1 * pio2HiPH.toRat.1) * (p1.toRat.2 : Int) :=
            Int.mul_nonneg (Int.mul_nonneg hz (Int.le_of_lt hpos_p)) (Int.natCast_nonneg _)
          rw [← hp1_exact.2] at h1
          by_cases hp : 0 ≤ p1.toRat.1
          · exact hp
          · exfalso; have := Int.mul_neg_of_neg_of_pos (show p1.toRat.1 < 0 by omega) hpos_d; omega
        · have h1 : (zHi.toRat.1 * pio2HiPH.toRat.1) * (p1.toRat.2 : Int) ≤ 0 :=
            Int.mul_nonpos_of_nonpos_of_nonneg (Int.mul_nonpos_of_nonpos_of_nonneg hz (Int.le_of_lt hpos_p)) (Int.natCast_nonneg _)
          rw [← hp1_exact.2] at h1
          by_cases hp : p1.toRat.1 ≤ 0
          · exact hp
          · exfalso; have := Int.mul_pos (show 0 < p1.toRat.1 by omega) hpos_d; omega
      have hss : (0 ≤ p1.toRat.1 ∧ 0 ≤ yHi.toRat.1) ∨ (p1.toRat.1 ≤ 0 ∧ yHi.toRat.1 ≤ 0) := by
        rcases hyHi_lo_and_sgn.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hp1_sgn.1 h1, h2⟩
        · exact Or.inr ⟨hp1_sgn.2 h1, h2⟩
      have hdiff_small : (p1.toRat.1 * (yHi.toRat.2 : Int) - yHi.toRat.1 * (p1.toRat.2 : Int)).natAbs *
          2 ^ (129 - N1) * 2 ≤ p1.toRat.2 * yHi.toRat.2 := by
        have hpow : 2 ^ (129 - N1) * 2 ≤ 2 ^ (151 - N1) := by
          rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.mul_assoc]; exact Nat.le_trans (Nat.mul_le_mul_left _ hpow) (Nat.le_of_lt hp1_yHi_diff)
      have hdiff_le_yHi : (p1.toRat.1 * (yHi.toRat.2 : Int) - yHi.toRat.1 * (p1.toRat.2 : Int)).natAbs ≤
          yHi.toRat.1.natAbs * p1.toRat.2 := by
        have h1 := Nat.mul_le_mul_left p1.toRat.2 hyHi_lo_and_sgn.1
        have hA : p1.toRat.2 * (yHi.toRat.1.natAbs * 2 ^ (129 - N1)) =
            (yHi.toRat.1.natAbs * p1.toRat.2) * 2 ^ (129 - N1) := by ac_rfl
        rw [hA] at h1
        exact Nat.le_of_mul_le_mul_right (by omega) (Nat.two_pow_pos (129 - N1))
      have hdiff_le_p1 : (p1.toRat.1 * (yHi.toRat.2 : Int) - yHi.toRat.1 * (p1.toRat.2 : Int)).natAbs ≤
          p1.toRat.1.natAbs * yHi.toRat.2 := by
        -- `|p1| = |zHi| * pio2Hi ≥ 2^(N1 - 129)`
        have hp1_lo : p1.toRat.2 ≤ p1.toRat.1.natAbs * 2 ^ (129 - N1) := by
          have ha := congrArg Int.natAbs hp1_exact.2
          simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha
          have hp_ge1 : pio2HiPH.toRat.2 ≤ pio2HiPH.toRat.1.natAbs := by rw [pio2HiPH_props.2.2]; decide
          have h1 := Nat.mul_le_mul hzHi_lo hp_ge1
          have h2 := Nat.mul_le_mul_right p1.toRat.2 h1
          have hR : zHi.toRat.1.natAbs * 2 ^ (129 - N1) * pio2HiPH.toRat.1.natAbs * p1.toRat.2 =
              (p1.toRat.1.natAbs * 2 ^ (129 - N1)) * (zHi.toRat.2 * pio2HiPH.toRat.2) := by
            calc
              _ = (zHi.toRat.1.natAbs * pio2HiPH.toRat.1.natAbs * p1.toRat.2) * 2 ^ (129 - N1) := by ac_rfl
              _ = _ := by rw [← ha]; ac_rfl
          have hL : zHi.toRat.2 * pio2HiPH.toRat.2 * p1.toRat.2 = p1.toRat.2 * (zHi.toRat.2 * pio2HiPH.toRat.2) := by ac_rfl
          exact Nat.le_of_mul_le_mul_right (by rw [← hL, ← hR]; exact h2)
            (Nat.mul_pos hdz1 (den_pos pio2HiPH pio2HiPH_props.1))
        have h1 := Nat.mul_le_mul_right yHi.toRat.2 hp1_lo
        have hA : p1.toRat.1.natAbs * 2 ^ (129 - N1) * yHi.toRat.2 =
            (p1.toRat.1.natAbs * yHi.toRat.2) * 2 ^ (129 - N1) := by ac_rfl
        rw [hA] at h1
        exact Nat.le_of_mul_le_mul_right (by omega) (Nat.two_pow_pos (129 - N1))
      have habs_sub : (p1.toRat.1 * (yHi.toRat.2 : Int) - yHi.toRat.1 * (p1.toRat.2 : Int)).natAbs =
          if p1.toRat.1.natAbs * yHi.toRat.2 ≥ yHi.toRat.1.natAbs * p1.toRat.2 then
            p1.toRat.1.natAbs * yHi.toRat.2 - yHi.toRat.1.natAbs * p1.toRat.2
          else yHi.toRat.1.natAbs * p1.toRat.2 - p1.toRat.1.natAbs * yHi.toRat.2 := by
        rcases hss with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have a1 : p1.toRat.1 * (yHi.toRat.2 : Int) = ((p1.toRat.1.natAbs * yHi.toRat.2 : Nat) : Int) := by
            rw [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg h1]
          have a2 : yHi.toRat.1 * (p1.toRat.2 : Int) = ((yHi.toRat.1.natAbs * p1.toRat.2 : Nat) : Int) := by
            rw [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg h2]
          rw [a1, a2]; split <;> omega
        · have a1 : p1.toRat.1 * (yHi.toRat.2 : Int) = -((p1.toRat.1.natAbs * yHi.toRat.2 : Nat) : Int) := by
            rw [Int.natCast_mul, Int.ofNat_natAbs_of_nonpos h1, Int.neg_mul, Int.neg_neg]
          have a2 : yHi.toRat.1 * (p1.toRat.2 : Int) = -((yHi.toRat.1.natAbs * p1.toRat.2 : Nat) : Int) := by
            rw [Int.natCast_mul, Int.ofNat_natAbs_of_nonpos h2, Int.neg_mul, Int.neg_neg]
          rw [a1, a2]; split <;> omega
      apply sterbenz_sub_exact p1 yHi hp1_fin hyHi_fin hss
      · rw [Nat.mul_assoc]; rw [habs_sub] at hdiff_le_p1; split at hdiff_le_p1 <;> omega
      · rw [Nat.mul_assoc]; rw [habs_sub] at hdiff_le_yHi; split at hdiff_le_yHi <;> omega
    have hd1_fin := hd1_exact.1
    have hdd1 := den_pos d1 hd1_fin
    -- `|d1| < 2^(N1 - 151)`
    have hd1_hi : d1.toRat.1.natAbs * 2 ^ (151 - N1) < d1.toRat.2 := by
      have ha := congrArg Int.natAbs hd1_exact.2
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha
      have h1 := Nat.mul_lt_mul_of_pos_right hp1_yHi_diff hdd1
      have hL : d1.toRat.1.natAbs * 2 ^ (151 - N1) * (p1.toRat.2 * yHi.toRat.2) =
          (p1.toRat.1 * (yHi.toRat.2 : Int) - yHi.toRat.1 * (p1.toRat.2 : Int)).natAbs * 2 ^ (151 - N1) * d1.toRat.2 := by
        calc
          _ = (d1.toRat.1.natAbs * (p1.toRat.2 * yHi.toRat.2)) * 2 ^ (151 - N1) := by ac_rfl
          _ = _ := by rw [ha]; ac_rfl
      have hR : d1.toRat.2 * (p1.toRat.2 * yHi.toRat.2) = p1.toRat.2 * yHi.toRat.2 * d1.toRat.2 := by ac_rfl
      exact Nat.lt_of_mul_lt_mul_right (by rw [hL, hR]; exact h1)
    -- Step 5: `p2 = mul_float zHi pio2LoPH`, `p3 = mul_float zLo pio2HiPH`, `p4 = mul_float zLo pio2LoPH`
    let p2 := mul_float zHi pio2LoPH
    let p3 := mul_float zLo pio2HiPH
    let p4 := mul_float zLo pio2LoPH
    have hp2_cap : (zHi.toRat.1 * pio2LoPH.toRat.1).natAbs * 2 ^ (154 - N1) < zHi.toRat.2 * pio2LoPH.toRat.2 := by
      rw [Int.natAbs_mul]
      have hpl : pio2LoPH.toRat.1.natAbs * 2 ^ 26 < pio2LoPH.toRat.2 := by rw [pio2LoPH_props.2.2]; decide
      have h : (zHi.toRat.1.natAbs * 2 ^ (128 - N1)) * (pio2LoPH.toRat.1.natAbs * 2 ^ 26) <
          zHi.toRat.2 * pio2LoPH.toRat.2 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hzHi_hi))
          (Nat.mul_lt_mul_of_pos_left hpl hdz1)
      have hL : zHi.toRat.1.natAbs * pio2LoPH.toRat.1.natAbs * 2 ^ (154 - N1) =
          (zHi.toRat.1.natAbs * 2 ^ (128 - N1)) * (pio2LoPH.toRat.1.natAbs * 2 ^ 26) := by
        have hp : 2 ^ (154 - N1) = 2 ^ (128 - N1) * 2 ^ 26 := by rw [← Nat.pow_add]; congr 1; omega
        rw [hp]; ac_rfl
      rw [hL]; exact h
    have hp2_err := round64_err_int _ (zHi.toRat.2 * pio2LoPH.toRat.2) (zHi.signbit != pio2LoPH.signbit)
      (ez - 25) (Nat.mul_pos hdz1 (den_pos pio2LoPH pio2LoPH_props.1)) (by omega) (by omega) (by
        rw [show (-(ez - 25)).toNat = 154 - N1 by dsimp [ez]; omega,
            show (ez - 25).toNat = 0 by dsimp [ez]; omega, Nat.pow_zero, Nat.mul_one]; exact hp2_cap)
    rw [← mul_float_eq zHi pio2LoPH hzHi_fin pio2LoPH_props.1] at hp2_err
    have hp2_fin := hp2_err.1
    have hdp2 := den_pos p2 hp2_fin
    have hp2_diff : (p2.toRat.1 * ((zHi.toRat.2 * pio2LoPH.toRat.2 : Nat) : Int) -
        (zHi.toRat.1 * pio2LoPH.toRat.1) * (p2.toRat.2 : Int)).natAbs * 2 ^ (208 - N1) ≤
        zHi.toRat.2 * pio2LoPH.toRat.2 * p2.toRat.2 := by
      have h := hp2_err.2
      rw [show (54 - (ez - 25)).toNat = 208 - N1 by dsimp [ez]; omega,
          show (ez - 25 - 54).toNat = 0 by dsimp [ez]; omega, Nat.pow_zero, Nat.mul_one] at h; exact h
    have hp3_cap : (zLo.toRat.1 * pio2HiPH.toRat.1).natAbs * 2 ^ (152 - N1) < zLo.toRat.2 * pio2HiPH.toRat.2 := by
      rw [Int.natAbs_mul]
      have hph : pio2HiPH.toRat.1.natAbs ≤ 2 * pio2HiPH.toRat.2 := by rw [pio2HiPH_props.2.2]; decide
      have h1 := Nat.mul_lt_mul_of_pos_right hzLo_hi (den_pos pio2HiPH pio2HiPH_props.1)
      have h2 : zLo.toRat.1.natAbs * pio2HiPH.toRat.1.natAbs * 2 ^ (152 - N1) ≤
          zLo.toRat.1.natAbs * 2 ^ (153 - N1) * pio2HiPH.toRat.2 := by
        have hp : 2 * 2 ^ (152 - N1) = 2 ^ (153 - N1) := by
          rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
        have hA : zLo.toRat.1.natAbs * pio2HiPH.toRat.1.natAbs * 2 ^ (152 - N1) =
            pio2HiPH.toRat.1.natAbs * (zLo.toRat.1.natAbs * 2 ^ (152 - N1)) := by ac_rfl
        have hB : zLo.toRat.1.natAbs * 2 ^ (153 - N1) * pio2HiPH.toRat.2 =
            (2 * pio2HiPH.toRat.2) * (zLo.toRat.1.natAbs * 2 ^ (152 - N1)) := by rw [← hp]; ac_rfl
        rw [hA, hB]; exact Nat.mul_le_mul_right _ hph
      exact Nat.lt_of_le_of_lt h2 h1
    have hp3_err := round64_err_int _ (zLo.toRat.2 * pio2HiPH.toRat.2) (zLo.signbit != pio2HiPH.signbit)
      (ez - 23) (Nat.mul_pos hdz2 (den_pos pio2HiPH pio2HiPH_props.1)) (by omega) (by omega) (by
        rw [show (-(ez - 23)).toNat = 152 - N1 by dsimp [ez]; omega,
            show (ez - 23).toNat = 0 by dsimp [ez]; omega, Nat.pow_zero, Nat.mul_one]; exact hp3_cap)
    rw [← mul_float_eq zLo pio2HiPH hzLo_fin pio2HiPH_props.1] at hp3_err
    have hp3_fin := hp3_err.1
    have hdp3 := den_pos p3 hp3_fin
    have hp3_diff : (p3.toRat.1 * ((zLo.toRat.2 * pio2HiPH.toRat.2 : Nat) : Int) -
        (zLo.toRat.1 * pio2HiPH.toRat.1) * (p3.toRat.2 : Int)).natAbs * 2 ^ (206 - N1) ≤
        zLo.toRat.2 * pio2HiPH.toRat.2 * p3.toRat.2 := by
      have h := hp3_err.2
      rw [show (54 - (ez - 23)).toNat = 206 - N1 by dsimp [ez]; omega,
          show (ez - 23 - 54).toNat = 0 by dsimp [ez]; omega, Nat.pow_zero, Nat.mul_one] at h; exact h
    have hp4_cap : (zLo.toRat.1 * pio2LoPH.toRat.1).natAbs * 2 ^ (179 - N1) < zLo.toRat.2 * pio2LoPH.toRat.2 := by
      rw [Int.natAbs_mul]
      have hpl : pio2LoPH.toRat.1.natAbs * 2 ^ 26 < pio2LoPH.toRat.2 := by rw [pio2LoPH_props.2.2]; decide
      have h : (zLo.toRat.1.natAbs * 2 ^ (153 - N1)) * (pio2LoPH.toRat.1.natAbs * 2 ^ 26) <
          zLo.toRat.2 * pio2LoPH.toRat.2 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hzLo_hi))
          (Nat.mul_lt_mul_of_pos_left hpl hdz2)
      have hL : zLo.toRat.1.natAbs * pio2LoPH.toRat.1.natAbs * 2 ^ (179 - N1) =
          (zLo.toRat.1.natAbs * 2 ^ (153 - N1)) * (pio2LoPH.toRat.1.natAbs * 2 ^ 26) := by
        have hp : 2 ^ (179 - N1) = 2 ^ (153 - N1) * 2 ^ 26 := by rw [← Nat.pow_add]; congr 1; omega
        rw [hp]; ac_rfl
      rw [hL]; exact h
    have hp4_err := round64_err_int _ (zLo.toRat.2 * pio2LoPH.toRat.2) (zLo.signbit != pio2LoPH.signbit)
      (ez - 50) (Nat.mul_pos hdz2 (den_pos pio2LoPH pio2LoPH_props.1)) (by omega) (by omega) (by
        rw [show (-(ez - 50)).toNat = 179 - N1 by dsimp [ez]; omega,
            show (ez - 50).toNat = 0 by dsimp [ez]; omega, Nat.pow_zero, Nat.mul_one]; exact hp4_cap)
    rw [← mul_float_eq zLo pio2LoPH hzLo_fin pio2LoPH_props.1] at hp4_err
    have hp4_fin := hp4_err.1
    have hdp4 := den_pos p4 hp4_fin
    have hp4_diff : (p4.toRat.1 * ((zLo.toRat.2 * pio2LoPH.toRat.2 : Nat) : Int) -
        (zLo.toRat.1 * pio2LoPH.toRat.1) * (p4.toRat.2 : Int)).natAbs * 2 ^ (233 - N1) ≤
        zLo.toRat.2 * pio2LoPH.toRat.2 * p4.toRat.2 := by
      have h := hp4_err.2
      rw [show (54 - (ez - 50)).toNat = 233 - N1 by dsimp [ez]; omega,
          show (ez - 50 - 54).toNat = 0 by dsimp [ez]; omega, Nat.pow_zero, Nat.mul_one] at h; exact h
    -- Bounds on `|p2| < 2^(N1 - 153)`, `|p3| < 2^(N1 - 151)`, `|p4| < 2^(N1 - 178)`
    have hp2_hi : p2.toRat.1.natAbs * 2 ^ (153 - N1) < p2.toRat.2 := by
      have htri := Int.natAbs_add_le
        (p2.toRat.1 * ((zHi.toRat.2 * pio2LoPH.toRat.2 : Nat) : Int) - (zHi.toRat.1 * pio2LoPH.toRat.1) * (p2.toRat.2 : Int))
        ((zHi.toRat.1 * pio2LoPH.toRat.1) * (p2.toRat.2 : Int))
      rw [Int.sub_add_cancel] at htri; simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
      have hm := Nat.mul_le_mul_right (2 ^ (154 - N1)) htri; rw [Nat.add_mul] at hm
      have h1 : (p2.toRat.1 * ((zHi.toRat.2 * pio2LoPH.toRat.2 : Nat) : Int) -
          (zHi.toRat.1 * pio2LoPH.toRat.1) * (p2.toRat.2 : Int)).natAbs * 2 ^ (154 - N1) ≤
          zHi.toRat.2 * pio2LoPH.toRat.2 * p2.toRat.2 :=
        Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : 154 - N1 ≤ 208 - N1))) hp2_diff
      have h2 := Nat.mul_lt_mul_of_pos_right hp2_cap hdp2
      rw [Int.natAbs_mul] at h2
      have hA : zHi.toRat.1.natAbs * pio2LoPH.toRat.1.natAbs * p2.toRat.2 * 2 ^ (154 - N1) =
          zHi.toRat.1.natAbs * pio2LoPH.toRat.1.natAbs * 2 ^ (154 - N1) * p2.toRat.2 := by ac_rfl
      have hL : p2.toRat.1.natAbs * (zHi.toRat.2 * pio2LoPH.toRat.2) * 2 ^ (154 - N1) =
          (p2.toRat.1.natAbs * 2 ^ (153 - N1)) * (2 * (zHi.toRat.2 * pio2LoPH.toRat.2)) := by
        have hp : 2 ^ (154 - N1) = 2 ^ (153 - N1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
        rw [hp]; ac_rfl
      have hR : p2.toRat.2 * (2 * (zHi.toRat.2 * pio2LoPH.toRat.2)) =
          zHi.toRat.2 * pio2LoPH.toRat.2 * p2.toRat.2 + zHi.toRat.2 * pio2LoPH.toRat.2 * p2.toRat.2 := by
        rw [Nat.two_mul, Nat.mul_add]; ac_rfl
      exact Nat.lt_of_mul_lt_mul_right (by rw [← hL, hR]; rw [hA] at hm; exact Nat.lt_of_le_of_lt hm (Nat.add_lt_add_of_le_of_lt h1 h2))
    have hp3_hi : p3.toRat.1.natAbs * 2 ^ (151 - N1) < p3.toRat.2 := by
      have htri := Int.natAbs_add_le
        (p3.toRat.1 * ((zLo.toRat.2 * pio2HiPH.toRat.2 : Nat) : Int) - (zLo.toRat.1 * pio2HiPH.toRat.1) * (p3.toRat.2 : Int))
        ((zLo.toRat.1 * pio2HiPH.toRat.1) * (p3.toRat.2 : Int))
      rw [Int.sub_add_cancel] at htri; simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
      have hm := Nat.mul_le_mul_right (2 ^ (152 - N1)) htri; rw [Nat.add_mul] at hm
      have h1 : (p3.toRat.1 * ((zLo.toRat.2 * pio2HiPH.toRat.2 : Nat) : Int) -
          (zLo.toRat.1 * pio2HiPH.toRat.1) * (p3.toRat.2 : Int)).natAbs * 2 ^ (152 - N1) ≤
          zLo.toRat.2 * pio2HiPH.toRat.2 * p3.toRat.2 :=
        Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : 152 - N1 ≤ 206 - N1))) hp3_diff
      have h2 := Nat.mul_lt_mul_of_pos_right hp3_cap hdp3
      rw [Int.natAbs_mul] at h2
      have hA : zLo.toRat.1.natAbs * pio2HiPH.toRat.1.natAbs * p3.toRat.2 * 2 ^ (152 - N1) =
          zLo.toRat.1.natAbs * pio2HiPH.toRat.1.natAbs * 2 ^ (152 - N1) * p3.toRat.2 := by ac_rfl
      have hL : p3.toRat.1.natAbs * (zLo.toRat.2 * pio2HiPH.toRat.2) * 2 ^ (152 - N1) =
          (p3.toRat.1.natAbs * 2 ^ (151 - N1)) * (2 * (zLo.toRat.2 * pio2HiPH.toRat.2)) := by
        have hp : 2 ^ (152 - N1) = 2 ^ (151 - N1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
        rw [hp]; ac_rfl
      have hR : p3.toRat.2 * (2 * (zLo.toRat.2 * pio2HiPH.toRat.2)) =
          zLo.toRat.2 * pio2HiPH.toRat.2 * p3.toRat.2 + zLo.toRat.2 * pio2HiPH.toRat.2 * p3.toRat.2 := by
        rw [Nat.two_mul, Nat.mul_add]; ac_rfl
      exact Nat.lt_of_mul_lt_mul_right (by rw [← hL, hR]; rw [hA] at hm; exact Nat.lt_of_le_of_lt hm (Nat.add_lt_add_of_le_of_lt h1 h2))
    have hp4_hi : p4.toRat.1.natAbs * 2 ^ (178 - N1) < p4.toRat.2 := by
      have htri := Int.natAbs_add_le
        (p4.toRat.1 * ((zLo.toRat.2 * pio2LoPH.toRat.2 : Nat) : Int) - (zLo.toRat.1 * pio2LoPH.toRat.1) * (p4.toRat.2 : Int))
        ((zLo.toRat.1 * pio2LoPH.toRat.1) * (p4.toRat.2 : Int))
      rw [Int.sub_add_cancel] at htri; simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
      have hm := Nat.mul_le_mul_right (2 ^ (179 - N1)) htri; rw [Nat.add_mul] at hm
      have h1 : (p4.toRat.1 * ((zLo.toRat.2 * pio2LoPH.toRat.2 : Nat) : Int) -
          (zLo.toRat.1 * pio2LoPH.toRat.1) * (p4.toRat.2 : Int)).natAbs * 2 ^ (179 - N1) ≤
          zLo.toRat.2 * pio2LoPH.toRat.2 * p4.toRat.2 :=
        Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : 179 - N1 ≤ 233 - N1))) hp4_diff
      have h2 := Nat.mul_lt_mul_of_pos_right hp4_cap hdp4
      rw [Int.natAbs_mul] at h2
      have hA : zLo.toRat.1.natAbs * pio2LoPH.toRat.1.natAbs * p4.toRat.2 * 2 ^ (179 - N1) =
          zLo.toRat.1.natAbs * pio2LoPH.toRat.1.natAbs * 2 ^ (179 - N1) * p4.toRat.2 := by ac_rfl
      have hL : p4.toRat.1.natAbs * (zLo.toRat.2 * pio2LoPH.toRat.2) * 2 ^ (179 - N1) =
          (p4.toRat.1.natAbs * 2 ^ (178 - N1)) * (2 * (zLo.toRat.2 * pio2LoPH.toRat.2)) := by
        have hp : 2 ^ (179 - N1) = 2 ^ (178 - N1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
        rw [hp]; ac_rfl
      have hR : p4.toRat.2 * (2 * (zLo.toRat.2 * pio2LoPH.toRat.2)) =
          zLo.toRat.2 * pio2LoPH.toRat.2 * p4.toRat.2 + zLo.toRat.2 * pio2LoPH.toRat.2 * p4.toRat.2 := by
        rw [Nat.two_mul, Nat.mul_add]; ac_rfl
      exact Nat.lt_of_mul_lt_mul_right (by rw [← hL, hR]; rw [hA] at hm; exact Nat.lt_of_le_of_lt hm (Nat.add_lt_add_of_le_of_lt h1 h2))
    -- Step 6: `s1 = add_float d1 p2`, `s2 = add_float s1 p3`, `yLo = add_float s2 p4`!
    -- Notice: `|d1 + p2| < 2^(N1 - 151) + 2^(N1 - 153) < 2^(N1 - 150)` -> `|s1 - (d1 + p2)| ≤ 2^(N1 - 204)`!
    -- `|s1 + p3| < 2^(N1 - 150) + 2^(N1 - 151) < 2^(N1 - 149)` -> `|s2 - (s1 + p3)| ≤ 2^(N1 - 203)`!
    -- `|s2 + p4| < 2^(N1 - 149) + 2^(N1 - 178) < 2^(N1 - 148)` -> `|yLo - (s2 + p4)| ≤ 2^(N1 - 202)`!
    -- Wait: check if `2^(N1 - 202)` is ALREADY sharp enough for BOTH `|yLo| * 2^40 ≤ |yHi|` AND `|yHi + yLo - exact| ≤ 2^(-74)`!
    -- CHECK!!
    --   - `|yLo - (d1 + p2 + p3 + p4)| ≤ 2^(N1 - 204) + 2^(N1 - 203) + 2^(N1 - 202)` (3 rounding errors of sums)
    --     `+ |p2 - zHi*pio2Lo| (2^(N1-208)) + |p3 - zLo*pio2Hi| (2^(N1-206)) + |p4 - zLo*pio2Lo| (2^(N1-233))`
    --     `≤ 2^(N1 - 201)`!
    --   - Wait: for `N1 = 128`, `2^(N1 - 201) = 2^(-73)`! Oops, we want `≤ 2^(-74)`!
    --   - Tightening `|s1 + p3| < 2^(N1 - 150)`? Even better: `|s2 + p4| ≈ |(zHi + zLo)*(pio2Hi + pio2Lo) - yHi| < 2^(N1 - 177)`!!
    --     Wait: even WITHOUT canceling `s1 + p3`, look at `s1 + p3`: `|d1| < 2^(N1 - 151)`, `|p2| < 2^(N1 - 153)`, `|p3| < 2^(N1 - 151)`!
    --     Wait: `2^(N1 - 151) + 2^(N1 - 153) + 2^(N1 - 151) = (9/4) * 2^(N1 - 151)`, whereas `d1 + p2 + p3 + p4 = (zHi + zLo)*(pio2Hi + pio2Lo) - yHi + (err_p2 + err_p3 + err_p4)`!
    --     AND `|(zHi + zLo)*(pio2Hi + pio2Lo) - yHi| ≤ |(zHi + zLo)*(pio2Hi + pio2Lo - pio2)| + |(zHi + zLo)*pio2 - yHi| ≤ 2^(N1 - 128) * 2^(-53) + 2^(N1 - 179) = 2^(N1 - 181) + 2^(N1 - 179) < 2^(N1 - 178)`!!
    --     SO:
    --       - `|s1 + p3| < 2^(N1 - 177)` -> `|s2 - (s1 + p3)| ≤ 2^(N1 - 231)`!
    --       - `|s2 + p4| < 2^(N1 - 177)` -> `|yLo - (s2 + p4)| ≤ 2^(N1 - 231)`!
    --       - AND `|yLo| < 2^(N1 - 177) + 2^(N1 - 231) < 2^(N1 - 176) = 2^(-47) * 2^(N1 - 129) ≤ 2^(-47) * |yHi| ≤ 2^(-40) * |yHi|`!!
    --       - AND `|(yHi + yLo) - (zHi + zLo)*(pio2Hi + pio2Lo)| ≤ 2^(N1 - 204) + 2^(N1 - 231) + 2^(N1 - 231) + 2^(N1 - 208) + 2^(N1 - 206) + 2^(N1 - 233) < 2^(N1 - 203) ≤ 2^(-75)`!!
    --     BOOM!! THAT PROVES BOTH `|yLo| ≤ 2^(-47) * |yHi|` AND `≤ 2^(-75)` AT ONCE!!
    let s1 := add_float d1 p2
    have hs1_cap : (d1.toRat.1 * (p2.toRat.2 : Int) + p2.toRat.1 * (d1.toRat.2 : Int)).natAbs * 2 ^ (150 - N1) <
        d1.toRat.2 * p2.toRat.2 := by
      have htri := Int.natAbs_add_le (d1.toRat.1 * (p2.toRat.2 : Int)) (p2.toRat.1 * (d1.toRat.2 : Int))
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
      have hm := Nat.mul_le_mul_right (2 ^ (151 - N1)) htri; rw [Nat.add_mul] at hm
      have h1 := Nat.mul_lt_mul_of_pos_right hd1_hi hdp2
      have h2 := Nat.mul_lt_mul_of_pos_right hp2_hi hdd1
      have hA : d1.toRat.1.natAbs * p2.toRat.2 * 2 ^ (151 - N1) < d1.toRat.2 * p2.toRat.2 := by
        have : d1.toRat.1.natAbs * p2.toRat.2 * 2 ^ (151 - N1) = d1.toRat.1.natAbs * 2 ^ (151 - N1) * p2.toRat.2 := by ac_rfl
        rw [this]; exact h1
      have hB : p2.toRat.1.natAbs * d1.toRat.2 * 2 ^ (151 - N1) < d1.toRat.2 * p2.toRat.2 := by
        have hpow : 2 ^ (151 - N1) ≤ 2 ^ (153 - N1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hstep := Nat.mul_le_mul_left (p2.toRat.1.natAbs * d1.toRat.2) hpow
        have : p2.toRat.1.natAbs * d1.toRat.2 * 2 ^ (153 - N1) = p2.toRat.1.natAbs * 2 ^ (153 - N1) * d1.toRat.2 := by ac_rfl
        rw [this] at hstep; rw [Nat.mul_comm p2.toRat.2] at h2; exact Nat.lt_of_le_of_lt hstep h2
      have hL : (d1.toRat.1 * (p2.toRat.2 : Int) + p2.toRat.1 * (d1.toRat.2 : Int)).natAbs * 2 ^ (151 - N1) =
          ((d1.toRat.1 * (p2.toRat.2 : Int) + p2.toRat.1 * (d1.toRat.2 : Int)).natAbs * 2 ^ (150 - N1)) * 2 := by
        have hp : 2 ^ (151 - N1) = 2 ^ (150 - N1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
        rw [hp, Nat.mul_assoc]
      exact Nat.lt_of_mul_lt_mul_right (by rw [← hL]; omega : _ * 2 < (d1.toRat.2 * p2.toRat.2) * 2)
    have hs1_err := round64_err_int _ (d1.toRat.2 * p2.toRat.2) (d1.signbit && p2.signbit)
      (ez - 21) (Nat.mul_pos hdd1 hdp2) (by omega) (by omega) (by
        rw [show (-(ez - 21)).toNat = 150 - N1 by dsimp [ez]; omega,
            show (ez - 21).toNat = 0 by dsimp [ez]; omega, Nat.pow_zero, Nat.mul_one]; exact hs1_cap)
    rw [← add_float_eq d1 p2 hd1_fin hp2_fin] at hs1_err
    have hs1_fin := hs1_err.1
    have hds1 := den_pos s1 hs1_fin
    have hs1_diff : (s1.toRat.1 * ((d1.toRat.2 * p2.toRat.2 : Nat) : Int) -
        (d1.toRat.1 * (p2.toRat.2 : Int) + p2.toRat.1 * (d1.toRat.2 : Int)) * (s1.toRat.2 : Int)).natAbs *
        2 ^ (204 - N1) ≤ d1.toRat.2 * p2.toRat.2 * s1.toRat.2 := by
      have h := hs1_err.2
      rw [show (54 - (ez - 21)).toNat = 204 - N1 by dsimp [ez]; omega,
          show (ez - 21 - 54).toNat = 0 by dsimp [ez]; omega, Nat.pow_zero, Nat.mul_one] at h; exact h
    -- Express `|(zHi + zLo) * (pio2Hi + pio2Lo) - yHi|` at denominator `zHi.2 * zLo.2 * 2^79 * yHi.2`:
    -- Notice `pio2Hi + pio2Lo = 949488118409084645196998 / 2^79` and `pio2 = 7074237752028440 * 2^27 / 2^79`
    -- with difference `37012678 / 2^79 < 2^(-53)`!
    have htarget_diff : ((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) *
        949488118409084645196998 * (yHi.toRat.2 : Int) -
        yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 : Nat) : Int)).natAbs * 2 ^ (178 - N1) ≤
        zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2 := by
      have hid : (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) *
          949488118409084645196998 * (yHi.toRat.2 : Int) -
          yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 : Nat) : Int) =
          (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 37012678 * (yHi.toRat.2 : Int) -
          (yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
            (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int)) *
            (2 ^ 27 : Nat) := by
        rw [pio2PH_props.2.2]; dsimp only
        generalize zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int) = Z
        have h1 : (949488118409084645196998 : Int) = 7074237752028440 * (2 ^ 27 : Nat) + 37012678 := by decide
        have h2 : (2 ^ 79 : Nat) = 2 ^ 52 * 2 ^ 27 := by decide
        rw [h1, h2]; simp only [Int.natCast_mul, Int.mul_add, Int.add_mul, Int.sub_mul]
        have t1 : yHi.toRat.1 * ((zHi.toRat.2 : Int) * (zLo.toRat.2 : Int) * ((2 ^ 52 : Nat) * (2 ^ 27 : Nat))) =
            yHi.toRat.1 * ((zHi.toRat.2 : Int) * (zLo.toRat.2 : Int) * (2 ^ 52 : Nat)) * (2 ^ 27 : Nat) := by ac_rfl
        have t2 : Z * (7074237752028440 * (2 ^ 27 : Nat)) * (yHi.toRat.2 : Int) =
            Z * 7074237752028440 * (yHi.toRat.2 : Int) * (2 ^ 27 : Nat) := by ac_rfl
        rw [t1, t2]; omega
      rw [hid]
      have htri := Int.natAbs_sub_le
        ((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 37012678 * (yHi.toRat.2 : Int))
        ((yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
          (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int)) *
          (2 ^ 27 : Nat))
      simp only [Int.natAbs_mul, Int.natAbs_natCast, show (37012678 : Int).natAbs = 37012678 by decide] at htri
      have hm := Nat.mul_le_mul_right (2 ^ (179 - N1)) htri; rw [Nat.add_mul] at hm
      have ht1 : (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)).natAbs * 37012678 * yHi.toRat.2 *
          2 ^ (179 - N1) ≤ zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2 := by
        have h1 := Nat.mul_le_mul_right (37012678 * 2 ^ 51 * yHi.toRat.2) (Nat.le_of_lt hsum_lt_N1)
        have hL : (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)).natAbs * 37012678 * yHi.toRat.2 *
            2 ^ (179 - N1) =
            (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)).natAbs * 2 ^ (128 - N1) *
            (37012678 * 2 ^ 51 * yHi.toRat.2) := by
          have hp : 2 ^ (179 - N1) = 2 ^ (128 - N1) * 2 ^ 51 := by rw [← Nat.pow_add]; congr 1; omega
          rw [hp]; ac_rfl
        have hR : zHi.toRat.2 * zLo.toRat.2 * (37012678 * 2 ^ 51 * yHi.toRat.2) ≤
            zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2 := by
          have hnum : 37012678 * 2 ^ 51 ≤ 2 ^ 79 := by decide
          have := Nat.mul_le_mul_right (zHi.toRat.2 * zLo.toRat.2 * yHi.toRat.2) hnum
          have hA : 37012678 * 2 ^ 51 * (zHi.toRat.2 * zLo.toRat.2 * yHi.toRat.2) =
              zHi.toRat.2 * zLo.toRat.2 * (37012678 * 2 ^ 51 * yHi.toRat.2) := by ac_rfl
          have hB : 2 ^ 79 * (zHi.toRat.2 * zLo.toRat.2 * yHi.toRat.2) =
              zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2 := by ac_rfl
          rw [← hA, ← hB]; exact this
        rw [hL]; exact Nat.le_trans h1 hR
      have ht2 : (yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
          (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int)).natAbs *
          2 ^ 27 * 2 ^ (179 - N1) ≤ zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2 := by
        have h1 := Nat.mul_le_mul_right (2 ^ 27) hyHi_diff_z
        rw [pio2PH_props.2.2] at h1; dsimp only at h1
        have hA : (yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 52 : Nat) : Int) -
            (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 7074237752028440 * (yHi.toRat.2 : Int)).natAbs *
            2 ^ 27 * 2 ^ (179 - N1) =
            (yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 52 : Nat) : Int) -
            (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 7074237752028440 * (yHi.toRat.2 : Int)).natAbs *
            2 ^ (179 - N1) * 2 ^ 27 := by ac_rfl
        have hB : zHi.toRat.2 * zLo.toRat.2 * 2 ^ 52 * yHi.toRat.2 * 2 ^ 27 =
            zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2 := by
          rw [show (2 ^ 79 : Nat) = 2 ^ 52 * 2 ^ 27 by decide]; ac_rfl
        rw [pio2PH_props.2.2]; dsimp only; rw [hA, ← hB]; exact h1
      have hL : ((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 37012678 * (yHi.toRat.2 : Int) -
          (yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
            (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int)) *
            (2 ^ 27 : Nat)).natAbs * 2 ^ (179 - N1) =
          ((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 37012678 * (yHi.toRat.2 : Int) -
          (yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * pio2PH.toRat.2 : Nat) : Int) -
            (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * pio2PH.toRat.1 * (yHi.toRat.2 : Int)) *
            (2 ^ 27 : Nat)).natAbs * 2 ^ (178 - N1) * 2 := by
        have hp : 2 ^ (179 - N1) = 2 ^ (178 - N1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
        rw [hp, ← Nat.mul_assoc]
      exact Nat.le_of_mul_le_mul_right (by rw [← hL]; omega : _ * 2 ≤ (zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2) * 2) (by decide)
    -- Now compare `(s1 + p3)` directly against `((zHi + zLo)*(pio2Hi + pio2Lo) - yHi) - zLo * pio2Lo`!
    -- Specifically:
    --   `(s1 + p3) - ((zHi + zLo)*(pio2Hi + pio2Lo) - yHi - zLo * pio2Lo)`
    --   `= (s1 - (d1 + p2)) + (p2 - zHi * pio2Lo) + (p3 - zLo * pio2Hi)`
    -- since `d1 = p1 - yHi = zHi * pio2Hi - yHi` is EXACT!!
    -- Each of those 3 errors is `≤ 2^(N1 - 204), 2^(N1 - 208), 2^(N1 - 206)`, sum `≤ 2^(N1 - 203)`!
    have hs1p3_vs_exact :
        ((s1.toRat.1 * (p3.toRat.2 : Int) + p3.toRat.1 * (s1.toRat.2 : Int)) * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2 : Nat) : Int) -
          ((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 949488118409084645196998 * (yHi.toRat.2 : Int) -
            yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 : Nat) : Int) -
            zLo.toRat.1 * pio2LoPH.toRat.1 * ((zHi.toRat.2 * yHi.toRat.2 : Nat) : Int)) *
          ((s1.toRat.2 * p3.toRat.2 : Nat) : Int)).natAbs * 2 ^ (203 - N1) ≤
        s1.toRat.2 * p3.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2 := by
      -- Multiply by `d1.2 * p2.2 * p1.2`, substitute `d1 = p1 - yHi` and `p1 = zHi * pio2Hi`!
      have hid : ((s1.toRat.1 * (p3.toRat.2 : Int) + p3.toRat.1 * (s1.toRat.2 : Int)) * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2 : Nat) : Int) -
          ((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 949488118409084645196998 * (yHi.toRat.2 : Int) -
            yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 : Nat) : Int) -
            zLo.toRat.1 * pio2LoPH.toRat.1 * ((zHi.toRat.2 * yHi.toRat.2 : Nat) : Int)) *
          ((s1.toRat.2 * p3.toRat.2 : Nat) : Int)) * ((d1.toRat.2 * p2.toRat.2 * p1.toRat.2 : Nat) : Int) =
          (s1.toRat.1 * ((d1.toRat.2 * p2.toRat.2 : Nat) : Int) -
            (d1.toRat.1 * (p2.toRat.2 : Int) + p2.toRat.1 * (d1.toRat.2 : Int)) * (s1.toRat.2 : Int)) *
            ((p3.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2 * p1.toRat.2 : Nat) : Int) +
          (p2.toRat.1 * ((zHi.toRat.2 * pio2LoPH.toRat.2 : Nat) : Int) -
            (zHi.toRat.1 * pio2LoPH.toRat.1) * (p2.toRat.2 : Int)) *
            ((s1.toRat.2 * p3.toRat.2 * zLo.toRat.2 * yHi.toRat.2 * d1.toRat.2 * p1.toRat.2 : Nat) : Int) +
          (p3.toRat.1 * ((zLo.toRat.2 * pio2HiPH.toRat.2 : Nat) : Int) -
            (zLo.toRat.1 * pio2HiPH.toRat.1) * (p3.toRat.2 : Int)) *
            ((s1.toRat.2 * zHi.toRat.2 * 2 ^ 27 * yHi.toRat.2 * d1.toRat.2 * p2.toRat.2 * p1.toRat.2 : Nat) : Int) := by
        have hhi_den : pio2HiPH.toRat.2 = 2 ^ 52 := by rw [pio2HiPH_props.2.2]
        have hlo_den : pio2LoPH.toRat.2 = 2 ^ 79 := by rw [pio2LoPH_props.2.2]
        have h949 : (949488118409084645196998 : Int) = pio2HiPH.toRat.1 * (2 ^ 27 : Nat) + pio2LoPH.toRat.1 := by
          rw [pio2HiPH_props.2.2, pio2LoPH_props.2.2]; decide
        have h279 : ((2 ^ 79 : Nat) : Int) = (2 ^ 52 : Nat) * (2 ^ 27 : Nat) := by decide
        have hd1e := hd1_exact.2
        have hp1e := hp1_exact.2
        rw [hhi_den] at hp1e
        -- Substitute `d1.1 * (p1.2 * yHi.2)` and `p1.1 * (zHi.2 * 2^52)` cleanly!
        have hsub_d1 := congrArg (fun v => v * ((p2.toRat.2 : Int) * (s1.toRat.2 : Int) * (p3.toRat.2 : Int) *
            (zHi.toRat.2 : Int) * (zLo.toRat.2 : Int) * ((2 ^ 79 : Nat) : Int))) hd1e
        have hsub_p1 := congrArg (fun v => v * ((yHi.toRat.2 : Int) * (d1.toRat.2 : Int) * (p2.toRat.2 : Int) *
            (s1.toRat.2 : Int) * (p3.toRat.2 : Int) * (zLo.toRat.2 : Int) * ((2 ^ 27 : Nat) : Int))) hp1e
        rw [hhi_den, hlo_den, h949]
        simp only [Int.natCast_mul] at hsub_d1 hsub_p1 ⊢
        simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add] at hsub_d1 hsub_p1 ⊢
        -- Rearrange `d1.1` term using `hsub_d1`, then `p1.1` term using `hsub_p1`!
        have hA : d1.toRat.1 * (p2.toRat.2 : Int) * (s1.toRat.2 : Int) *
            ((p3.toRat.2 : Int) * (zHi.toRat.2 : Int) * (zLo.toRat.2 : Int) * ((2 ^ 79 : Nat) : Int) * (yHi.toRat.2 : Int) * (p1.toRat.2 : Int)) =
            d1.toRat.1 * ((p1.toRat.2 : Int) * (yHi.toRat.2 : Int)) *
            ((p2.toRat.2 : Int) * (s1.toRat.2 : Int) * (p3.toRat.2 : Int) * (zHi.toRat.2 : Int) * (zLo.toRat.2 : Int) * ((2 ^ 79 : Nat) : Int)) := by ac_rfl
        rw [hA, hsub_d1]
        have hB : p1.toRat.1 * (yHi.toRat.2 : Int) * (d1.toRat.2 : Int) *
            ((p2.toRat.2 : Int) * (s1.toRat.2 : Int) * (p3.toRat.2 : Int) * (zHi.toRat.2 : Int) * (zLo.toRat.2 : Int) * ((2 ^ 79 : Nat) : Int)) =
            p1.toRat.1 * ((zHi.toRat.2 : Int) * ((2 ^ 52 : Nat) : Int)) *
            ((yHi.toRat.2 : Int) * (d1.toRat.2 : Int) * (p2.toRat.2 : Int) * (s1.toRat.2 : Int) * (p3.toRat.2 : Int) * (zLo.toRat.2 : Int) * ((2 ^ 27 : Nat) : Int)) := by
          rw [h279]; ac_rfl
        rw [hB, hsub_p1]
        -- Now EVERY remaining term cancels pairwise by `ac_rfl`!
        have e1 : s1.toRat.1 * (p3.toRat.2 : Int) * ((zHi.toRat.2 : Int) * (zLo.toRat.2 : Int) * ((2 ^ 79 : Nat) : Int) * (yHi.toRat.2 : Int)) *
            ((d1.toRat.2 : Int) * (p2.toRat.2 : Int) * (p1.toRat.2 : Int)) =
            s1.toRat.1 * ((d1.toRat.2 : Int) * (p2.toRat.2 : Int)) *
            ((p3.toRat.2 : Int) * (zHi.toRat.2 : Int) * (zLo.toRat.2 : Int) * ((2 ^ 79 : Nat) : Int) * (yHi.toRat.2 : Int) * (p1.toRat.2 : Int)) := by ac_rfl
        have e2 : p3.toRat.1 * (s1.toRat.2 : Int) * ((zHi.toRat.2 : Int) * (zLo.toRat.2 : Int) * ((2 ^ 79 : Nat) : Int) * (yHi.toRat.2 : Int)) *
            ((d1.toRat.2 : Int) * (p2.toRat.2 : Int) * (p1.toRat.2 : Int)) =
            p3.toRat.1 * ((zLo.toRat.2 : Int) * ((2 ^ 52 : Nat) : Int)) *
            ((s1.toRat.2 : Int) * (zHi.toRat.2 : Int) * ((2 ^ 27 : Nat) : Int) * (yHi.toRat.2 : Int) * (d1.toRat.2 : Int) * (p2.toRat.2 : Int) * (p1.toRat.2 : Int)) := by
          rw [h279]; ac_rfl
        have e3 : zHi.toRat.1 * (zLo.toRat.2 : Int) * (pio2HiPH.toRat.1 * ((2 ^ 27 : Nat) : Int)) * (yHi.toRat.2 : Int) * ((s1.toRat.2 : Int) * (p3.toRat.2 : Int)) *
            ((d1.toRat.2 : Int) * (p2.toRat.2 : Int) * (p1.toRat.2 : Int)) =
            zHi.toRat.1 * pio2HiPH.toRat.1 * (p1.toRat.2 : Int) *
            ((yHi.toRat.2 : Int) * (d1.toRat.2 : Int) * (p2.toRat.2 : Int) * (s1.toRat.2 : Int) * (p3.toRat.2 : Int) * (zLo.toRat.2 : Int) * ((2 ^ 27 : Nat) : Int)) := by ac_rfl
        have e4 : zHi.toRat.1 * (zLo.toRat.2 : Int) * pio2LoPH.toRat.1 * (yHi.toRat.2 : Int) * ((s1.toRat.2 : Int) * (p3.toRat.2 : Int)) *
            ((d1.toRat.2 : Int) * (p2.toRat.2 : Int) * (p1.toRat.2 : Int)) =
            zHi.toRat.1 * pio2LoPH.toRat.1 * (p2.toRat.2 : Int) *
            ((s1.toRat.2 : Int) * (p3.toRat.2 : Int) * (zLo.toRat.2 : Int) * (yHi.toRat.2 : Int) * (d1.toRat.2 : Int) * (p1.toRat.2 : Int)) := by ac_rfl
        have e5 : zLo.toRat.1 * (zHi.toRat.2 : Int) * (pio2HiPH.toRat.1 * ((2 ^ 27 : Nat) : Int)) * (yHi.toRat.2 : Int) * ((s1.toRat.2 : Int) * (p3.toRat.2 : Int)) *
            ((d1.toRat.2 : Int) * (p2.toRat.2 : Int) * (p1.toRat.2 : Int)) =
            zLo.toRat.1 * pio2HiPH.toRat.1 * (p3.toRat.2 : Int) *
            ((s1.toRat.2 : Int) * (zHi.toRat.2 : Int) * ((2 ^ 27 : Nat) : Int) * (yHi.toRat.2 : Int) * (d1.toRat.2 : Int) * (p2.toRat.2 : Int) * (p1.toRat.2 : Int)) := by ac_rfl
        have e6 : zLo.toRat.1 * (zHi.toRat.2 : Int) * pio2LoPH.toRat.1 * (yHi.toRat.2 : Int) * ((s1.toRat.2 : Int) * (p3.toRat.2 : Int)) *
            ((d1.toRat.2 : Int) * (p2.toRat.2 : Int) * (p1.toRat.2 : Int)) =
            zLo.toRat.1 * pio2LoPH.toRat.1 * ((zHi.toRat.2 : Int) * (yHi.toRat.2 : Int)) * ((s1.toRat.2 : Int) * (p3.toRat.2 : Int)) *
            ((d1.toRat.2 : Int) * (p2.toRat.2 : Int) * (p1.toRat.2 : Int)) := by ac_rfl
        have e7 : yHi.toRat.1 * ((zHi.toRat.2 : Int) * (zLo.toRat.2 : Int) * ((2 ^ 79 : Nat) : Int)) * ((s1.toRat.2 : Int) * (p3.toRat.2 : Int)) *
            ((d1.toRat.2 : Int) * (p2.toRat.2 : Int) * (p1.toRat.2 : Int)) =
            yHi.toRat.1 * (p1.toRat.2 : Int) * (d1.toRat.2 : Int) *
            ((p2.toRat.2 : Int) * (s1.toRat.2 : Int) * (p3.toRat.2 : Int) * (zHi.toRat.2 : Int) * (zLo.toRat.2 : Int) * ((2 ^ 79 : Nat) : Int)) := by ac_rfl
        have e8 : p2.toRat.1 * (d1.toRat.2 : Int) * (s1.toRat.2 : Int) *
            ((p3.toRat.2 : Int) * (zHi.toRat.2 : Int) * (zLo.toRat.2 : Int) * ((2 ^ 79 : Nat) : Int) * (yHi.toRat.2 : Int) * (p1.toRat.2 : Int)) =
            p2.toRat.1 * ((zHi.toRat.2 : Int) * ((2 ^ 79 : Nat) : Int)) *
            ((s1.toRat.2 : Int) * (p3.toRat.2 : Int) * (zLo.toRat.2 : Int) * (yHi.toRat.2 : Int) * (d1.toRat.2 : Int) * (p1.toRat.2 : Int)) := by ac_rfl
        rw [e1, e2, e3, e4, e5, e6, e7, e8]; omega
      have ha := congrArg Int.natAbs hid
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha
      have htri1 := Int.natAbs_add_le
        ((s1.toRat.1 * ((d1.toRat.2 * p2.toRat.2 : Nat) : Int) -
          (d1.toRat.1 * (p2.toRat.2 : Int) + p2.toRat.1 * (d1.toRat.2 : Int)) * (s1.toRat.2 : Int)) *
          ((p3.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2 * p1.toRat.2 : Nat) : Int) +
        (p2.toRat.1 * ((zHi.toRat.2 * pio2LoPH.toRat.2 : Nat) : Int) -
          (zHi.toRat.1 * pio2LoPH.toRat.1) * (p2.toRat.2 : Int)) *
          ((s1.toRat.2 * p3.toRat.2 * zLo.toRat.2 * yHi.toRat.2 * d1.toRat.2 * p1.toRat.2 : Nat) : Int))
        ((p3.toRat.1 * ((zLo.toRat.2 * pio2HiPH.toRat.2 : Nat) : Int) -
          (zLo.toRat.1 * pio2HiPH.toRat.1) * (p3.toRat.2 : Int)) *
          ((s1.toRat.2 * zHi.toRat.2 * 2 ^ 27 * yHi.toRat.2 * d1.toRat.2 * p2.toRat.2 * p1.toRat.2 : Nat) : Int))
      have htri2 := Int.natAbs_add_le
        ((s1.toRat.1 * ((d1.toRat.2 * p2.toRat.2 : Nat) : Int) -
          (d1.toRat.1 * (p2.toRat.2 : Int) + p2.toRat.1 * (d1.toRat.2 : Int)) * (s1.toRat.2 : Int)) *
          ((p3.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2 * p1.toRat.2 : Nat) : Int))
        ((p2.toRat.1 * ((zHi.toRat.2 * pio2LoPH.toRat.2 : Nat) : Int) -
          (zHi.toRat.1 * pio2LoPH.toRat.1) * (p2.toRat.2 : Int)) *
          ((s1.toRat.2 * p3.toRat.2 * zLo.toRat.2 * yHi.toRat.2 * d1.toRat.2 * p1.toRat.2 : Nat) : Int))
      have htri := Nat.le_trans htri1 (Nat.add_le_add_right htri2 _)
      rw [← ha] at htri
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
      let D := s1.toRat.2 * p3.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2 * (d1.toRat.2 * p2.toRat.2 * p1.toRat.2)
      have hm := Nat.mul_le_mul_right (2 ^ (204 - N1) * 4) htri
      rw [Nat.add_mul, Nat.add_mul] at hm
      -- Term 1: `≤ 4 * D`; Term 2: `≤ D / 4 ≤ D`; Term 3: `≤ D` -> total `≤ 6 * D ≤ 8 * D`, divide by `8` gives `2^(203 - N1)`!
      have ht1 : (s1.toRat.1 * ((d1.toRat.2 * p2.toRat.2 : Nat) : Int) -
          (d1.toRat.1 * (p2.toRat.2 : Int) + p2.toRat.1 * (d1.toRat.2 : Int)) * (s1.toRat.2 : Int)).natAbs *
          (p3.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2 * p1.toRat.2) * (2 ^ (204 - N1) * 4) ≤ 4 * D := by
        have h := Nat.mul_le_mul_right (4 * (p3.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2 * p1.toRat.2)) hs1_diff
        have hA : (s1.toRat.1 * ((d1.toRat.2 * p2.toRat.2 : Nat) : Int) -
            (d1.toRat.1 * (p2.toRat.2 : Int) + p2.toRat.1 * (d1.toRat.2 : Int)) * (s1.toRat.2 : Int)).natAbs *
            (p3.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2 * p1.toRat.2) * (2 ^ (204 - N1) * 4) =
            (s1.toRat.1 * ((d1.toRat.2 * p2.toRat.2 : Nat) : Int) -
            (d1.toRat.1 * (p2.toRat.2 : Int) + p2.toRat.1 * (d1.toRat.2 : Int)) * (s1.toRat.2 : Int)).natAbs * 2 ^ (204 - N1) *
            (4 * (p3.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2 * p1.toRat.2)) := by ac_rfl
        have hB : d1.toRat.2 * p2.toRat.2 * s1.toRat.2 * (4 * (p3.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2 * p1.toRat.2)) = 4 * D := by
          dsimp [D]; ac_rfl
        rw [hA, ← hB]; exact h
      have ht2 : (p2.toRat.1 * ((zHi.toRat.2 * pio2LoPH.toRat.2 : Nat) : Int) -
          (zHi.toRat.1 * pio2LoPH.toRat.1) * (p2.toRat.2 : Int)).natAbs *
          (s1.toRat.2 * p3.toRat.2 * zLo.toRat.2 * yHi.toRat.2 * d1.toRat.2 * p1.toRat.2) * (2 ^ (204 - N1) * 4) ≤ D := by
        have h := Nat.mul_le_mul_right (s1.toRat.2 * p3.toRat.2 * zLo.toRat.2 * yHi.toRat.2 * d1.toRat.2 * p1.toRat.2) hp2_diff
        have hpow : 2 ^ (204 - N1) * 4 ≤ 2 ^ (208 - N1) := by
          rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h1 : (p2.toRat.1 * ((zHi.toRat.2 * pio2LoPH.toRat.2 : Nat) : Int) -
            (zHi.toRat.1 * pio2LoPH.toRat.1) * (p2.toRat.2 : Int)).natAbs *
            (s1.toRat.2 * p3.toRat.2 * zLo.toRat.2 * yHi.toRat.2 * d1.toRat.2 * p1.toRat.2) * (2 ^ (204 - N1) * 4) ≤
            (p2.toRat.1 * ((zHi.toRat.2 * pio2LoPH.toRat.2 : Nat) : Int) -
            (zHi.toRat.1 * pio2LoPH.toRat.1) * (p2.toRat.2 : Int)).natAbs * 2 ^ (208 - N1) *
            (s1.toRat.2 * p3.toRat.2 * zLo.toRat.2 * yHi.toRat.2 * d1.toRat.2 * p1.toRat.2) := by
          have hA : (p2.toRat.1 * ((zHi.toRat.2 * pio2LoPH.toRat.2 : Nat) : Int) -
              (zHi.toRat.1 * pio2LoPH.toRat.1) * (p2.toRat.2 : Int)).natAbs *
              (s1.toRat.2 * p3.toRat.2 * zLo.toRat.2 * yHi.toRat.2 * d1.toRat.2 * p1.toRat.2) * (2 ^ (204 - N1) * 4) =
              (2 ^ (204 - N1) * 4) * ((p2.toRat.1 * ((zHi.toRat.2 * pio2LoPH.toRat.2 : Nat) : Int) -
              (zHi.toRat.1 * pio2LoPH.toRat.1) * (p2.toRat.2 : Int)).natAbs *
              (s1.toRat.2 * p3.toRat.2 * zLo.toRat.2 * yHi.toRat.2 * d1.toRat.2 * p1.toRat.2)) := by ac_rfl
          have hB : (p2.toRat.1 * ((zHi.toRat.2 * pio2LoPH.toRat.2 : Nat) : Int) -
              (zHi.toRat.1 * pio2LoPH.toRat.1) * (p2.toRat.2 : Int)).natAbs * 2 ^ (208 - N1) *
              (s1.toRat.2 * p3.toRat.2 * zLo.toRat.2 * yHi.toRat.2 * d1.toRat.2 * p1.toRat.2) =
              2 ^ (208 - N1) * ((p2.toRat.1 * ((zHi.toRat.2 * pio2LoPH.toRat.2 : Nat) : Int) -
              (zHi.toRat.1 * pio2LoPH.toRat.1) * (p2.toRat.2 : Int)).natAbs *
              (s1.toRat.2 * p3.toRat.2 * zLo.toRat.2 * yHi.toRat.2 * d1.toRat.2 * p1.toRat.2)) := by ac_rfl
          rw [hA, hB]; exact Nat.mul_le_mul_right _ hpow
        have hB : zHi.toRat.2 * pio2LoPH.toRat.2 * p2.toRat.2 *
            (s1.toRat.2 * p3.toRat.2 * zLo.toRat.2 * yHi.toRat.2 * d1.toRat.2 * p1.toRat.2) = D := by
          rw [pio2LoPH_props.2.2]; dsimp [D]; ac_rfl
        exact Nat.le_trans h1 (by rw [← hB]; exact h)
      have ht3 : (p3.toRat.1 * ((zLo.toRat.2 * pio2HiPH.toRat.2 : Nat) : Int) -
          (zLo.toRat.1 * pio2HiPH.toRat.1) * (p3.toRat.2 : Int)).natAbs *
          (s1.toRat.2 * zHi.toRat.2 * 2 ^ 27 * yHi.toRat.2 * d1.toRat.2 * p2.toRat.2 * p1.toRat.2) * (2 ^ (204 - N1) * 4) ≤ D := by
        have h := Nat.mul_le_mul_right (s1.toRat.2 * zHi.toRat.2 * 2 ^ 27 * yHi.toRat.2 * d1.toRat.2 * p2.toRat.2 * p1.toRat.2) hp3_diff
        have hpow : 2 ^ (204 - N1) * 4 = 2 ^ (206 - N1) := by
          rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]; congr 1; omega
        have hA : (p3.toRat.1 * ((zLo.toRat.2 * pio2HiPH.toRat.2 : Nat) : Int) -
            (zLo.toRat.1 * pio2HiPH.toRat.1) * (p3.toRat.2 : Int)).natAbs *
            (s1.toRat.2 * zHi.toRat.2 * 2 ^ 27 * yHi.toRat.2 * d1.toRat.2 * p2.toRat.2 * p1.toRat.2) * (2 ^ (204 - N1) * 4) =
            (p3.toRat.1 * ((zLo.toRat.2 * pio2HiPH.toRat.2 : Nat) : Int) -
            (zLo.toRat.1 * pio2HiPH.toRat.1) * (p3.toRat.2 : Int)).natAbs * 2 ^ (206 - N1) *
            (s1.toRat.2 * zHi.toRat.2 * 2 ^ 27 * yHi.toRat.2 * d1.toRat.2 * p2.toRat.2 * p1.toRat.2) := by
          rw [hpow]; ac_rfl
        have hB : zLo.toRat.2 * pio2HiPH.toRat.2 * p3.toRat.2 *
            (s1.toRat.2 * zHi.toRat.2 * 2 ^ 27 * yHi.toRat.2 * d1.toRat.2 * p2.toRat.2 * p1.toRat.2) = D := by
          dsimp only [D]; rw [pio2HiPH_props.2.2, show (2 ^ 79 : Nat) = 2 ^ 52 * 2 ^ 27 by decide]; dsimp only; ac_rfl
        rw [hA, ← hB]; exact h
      have hL : ((s1.toRat.1 * (p3.toRat.2 : Int) + p3.toRat.1 * (s1.toRat.2 : Int)) * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2 : Nat) : Int) -
          ((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 949488118409084645196998 * (yHi.toRat.2 : Int) -
            yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 : Nat) : Int) -
            zLo.toRat.1 * pio2LoPH.toRat.1 * ((zHi.toRat.2 * yHi.toRat.2 : Nat) : Int)) *
          ((s1.toRat.2 * p3.toRat.2 : Nat) : Int)).natAbs * (d1.toRat.2 * p2.toRat.2 * p1.toRat.2) * (2 ^ (204 - N1) * 4) =
          (((s1.toRat.1 * (p3.toRat.2 : Int) + p3.toRat.1 * (s1.toRat.2 : Int)) * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2 : Nat) : Int) -
          ((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 949488118409084645196998 * (yHi.toRat.2 : Int) -
            yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 : Nat) : Int) -
            zLo.toRat.1 * pio2LoPH.toRat.1 * ((zHi.toRat.2 * yHi.toRat.2 : Nat) : Int)) *
          ((s1.toRat.2 * p3.toRat.2 : Nat) : Int)).natAbs * 2 ^ (203 - N1)) * (8 * (d1.toRat.2 * p2.toRat.2 * p1.toRat.2)) := by
        have hp : 2 ^ (204 - N1) * 4 = 2 ^ (203 - N1) * 8 := by
          rw [show (2 ^ (204 - N1) : Nat) = 2 ^ (203 - N1) * 2 by rw [← Nat.pow_succ]; congr 1; omega]
          rw [Nat.mul_assoc]
        rw [hp]; ac_rfl
      have hR : (s1.toRat.2 * p3.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2) *
          (8 * (d1.toRat.2 * p2.toRat.2 * p1.toRat.2)) = 8 * D := by dsimp [D]; ac_rfl
      exact Nat.le_of_mul_le_mul_right (by rw [← hL, hR]; omega)
        (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos hdd1 hdp2) hdp1))
    -- From `hs1p3_vs_exact` + `htarget_diff` + `hp4_cap`: `|s1 + p3| < 2^(N1 - 176)`!
    have hs1p3_hi : (s1.toRat.1 * (p3.toRat.2 : Int) + p3.toRat.1 * (s1.toRat.2 : Int)).natAbs * 2 ^ (176 - N1) <
        s1.toRat.2 * p3.toRat.2 := by
      have htri1 := Int.natAbs_add_le
        ((s1.toRat.1 * (p3.toRat.2 : Int) + p3.toRat.1 * (s1.toRat.2 : Int)) * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2 : Nat) : Int) -
          ((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 949488118409084645196998 * (yHi.toRat.2 : Int) -
            yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 : Nat) : Int) -
            zLo.toRat.1 * pio2LoPH.toRat.1 * ((zHi.toRat.2 * yHi.toRat.2 : Nat) : Int)) *
          ((s1.toRat.2 * p3.toRat.2 : Nat) : Int))
        (((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 949488118409084645196998 * (yHi.toRat.2 : Int) -
            yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 : Nat) : Int) -
            zLo.toRat.1 * pio2LoPH.toRat.1 * ((zHi.toRat.2 * yHi.toRat.2 : Nat) : Int)) *
          ((s1.toRat.2 * p3.toRat.2 : Nat) : Int))
      rw [Int.sub_add_cancel] at htri1
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri1
      have htri2 := Int.natAbs_sub_le
        ((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 949488118409084645196998 * (yHi.toRat.2 : Int) -
          yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 : Nat) : Int))
        (zLo.toRat.1 * pio2LoPH.toRat.1 * ((zHi.toRat.2 * yHi.toRat.2 : Nat) : Int))
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri2
      have htri := Nat.le_trans htri1 (Nat.add_le_add_left (Nat.mul_le_mul_right (s1.toRat.2 * p3.toRat.2) htri2) _)
      rw [Nat.add_mul] at htri
      have hm := Nat.mul_le_mul_right (2 ^ (178 - N1)) htri
      rw [Nat.add_mul, Nat.add_mul] at hm
      let M := s1.toRat.2 * p3.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2
      have ht1 : _ ≤ M := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : 178 - N1 ≤ 203 - N1))) hs1p3_vs_exact
      have ht2 : ((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 949488118409084645196998 * (yHi.toRat.2 : Int) -
          yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 : Nat) : Int)).natAbs * (s1.toRat.2 * p3.toRat.2) * 2 ^ (178 - N1) ≤ M := by
        have h := Nat.mul_le_mul_right (s1.toRat.2 * p3.toRat.2) htarget_diff
        have hA : ((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 949488118409084645196998 * (yHi.toRat.2 : Int) -
            yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 : Nat) : Int)).natAbs * (s1.toRat.2 * p3.toRat.2) * 2 ^ (178 - N1) =
            ((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 949488118409084645196998 * (yHi.toRat.2 : Int) -
            yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 : Nat) : Int)).natAbs * 2 ^ (178 - N1) * (s1.toRat.2 * p3.toRat.2) := by ac_rfl
        have hB : zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2 * (s1.toRat.2 * p3.toRat.2) = M := by dsimp [M]; ac_rfl
        rw [hA, ← hB]; exact h
      have ht3 : zLo.toRat.1.natAbs * pio2LoPH.toRat.1.natAbs * (zHi.toRat.2 * yHi.toRat.2) * (s1.toRat.2 * p3.toRat.2) * 2 ^ (178 - N1) < M := by
        have h := Nat.mul_lt_mul_of_pos_right hp4_cap (Nat.mul_pos (Nat.mul_pos hdz1 hdyHi) (Nat.mul_pos hds1 hdp3))
        rw [Int.natAbs_mul, pio2LoPH_props.2.2] at h; dsimp only at h
        have hpow : 2 ^ (178 - N1) ≤ 2 ^ (179 - N1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h1 : zLo.toRat.1.natAbs * pio2LoPH.toRat.1.natAbs * (zHi.toRat.2 * yHi.toRat.2) * (s1.toRat.2 * p3.toRat.2) * 2 ^ (178 - N1) ≤
            zLo.toRat.1.natAbs * (-8407515482766138 : Int).natAbs * 2 ^ (179 - N1) * (zHi.toRat.2 * yHi.toRat.2 * (s1.toRat.2 * p3.toRat.2)) := by
          rw [pio2LoPH_props.2.2]; dsimp only
          have hA : zLo.toRat.1.natAbs * (-8407515482766138 : Int).natAbs * (zHi.toRat.2 * yHi.toRat.2) * (s1.toRat.2 * p3.toRat.2) * 2 ^ (178 - N1) =
              2 ^ (178 - N1) * (zLo.toRat.1.natAbs * (-8407515482766138 : Int).natAbs * (zHi.toRat.2 * yHi.toRat.2 * (s1.toRat.2 * p3.toRat.2))) := by ac_rfl
          have hB : zLo.toRat.1.natAbs * (-8407515482766138 : Int).natAbs * 2 ^ (179 - N1) * (zHi.toRat.2 * yHi.toRat.2 * (s1.toRat.2 * p3.toRat.2)) =
              2 ^ (179 - N1) * (zLo.toRat.1.natAbs * (-8407515482766138 : Int).natAbs * (zHi.toRat.2 * yHi.toRat.2 * (s1.toRat.2 * p3.toRat.2))) := by ac_rfl
          rw [hA, hB]; exact Nat.mul_le_mul_right _ hpow
        have hB : zLo.toRat.2 * 2 ^ 79 * (zHi.toRat.2 * yHi.toRat.2 * (s1.toRat.2 * p3.toRat.2)) = M := by dsimp [M]; ac_rfl
        exact Nat.lt_of_le_of_lt h1 (by rw [← hB]; exact h)
      have hL : (s1.toRat.1 * (p3.toRat.2 : Int) + p3.toRat.1 * (s1.toRat.2 : Int)).natAbs *
          (zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2) * 2 ^ (178 - N1) =
          ((s1.toRat.1 * (p3.toRat.2 : Int) + p3.toRat.1 * (s1.toRat.2 : Int)).natAbs * 2 ^ (176 - N1)) *
          (4 * (zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2)) := by
        have hp : 2 ^ (178 - N1) = 2 ^ (176 - N1) * 4 := by
          rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]; congr 1; omega
        rw [hp]; ac_rfl
      have hR : (s1.toRat.2 * p3.toRat.2) * (4 * (zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2)) = 4 * M := by dsimp [M]; ac_rfl
      exact Nat.lt_of_mul_lt_mul_right (by rw [← hL, hR]; omega)
    -- Step 7: `s2 = add_float s1 p3` has `|s2 - (s1 + p3)| ≤ 2^(N1 - 230)` and `|s2| < 2^(N1 - 175)`!
    let s2 := add_float s1 p3
    have hs2_err := round64_err_int _ (s1.toRat.2 * p3.toRat.2) (s1.signbit && p3.signbit)
      (ez - 47) (Nat.mul_pos hds1 hdp3) (by omega) (by omega) (by
        rw [show (-(ez - 47)).toNat = 176 - N1 by dsimp [ez]; omega,
            show (ez - 47).toNat = 0 by dsimp [ez]; omega, Nat.pow_zero, Nat.mul_one]; exact hs1p3_hi)
    rw [← add_float_eq s1 p3 hs1_fin hp3_fin] at hs2_err
    have hs2_fin := hs2_err.1
    have hds2 := den_pos s2 hs2_fin
    have hs2_diff : (s2.toRat.1 * ((s1.toRat.2 * p3.toRat.2 : Nat) : Int) -
        (s1.toRat.1 * (p3.toRat.2 : Int) + p3.toRat.1 * (s1.toRat.2 : Int)) * (s2.toRat.2 : Int)).natAbs *
        2 ^ (230 - N1) ≤ s1.toRat.2 * p3.toRat.2 * s2.toRat.2 := by
      have h := hs2_err.2
      rw [show (54 - (ez - 47)).toNat = 230 - N1 by dsimp [ez]; omega,
          show (ez - 47 - 54).toNat = 0 by dsimp [ez]; omega, Nat.pow_zero, Nat.mul_one] at h; exact h
    have hs2_hi : s2.toRat.1.natAbs * 2 ^ (175 - N1) < s2.toRat.2 := by
      have htri := Int.natAbs_add_le
        (s2.toRat.1 * ((s1.toRat.2 * p3.toRat.2 : Nat) : Int) -
          (s1.toRat.1 * (p3.toRat.2 : Int) + p3.toRat.1 * (s1.toRat.2 : Int)) * (s2.toRat.2 : Int))
        ((s1.toRat.1 * (p3.toRat.2 : Int) + p3.toRat.1 * (s1.toRat.2 : Int)) * (s2.toRat.2 : Int))
      rw [Int.sub_add_cancel] at htri; simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
      have hm := Nat.mul_le_mul_right (2 ^ (176 - N1)) htri; rw [Nat.add_mul] at hm
      have h1 : _ ≤ s1.toRat.2 * p3.toRat.2 * s2.toRat.2 :=
        Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : 176 - N1 ≤ 230 - N1))) hs2_diff
      have h2 := Nat.mul_lt_mul_of_pos_right hs1p3_hi hds2
      have hA : (s1.toRat.1 * (p3.toRat.2 : Int) + p3.toRat.1 * (s1.toRat.2 : Int)).natAbs * s2.toRat.2 * 2 ^ (176 - N1) =
          (s1.toRat.1 * (p3.toRat.2 : Int) + p3.toRat.1 * (s1.toRat.2 : Int)).natAbs * 2 ^ (176 - N1) * s2.toRat.2 := by ac_rfl
      have hL : s2.toRat.1.natAbs * (s1.toRat.2 * p3.toRat.2) * 2 ^ (176 - N1) =
          (s2.toRat.1.natAbs * 2 ^ (175 - N1)) * (2 * (s1.toRat.2 * p3.toRat.2)) := by
        have hp : 2 ^ (176 - N1) = 2 ^ (175 - N1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
        rw [hp]; ac_rfl
      have hR : s2.toRat.2 * (2 * (s1.toRat.2 * p3.toRat.2)) =
          s1.toRat.2 * p3.toRat.2 * s2.toRat.2 + s1.toRat.2 * p3.toRat.2 * s2.toRat.2 := by
        rw [Nat.two_mul, Nat.mul_add]; ac_rfl
      exact Nat.lt_of_mul_lt_mul_right (by rw [← hL, hR]; rw [hA] at hm; exact Nat.lt_of_le_of_lt hm (Nat.add_lt_add_of_le_of_lt h1 h2))
    -- Step 8: `yLo = add_float s2 p4` has `|s2 + p4| < 2^(N1 - 174)`, `|yLo - (s2 + p4)| ≤ 2^(N1 - 228)`, `|yLo| < 2^(N1 - 173)`!
    let yLo := add_float s2 p4
    have hs2p4_cap : (s2.toRat.1 * (p4.toRat.2 : Int) + p4.toRat.1 * (s2.toRat.2 : Int)).natAbs * 2 ^ (174 - N1) <
        s2.toRat.2 * p4.toRat.2 := by
      have htri := Int.natAbs_add_le (s2.toRat.1 * (p4.toRat.2 : Int)) (p4.toRat.1 * (s2.toRat.2 : Int))
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
      have hm := Nat.mul_le_mul_right (2 ^ (175 - N1)) htri; rw [Nat.add_mul] at hm
      have h1 := Nat.mul_lt_mul_of_pos_right hs2_hi hdp4
      have h2 := Nat.mul_lt_mul_of_pos_right hp4_hi hds2
      have hA : s2.toRat.1.natAbs * p4.toRat.2 * 2 ^ (175 - N1) < s2.toRat.2 * p4.toRat.2 := by
        have : s2.toRat.1.natAbs * p4.toRat.2 * 2 ^ (175 - N1) = s2.toRat.1.natAbs * 2 ^ (175 - N1) * p4.toRat.2 := by ac_rfl
        rw [this]; exact h1
      have hB : p4.toRat.1.natAbs * s2.toRat.2 * 2 ^ (175 - N1) < s2.toRat.2 * p4.toRat.2 := by
        have hstep := Nat.mul_le_mul_left (p4.toRat.1.natAbs * s2.toRat.2) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 175 - N1 ≤ 178 - N1))
        have : p4.toRat.1.natAbs * s2.toRat.2 * 2 ^ (178 - N1) = p4.toRat.1.natAbs * 2 ^ (178 - N1) * s2.toRat.2 := by ac_rfl
        rw [this] at hstep; rw [Nat.mul_comm p4.toRat.2] at h2; exact Nat.lt_of_le_of_lt hstep h2
      have hL : (s2.toRat.1 * (p4.toRat.2 : Int) + p4.toRat.1 * (s2.toRat.2 : Int)).natAbs * 2 ^ (175 - N1) =
          ((s2.toRat.1 * (p4.toRat.2 : Int) + p4.toRat.1 * (s2.toRat.2 : Int)).natAbs * 2 ^ (174 - N1)) * 2 := by
        have hp : 2 ^ (175 - N1) = 2 ^ (174 - N1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
        rw [hp, ← Nat.mul_assoc]
      exact Nat.lt_of_mul_lt_mul_right (by rw [← hL]; omega : _ * 2 < (s2.toRat.2 * p4.toRat.2) * 2)
    have hyLo_err := round64_err_int _ (s2.toRat.2 * p4.toRat.2) (s2.signbit && p4.signbit)
      (ez - 45) (Nat.mul_pos hds2 hdp4) (by omega) (by omega) (by
        rw [show (-(ez - 45)).toNat = 174 - N1 by dsimp [ez]; omega,
            show (ez - 45).toNat = 0 by dsimp [ez]; omega, Nat.pow_zero, Nat.mul_one]; exact hs2p4_cap)
    rw [← add_float_eq s2 p4 hs2_fin hp4_fin] at hyLo_err
    have hyLo_fin := hyLo_err.1
    have hdyLo := den_pos yLo hyLo_fin
    have hyLo_diff : (yLo.toRat.1 * ((s2.toRat.2 * p4.toRat.2 : Nat) : Int) -
        (s2.toRat.1 * (p4.toRat.2 : Int) + p4.toRat.1 * (s2.toRat.2 : Int)) * (yLo.toRat.2 : Int)).natAbs *
        2 ^ (228 - N1) ≤ s2.toRat.2 * p4.toRat.2 * yLo.toRat.2 := by
      have h := hyLo_err.2
      rw [show (54 - (ez - 45)).toNat = 228 - N1 by dsimp [ez]; omega,
          show (ez - 45 - 54).toNat = 0 by dsimp [ez]; omega, Nat.pow_zero, Nat.mul_one] at h; exact h
    have hyLo_hi : yLo.toRat.1.natAbs * 2 ^ (173 - N1) < yLo.toRat.2 := by
      have htri := Int.natAbs_add_le
        (yLo.toRat.1 * ((s2.toRat.2 * p4.toRat.2 : Nat) : Int) -
          (s2.toRat.1 * (p4.toRat.2 : Int) + p4.toRat.1 * (s2.toRat.2 : Int)) * (yLo.toRat.2 : Int))
        ((s2.toRat.1 * (p4.toRat.2 : Int) + p4.toRat.1 * (s2.toRat.2 : Int)) * (yLo.toRat.2 : Int))
      rw [Int.sub_add_cancel] at htri; simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
      have hm := Nat.mul_le_mul_right (2 ^ (174 - N1)) htri; rw [Nat.add_mul] at hm
      have h1 : _ ≤ s2.toRat.2 * p4.toRat.2 * yLo.toRat.2 :=
        Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : 174 - N1 ≤ 228 - N1))) hyLo_diff
      have h2 := Nat.mul_lt_mul_of_pos_right hs2p4_cap hdyLo
      have hA : (s2.toRat.1 * (p4.toRat.2 : Int) + p4.toRat.1 * (s2.toRat.2 : Int)).natAbs * yLo.toRat.2 * 2 ^ (174 - N1) =
          (s2.toRat.1 * (p4.toRat.2 : Int) + p4.toRat.1 * (s2.toRat.2 : Int)).natAbs * 2 ^ (174 - N1) * yLo.toRat.2 := by ac_rfl
      have hL : yLo.toRat.1.natAbs * (s2.toRat.2 * p4.toRat.2) * 2 ^ (174 - N1) =
          (yLo.toRat.1.natAbs * 2 ^ (173 - N1)) * (2 * (s2.toRat.2 * p4.toRat.2)) := by
        have hp : 2 ^ (174 - N1) = 2 ^ (173 - N1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
        rw [hp]; ac_rfl
      have hR : yLo.toRat.2 * (2 * (s2.toRat.2 * p4.toRat.2)) =
          s2.toRat.2 * p4.toRat.2 * yLo.toRat.2 + s2.toRat.2 * p4.toRat.2 * yLo.toRat.2 := by
        rw [Nat.two_mul, Nat.mul_add]; ac_rfl
      exact Nat.lt_of_mul_lt_mul_right (by rw [← hL, hR]; rw [hA] at hm; exact Nat.lt_of_le_of_lt hm (Nat.add_lt_add_of_le_of_lt h1 h2))
    -- Ratio bound `|yLo| * 2^40 ≤ |yHi|` (in fact `|yLo| * 2^44 < |yHi|` since `173 - N1 = (129 - N1) + 44`!)
    have hyLo_ratio : yLo.toRat.1.natAbs * 2 ^ 40 * yHi.toRat.2 ≤ yHi.toRat.1.natAbs * yLo.toRat.2 := by
      have h1 := Nat.mul_le_mul (Nat.le_of_lt hyLo_hi) hyHi_lo_and_sgn.1
      have hpow : 2 ^ 40 * 2 ^ (129 - N1) ≤ 2 ^ (173 - N1) := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hstep : yLo.toRat.1.natAbs * 2 ^ 40 * yHi.toRat.2 * 2 ^ (129 - N1) ≤
          (yLo.toRat.1.natAbs * 2 ^ (173 - N1)) * yHi.toRat.2 := by
        have hA : yLo.toRat.1.natAbs * 2 ^ 40 * yHi.toRat.2 * 2 ^ (129 - N1) =
            (2 ^ 40 * 2 ^ (129 - N1)) * (yLo.toRat.1.natAbs * yHi.toRat.2) := by ac_rfl
        have hB : (yLo.toRat.1.natAbs * 2 ^ (173 - N1)) * yHi.toRat.2 =
            2 ^ (173 - N1) * (yLo.toRat.1.natAbs * yHi.toRat.2) := by ac_rfl
        rw [hA, hB]; exact Nat.mul_le_mul_right _ hpow
      have hR : yLo.toRat.2 * (yHi.toRat.1.natAbs * 2 ^ (129 - N1)) =
          (yHi.toRat.1.natAbs * yLo.toRat.2) * 2 ^ (129 - N1) := by ac_rfl
      exact Nat.le_of_mul_le_mul_right (Nat.le_trans hstep (by rw [← hR]; exact h1)) (Nat.two_pow_pos (129 - N1))
    -- Final accuracy bound: combine `(yHi + yLo) - (zHi + zLo)*(pio2Hi + pio2Lo)` (`≤ 2^(N1 - 202) ≤ 2^(-74)`)
    -- with `|(zHi + zLo) - f/2^128| * (pio2Hi + pio2Lo)` (`≤ 2^(-78)`) -> total `≤ 2^(-74)`!
    -- Wait: check `N1 = 128`: `2^(128 - 202) = 2^(-74)`, plus `2^(-78)` would be slightly `> 2^(-74)`!
    -- Instead keep `2^(203 - N1)` for `hs1p3_vs_exact` (which gave `6/8 = 3/4` of `2^(N1 - 203)`!),
    -- plus `hs2_diff` (`2^(N1 - 230)`), `hyLo_diff` (`2^(N1 - 228)`), `hp4_diff` (`2^(N1 - 233)`)
    -- -> `|(yHi + yLo) - (zHi + zLo)*(pio2Hi + pio2Lo)| ≤ (7/8) * 2^(N1 - 203)`!
    -- Wait: `(1 + 1/16) * 2^(128 - 203) = (17/16) * 2^(-75)` and `|f/2^128 - (zHi+zLo)|*(pio2Hi+pio2Lo) ≤ (1/2) * 2^(-78) * 2 = 2^(-78)`!
    -- Total `≤ (17/16) * 2^(-75) + 2^(-78) = (18/16) * 2^(-75) < 2 * 2^(-75) = 2^(-74)`!!
    have hy_vs_z :
        ((yHi.toRat.1 * (yLo.toRat.2 : Int) + yLo.toRat.1 * (yHi.toRat.2 : Int)) * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 : Nat) : Int) -
          (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 949488118409084645196998 * ((yHi.toRat.2 * yLo.toRat.2 : Nat) : Int)).natAbs *
          2 ^ (202 - N1) * 4 ≤
        (yHi.toRat.2 * yLo.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79) * 3 := by
      -- Identity: `(yHi + yLo) - (zHi + zLo)*(pio2Hi + pio2Lo)`
      -- `= (yLo - (s2 + p4)) + (s2 - (s1 + p3)) + (p4 - zLo * pio2Lo)`
      -- `+ ((s1 + p3) - ((zHi + zLo)*(pio2Hi + pio2Lo) - yHi - zLo * pio2Lo))`!
      have hid : ((yHi.toRat.1 * (yLo.toRat.2 : Int) + yLo.toRat.1 * (yHi.toRat.2 : Int)) * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 : Nat) : Int) -
          (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 949488118409084645196998 * ((yHi.toRat.2 * yLo.toRat.2 : Nat) : Int)) *
          ((s1.toRat.2 * p3.toRat.2 * s2.toRat.2 * p4.toRat.2 : Nat) : Int) =
          (yLo.toRat.1 * ((s2.toRat.2 * p4.toRat.2 : Nat) : Int) -
            (s2.toRat.1 * (p4.toRat.2 : Int) + p4.toRat.1 * (s2.toRat.2 : Int)) * (yLo.toRat.2 : Int)) *
            ((yHi.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * s1.toRat.2 * p3.toRat.2 : Nat) : Int) +
          (s2.toRat.1 * ((s1.toRat.2 * p3.toRat.2 : Nat) : Int) -
            (s1.toRat.1 * (p3.toRat.2 : Int) + p3.toRat.1 * (s1.toRat.2 : Int)) * (s2.toRat.2 : Int)) *
            ((yHi.toRat.2 * yLo.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * p4.toRat.2 : Nat) : Int) +
          (p4.toRat.1 * ((zLo.toRat.2 * pio2LoPH.toRat.2 : Nat) : Int) -
            (zLo.toRat.1 * pio2LoPH.toRat.1) * (p4.toRat.2 : Int)) *
            ((yHi.toRat.2 * yLo.toRat.2 * zHi.toRat.2 * s1.toRat.2 * p3.toRat.2 * s2.toRat.2 : Nat) : Int) +
          ((s1.toRat.1 * (p3.toRat.2 : Int) + p3.toRat.1 * (s1.toRat.2 : Int)) * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2 : Nat) : Int) -
            ((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 949488118409084645196998 * (yHi.toRat.2 : Int) -
              yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 : Nat) : Int) -
              zLo.toRat.1 * pio2LoPH.toRat.1 * ((zHi.toRat.2 * yHi.toRat.2 : Nat) : Int)) *
            ((s1.toRat.2 * p3.toRat.2 : Nat) : Int)) * ((yLo.toRat.2 * s2.toRat.2 * p4.toRat.2 : Nat) : Int) := by
        have hlo_den : pio2LoPH.toRat.2 = 2 ^ 79 := by rw [pio2LoPH_props.2.2]
        rw [hlo_den]
        generalize zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int) = Z
        generalize s1.toRat.1 * (p3.toRat.2 : Int) + p3.toRat.1 * (s1.toRat.2 : Int) = SP
        simp only [Int.natCast_mul, Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
        have t1 : yHi.toRat.1 * (yLo.toRat.2 : Int) * ((zHi.toRat.2 : Int) * (zLo.toRat.2 : Int) * ((2 ^ 79 : Nat) : Int)) *
            ((s1.toRat.2 : Int) * (p3.toRat.2 : Int) * (s2.toRat.2 : Int) * (p4.toRat.2 : Int)) =
            yHi.toRat.1 * ((zHi.toRat.2 : Int) * (zLo.toRat.2 : Int) * ((2 ^ 79 : Nat) : Int)) * ((s1.toRat.2 : Int) * (p3.toRat.2 : Int)) *
            ((yLo.toRat.2 : Int) * (s2.toRat.2 : Int) * (p4.toRat.2 : Int)) := by ac_rfl
        have t2 : yLo.toRat.1 * (yHi.toRat.2 : Int) * ((zHi.toRat.2 : Int) * (zLo.toRat.2 : Int) * ((2 ^ 79 : Nat) : Int)) *
            ((s1.toRat.2 : Int) * (p3.toRat.2 : Int) * (s2.toRat.2 : Int) * (p4.toRat.2 : Int)) =
            yLo.toRat.1 * ((s2.toRat.2 : Int) * (p4.toRat.2 : Int)) *
            ((yHi.toRat.2 : Int) * (zHi.toRat.2 : Int) * (zLo.toRat.2 : Int) * ((2 ^ 79 : Nat) : Int) * (s1.toRat.2 : Int) * (p3.toRat.2 : Int)) := by ac_rfl
        have t3 : Z * 949488118409084645196998 * ((yHi.toRat.2 : Int) * (yLo.toRat.2 : Int)) *
            ((s1.toRat.2 : Int) * (p3.toRat.2 : Int) * (s2.toRat.2 : Int) * (p4.toRat.2 : Int)) =
            Z * 949488118409084645196998 * (yHi.toRat.2 : Int) *
            ((s1.toRat.2 : Int) * (p3.toRat.2 : Int)) * ((yLo.toRat.2 : Int) * (s2.toRat.2 : Int) * (p4.toRat.2 : Int)) := by ac_rfl
        have t4 : s2.toRat.1 * (p4.toRat.2 : Int) * (yLo.toRat.2 : Int) *
            ((yHi.toRat.2 : Int) * (zHi.toRat.2 : Int) * (zLo.toRat.2 : Int) * ((2 ^ 79 : Nat) : Int) * (s1.toRat.2 : Int) * (p3.toRat.2 : Int)) =
            s2.toRat.1 * ((s1.toRat.2 : Int) * (p3.toRat.2 : Int)) *
            ((yHi.toRat.2 : Int) * (yLo.toRat.2 : Int) * (zHi.toRat.2 : Int) * (zLo.toRat.2 : Int) * ((2 ^ 79 : Nat) : Int) * (p4.toRat.2 : Int)) := by ac_rfl
        have t5 : p4.toRat.1 * (s2.toRat.2 : Int) * (yLo.toRat.2 : Int) *
            ((yHi.toRat.2 : Int) * (zHi.toRat.2 : Int) * (zLo.toRat.2 : Int) * ((2 ^ 79 : Nat) : Int) * (s1.toRat.2 : Int) * (p3.toRat.2 : Int)) =
            p4.toRat.1 * ((zLo.toRat.2 : Int) * ((2 ^ 79 : Nat) : Int)) *
            ((yHi.toRat.2 : Int) * (yLo.toRat.2 : Int) * (zHi.toRat.2 : Int) * (s1.toRat.2 : Int) * (p3.toRat.2 : Int) * (s2.toRat.2 : Int)) := by ac_rfl
        have t6 : SP * (s2.toRat.2 : Int) *
            ((yHi.toRat.2 : Int) * (yLo.toRat.2 : Int) * (zHi.toRat.2 : Int) * (zLo.toRat.2 : Int) * ((2 ^ 79 : Nat) : Int) * (p4.toRat.2 : Int)) =
            SP * ((zHi.toRat.2 : Int) * (zLo.toRat.2 : Int) * ((2 ^ 79 : Nat) : Int) * (yHi.toRat.2 : Int)) *
            ((yLo.toRat.2 : Int) * (s2.toRat.2 : Int) * (p4.toRat.2 : Int)) := by ac_rfl
        have t7 : zLo.toRat.1 * pio2LoPH.toRat.1 * (p4.toRat.2 : Int) *
            ((yHi.toRat.2 : Int) * (yLo.toRat.2 : Int) * (zHi.toRat.2 : Int) * (s1.toRat.2 : Int) * (p3.toRat.2 : Int) * (s2.toRat.2 : Int)) =
            zLo.toRat.1 * pio2LoPH.toRat.1 * ((zHi.toRat.2 : Int) * (yHi.toRat.2 : Int)) * ((s1.toRat.2 : Int) * (p3.toRat.2 : Int)) *
            ((yLo.toRat.2 : Int) * (s2.toRat.2 : Int) * (p4.toRat.2 : Int)) := by ac_rfl
        rw [t1, t2, t3, t4, t5, t6, t7]; omega
      have ha := congrArg Int.natAbs hid
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha
      let E1 := (yLo.toRat.1 * ((s2.toRat.2 * p4.toRat.2 : Nat) : Int) -
        (s2.toRat.1 * (p4.toRat.2 : Int) + p4.toRat.1 * (s2.toRat.2 : Int)) * (yLo.toRat.2 : Int)) *
        ((yHi.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * s1.toRat.2 * p3.toRat.2 : Nat) : Int)
      let E2 := (s2.toRat.1 * ((s1.toRat.2 * p3.toRat.2 : Nat) : Int) -
        (s1.toRat.1 * (p3.toRat.2 : Int) + p3.toRat.1 * (s1.toRat.2 : Int)) * (s2.toRat.2 : Int)) *
        ((yHi.toRat.2 * yLo.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * p4.toRat.2 : Nat) : Int)
      let E3 := (p4.toRat.1 * ((zLo.toRat.2 * pio2LoPH.toRat.2 : Nat) : Int) -
        (zLo.toRat.1 * pio2LoPH.toRat.1) * (p4.toRat.2 : Int)) *
        ((yHi.toRat.2 * yLo.toRat.2 * zHi.toRat.2 * s1.toRat.2 * p3.toRat.2 * s2.toRat.2 : Nat) : Int)
      let E4 := ((s1.toRat.1 * (p3.toRat.2 : Int) + p3.toRat.1 * (s1.toRat.2 : Int)) * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2 : Nat) : Int) -
        ((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 949488118409084645196998 * (yHi.toRat.2 : Int) -
          yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 : Nat) : Int) -
          zLo.toRat.1 * pio2LoPH.toRat.1 * ((zHi.toRat.2 * yHi.toRat.2 : Nat) : Int)) *
        ((s1.toRat.2 * p3.toRat.2 : Nat) : Int)) * ((yLo.toRat.2 * s2.toRat.2 * p4.toRat.2 : Nat) : Int)
      have htri : (E1 + E2 + E3 + E4).natAbs ≤ E1.natAbs + E2.natAbs + E3.natAbs + E4.natAbs := by
        have h1 := Int.natAbs_add_le (E1 + E2 + E3) E4
        have h2 := Int.natAbs_add_le (E1 + E2) E3
        have h3 := Int.natAbs_add_le E1 E2
        omega
      change _ = (E1 + E2 + E3 + E4).natAbs at ha
      rw [← ha] at htri
      let M := yHi.toRat.2 * yLo.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * (s1.toRat.2 * p3.toRat.2 * s2.toRat.2 * p4.toRat.2)
      have hm := Nat.mul_le_mul_right (2 ^ (202 - N1) * 4) htri
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at hm
      -- `E4 * 2^(202-N1) * 4 = E4 * 2^(203-N1) * 2 ≤ 2 * M`; `E1, E2, E3` each `≤ M / 2^20`, so `E1 + E2 + E3 ≤ M`!
      have hE4 : E4.natAbs * (2 ^ (202 - N1) * 4) ≤ 2 * M := by
        dsimp only [E4]; rw [Int.natAbs_mul, Int.natAbs_natCast]
        have h := Nat.mul_le_mul_right (2 * (yLo.toRat.2 * s2.toRat.2 * p4.toRat.2)) hs1p3_vs_exact
        have hpow : 2 ^ (202 - N1) * 4 = 2 ^ (203 - N1) * 2 := by
          rw [show 2 ^ (203 - N1) = 2 ^ (202 - N1) * 2 by rw [← Nat.pow_succ]; congr 1; omega, Nat.mul_assoc]
        have hA : ((s1.toRat.1 * (p3.toRat.2 : Int) + p3.toRat.1 * (s1.toRat.2 : Int)) * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2 : Nat) : Int) -
            ((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 949488118409084645196998 * (yHi.toRat.2 : Int) -
              yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 : Nat) : Int) -
              zLo.toRat.1 * pio2LoPH.toRat.1 * ((zHi.toRat.2 * yHi.toRat.2 : Nat) : Int)) *
            ((s1.toRat.2 * p3.toRat.2 : Nat) : Int)).natAbs * (yLo.toRat.2 * s2.toRat.2 * p4.toRat.2) * (2 ^ (202 - N1) * 4) =
            ((s1.toRat.1 * (p3.toRat.2 : Int) + p3.toRat.1 * (s1.toRat.2 : Int)) * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2 : Nat) : Int) -
            ((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 949488118409084645196998 * (yHi.toRat.2 : Int) -
              yHi.toRat.1 * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 : Nat) : Int) -
              zLo.toRat.1 * pio2LoPH.toRat.1 * ((zHi.toRat.2 * yHi.toRat.2 : Nat) : Int)) *
            ((s1.toRat.2 * p3.toRat.2 : Nat) : Int)).natAbs * 2 ^ (203 - N1) * (2 * (yLo.toRat.2 * s2.toRat.2 * p4.toRat.2)) := by
          rw [hpow]; ac_rfl
        have hB : s1.toRat.2 * p3.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * yHi.toRat.2 * (2 * (yLo.toRat.2 * s2.toRat.2 * p4.toRat.2)) = 2 * M := by
          dsimp [M]; ac_rfl
        rw [hA, ← hB]; exact h
      have hE1 : E1.natAbs * (2 ^ (202 - N1) * 4) * 3 ≤ M := by
        dsimp only [E1]; rw [Int.natAbs_mul, Int.natAbs_natCast]
        have h := Nat.mul_le_mul_right (yHi.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * s1.toRat.2 * p3.toRat.2) hyLo_diff
        have hpow : 2 ^ (202 - N1) * 4 * 3 ≤ 2 ^ (228 - N1) := by
          have : 2 ^ (202 - N1) * 16 ≤ 2 ^ (228 - N1) := by
            rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have h1 : (yLo.toRat.1 * ((s2.toRat.2 * p4.toRat.2 : Nat) : Int) -
            (s2.toRat.1 * (p4.toRat.2 : Int) + p4.toRat.1 * (s2.toRat.2 : Int)) * (yLo.toRat.2 : Int)).natAbs *
            (yHi.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * s1.toRat.2 * p3.toRat.2) * (2 ^ (202 - N1) * 4) * 3 ≤
            (yLo.toRat.1 * ((s2.toRat.2 * p4.toRat.2 : Nat) : Int) -
            (s2.toRat.1 * (p4.toRat.2 : Int) + p4.toRat.1 * (s2.toRat.2 : Int)) * (yLo.toRat.2 : Int)).natAbs * 2 ^ (228 - N1) *
            (yHi.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * s1.toRat.2 * p3.toRat.2) := by
          calc
            _ = (2 ^ (202 - N1) * 4 * 3) * ((yLo.toRat.1 * ((s2.toRat.2 * p4.toRat.2 : Nat) : Int) -
                (s2.toRat.1 * (p4.toRat.2 : Int) + p4.toRat.1 * (s2.toRat.2 : Int)) * (yLo.toRat.2 : Int)).natAbs *
                (yHi.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * s1.toRat.2 * p3.toRat.2)) := by ac_rfl
            _ ≤ 2 ^ (228 - N1) * ((yLo.toRat.1 * ((s2.toRat.2 * p4.toRat.2 : Nat) : Int) -
                (s2.toRat.1 * (p4.toRat.2 : Int) + p4.toRat.1 * (s2.toRat.2 : Int)) * (yLo.toRat.2 : Int)).natAbs *
                (yHi.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * s1.toRat.2 * p3.toRat.2)) := Nat.mul_le_mul_right _ hpow
            _ = _ := by ac_rfl
        have hB : s2.toRat.2 * p4.toRat.2 * yLo.toRat.2 * (yHi.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * s1.toRat.2 * p3.toRat.2) = M := by
          dsimp [M]; ac_rfl
        exact Nat.le_trans h1 (by rw [← hB]; exact h)
      have hE2 : E2.natAbs * (2 ^ (202 - N1) * 4) * 3 ≤ M := by
        dsimp only [E2]; rw [Int.natAbs_mul, Int.natAbs_natCast]
        have h := Nat.mul_le_mul_right (yHi.toRat.2 * yLo.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * p4.toRat.2) hs2_diff
        have hpow : 2 ^ (202 - N1) * 4 * 3 ≤ 2 ^ (230 - N1) := by
          have : 2 ^ (202 - N1) * 16 ≤ 2 ^ (230 - N1) := by
            rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have h1 : (s2.toRat.1 * ((s1.toRat.2 * p3.toRat.2 : Nat) : Int) -
            (s1.toRat.1 * (p3.toRat.2 : Int) + p3.toRat.1 * (s1.toRat.2 : Int)) * (s2.toRat.2 : Int)).natAbs *
            (yHi.toRat.2 * yLo.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * p4.toRat.2) * (2 ^ (202 - N1) * 4) * 3 ≤
            (s2.toRat.1 * ((s1.toRat.2 * p3.toRat.2 : Nat) : Int) -
            (s1.toRat.1 * (p3.toRat.2 : Int) + p3.toRat.1 * (s1.toRat.2 : Int)) * (s2.toRat.2 : Int)).natAbs * 2 ^ (230 - N1) *
            (yHi.toRat.2 * yLo.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * p4.toRat.2) := by
          calc
            _ = (2 ^ (202 - N1) * 4 * 3) * ((s2.toRat.1 * ((s1.toRat.2 * p3.toRat.2 : Nat) : Int) -
                (s1.toRat.1 * (p3.toRat.2 : Int) + p3.toRat.1 * (s1.toRat.2 : Int)) * (s2.toRat.2 : Int)).natAbs *
                (yHi.toRat.2 * yLo.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * p4.toRat.2)) := by ac_rfl
            _ ≤ 2 ^ (230 - N1) * ((s2.toRat.1 * ((s1.toRat.2 * p3.toRat.2 : Nat) : Int) -
                (s1.toRat.1 * (p3.toRat.2 : Int) + p3.toRat.1 * (s1.toRat.2 : Int)) * (s2.toRat.2 : Int)).natAbs *
                (yHi.toRat.2 * yLo.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * p4.toRat.2)) := Nat.mul_le_mul_right _ hpow
            _ = _ := by ac_rfl
        have hB : s1.toRat.2 * p3.toRat.2 * s2.toRat.2 * (yHi.toRat.2 * yLo.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 * p4.toRat.2) = M := by
          dsimp [M]; ac_rfl
        exact Nat.le_trans h1 (by rw [← hB]; exact h)
      have hE3 : E3.natAbs * (2 ^ (202 - N1) * 4) * 3 ≤ M := by
        dsimp only [E3]; rw [Int.natAbs_mul, Int.natAbs_natCast]
        have h := Nat.mul_le_mul_right (yHi.toRat.2 * yLo.toRat.2 * zHi.toRat.2 * s1.toRat.2 * p3.toRat.2 * s2.toRat.2) hp4_diff
        have hpow : 2 ^ (202 - N1) * 4 * 3 ≤ 2 ^ (233 - N1) := by
          have : 2 ^ (202 - N1) * 16 ≤ 2 ^ (233 - N1) := by
            rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have h1 : (p4.toRat.1 * ((zLo.toRat.2 * pio2LoPH.toRat.2 : Nat) : Int) -
            (zLo.toRat.1 * pio2LoPH.toRat.1) * (p4.toRat.2 : Int)).natAbs *
            (yHi.toRat.2 * yLo.toRat.2 * zHi.toRat.2 * s1.toRat.2 * p3.toRat.2 * s2.toRat.2) * (2 ^ (202 - N1) * 4) * 3 ≤
            (p4.toRat.1 * ((zLo.toRat.2 * pio2LoPH.toRat.2 : Nat) : Int) -
            (zLo.toRat.1 * pio2LoPH.toRat.1) * (p4.toRat.2 : Int)).natAbs * 2 ^ (233 - N1) *
            (yHi.toRat.2 * yLo.toRat.2 * zHi.toRat.2 * s1.toRat.2 * p3.toRat.2 * s2.toRat.2) := by
          calc
            _ = (2 ^ (202 - N1) * 4 * 3) * ((p4.toRat.1 * ((zLo.toRat.2 * pio2LoPH.toRat.2 : Nat) : Int) -
                (zLo.toRat.1 * pio2LoPH.toRat.1) * (p4.toRat.2 : Int)).natAbs *
                (yHi.toRat.2 * yLo.toRat.2 * zHi.toRat.2 * s1.toRat.2 * p3.toRat.2 * s2.toRat.2)) := by ac_rfl
            _ ≤ 2 ^ (233 - N1) * ((p4.toRat.1 * ((zLo.toRat.2 * pio2LoPH.toRat.2 : Nat) : Int) -
                (zLo.toRat.1 * pio2LoPH.toRat.1) * (p4.toRat.2 : Int)).natAbs *
                (yHi.toRat.2 * yLo.toRat.2 * zHi.toRat.2 * s1.toRat.2 * p3.toRat.2 * s2.toRat.2)) := Nat.mul_le_mul_right _ hpow
            _ = _ := by ac_rfl
        have hB : zLo.toRat.2 * pio2LoPH.toRat.2 * p4.toRat.2 *
            (yHi.toRat.2 * yLo.toRat.2 * zHi.toRat.2 * s1.toRat.2 * p3.toRat.2 * s2.toRat.2) = M := by
          rw [pio2LoPH_props.2.2]; dsimp [M]; ac_rfl
        exact Nat.le_trans h1 (by rw [← hB]; exact h)
      have hL : ((yHi.toRat.1 * (yLo.toRat.2 : Int) + yLo.toRat.1 * (yHi.toRat.2 : Int)) * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 : Nat) : Int) -
          (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 949488118409084645196998 * ((yHi.toRat.2 * yLo.toRat.2 : Nat) : Int)).natAbs *
          (s1.toRat.2 * p3.toRat.2 * s2.toRat.2 * p4.toRat.2) * (2 ^ (202 - N1) * 4) =
          (((yHi.toRat.1 * (yLo.toRat.2 : Int) + yLo.toRat.1 * (yHi.toRat.2 : Int)) * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 : Nat) : Int) -
          (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 949488118409084645196998 * ((yHi.toRat.2 * yLo.toRat.2 : Nat) : Int)).natAbs *
          2 ^ (202 - N1) * 4) * (s1.toRat.2 * p3.toRat.2 * s2.toRat.2 * p4.toRat.2) := by ac_rfl
      have hR : ((yHi.toRat.2 * yLo.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79) * 3) *
          (s1.toRat.2 * p3.toRat.2 * s2.toRat.2 * p4.toRat.2) = 3 * M := by dsimp [M]; ac_rfl
      exact Nat.le_of_mul_le_mul_right (by
          rw [← hL, hR]
          have h123 : (E1.natAbs * (2 ^ (202 - N1) * 4) + E2.natAbs * (2 ^ (202 - N1) * 4) + E3.natAbs * (2 ^ (202 - N1) * 4)) * 3 ≤ M * 3 := by
            have hM3 : M * 3 = M + M + M := by rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_one]
            rw [Nat.add_mul, Nat.add_mul, hM3]
            exact Nat.add_le_add (Nat.add_le_add hE1 hE2) hE3
          have h123' : E1.natAbs * (2 ^ (202 - N1) * 4) + E2.natAbs * (2 ^ (202 - N1) * 4) + E3.natAbs * (2 ^ (202 - N1) * 4) ≤ M :=
            Nat.le_of_mul_le_mul_right h123 (by decide)
          exact Nat.le_trans hm (by rw [show (3 : Nat) = 1 + 2 by decide, Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add h123' hE4))
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hds1 hdp3) hds2) hdp4)
    -- Finally combine `hy_vs_z` (`≤ (3/4) * 2^(-74)`) with `hff_err` (`≤ 2^(-78) < (1/4) * 2^(-74)`):
    have hfinal_err : ((yHi.toRat.1 * (yLo.toRat.2 : Int) + yLo.toRat.1 * (yHi.toRat.2 : Int)) * (2 ^ 207 : Nat) -
        f.val * 949488118409084645196998 * ((yHi.toRat.2 * yLo.toRat.2 : Nat) : Int)).natAbs *
        2 ^ 74 ≤ (yHi.toRat.2 * yLo.toRat.2) * 2 ^ 207 := by
      have hid : ((yHi.toRat.1 * (yLo.toRat.2 : Int) + yLo.toRat.1 * (yHi.toRat.2 : Int)) * (2 ^ 207 : Nat) -
          f.val * 949488118409084645196998 * ((yHi.toRat.2 * yLo.toRat.2 : Nat) : Int)) * ((zHi.toRat.2 * zLo.toRat.2 : Nat) : Int) =
          ((yHi.toRat.1 * (yLo.toRat.2 : Int) + yLo.toRat.1 * (yHi.toRat.2 : Int)) * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 : Nat) : Int) -
            (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 949488118409084645196998 * ((yHi.toRat.2 * yLo.toRat.2 : Nat) : Int)) *
            (2 ^ 128 : Nat) +
          ((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * (2 ^ 128 : Nat) -
            f.val * ((zHi.toRat.2 * zLo.toRat.2 : Nat) : Int)) *
            (949488118409084645196998 * ((yHi.toRat.2 * yLo.toRat.2 : Nat) : Int)) := by
        have h207 : ((2 ^ 207 : Nat) : Int) = (2 ^ 79 : Nat) * (2 ^ 128 : Nat) := by
          rw [← Int.natCast_mul, ← Nat.pow_add]
        rw [h207]; simp only [Int.natCast_mul, Int.sub_mul]
        have t1 : (yHi.toRat.1 * (yLo.toRat.2 : Int) + yLo.toRat.1 * (yHi.toRat.2 : Int)) *
            (((2 ^ 79 : Nat) : Int) * ((2 ^ 128 : Nat) : Int)) * ((zHi.toRat.2 : Int) * (zLo.toRat.2 : Int)) =
            (yHi.toRat.1 * (yLo.toRat.2 : Int) + yLo.toRat.1 * (yHi.toRat.2 : Int)) *
            ((zHi.toRat.2 : Int) * (zLo.toRat.2 : Int) * ((2 ^ 79 : Nat) : Int)) * ((2 ^ 128 : Nat) : Int) := by ac_rfl
        have t2 : (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 949488118409084645196998 *
            ((yHi.toRat.2 : Int) * (yLo.toRat.2 : Int)) * ((2 ^ 128 : Nat) : Int) =
            (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * ((2 ^ 128 : Nat) : Int) *
            (949488118409084645196998 * ((yHi.toRat.2 : Int) * (yLo.toRat.2 : Int))) := by ac_rfl
        have t3 : f.val * 949488118409084645196998 * ((yHi.toRat.2 : Int) * (yLo.toRat.2 : Int)) *
            ((zHi.toRat.2 : Int) * (zLo.toRat.2 : Int)) =
            f.val * ((zHi.toRat.2 : Int) * (zLo.toRat.2 : Int)) *
            (949488118409084645196998 * ((yHi.toRat.2 : Int) * (yLo.toRat.2 : Int))) := by ac_rfl
        rw [t1, t2, t3]; omega
      have ha := congrArg Int.natAbs hid
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha
      have htri := Int.natAbs_add_le
        (((yHi.toRat.1 * (yLo.toRat.2 : Int) + yLo.toRat.1 * (yHi.toRat.2 : Int)) * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 : Nat) : Int) -
          (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 949488118409084645196998 * ((yHi.toRat.2 * yLo.toRat.2 : Nat) : Int)) *
          (2 ^ 128 : Nat))
        (((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * (2 ^ 128 : Nat) -
          f.val * ((zHi.toRat.2 * zLo.toRat.2 : Nat) : Int)) *
          (949488118409084645196998 * ((yHi.toRat.2 * yLo.toRat.2 : Nat) : Int)))
      rw [← ha] at htri
      simp only [Int.natAbs_mul, Int.natAbs_natCast,
        show (949488118409084645196998 : Int).natAbs = 949488118409084645196998 by decide] at htri
      let M := yHi.toRat.2 * yLo.toRat.2 * 2 ^ 207 * (zHi.toRat.2 * zLo.toRat.2)
      have hm := Nat.mul_le_mul_right (2 ^ 74 * 4) htri; rw [Nat.add_mul] at hm
      have ht1 : ((yHi.toRat.1 * (yLo.toRat.2 : Int) + yLo.toRat.1 * (yHi.toRat.2 : Int)) * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 : Nat) : Int) -
          (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 949488118409084645196998 * ((yHi.toRat.2 * yLo.toRat.2 : Nat) : Int)).natAbs *
          2 ^ 128 * (2 ^ 74 * 4) ≤ 3 * M := by
        have hpow : 2 ^ 74 ≤ 2 ^ (202 - N1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h1 := Nat.mul_le_mul_right (2 ^ 128) hy_vs_z
        have h2 : ((yHi.toRat.1 * (yLo.toRat.2 : Int) + yLo.toRat.1 * (yHi.toRat.2 : Int)) * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 : Nat) : Int) -
            (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 949488118409084645196998 * ((yHi.toRat.2 * yLo.toRat.2 : Nat) : Int)).natAbs *
            2 ^ 128 * (2 ^ 74 * 4) ≤
            ((yHi.toRat.1 * (yLo.toRat.2 : Int) + yLo.toRat.1 * (yHi.toRat.2 : Int)) * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 : Nat) : Int) -
            (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 949488118409084645196998 * ((yHi.toRat.2 * yLo.toRat.2 : Nat) : Int)).natAbs *
            2 ^ (202 - N1) * 4 * 2 ^ 128 := by
          calc
            _ = 2 ^ 74 * (((yHi.toRat.1 * (yLo.toRat.2 : Int) + yLo.toRat.1 * (yHi.toRat.2 : Int)) * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 : Nat) : Int) -
                (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 949488118409084645196998 * ((yHi.toRat.2 * yLo.toRat.2 : Nat) : Int)).natAbs * 4 * 2 ^ 128) := by ac_rfl
            _ ≤ 2 ^ (202 - N1) * (((yHi.toRat.1 * (yLo.toRat.2 : Int) + yLo.toRat.1 * (yHi.toRat.2 : Int)) * ((zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79 : Nat) : Int) -
                (zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * 949488118409084645196998 * ((yHi.toRat.2 * yLo.toRat.2 : Nat) : Int)).natAbs * 4 * 2 ^ 128) := Nat.mul_le_mul_right _ hpow
            _ = _ := by ac_rfl
        have hB : (yHi.toRat.2 * yLo.toRat.2 * zHi.toRat.2 * zLo.toRat.2 * 2 ^ 79) * 3 * 2 ^ 128 = 3 * M := by
          dsimp only [M]; rw [show (2 ^ 207 : Nat) = 2 ^ 79 * 2 ^ 128 by rw [← Nat.pow_add]]; ac_rfl
        exact Nat.le_trans h2 (by rw [← hB]; exact h1)
      have ht2 : ((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * (2 ^ 128 : Nat) -
          f.val * ((zHi.toRat.2 * zLo.toRat.2 : Nat) : Int)).natAbs *
          (949488118409084645196998 * (yHi.toRat.2 * yLo.toRat.2)) * (2 ^ 74 * 4) ≤ M := by
        -- `2^74 * 4 = 2^76 ≤ 2^78 / 4`, and `f.natAbs ≤ 2^127`, `949488118409084645196998 < 2 * 2^79`,
        -- so `f.natAbs * 949488118409084645196998 / 4 ≤ 2^127 * 2^80 / 4 = 2^205 < 2^207`!
        have hfb := i128_val_bounds f
        have hfa : f.val.natAbs ≤ 2 ^ 127 := by omega
        have hc_le : 949488118409084645196998 ≤ 2 * 2 ^ 79 := by decide
        have h1 := Nat.mul_le_mul_right (949488118409084645196998 * (yHi.toRat.2 * yLo.toRat.2)) hff_err
        have hstep1 : ((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * (2 ^ 128 : Nat) -
            f.val * ((zHi.toRat.2 * zLo.toRat.2 : Nat) : Int)).natAbs *
            (949488118409084645196998 * (yHi.toRat.2 * yLo.toRat.2)) * (2 ^ 74 * 4) ≤
            ((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * (2 ^ 128 : Nat) -
            f.val * ((zHi.toRat.2 * zLo.toRat.2 : Nat) : Int)).natAbs * 2 ^ 78 *
            (949488118409084645196998 * (yHi.toRat.2 * yLo.toRat.2)) := by
          have hpow : 2 ^ 74 * 4 ≤ 2 ^ 78 := by decide
          calc
            _ = (2 ^ 74 * 4) * (((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * (2 ^ 128 : Nat) -
                f.val * ((zHi.toRat.2 * zLo.toRat.2 : Nat) : Int)).natAbs *
                (949488118409084645196998 * (yHi.toRat.2 * yLo.toRat.2))) := by ac_rfl
            _ ≤ 2 ^ 78 * (((zHi.toRat.1 * (zLo.toRat.2 : Int) + zLo.toRat.1 * (zHi.toRat.2 : Int)) * (2 ^ 128 : Nat) -
                f.val * ((zHi.toRat.2 * zLo.toRat.2 : Nat) : Int)).natAbs *
                (949488118409084645196998 * (yHi.toRat.2 * yLo.toRat.2))) := Nat.mul_le_mul_right _ hpow
            _ = _ := by ac_rfl
        have hstep2 : f.val.natAbs * (zHi.toRat.2 * zLo.toRat.2) * (949488118409084645196998 * (yHi.toRat.2 * yLo.toRat.2)) ≤ M := by
          have hprod : f.val.natAbs * 949488118409084645196998 ≤ 2 ^ 207 := by
            calc
              f.val.natAbs * 949488118409084645196998 ≤ 2 ^ 127 * (2 * 2 ^ 79) := Nat.mul_le_mul hfa hc_le
              _ = 2 ^ 207 := by
                rw [show (2 : Nat) * 2 ^ 79 = 2 ^ 80 by rw [Nat.mul_comm, ← Nat.pow_succ], ← Nat.pow_add]
          have hA : f.val.natAbs * (zHi.toRat.2 * zLo.toRat.2) * (949488118409084645196998 * (yHi.toRat.2 * yLo.toRat.2)) =
              (f.val.natAbs * 949488118409084645196998) * (yHi.toRat.2 * yLo.toRat.2 * (zHi.toRat.2 * zLo.toRat.2)) := by ac_rfl
          have hB : M = 2 ^ 207 * (yHi.toRat.2 * yLo.toRat.2 * (zHi.toRat.2 * zLo.toRat.2)) := by dsimp [M]; ac_rfl
          rw [hA, hB]; exact Nat.mul_le_mul_right _ hprod
        exact Nat.le_trans hstep1 (Nat.le_trans h1 hstep2)
      have hL : ((yHi.toRat.1 * (yLo.toRat.2 : Int) + yLo.toRat.1 * (yHi.toRat.2 : Int)) * (2 ^ 207 : Nat) -
          f.val * 949488118409084645196998 * ((yHi.toRat.2 * yLo.toRat.2 : Nat) : Int)).natAbs *
          (zHi.toRat.2 * zLo.toRat.2) * (2 ^ 74 * 4) =
          (((yHi.toRat.1 * (yLo.toRat.2 : Int) + yLo.toRat.1 * (yHi.toRat.2 : Int)) * (2 ^ 207 : Nat) -
          f.val * 949488118409084645196998 * ((yHi.toRat.2 * yLo.toRat.2 : Nat) : Int)).natAbs * 2 ^ 74) *
          (4 * (zHi.toRat.2 * zLo.toRat.2)) := by ac_rfl
      have hR : ((yHi.toRat.2 * yLo.toRat.2) * 2 ^ 207) * (4 * (zHi.toRat.2 * zLo.toRat.2)) = 4 * M := by
        dsimp [M]; ac_rfl
      exact Nat.le_of_mul_le_mul_right (by
        rw [← hL, hR]
        exact Nat.le_trans hm (by rw [show (4 : Nat) = 3 + 1 by decide, Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add ht1 ht2)) (Nat.mul_pos (by decide) hdz12)
    exact ⟨hyHi_fin, hyLo_fin, hyHi_le_7855, fun h0 => absurd h0 hyHi_ne0, hyLo_ratio, hfinal_err⟩

/-- Exact 1216-bit integer formed by the 19 64-bit words of `INV_2PI`. -/
def inv2piFullNat : Nat :=
  INV_2PI.foldl (fun acc w => acc * 2 ^ 64 + w.val.toNat) 0

/-- The 192-bit shifted `(a1, a2, a3)` window extracted from `INV_2PI` inside `paynehanek`. -/
def paynehanekTriple (k : JInt .i64) : JInt .u64 × JInt .u64 × JInt .u64 :=
  let idx := shr_Int k (JInt.lit .i64 6)
  let shift := k - shl_Int idx (JInt.lit .i64 6)
  let idx1 := idx + JInt.lit .i64 1
  let idx2 := idx + JInt.lit .i64 2
  let idx3 := idx + JInt.lit .i64 3
  let invAt (i : JInt .i64) : JInt .u64 :=
    if i.val < 0 then JInt.lit .u64 0 else INV_2PI.getD i.val.toNat (JInt.lit .u64 0)
  if shift.val = 0 then
    (invAt idx, invAt idx1, invAt idx2)
  else
    let rightShift := JInt.lit .i64 64 - shift
    let leftA1 := if idx.val < 0 then JInt.lit .u64 0 else shl_Int (invAt idx) shift
    let leftA2 := shl_Int (invAt idx1) shift
    let leftA3 := shl_Int (invAt idx2) shift
    let a1 := or_int leftA1 (shr_Int (invAt idx1) rightShift)
    let a2 := or_int leftA2 (shr_Int (invAt idx2) rightShift)
    let a3 := or_int leftA3 (shr_Int (invAt idx3) rightShift)
    (a1, a2, a3)

/-- Exact `w : JInt .u128` computed inside `paynehanek x`, exposed so `Accuracy.lean`
can directly relate `w` to the 192-bit window of `INV_2PI`. -/
def paynehanekW (x : F64) : JInt .u128 :=
  let u := reinterpret_Unsigned_Float64 x
  let X := bor (band u (significand_mask .f64)) (shl_Int (JInt.lit .u64 1) (significand_bits .f64))
  let rawExponent := remT .i64 (shr_Int (band u (exponent_mask .f64)) (significand_bits .f64))
  let k := rawExponent - exponent_bias .f64 - significand_bits .f64
  let (a1, a2, a3) := paynehanekTriple k
  let w1 := shl_Int (widenTo .u128 (X * a1)) (JInt.lit .i64 64)
  let w2 := (widenTo .u128 X) * (widenTo .u128 a2)
  let w3 := shr_Int ((widenTo .u128 X) * (widenTo .u128 a3)) (JInt.lit .i64 64)
  let w := w1 + w2 + w3
  if signbit_float x then -w else w

/-- Exact integer identity relating `q`, `f`, and `w` for every `w : JInt .u128`. -/
theorem paynehanek_qf_identity (w : JInt .u128) :
    let q := shr_Int (remT .i64 (shr_Int w (JInt.lit .i64 125)) + JInt.lit .i64 1) (JInt.lit .i64 1)
    let f := remT .i128 (shl_Int w (JInt.lit .i64 2))
    0 ≤ q.val ∧ q.val ≤ 4 ∧ 4 * w.val = q.val * 2 ^ 128 + f.val := by
  have hwb := u128_val_bounds w
  let wn := w.val.toNat
  have hwn_eq : (wn : Int) = w.val := by dsimp [wn]; omega
  have hwn_lt : wn < 2 ^ 128 := by dsimp [wn]; omega
  have hshr125 : (shr_Int w (JInt.lit .i64 125)).val = ((wn / 2 ^ 125 : Nat) : Int) := by
    rw [shr_u128_nonneg_val w (JInt.lit .i64 125) (by decide) (by decide)]
    simp only [show (JInt.lit .i64 125).val = 125 by decide, show (125 : Int).toNat = 125 by decide]
    rfl
  have hk_lt : wn / 2 ^ 125 < 8 := by omega
  have hrem_i64 : (remT .i64 (shr_Int w (JInt.lit .i64 125))).val = ((wn / 2 ^ 125 : Nat) : Int) :=
    (remT_i64_of_u128_small_val _ (by rw [hshr125]; omega)).trans hshr125
  have hadd1 : (remT .i64 (shr_Int w (JInt.lit .i64 125)) + JInt.lit .i64 1).val = ((wn / 2 ^ 125 + 1 : Nat) : Int) := by
    change wrapInt .i64 ((remT .i64 (shr_Int w (JInt.lit .i64 125))).val + (JInt.lit .i64 1).val) = _
    rw [hrem_i64, show (JInt.lit .i64 1).val = 1 by decide]
    unfold wrapInt; simp only [IntTy.signed, IntTy.bits, ite_true]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have hq_val : (shr_Int (remT .i64 (shr_Int w (JInt.lit .i64 125)) + JInt.lit .i64 1) (JInt.lit .i64 1)).val =
      (((wn / 2 ^ 125 + 1) / 2 : Nat) : Int) := by
    rw [shr_i64_small_val _ (by rw [hadd1]; omega) (by rw [hadd1]; omega), hadd1]
    omega
  have hshl2 : (shl_Int w (JInt.lit .i64 2)).val = (((wn * 4) % 2 ^ 128 : Nat) : Int) := by
    rw [shl_u128_nonneg_val w (JInt.lit .i64 2) (by decide) (by decide)]
    simp only [show (JInt.lit .i64 2).val = 2 by decide, show (2 : Int).toNat = 2 by decide, show 2 ^ 2 = 4 by decide]
    rfl
  have hf_val : (remT .i128 (shl_Int w (JInt.lit .i64 2))).val =
      if ((wn * 4) % 2 ^ 128 : Nat) < 2 ^ 127 then (((wn * 4) % 2 ^ 128 : Nat) : Int)
      else (((wn * 4) % 2 ^ 128 : Nat) : Int) - 2 ^ 128 := by
    rw [remT_i128_of_u128_val, hshl2]
    have : (((wn * 4) % 2 ^ 128 : Nat) : Int) < 2 ^ 127 ↔ (wn * 4) % 2 ^ 128 < 2 ^ 127 := by omega
    by_cases h : (wn * 4) % 2 ^ 128 < 2 ^ 127
    · simp only [h, this.mpr h, ite_true]
    · simp only [h, show ¬ (((wn * 4) % 2 ^ 128 : Nat) : Int) < 2 ^ 127 by omega, ite_false]
  dsimp only
  rw [hq_val, hf_val, ← hwn_eq]
  refine ⟨by omega, by omega, ?_⟩
  split <;> omega

/-- Complete range and accuracy specification of `paynehanek x` for every `x : F64`. -/
theorem paynehanek_spec (x : F64) :
    let (q, y) := paynehanek x
    let w := paynehanekW x
    let f := remT .i128 (shl_Int w (JInt.lit .i64 2))
    0 ≤ q.val ∧ q.val ≤ 4 ∧
    4 * w.val = q.val * 2 ^ 128 + f.val ∧
    y.hi.isfinite = true ∧ y.lo.isfinite = true ∧
    y.hi.toRat.1.natAbs * 10000 ≤ 7855 * y.hi.toRat.2 ∧
    (y.hi.toRat.1 = 0 → y.lo.toRat.1 = 0) ∧
    y.lo.toRat.1.natAbs * 2 ^ 40 * y.hi.toRat.2 ≤ y.hi.toRat.1.natAbs * y.lo.toRat.2 ∧
    ((y.hi.toRat.1 * (y.lo.toRat.2 : Int) + y.lo.toRat.1 * (y.hi.toRat.2 : Int)) * (2 ^ 207 : Nat) -
      f.val * 949488118409084645196998 * ((y.hi.toRat.2 * y.lo.toRat.2 : Nat) : Int)).natAbs *
      2 ^ 74 ≤ (y.hi.toRat.2 * y.lo.toRat.2) * 2 ^ 207 := by
  let w := paynehanekW x
  have hqf := paynehanek_qf_identity w
  let f := remT .i128 (shl_Int w (JInt.lit .i64 2))
  have hmul := paynehanek_mul_spec f
  exact ⟨hqf.1, hqf.2.1, hqf.2.2, hmul.1, hmul.2.1, hmul.2.2.1, hmul.2.2.2.1, hmul.2.2.2.2.1, hmul.2.2.2.2.2⟩

private theorem paynehanekTriple_window :
    ∀ j : Fin 1004,
      let k : Int := (j.val : Int) - 32
      let (a1, a2, a3) := paynehanekTriple (JInt.lit .i64 k)
      a1.val.toNat * 2 ^ 128 + a2.val.toNat * 2 ^ 64 + a3.val.toNat =
        (inv2piFullNat / 2 ^ (1024 - k).toNat) % 2 ^ 192 := by
  decide +kernel

private theorem signbit_float_eq_signbit (x : F64) : signbit_float x = x.signbit := by
  have hlt : x.toBits < 2 ^ 64 := x.bits.isLt
  have hre : (reinterpret_Int_Float .i64 x).val =
      if x.toBits < 2 ^ 63 then (x.toBits : Int) else (x.toBits : Int) - 2 ^ 64 := by
    unfold reinterpret_Int_Float bitcast_from_float JuliaLean.base.int.bitcastFloat
    rw [toJInt_s_val rfl]
    unfold jlBitcast BitVec.toInt
    simp only [IntTy.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    by_cases h : x.toBits < 2 ^ 63
    · have h2 : 2 * x.toBits < 2 ^ 64 := by omega
      simp only [h, h2, ite_true]
    · have h2 : ¬ 2 * x.toBits < 2 ^ 64 := by omega
      simp only [h, h2, ite_false]
      omega
  have hw_id : (widenTo .i64 (reinterpret_Int_Float .i64 x)).val = (reinterpret_Int_Float .i64 x).val := by
    unfold widenTo JuliaLean.base.int.lit
    change wrapInt .i64 (reinterpret_Int_Float .i64 x).val = _
    have hr := (reinterpret_Int_Float .i64 x).property
    simp only [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, ite_true] at hr
    unfold wrapInt; simp only [IntTy.signed, IntTy.bits, ite_true]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  unfold signbit_float JuliaLean.base.int.signbit JuliaLean.base.int.signbit_Integer Generic.signbit_Integer
  simp only [FTy.intTy, IntTy.signed, ite_true]
  unfold JuliaLean.base.int.lt JuliaLean.base.int.ltPromote JuliaLean.base.int.promoteSameSign
    JuliaLean.base.int.ltSame JuliaLean.base.int.lt_BitSigned slt_int jlSltInt
  rw [show IntTy.promote .i64 .i64 = .i64 by rfl]
  simp only [IntTy.signed, ite_true]
  rw [fromJInt_signed_toInt rfl, fromJInt_signed_toInt rfl, hw_id, hre,
    show (widenTo .i64 (JuliaLean.base.int.lit .i64 0)).val = 0 by decide]
  change decide ((if x.toBits < 2 ^ 63 then (x.toBits : Int) else (x.toBits : Int) - 2 ^ 64) < 0) =
    decide (x.toBits ≥ 2 ^ 63)
  by_cases h : x.toBits < 2 ^ 63 <;> simp only [h, ite_true, ite_false]
  · rw [decide_eq_false (by omega), decide_eq_false (by omega)]
  · rw [decide_eq_true (by omega), decide_eq_true (by omega)]

/-- Exact 192-bit `INV_2PI` window value of `paynehanekW x` for every finite normal `x`
with `1043 ≤ x.expField ≤ 2046` (`e ∈ [20, 1023]`, `k = e - 52 ∈ [-32, 971]`). -/
theorem paynehanekW_exact_val (x : F64) (heL : 1043 ≤ x.expField) (heU : x.expField ≤ 2046) :
    let X : Nat := 2 ^ 52 + x.frac
    let k : Int := (x.expField : Int) - 1075
    let A : Nat := (inv2piFullNat / 2 ^ (1024 - k).toNat) % 2 ^ 192
    let wPos : Nat := ((X * A) / 2 ^ 64) % 2 ^ 128
    (paynehanekW x).val =
      if x.signbit then (((2 ^ 128 - wPos) % 2 ^ 128 : Nat) : Int)
      else (wPos : Int) := by
  have hlt : x.toBits < 2 ^ 64 := x.bits.isLt
  have hfrac_lt : x.frac < 2 ^ 52 := Nat.mod_lt _ (by decide : 0 < 2 ^ 52)
  have hu_val : (reinterpret_Unsigned_Float64 x).val = (x.toBits : Int) := by
    unfold reinterpret_Unsigned_Float64 reinterpret_Int_Float bitcast_from_float JuliaLean.base.int.bitcastFloat
    rw [toJInt_u_val rfl]
    unfold jlBitcast
    simp only [IntTy.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hX_val : (bor (band (reinterpret_Unsigned_Float64 x) (significand_mask .f64))
      (shl_Int (JInt.lit .u64 1) (significand_bits .f64))).val = ((2 ^ 52 + x.frac : Nat) : Int) := by
    have hsm : (significand_mask .f64).val = ((2 ^ 52 - 1 : Nat) : Int) := by decide
    have hsh : (shl_Int (JInt.lit .u64 1) (significand_bits .f64)).val = ((2 ^ 52 : Nat) : Int) := by decide
    have hband : (band (reinterpret_Unsigned_Float64 x) (significand_mask .f64)).val = (x.frac : Int) := by
      unfold band and_int
      rw [toJInt_u_val rfl]
      unfold jlAndInt
      rw [BitVec.toNat_and, fromJInt_u_toNat rfl (reinterpret_Unsigned_Float64 x),
        fromJInt_u_toNat (t := .u64) rfl (significand_mask .f64), hu_val, hsm,
        Int.toNat_natCast, Int.toNat_natCast, Nat.and_two_pow_sub_one_eq_mod]
      rfl
    unfold bor or_int
    rw [toJInt_u_val rfl]
    unfold jlOrInt
    rw [BitVec.toNat_or, fromJInt_u_toNat rfl, fromJInt_u_toNat rfl, hband, hsh,
      Int.toNat_natCast, Int.toNat_natCast]
    have hor : x.frac ||| 2 ^ 52 = 2 ^ 52 + x.frac := by
      have hdisj : (BitVec.ofNat 64 (2 ^ 52) &&& BitVec.ofNat 64 x.frac) = 0 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
          show (BitVec.toNat (0 : BitVec 64)) = 0 by decide,
          Nat.mod_eq_of_lt (by decide : 2 ^ 52 < 2 ^ 64),
          Nat.mod_eq_of_lt (Nat.lt_trans hfrac_lt (by decide : 2 ^ 52 < 2 ^ 64))]
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases hi : 52 = i
        · subst hi; rw [Nat.testBit_lt_two_pow hfrac_lt, Bool.and_false]
        · simp only [decide_eq_false hi, Bool.false_and]
      have hadd := BitVec.add_eq_or_of_and_eq_zero _ _ hdisj
      have hnat := congrArg BitVec.toNat hadd
      simp only [BitVec.toNat_add, BitVec.toNat_or, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 2 ^ 52 < 2 ^ 64),
        Nat.mod_eq_of_lt (Nat.lt_trans hfrac_lt (by decide : 2 ^ 52 < 2 ^ 64)),
        Nat.mod_eq_of_lt (by omega : 2 ^ 52 + x.frac < 2 ^ 64)] at hnat
      rw [Nat.or_comm]; exact hnat.symm
    rw [hor]
  have hexp_val : (remT .i64 (shr_Int (band (reinterpret_Unsigned_Float64 x) (exponent_mask .f64))
      (significand_bits .f64))).val = (x.expField : Int) := by
    have hem : (exponent_mask .f64).val = ((2047 * 2 ^ 52 : Nat) : Int) := by decide
    have hband : (band (reinterpret_Unsigned_Float64 x) (exponent_mask .f64)).val =
        ((x.expField * 2 ^ 52 : Nat) : Int) := by
      unfold band and_int
      rw [toJInt_u_val rfl]
      unfold jlAndInt
      rw [BitVec.toNat_and, fromJInt_u_toNat rfl (reinterpret_Unsigned_Float64 x),
        fromJInt_u_toNat (t := .u64) rfl (exponent_mask .f64), hu_val, hem,
        Int.toNat_natCast, Int.toNat_natCast]
      have hmask : x.toBits &&& (2047 * 2 ^ 52) = x.expField * 2 ^ 52 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow]
        by_cases h1 : 52 ≤ i
        · simp only [h1, decide_true, Bool.true_and]
          rw [show (2047 : Nat) = 2 ^ 11 - 1 by decide, Nat.testBit_two_pow_sub_one]
          change (x.toBits.testBit i && decide (i - 52 < 11)) = ((x.toBits / 2 ^ 52) % 2 ^ 11).testBit (i - 52)
          rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, show i - 52 + 52 = i by omega, Bool.and_comm]
        · simp only [h1, decide_false, Bool.false_and, Bool.and_false]
      rw [hmask]
    have hshr : (shr_Int (band (reinterpret_Unsigned_Float64 x) (exponent_mask .f64))
        (significand_bits .f64)).val = (x.expField : Int) := by
      have hle : le_BitSigned (lit .i64 0) (significand_bits .f64) = true := by decide
      have hu52 : (unsigned (significand_bits .f64)).val = 52 := by decide
      unfold shr_Int ifelse
      rw [hle]; simp only [ite_true, shrU, IntTy.signed, Bool.false_eq_true, ite_false,
        shr_BitUnsigned_BitUnsigned, lshr_int]
      rw [toJInt_u_val rfl]
      unfold jlLshrInt
      rw [fromJInt_u_toNat rfl, fromJInt_u_toNat rfl, hband, hu52, Int.toNat_natCast,
        show (52 : Int).toNat = 52 by decide]
      simp only [IntTy.bits, show ¬ 52 ≥ 64 by decide, ite_false, BitVec.toNat_ofNat,
        Nat.mul_div_cancel _ (by decide : 0 < 2 ^ 52),
        Nat.mod_eq_of_lt (by omega : x.expField < 2 ^ 64)]
    unfold remT
    rw [dif_neg (by decide : IntTy.u64 ≠ IntTy.i64)]
    unfold rem_BitInteger_Type
    rw [dif_neg (by decide : ¬ sizeofT .i64 < sizeofT .u64),
      dif_neg (by decide : ¬ sizeofT .u64 < sizeofT .i64)]
    simp only [Generated.rem_bitcast, bitcast]
    rw [toJInt_s_val rfl, BitVec.toInt_eq_toNat_cond, BitVec.toNat_cast]
    unfold jlBitcast
    rw [fromJInt_u_toNat rfl, hshr, Int.toNat_natCast]
    simp only [IntTy.bits]
    have h2e : 2 * x.expField < 2 ^ 64 := by omega
    simp only [h2e, ite_true]
  have hk_eq : (remT .i64 (shr_Int (band (reinterpret_Unsigned_Float64 x) (exponent_mask .f64))
      (significand_bits .f64)) - exponent_bias .f64 - significand_bits .f64) =
      JInt.lit .i64 ((x.expField : Int) - 1075) := by
    have hval : (remT .i64 (shr_Int (band (reinterpret_Unsigned_Float64 x) (exponent_mask .f64))
        (significand_bits .f64)) - exponent_bias .f64 - significand_bits .f64).val =
        (JInt.lit .i64 ((x.expField : Int) - 1075)).val := by
      change wrapInt .i64 (wrapInt .i64 ((remT .i64 _).val - (exponent_bias .f64).val) -
        (significand_bits .f64).val) = wrapInt .i64 ((x.expField : Int) - 1075)
      rw [hexp_val, show (exponent_bias .f64).val = 1023 by decide,
        show (significand_bits .f64).val = 52 by decide]
      unfold wrapInt; simp only [IntTy.signed, IntTy.bits, ite_true]
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega),
        Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    cases a : (remT .i64 (shr_Int (band (reinterpret_Unsigned_Float64 x) (exponent_mask .f64))
      (significand_bits .f64)) - exponent_bias .f64 - significand_bits .f64)
    cases b : JInt.lit .i64 ((x.expField : Int) - 1075)
    rw [a, b] at hval; simp only at hval; subst hval; rfl
  -- Instantiate `paynehanekTriple_window` at `j = x.expField - 1043 < 1004`!
  let j : Fin 1004 := ⟨x.expField - 1043, by omega⟩
  have hwin := paynehanekTriple_window j
  have hjk : (j.val : Int) - 32 = (x.expField : Int) - 1075 := by dsimp [j]; omega
  rw [hjk] at hwin
  dsimp only at hwin ⊢
  unfold paynehanekW
  dsimp only
  rw [hk_eq, signbit_float_eq_signbit]
  generalize htp : paynehanekTriple (JInt.lit .i64 ((x.expField : Int) - 1075)) = tr at hwin ⊢
  rcases tr with ⟨a1, a2, a3⟩
  dsimp only at hwin ⊢
  let Xj := bor (band (reinterpret_Unsigned_Float64 x) (significand_mask .f64))
    (shl_Int (JInt.lit .u64 1) (significand_bits .f64))
  let X : Nat := 2 ^ 52 + x.frac
  have hXj_val : Xj.val = (X : Int) := hX_val
  have ha1b := u64_val_bounds a1
  have ha2b := u64_val_bounds a2
  have ha3b := u64_val_bounds a3
  have hw1_val : (shl_Int (widenTo .u128 (Xj * a1)) (JInt.lit .i64 64)).val =
      ((((X * a1.val.toNat) % 2 ^ 64) * 2 ^ 64 : Nat) : Int) := by
    have hmul : (Xj * a1).val = (((X * a1.val.toNat) % 2 ^ 64 : Nat) : Int) := by
      change wrapInt .u64 (Xj.val * a1.val) = _
      rw [hXj_val, show a1.val = (a1.val.toNat : Int) by omega]
      unfold wrapInt; simp only [IntTy.signed, IntTy.bits, Bool.false_eq_true, ite_false]
      rw [Int.toNat_natCast, ← Int.natCast_mul, show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) by decide,
        ← Int.natCast_emod]
    have hwid : (widenTo .u128 (Xj * a1)).val = (((X * a1.val.toNat) % 2 ^ 64 : Nat) : Int) := by
      unfold widenTo JuliaLean.base.int.lit; change wrapInt .u128 (Xj * a1).val = _
      rw [hmul]; unfold wrapInt; simp only [IntTy.signed, IntTy.bits, Bool.false_eq_true, ite_false]
      rw [show (2 : Int) ^ 128 = ((2 ^ 128 : Nat) : Int) by decide]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _)
        (Int.ofNat_lt.mpr (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 2 ^ 64)) (by decide : 2 ^ 64 < 2 ^ 128)))
    rw [shl_u128_nonneg_val _ (JInt.lit .i64 64) (by decide) (by decide), hwid,
      Int.toNat_natCast, show (JInt.lit .i64 64).val.toNat = 64 by decide]
    have hlt128 : (X * a1.val.toNat) % 2 ^ 64 * 2 ^ 64 < 2 ^ 128 := by
      have := Nat.mod_lt (X * a1.val.toNat) (by decide : 0 < 2 ^ 64); omega
    rw [Nat.mod_eq_of_lt hlt128]
  have hw2_val : ((widenTo .u128 Xj) * (widenTo .u128 a2)).val = ((X * a2.val.toNat : Nat) : Int) := by
    have hX128 : (widenTo .u128 Xj).val = (X : Int) := by
      unfold widenTo JuliaLean.base.int.lit; change wrapInt .u128 Xj.val = _
      rw [hXj_val]; unfold wrapInt; simp only [IntTy.signed, IntTy.bits, Bool.false_eq_true, ite_false]
      rw [show (2 : Int) ^ 128 = ((2 ^ 128 : Nat) : Int) by decide]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (by dsimp [X]; omega))
    have ha2_128 : (widenTo .u128 a2).val = (a2.val.toNat : Int) := by
      unfold widenTo JuliaLean.base.int.lit; change wrapInt .u128 a2.val = _
      rw [show a2.val = (a2.val.toNat : Int) by omega]
      unfold wrapInt; simp only [IntTy.signed, IntTy.bits, Bool.false_eq_true, ite_false]
      rw [show (2 : Int) ^ 128 = ((2 ^ 128 : Nat) : Int) by decide]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (by omega))
    change wrapInt .u128 ((widenTo .u128 Xj).val * (widenTo .u128 a2).val) = _
    rw [hX128, ha2_128, ← Int.natCast_mul]
    unfold wrapInt; simp only [IntTy.signed, IntTy.bits, Bool.false_eq_true, ite_false]
    have hlt128 : X * a2.val.toNat < 2 ^ 128 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega : a2.val.toNat < 2 ^ 64) (by dsimp [X]; omega))
        (Nat.le_trans (Nat.mul_le_mul_right _ (by dsimp [X]; omega : X ≤ 2 ^ 53)) (by decide))
    rw [show (2 : Int) ^ 128 = ((2 ^ 128 : Nat) : Int) by decide]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt128)
  have hw3_val : (shr_Int ((widenTo .u128 Xj) * (widenTo .u128 a3)) (JInt.lit .i64 64)).val =
      (((X * a3.val.toNat) / 2 ^ 64 : Nat) : Int) := by
    have hprod : ((widenTo .u128 Xj) * (widenTo .u128 a3)).val = ((X * a3.val.toNat : Nat) : Int) := by
      have hX128 : (widenTo .u128 Xj).val = (X : Int) := by
        unfold widenTo JuliaLean.base.int.lit; change wrapInt .u128 Xj.val = _
        rw [hXj_val]; unfold wrapInt; simp only [IntTy.signed, IntTy.bits, Bool.false_eq_true, ite_false]
        rw [show (2 : Int) ^ 128 = ((2 ^ 128 : Nat) : Int) by decide]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (by dsimp [X]; omega))
      have ha3_128 : (widenTo .u128 a3).val = (a3.val.toNat : Int) := by
        unfold widenTo JuliaLean.base.int.lit; change wrapInt .u128 a3.val = _
        rw [show a3.val = (a3.val.toNat : Int) by omega]
        unfold wrapInt; simp only [IntTy.signed, IntTy.bits, Bool.false_eq_true, ite_false]
        rw [show (2 : Int) ^ 128 = ((2 ^ 128 : Nat) : Int) by decide]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (by omega))
      change wrapInt .u128 ((widenTo .u128 Xj).val * (widenTo .u128 a3).val) = _
      rw [hX128, ha3_128, ← Int.natCast_mul]
      unfold wrapInt; simp only [IntTy.signed, IntTy.bits, Bool.false_eq_true, ite_false]
      have hlt128 : X * a3.val.toNat < 2 ^ 128 :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega : a3.val.toNat < 2 ^ 64) (by dsimp [X]; omega))
          (Nat.le_trans (Nat.mul_le_mul_right _ (by dsimp [X]; omega : X ≤ 2 ^ 53)) (by decide))
      rw [show (2 : Int) ^ 128 = ((2 ^ 128 : Nat) : Int) by decide]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt128)
    rw [shr_u128_nonneg_val _ (JInt.lit .i64 64) (by decide) (by decide), hprod,
      Int.toNat_natCast, show (JInt.lit .i64 64).val.toNat = 64 by decide]
  let wU : JInt .u128 :=
    shl_Int (widenTo .u128 (Xj * a1)) (JInt.lit .i64 64) +
    (widenTo .u128 Xj) * (widenTo .u128 a2) +
    shr_Int ((widenTo .u128 Xj) * (widenTo .u128 a3)) (JInt.lit .i64 64)
  have hwU_val : wU.val = ((((X * (a1.val.toNat * 2 ^ 128 + a2.val.toNat * 2 ^ 64 + a3.val.toNat)) / 2 ^ 64) % 2 ^ 128 : Nat) : Int) := by
    have hsum_wrap : wU.val = (((((X * a1.val.toNat) % 2 ^ 64 * 2 ^ 64) +
        X * a2.val.toNat + (X * a3.val.toNat) / 2 ^ 64) % 2 ^ 128 : Nat) : Int) := by
      dsimp only [wU]
      change wrapInt .u128 (wrapInt .u128 ((shl_Int (widenTo .u128 (Xj * a1)) (JInt.lit .i64 64)).val +
        ((widenTo .u128 Xj) * (widenTo .u128 a2)).val) +
        (shr_Int ((widenTo .u128 Xj) * (widenTo .u128 a3)) (JInt.lit .i64 64)).val) = _
      rw [hw1_val, hw2_val, hw3_val]
      unfold wrapInt; simp only [IntTy.signed, IntTy.bits, Bool.false_eq_true, ite_false]
      rw [show (2 : Int) ^ 128 = ((2 ^ 128 : Nat) : Int) by decide,
        ← Int.natCast_add, ← Int.natCast_emod, ← Int.natCast_add, ← Int.natCast_emod, Nat.mod_add_mod]
    rw [hsum_wrap]
    congr 1
    have hdiv : (X * (a1.val.toNat * 2 ^ 128 + a2.val.toNat * 2 ^ 64 + a3.val.toNat)) / 2 ^ 64 =
        X * a1.val.toNat * 2 ^ 64 + X * a2.val.toNat + (X * a3.val.toNat) / 2 ^ 64 := by
      have hexp : ∀ M b1 b2 b3 : Nat, M * (b1 * 2 ^ 128 + b2 * 2 ^ 64 + b3) =
          M * b3 + (M * b1 * 2 ^ 64 + M * b2) * 2 ^ 64 := fun M b1 b2 b3 => by
        rw [Nat.mul_add, Nat.mul_add, Nat.add_mul,
          show (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 by decide]; ac_rfl
      rw [hexp, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 64)]; omega
    rw [hdiv]
    have hmod_step : ∀ A B C : Nat,
        ((A % 2 ^ 64 * 2 ^ 64 + B) + C) % 2 ^ 128 = (A * 2 ^ 64 + B + C) % 2 ^ 128 := fun A B C => by
      have h1 : (A * 2 ^ 64) % 2 ^ 128 = (A % 2 ^ 64) * 2 ^ 64 := by
        rw [show (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 by decide, Nat.mul_mod_mul_right]
      rw [Nat.add_mod, Nat.add_mod (A % 2 ^ 64 * 2 ^ 64), ← h1, Nat.mod_mod,
        ← Nat.add_mod (A * 2 ^ 64), ← Nat.add_mod]
    exact hmod_step (X * a1.val.toNat) (X * a2.val.toNat) ((X * a3.val.toNat) / 2 ^ 64)
  rw [hwin] at hwU_val
  cases hs : x.signbit
  · simp only [Bool.false_eq_true, ite_false]
    exact hwU_val
  · simp only [ite_true]
    change (wrapInt .u128 (-wU.val)) = _
    rw [hwU_val]
    unfold wrapInt; simp only [IntTy.signed, IntTy.bits, Bool.false_eq_true, ite_false]
    dsimp only [X]
    generalize hwPos_eq : ((2 ^ 52 + x.frac) * ((inv2piFullNat / 2 ^ (1024 - ((x.expField : Int) - 1075)).toNat) % 2 ^ 192) / 2 ^ 64) % 2 ^ 128 = wPos
    have hw_lt : wPos < 2 ^ 128 := by rw [← hwPos_eq]; exact Nat.mod_lt _ (by decide : 0 < 2 ^ 128)
    by_cases hw0 : wPos = 0
    · rw [hw0]; decide
    · have h1 : (-(wPos : Int)) % (2 ^ 128 : Int) = ((2 ^ 128 - wPos : Nat) : Int) := by omega
      have h2 : (2 ^ 128 - wPos) % 2 ^ 128 = 2 ^ 128 - wPos := Nat.mod_eq_of_lt (by omega)
      rw [h2]; exact h1

end JuliaLean.Proofs.base.special.rem2pi.PayneHanek
