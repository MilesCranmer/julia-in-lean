import JuliaLean.Proofs.RemainingGaps.Division.FloatFields
import JuliaLean.Proofs.RemainingGaps.Division.IntegerCasts

namespace JuliaLean.Proofs.RemainingGaps

open JuliaLean JuliaLean.base.float
open JuliaLean.Promotion (Fmt)

namespace RemainderLoop

/-- The integer work formats have room for all float exponent arithmetic. -/
theorem float_work_bounds (T : FTy) :
    T.intTy.min ≤ -((T.fmt.sb + 2 : Nat) : Int) ∧
    ((T.fmt.emax + T.fmt.sb + 2 : Nat) : Int) ≤ T.intTy.max ∧
    ((T.fmt.emax + T.fmt.sb + 2 : Nat) : Int) ≤ IntTy.i64.max := by cases T <;> decide

theorem exponent_bits_val (T : FTy) : (exponent_bits T).val = (T.fmt.eb : Int) := by
  rw [exponent_bits_eq]
  cases T <;> decide

theorem exponent_bits_unsigned_nat (T : FTy) :
    (JuliaLean.base.int.remT T.uintTy (exponent_bits T)).val.toNat = T.fmt.eb := by
  have hr := remT_nonnegative_eq_wrap T.uintTy (exponent_bits T)
    (by rw [exponent_bits_val]; omega)
  rw [hr, exponent_bits_val]
  exact unsigned_wrap_toNat (float_unsigned T) _ (by cases T <;> decide)

/-- Multiplying a positive bounded significand by its normalization power places
its leading bit at the format's implicit-bit position. -/
theorem normalized_number_bounds (sb n : Nat) (hn : 0 < n) (hbits : n < 2 ^ (sb + 1)) :
    n.log2 ≤ sb ∧ 2 ^ sb ≤ n * 2 ^ (sb - n.log2) ∧
      n * 2 ^ (sb - n.log2) < 2 ^ (sb + 1) := by
  have hl : n.log2 < sb + 1 := (Nat.log2_lt (by omega)).mpr hbits
  have hlow := Nat.log2_self_le (by omega : n ≠ 0)
  have hupp := Nat.lt_log2_self (n := n)
  have hlmul := Nat.mul_le_mul_right (2 ^ (sb - n.log2)) hlow
  have humul := Nat.mul_lt_mul_of_pos_right hupp (Nat.two_pow_pos (sb - n.log2))
  rw [← Nat.pow_add, Nat.add_sub_of_le (by omega : n.log2 ≤ sb)] at hlmul
  rw [← Nat.pow_add] at humul
  have he : n.log2 + 1 + (sb - n.log2) = sb + 1 := by omega
  rw [he] at humul
  exact ⟨by omega, hlmul, humul⟩

/-- The source computes the exact nonnegative normalization count `sb-log2(n)`. -/
theorem to_float_normalization_count (T : FTy) (n : JInt T.uintTy)
    (hn : 0 < n.val.toNat) (hbits : n.val.toNat < 2 ^ (T.fmt.sb + 1)) :
    (JuliaLean.base.int.remT T.intTy
      (JuliaLean.base.int.sub (JuliaLean.base.int.ctlz_int n)
        (JuliaLean.base.int.remT T.uintTy (exponent_bits T)))).val =
      ((T.fmt.sb - n.val.toNat.log2 : Nat) : Int) := by
  have hb := normalized_number_bounds T.fmt.sb n.val.toNat hn hbits
  have hlz := unsigned_ctlz_toNat (float_unsigned T) n hn
  have heb := exponent_bits_unsigned_nat T
  have hdiff : T.uintTy.bits - n.val.toNat.log2 - 1 - T.fmt.eb = T.fmt.sb - n.val.toNat.log2 := by
    cases T <;> simp only [FTy.uintTy, IntTy.bits, FTy.fmt, Promotion.half,
      Promotion.single, Promotion.double] at hb ⊢ <;> omega
  have hle : (JuliaLean.base.int.remT T.uintTy (exponent_bits T)).val.toNat ≤
      (JuliaLean.base.int.ctlz_int n).val.toNat := by
    rw [heb, hlz]
    cases T <;> simp only [FTy.uintTy, IntTy.bits, FTy.fmt, Promotion.half,
      Promotion.single, Promotion.double] at hb ⊢ <;> omega
  have hraw := unsigned_sub_toNat (float_unsigned T) (JuliaLean.base.int.ctlz_int n)
    (JuliaLean.base.int.remT T.uintTy (exponent_bits T)) hle
  rw [hlz, heb, hdiff] at hraw
  have hval : (JuliaLean.base.int.sub (JuliaLean.base.int.ctlz_int n)
      (JuliaLean.base.int.remT T.uintTy (exponent_bits T))).val =
      ((T.fmt.sb - n.val.toNat.log2 : Nat) : Int) := by
    rw [← unsigned_toInt (float_unsigned T), hraw]
  have hbounds := float_work_bounds T
  rw [trunc_integer_nonnegative_val _ _ (by rw [hval]; omega) (by rw [hval]; constructor <;> omega), hval]

/-- The source normalization shift produces the exact canonical significand,
with its leading bit at `sb` and no unsigned overflow. -/
theorem to_float_normalized_number (T : FTy) (n : JInt T.uintTy)
    (hn : 0 < n.val.toNat) (hbits : n.val.toNat < 2 ^ (T.fmt.sb + 1)) :
    let lz := JuliaLean.base.int.remT T.intTy
      (JuliaLean.base.int.sub (JuliaLean.base.int.ctlz_int n)
        (JuliaLean.base.int.remT T.uintTy (exponent_bits T)))
    let shifted := JuliaLean.base.int.shl_Int n (JuliaLean.base.int.widenTo .i64 lz)
    shifted.val.toNat = n.val.toNat * 2 ^ (T.fmt.sb - n.val.toNat.log2) ∧
      2 ^ T.fmt.sb ≤ shifted.val.toNat ∧ shifted.val.toNat < 2 ^ (T.fmt.sb + 1) := by
  let lz := JuliaLean.base.int.remT T.intTy
    (JuliaLean.base.int.sub (JuliaLean.base.int.ctlz_int n)
      (JuliaLean.base.int.remT T.uintTy (exponent_bits T)))
  have hlz : lz.val = ((T.fmt.sb - n.val.toNat.log2 : Nat) : Int) :=
    to_float_normalization_count T n hn hbits
  have hbounds := float_work_bounds T
  have hw : (JuliaLean.base.int.widenTo .i64 lz).val = lz.val := by
    change wrapInt .i64 lz.val = lz.val
    apply wrapInt_of_inRange
    rw [hlz]
    constructor
    · change -9223372036854775808 ≤ ((T.fmt.sb - n.val.toNat.log2 : Nat) : Int)
      omega
    · omega
  have hnorm := normalized_number_bounds T.fmt.sb n.val.toNat hn hbits
  have hwidth : T.fmt.sb + 1 ≤ T.uintTy.bits := by cases T <;> decide
  have hfit : n.val.toNat * 2 ^ (T.fmt.sb - n.val.toNat.log2) < 2 ^ T.uintTy.bits :=
    Nat.lt_of_lt_of_le hnorm.2.2 (Nat.pow_le_pow_right (by decide) hwidth)
  have hshift := unsigned_shl_Int_toNat (float_unsigned T) n
    (JuliaLean.base.int.widenTo .i64 lz) (by rw [hw, hlz]; omega)
    (by rw [hw, hlz]; simp only [Int.toNat_natCast]; omega)
    (by rw [hw, hlz]; simp only [Int.toNat_natCast]; exact hfit)
  rw [hw, hlz] at hshift
  simp only [Int.toNat_natCast] at hshift
  change (JuliaLean.base.int.shl_Int n (JuliaLean.base.int.widenTo .i64 lz)).val.toNat = _ ∧ _
  rw [hshift]
  exact ⟨rfl, hnorm.2.1, hnorm.2.2⟩

end RemainderLoop
end JuliaLean.Proofs.RemainingGaps
