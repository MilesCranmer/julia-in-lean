import JuliaLean.Proofs.RemainingGaps.Division.Preprocess
import JuliaLean.Proofs.RemainingGaps.Arithmetic

namespace JuliaLean.Proofs.RemainingGaps

open JuliaLean JuliaLean.C JuliaLean.base.float
open JuliaLean.Promotion (Fl half single double)

namespace RemainderLoop

@[simp] theorem uint_width (T : FTy) : T.uintTy.bits = T.fmt.width := by cases T <;> rfl

theorem reinterpret_unsigned_nat (T : FTy) (x : FV T) :
    (reinterpret_Unsigned x).val.toNat = x.toBits := by
  have hr : reinterpret_Unsigned x = JuliaLean.base.int.bitcastFloat T.uintTy x := by cases T <;> rfl
  rw [hr]
  unfold JuliaLean.base.int.bitcastFloat jlBitcast
  rw [unsigned_to_toNat (float_unsigned T), BitVec.toNat_ofNat, uint_width]
  exact Nat.mod_eq_of_lt x.bits.isLt

theorem significand_mask_nat (T : FTy) :
    (significand_mask T).val.toNat = 2 ^ T.fmt.sb - 1 := by cases T <;> decide

theorem significand_implicit_bit (T : FTy) :
    (JuliaLean.base.int.add (significand_mask T) (JuliaLean.base.int.lit T.uintTy 1)).val.toNat =
      2 ^ T.fmt.sb := by cases T <;> decide

/-- The source's bitwise mantissa extraction agrees with the independent IEEE fraction field. -/
theorem mantissa_nat (T : FTy) (x : FV T) : (mantissa x).val.toNat = x.frac := by
  rw [mantissa, unsigned_band_toNat (float_unsigned T), reinterpret_unsigned_nat,
    significand_mask_nat, Nat.and_two_pow_sub_one_eq_mod]
  rfl

/-- On every nonzero input the source restores exactly the implicit normal bit. -/
theorem explicit_mantissa_nat (T : FTy) (x : FV T) (hz : x.iszero = false) :
    (explicit_mantissa_noinfnan x).val.toNat =
      x.frac + if x.expField = 0 then 0 else 2 ^ T.fmt.sb := by
  have hsub : issubnormal_callee x = decide (x.expField = 0) := by
    by_cases he : x.expField = 0
    · have hm : x.frac ≠ 0 := by
        intro hm
        have hzero := zero_exponent_zero_fraction_is_zero x he hm
        simp only [hz, Bool.false_eq_true] at hzero
      simp [issubnormal_callee, he, hm]
    · simp [issubnormal_callee, he]
  simp only [explicit_mantissa_noinfnan, hsub, decide_eq_true_eq]
  split
  · simp only [mantissa_nat, Nat.add_zero]
  · rw [unsigned_bor_toNat (float_unsigned T), mantissa_nat, significand_implicit_bit]
    exact Nat.or_two_pow_eq_add_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))

/-- The explicit significand has at most `sb+1` bits and is positive on nonzero inputs. -/
theorem explicit_mantissa_bounds (T : FTy) (x : FV T) (hz : x.iszero = false) :
    0 < (explicit_mantissa_noinfnan x).val.toNat ∧
      (explicit_mantissa_noinfnan x).val.toNat < 2 ^ (T.fmt.sb + 1) := by
  rw [explicit_mantissa_nat T x hz]
  have hfrac : x.frac < 2 ^ T.fmt.sb := Nat.mod_lt _ (Nat.two_pow_pos _)
  refine ⟨nonzero_significand x hz, ?_⟩
  rw [Nat.pow_succ]
  split <;> omega

/-- The source's computed format constants have their advertised numeric values. -/
theorem significand_bits_eq (T : FTy) :
    significand_bits T = JuliaLean.base.int.lit .i64 (T.fmt.sb : Int) := by cases T <;> decide

theorem exponent_bits_eq (T : FTy) :
    exponent_bits T = JuliaLean.base.int.lit .i64 (T.fmt.eb : Int) := by cases T <;> decide

/-- The source's signed-count shift by its significand width is exact unsigned division. -/
theorem shift_significand_bits_nat (T : FTy) (m : JInt T.uintTy) :
    (JuliaLean.base.int.shr_Int m (significand_bits T)).val.toNat =
      m.val.toNat / 2 ^ T.fmt.sb := by
  rw [significand_bits_eq]
  cases T
  · change (JuliaLean.base.int.shr_BitUnsigned_BitUnsigned m
      (JuliaLean.base.int.lit .u64 10)).val.toNat = m.val.toNat / 2 ^ 10
    exact unsigned_shr_toNat rfl rfl m _ (by decide)
  · change (JuliaLean.base.int.shr_BitUnsigned_BitUnsigned m
      (JuliaLean.base.int.lit .u64 23)).val.toNat = m.val.toNat / 2 ^ 23
    exact unsigned_shr_toNat rfl rfl m _ (by decide)
  · change (JuliaLean.base.int.shr_BitUnsigned_BitUnsigned m
      (JuliaLean.base.int.lit .u64 52)).val.toNat = m.val.toNat / 2 ^ 52
    exact unsigned_shr_toNat rfl rfl m _ (by decide)

theorem exponent_mask_shifted_nat (T : FTy) :
    (exponent_mask T).val.toNat / 2 ^ T.fmt.sb = 2 ^ T.fmt.eb - 1 := by cases T <;> decide

/-- The source's raw exponent extraction agrees with the independent IEEE exponent field. -/
theorem unbiased_exponent_nat (T : FTy) (x : FV T) :
    (unbiased_exponent x).val.toNat = x.expField := by
  rw [unbiased_exponent, shift_significand_bits_nat, unsigned_band_toNat (float_unsigned T),
    reinterpret_unsigned_nat, Nat.and_div_two_pow, exponent_mask_shifted_nat,
    Nat.and_two_pow_sub_one_eq_mod]
  rfl

/-- Every nonzero explicit float significand leaves leading empty bits, as required
by the repeated remainder shift. -/
theorem explicit_mantissa_leading_room (T : FTy) (x : FV T) (hz : x.iszero = false) :
    0 < T.uintTy.bits - (explicit_mantissa_noinfnan x).val.toNat.log2 - 1 := by
  have hb := explicit_mantissa_bounds T x hz
  have hl : (explicit_mantissa_noinfnan x).val.toNat.log2 < T.fmt.sb + 1 :=
    (Nat.log2_lt (by omega)).mpr hb.2
  cases T <;> change 0 < _ - _ - 1 <;> simp only [FTy.uintTy, IntTy.bits, FTy.fmt,
    half, single, double] at hl ⊢ <;> omega

end RemainderLoop
end JuliaLean.Proofs.RemainingGaps
