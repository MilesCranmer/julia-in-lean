import JuliaLean.Proofs.RemainingGaps.Division.ToFloat.Normalize

namespace JuliaLean.Proofs.RemainingGaps

open JuliaLean JuliaLean.C JuliaLean.base.float
open JuliaLean.Promotion (Fl Fmt)

namespace RemainderLoop

@[simp] theorem float_signed (T : FTy) : T.intTy.signed = true := by cases T <;> rfl

theorem significand_bits_val (T : FTy) : (significand_bits T).val = (T.fmt.sb : Int) := by
  rw [significand_bits_eq]
  cases T <;> decide

theorem intTy_one_val (T : FTy) : (JuliaLean.base.int.lit T.intTy 1).val = 1 := by cases T <;> decide

theorem exponent_mask_nat (T : FTy) :
    (exponent_mask T).val.toNat = (2 ^ T.fmt.eb - 1) * 2 ^ T.fmt.sb := by cases T <;> decide

/-- Reinterpreting the unsigned encoding gives the same independent IEEE bit constructor. -/
theorem reinterpret_float_of_nat (T : FTy) (m : JInt T.uintTy) :
    reinterpret_Float_Int T m = Fl.ofBits m.val.toNat := by
  unfold reinterpret_Float_Int bitcast_to_float jlBitcast
  rw [unsigned_from_toNat (float_unsigned T)]

/-- A fitting exponent field fits the signed work format even after its bit shift. -/
theorem exponent_field_fits (T : FTy) (e : Nat) (he : e < T.fmt.emax) :
    T.intTy.min ≤ ((e * 2 ^ T.fmt.sb : Nat) : Int) ∧
      ((e * 2 ^ T.fmt.sb : Nat) : Int) ≤ T.intTy.max := by
  cases T <;> simp [FTy.fmt, Promotion.half, Promotion.single, Promotion.double,
    Fmt.emax, FTy.intTy, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at he ⊢ <;> omega

/-- Masking a properly aligned bounded exponent retains every exponent bit. -/
theorem exponent_mask_identity (e sb eb : Nat) (he : e < 2 ^ eb) :
    (e * 2 ^ sb) &&& ((2 ^ eb - 1) * 2 ^ sb) = e * 2 ^ sb := by
  rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_and_distrib,
    Nat.and_two_pow_sub_one_of_lt_two_pow he, Nat.shiftLeft_eq]

/-- The normal branch of `_to_float` constructs its advertised exponent and fraction bits. -/
theorem to_float_normal_branch (T : FTy) (n : JInt T.uintTy) (e : JInt T.intTy)
    (hnlo : 2 ^ T.fmt.sb ≤ n.val.toNat) (hnhi : n.val.toNat < 2 ^ (T.fmt.sb + 1))
    (he : 0 ≤ e.val) (hemax : e.val.toNat + 1 < T.fmt.emax) :
    reinterpret_Float_Int T
      (JuliaLean.base.int.bor (JuliaLean.base.int.band n (significand_mask T))
        (JuliaLean.base.int.band
          (JuliaLean.base.int.remT T.uintTy
            (JuliaLean.base.int.shl_Int (JuliaLean.base.int.add e (JuliaLean.base.int.lit T.intTy 1))
              (significand_bits T))) (exponent_mask T))) =
      Fl.ofBits ((e.val.toNat + 1) * 2 ^ T.fmt.sb + (n.val.toNat - 2 ^ T.fmt.sb)) := by
  have hbounds := float_work_bounds T
  have hev : (e.val.toNat : Int) = e.val := Int.toNat_of_nonneg he
  have hadd : (JuliaLean.base.int.add e (JuliaLean.base.int.lit T.intTy 1)).val = e.val + 1 := by
    rw [ComplexArithmetic.add_val, intTy_one_val]
    apply wrapInt_of_inRange
    constructor <;> omega
  have haddnat : (JuliaLean.base.int.add e (JuliaLean.base.int.lit T.intTy 1)).val.toNat = e.val.toNat + 1 := by
    rw [hadd]
    omega
  have hsb := significand_bits_val T
  have hshift : (JuliaLean.base.int.shl_Int
      (JuliaLean.base.int.add e (JuliaLean.base.int.lit T.intTy 1)) (significand_bits T)).val =
      (((e.val.toNat + 1) * 2 ^ T.fmt.sb : Nat) : Int) := by
    rw [nonnegative_shl_Int_val _ _ (by rw [hadd]; omega) (by rw [hsb]; omega)
      (by rw [hsb]; cases T <;> decide)
      (by rw [haddnat, hsb]; simp only [Int.toNat_natCast]; exact exponent_field_fits T _ hemax),
      haddnat, hsb]
    rfl
  have hu : 0 = T.uintTy.min ∧ T.intTy.max ≤ T.uintTy.max := by cases T <;> decide
  have hshiftNonneg : 0 ≤ (JuliaLean.base.int.shl_Int
      (JuliaLean.base.int.add e (JuliaLean.base.int.lit T.intTy 1)) (significand_bits T)).val := by
    rw [hshift]
    omega
  have hconv := trunc_integer_nonnegative_val T.uintTy
    (JuliaLean.base.int.shl_Int (JuliaLean.base.int.add e (JuliaLean.base.int.lit T.intTy 1))
      (significand_bits T)) hshiftNonneg
    ⟨by rw [← hu.1]; exact hshiftNonneg,
      Int.le_trans (JuliaLean.base.int.shl_Int
        (JuliaLean.base.int.add e (JuliaLean.base.int.lit T.intTy 1)) (significand_bits T)).property.2 hu.2⟩
  have hfrac : n.val.toNat % 2 ^ T.fmt.sb = n.val.toNat - 2 ^ T.fmt.sb := by
    rw [Nat.mod_eq_sub_mod hnlo, Nat.mod_eq_of_lt (by rw [Nat.pow_succ] at hnhi; omega)]
  have hef : e.val.toNat + 1 < 2 ^ T.fmt.eb := by
    have hem : T.fmt.emax < 2 ^ T.fmt.eb := by cases T <;> decide
    omega
  rw [reinterpret_float_of_nat, unsigned_bor_toNat (float_unsigned T),
    unsigned_band_toNat (float_unsigned T), unsigned_band_toNat (float_unsigned T),
    hconv, hshift, Int.toNat_natCast, significand_mask_nat, exponent_mask_nat,
    Nat.and_two_pow_sub_one_eq_mod, hfrac, exponent_mask_identity _ _ _ hef]
  congr 1
  rw [Nat.or_comm, Nat.mul_comm (e.val.toNat + 1),
    ← Nat.two_pow_add_eq_or_of_lt (by rw [Nat.pow_succ] at hnhi; omega : n.val.toNat - 2 ^ T.fmt.sb < 2 ^ T.fmt.sb)]

/-- The subnormal branch of `_to_float` shifts by the negated working exponent
and preserves every resulting fraction bit. -/
theorem to_float_subnormal_branch (T : FTy) (n : JInt T.uintTy) (e : JInt T.intTy)
    (helo : -(T.fmt.sb : Int) ≤ e.val) (he : e.val < 0)
    (hsmall : n.val.toNat / 2 ^ (-e.val).toNat < 2 ^ T.fmt.sb) :
    reinterpret_Float_Int T
      (JuliaLean.base.int.band
        (JuliaLean.base.int.shr_Int n
          (JuliaLean.base.int.widenTo .i64 (JuliaLean.base.int.neg e))) (significand_mask T)) =
      Fl.ofBits (n.val.toNat / 2 ^ (-e.val).toNat) := by
  have hb := float_work_bounds T
  have hneg : (JuliaLean.base.int.neg e).val = -e.val := by
    rw [ComplexArithmetic.neg_val]
    apply wrapInt_of_inRange
    constructor <;> omega
  have hw : (JuliaLean.base.int.widenTo .i64 (JuliaLean.base.int.neg e)).val = -e.val := by
    change wrapInt .i64 (JuliaLean.base.int.neg e).val = -e.val
    rw [hneg]
    apply wrapInt_of_inRange
    constructor
    · change -9223372036854775808 ≤ -e.val
      omega
    · omega
  have hsbwidth : T.fmt.sb < T.uintTy.bits := by cases T <;> decide
  have hs := unsigned_shr_Int_toNat (float_unsigned T) n
    (JuliaLean.base.int.widenTo .i64 (JuliaLean.base.int.neg e))
    (by rw [hw]; omega) (by rw [hw]; omega)
  rw [hw] at hs
  rw [reinterpret_float_of_nat, unsigned_band_toNat (float_unsigned T), hs,
    significand_mask_nat, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hsmall]

end RemainderLoop
end JuliaLean.Proofs.RemainingGaps
