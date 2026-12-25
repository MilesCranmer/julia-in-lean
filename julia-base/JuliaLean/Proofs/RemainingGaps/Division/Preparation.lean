import JuliaLean.Proofs.RemainingGaps.Division.General
import JuliaLean.Proofs.RemainingGaps.Division.UnitOrder
import JuliaLean.Proofs.RemainingGaps.Arithmetic.IntegerComparisons

namespace JuliaLean.Proofs.RemainingGaps

open JuliaLean JuliaLean.base.float
open JuliaLean.Promotion (Fl)

namespace RemainderLoop

theorem integer_one_nat (t : IntTy) : (JuliaLean.base.int.lit t 1).val.toNat = 1 := by
  cases t <;> decide

theorem unsigned_le {t : IntTy} (ht : t.signed = false) (x y : JInt t) :
    JuliaLean.base.int.le_BitUnsigned x y = decide (x.val.toNat ≤ y.val.toNat) := by
  simp only [JuliaLean.base.int.le_BitUnsigned, JuliaLean.base.int.ule_int,
    JuliaLean.C.jlUleInt, unsigned_from_toNat ht]

/-- The source's direct two-subnormal branch computes the natural remainder of
the fraction payloads and returns their exact minimum-subnormal units. -/
theorem rem_subnormal_units (T : FTy) (x y : FV T)
    (hsx : x.signbit = false) (hsy : y.signbit = false)
    (hyz : y.iszero = false) (hex : x.expField = 0) (hey : y.expField = 0) :
    let r := reinterpret_Float_Int T (JuliaLean.base.int.band
      (urem_int (reinterpret_Unsigned x) (reinterpret_Unsigned y)) (significand_mask T))
    r.isfinite = true ∧ r.signbit = false ∧ dyadicUnits r = dyadicUnits x % dyadicUnits y := by
  have hxb : x.toBits = x.frac := by
    rw [nonnegative_bits_fields x hsx, hex, Nat.zero_mul, Nat.zero_add]
  have hyb : y.toBits = y.frac := by
    rw [nonnegative_bits_fields y hsy, hey, Nat.zero_mul, Nat.zero_add]
  have hypos : 0 < y.frac := by
    have hp := nonzero_significand y hyz
    simpa only [hey, ite_true, Nat.add_zero] using hp
  have hyfrac : y.frac < 2 ^ T.fmt.sb := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hmod : x.frac % y.frac < 2 ^ T.fmt.sb := Nat.lt_trans (Nat.mod_lt _ hypos) hyfrac
  have hyuint : 0 < (reinterpret_Unsigned y).val.toNat := by rw [reinterpret_unsigned_nat, hyb]; exact hypos
  have hnat : (JuliaLean.base.int.band
      (urem_int (reinterpret_Unsigned x) (reinterpret_Unsigned y)) (significand_mask T)).val.toNat =
      x.frac % y.frac := by
    rw [unsigned_band_toNat (float_unsigned T), unsigned_rem_toNat (float_unsigned T) _ _ hyuint,
      reinterpret_unsigned_nat, reinterpret_unsigned_nat, hxb, hyb, significand_mask_nat,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hmod]
  dsimp only
  rw [reinterpret_float_of_nat, hnat]
  have hd := DecodedPacking.subnormal_bits_decode (f := T.fmt) false (x.frac % y.frac) hmod
    (by cases T <;> decide)
  simp only [Bool.false_eq_true, ite_false, Nat.zero_add] at hd
  refine ⟨hd.1, hd.2.1, ?_⟩
  rw [subnormal_bits_units _ hmod]
  simp only [dyadicUnits, hex, hey, ite_true, Nat.add_zero, Nat.zero_sub, Nat.pow_zero, Nat.mul_one]

/-- Preparation of either a normal or subnormal divisor supplies the exact
significand/exponent/leading-zero data required by the source's general branch. -/
theorem prepared_general_units (T : FTy) (x y : FV T)
    (hxz : x.iszero = false) (hyz : y.iszero = false) (hyf : y.isfinite = true)
    (hexpos : 0 < x.expField) (heorder : y.expField ≤ x.expField) :
    let mx := explicit_mantissa_noinfnan x
    let ex := JuliaLean.base.int.sub (unbiased_exponent x) (JuliaLean.base.int.lit T.uintTy 1)
    let (ey, my, lz) :=
      if JuliaLean.base.int.lt (JuliaLean.base.int.lit .i64 0) (unbiased_exponent y) then
        (JuliaLean.base.int.sub (unbiased_exponent y) (JuliaLean.base.int.lit T.uintTy 1),
          explicit_mantissa_noinfnan y, JuliaLean.base.int.remT T.uintTy (exponent_bits T))
      else (unbiased_exponent y, mantissa y, JuliaLean.base.int.ctlz_int (mantissa y))
    let r := generalBranch T ex ey mx my lz
    r.isfinite = true ∧ r.signbit = false ∧ dyadicUnits r = dyadicUnits x % dyadicUnits y := by
  let mx := explicit_mantissa_noinfnan x
  let ex := JuliaLean.base.int.sub (unbiased_exponent x) (JuliaLean.base.int.lit T.uintTy 1)
  have ht := float_unsigned T
  have hex : ex.val.toNat = x.expField - 1 := by
    rw [unsigned_sub_toNat ht, unbiased_exponent_nat, integer_one_nat]
    rw [unbiased_exponent_nat, integer_one_nat]
    omega
  have hmx := explicit_mantissa_bounds T x hxz
  have hxunits : dyadicUnits x = mx.val.toNat * 2 ^ ex.val.toNat := by
    rw [hex]
    exact dyadicUnits_explicit T x hxz
  simp only [IntegerComparisons.zero_lt_unsigned, unbiased_exponent_nat, decide_eq_true_eq]
  by_cases hyzero : y.expField = 0
  · have hynotpos : ¬0 < y.expField := by omega
    rw [ite_eq_right hynotpos]
    have hyraw : (unbiased_exponent y).val.toNat = 0 := by rw [unbiased_exponent_nat, hyzero]
    have hym : (mantissa y).val.toNat = (explicit_mantissa_noinfnan y).val.toNat := by
      simp only [mantissa_nat, explicit_mantissa_nat T y hyz, hyzero, ite_true, Nat.add_zero]
    have hymb := explicit_mantissa_bounds T y hyz
    have hyunits : dyadicUnits y = (mantissa y).val.toNat * 2 ^ (unbiased_exponent y).val.toNat := by
      rw [hym, hyraw, dyadicUnits_explicit T y hyz, hyzero, Nat.zero_sub]
    have hv := generalBranch_units T ex (unbiased_exponent y) mx (mantissa y)
      (JuliaLean.base.int.ctlz_int (mantissa y)) (by rw [hyraw]; omega) hmx.2
      (by rw [hym]; exact hymb.1) (by rw [hym]; exact hymb.2) rfl y hyf hyunits
    rw [← hxunits] at hv
    exact hv
  · have hypos : 0 < y.expField := by omega
    rw [ite_eq_left hypos]
    let ey := JuliaLean.base.int.sub (unbiased_exponent y) (JuliaLean.base.int.lit T.uintTy 1)
    have hey : ey.val.toNat = y.expField - 1 := by
      rw [unsigned_sub_toNat ht, unbiased_exponent_nat, integer_one_nat]
      rw [unbiased_exponent_nat, integer_one_nat]
      omega
    have hymb := explicit_mantissa_bounds T y hyz
    have hyunits : dyadicUnits y = (explicit_mantissa_noinfnan y).val.toNat * 2 ^ ey.val.toNat := by
      rw [hey]
      exact dyadicUnits_explicit T y hyz
    have hv := generalBranch_units T ex ey mx (explicit_mantissa_noinfnan y)
      (JuliaLean.base.int.remT T.uintTy (exponent_bits T)) (by rw [hex, hey]; omega) hmx.2
      hymb.1 hymb.2 (normal_leading_zero_count T y hyz hyzero).symm y hyf hyunits
    rw [← hxunits] at hv
    exact hv

end RemainderLoop
end JuliaLean.Proofs.RemainingGaps
