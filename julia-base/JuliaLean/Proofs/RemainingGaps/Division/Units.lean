import JuliaLean.Proofs.RemainingGaps.Division.ToFloat.Value

namespace JuliaLean.Proofs.RemainingGaps

open JuliaLean JuliaLean.base.float
open JuliaLean.Promotion (Fl Fmt)
open DecodedPacking

namespace RemainderLoop

/-- Magnitude measured in units of a format's smallest positive subnormal. -/
def dyadicUnits {f : Fmt} (x : Fl f) : Nat :=
  (x.frac + if x.expField = 0 then 0 else 2 ^ f.sb) * 2 ^ (x.expField - 1)

/-- The integer-unit interpretation agrees with the independent rational
decoder for every nonnegative finite source-format float, including zero. -/
theorem dyadicUnits_value (T : FTy) (x : FV T)
    (hf : x.isfinite = true) (hs : x.signbit = false) :
    x.toRat.1 * (2 ^ (T.fmt.bias + T.fmt.sb - 1) : Nat) =
      (dyadicUnits x : Int) * x.toRat.2 := by
  have hbase : 1 ≤ T.fmt.bias + T.fmt.sb := by cases T <;> decide
  have hk : (if x.expField = 0 then 1 - (T.fmt.bias : Int) - T.fmt.sb
      else (x.expField : Int) - T.fmt.bias - T.fmt.sb) = ((x.expField - 1 : Nat) : Int) -
      (T.fmt.bias + T.fmt.sb - 1 : Nat) := by split <;> omega
  have hp : x.toRat = dyadicPair false
      (x.frac + if x.expField = 0 then 0 else 2 ^ T.fmt.sb)
      (((x.expField - 1 : Nat) : Int) - (T.fmt.bias + T.fmt.sb - 1 : Nat)) := by
    simp only [Fl.toRat, hf, Bool.not_true, Bool.false_eq_true, ite_false,
      hs, beq_iff_eq, hk, dyadicPair, signedMantissa]
  rw [hp]
  have hv := dyadic_shift_value
    (x.frac + if x.expField = 0 then 0 else 2 ^ T.fmt.sb) 0
    (x.expField - 1) (T.fmt.bias + T.fmt.sb - 1)
  simpa only [Nat.pow_zero, Nat.mul_one, Int.natCast_zero, Int.sub_zero, dyadicUnits] using hv

theorem dyadicUnits_positive {f : Fmt} (x : Fl f) (hz : x.iszero = false) :
    0 < dyadicUnits x := by
  exact Nat.mul_pos (nonzero_significand x hz) (Nat.two_pow_pos _)

theorem dyadicUnits_explicit (T : FTy) (x : FV T) (hz : x.iszero = false) :
    dyadicUnits x = (explicit_mantissa_noinfnan x).val.toNat * 2 ^ (x.expField - 1) := by
  rw [explicit_mantissa_nat T x hz]
  rfl

/-- Source normal significands have their highest bit exactly at the fraction
width; this justifies the fixed leading-zero count used by `rem_internal`. -/
theorem explicit_mantissa_normal_log (T : FTy) (x : FV T)
    (hz : x.iszero = false) (he : x.expField ≠ 0) :
    (explicit_mantissa_noinfnan x).val.toNat.log2 = T.fmt.sb := by
  have hb := explicit_mantissa_bounds T x hz
  have hlo : 2 ^ T.fmt.sb ≤ (explicit_mantissa_noinfnan x).val.toNat := by
    rw [explicit_mantissa_nat T x hz, ite_eq_right he]
    omega
  have hl := (Nat.le_log2 (by omega)).mpr hlo
  have hu := (Nat.log2_lt (by omega)).mpr hb.2
  omega

theorem normal_leading_zero_count (T : FTy) (x : FV T)
    (hz : x.iszero = false) (he : x.expField ≠ 0) :
    JuliaLean.base.int.ctlz_int (explicit_mantissa_noinfnan x) =
      JuliaLean.base.int.remT T.uintTy (exponent_bits T) := by
  apply Subtype.ext
  have hnat : (JuliaLean.base.int.ctlz_int (explicit_mantissa_noinfnan x)).val.toNat =
      (JuliaLean.base.int.remT T.uintTy (exponent_bits T)).val.toNat := by
    rw [unsigned_ctlz_toNat (float_unsigned T) _ (explicit_mantissa_bounds T x hz).1,
      explicit_mantissa_normal_log T x hz he, exponent_bits_unsigned_nat]
    cases T <;> rfl
  have := unsigned_toInt (float_unsigned T)
    (JuliaLean.base.int.ctlz_int (explicit_mantissa_noinfnan x))
  have := unsigned_toInt (float_unsigned T)
    (JuliaLean.base.int.remT T.uintTy (exponent_bits T))
  omega

/-- Shifting any source significand by at most the exponent-field width fits in
the unsigned work word. This covers the source's initial remainder shift. -/
theorem significand_shift_fits (T : FTy) (x : FV T) (hz : x.iszero = false) :
    T.fmt.eb < T.uintTy.bits ∧
      (explicit_mantissa_noinfnan x).val.toNat * 2 ^ T.fmt.eb < 2 ^ T.uintTy.bits := by
  have hb := (explicit_mantissa_bounds T x hz).2
  constructor
  · cases T <;> decide
  · have hm := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos T.fmt.eb)
    rw [← Nat.pow_add] at hm
    have hw : T.fmt.sb + 1 + T.fmt.eb = T.uintTy.bits := by cases T <;> rfl
    rwa [hw] at hm

end RemainderLoop
end JuliaLean.Proofs.RemainingGaps
