import JuliaLean.Proofs.RemainingGaps.Division.Units
import JuliaLean.Proofs.RemainingGaps.Arithmetic.Ordering

namespace JuliaLean.Proofs.RemainingGaps

open JuliaLean JuliaLean.base.float
open JuliaLean.Promotion (Fl Fmt)

namespace RemainderLoop

theorem nonnegative_exponent_quotient {f : Fmt} (x : Fl f) (hs : x.signbit = false) :
    x.expField = x.toBits / 2 ^ f.sb := by
  have hb := FloatOrdering.nonnegative_bits x hs
  have hd : x.toBits / 2 ^ f.sb < 2 ^ f.eb := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [← Nat.pow_add]
    exact hb
  exact Nat.mod_eq_of_lt hd

theorem nonnegative_bits_fields {f : Fmt} (x : Fl f) (hs : x.signbit = false) :
    x.toBits = x.expField * 2 ^ f.sb + x.frac := by
  rw [nonnegative_exponent_quotient x hs]
  simpa only [Fl.frac, Nat.mul_comm] using (Nat.div_add_mod x.toBits (2 ^ f.sb)).symm

theorem dyadicUnits_exp_strict {f : Fmt} (x y : Fl f) (he : x.expField < y.expField) :
    dyadicUnits x < dyadicUnits y := by
  have hxf : x.frac < 2 ^ f.sb := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hypos : y.expField ≠ 0 := by omega
  have hylo : 2 ^ f.sb * 2 ^ (y.expField - 1) ≤ dyadicUnits y := by
    unfold dyadicUnits
    rw [ite_eq_right hypos]
    exact Nat.mul_le_mul_right _ (by omega)
  by_cases hxzero : x.expField = 0
  · have hxunits : dyadicUnits x = x.frac := by
      simp only [dyadicUnits, hxzero, ite_true, Nat.add_zero, Nat.zero_sub,
        Nat.pow_zero, Nat.mul_one]
    rw [hxunits]
    apply Nat.lt_of_lt_of_le hxf
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) hylo
  · have hxhi : dyadicUnits x < 2 ^ (f.sb + x.expField) := by
      unfold dyadicUnits
      rw [ite_eq_right hxzero]
      have hm : x.frac + 2 ^ f.sb < 2 ^ (f.sb + 1) := by rw [Nat.pow_succ]; omega
      have hh := Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos (x.expField - 1))
      rw [← Nat.pow_add] at hh
      have hexp : f.sb + 1 + (x.expField - 1) = f.sb + x.expField := by omega
      rwa [hexp] at hh
    apply Nat.lt_of_lt_of_le hxhi
    apply Nat.le_trans _ hylo
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Ordering positive IEEE encodings also orders their exact integer-unit
values. This comparison is independent of the source arithmetic routines. -/
theorem dyadicUnits_strict {f : Fmt} (x y : Fl f)
    (hsx : x.signbit = false) (hsy : y.signbit = false) (hxy : x.toBits < y.toBits) :
    dyadicUnits x < dyadicUnits y := by
  have hexp : x.expField ≤ y.expField := by
    rw [nonnegative_exponent_quotient x hsx, nonnegative_exponent_quotient y hsy]
    exact Nat.div_le_div_right (Nat.le_of_lt hxy)
  by_cases heq : x.expField = y.expField
  · have hfx := nonnegative_bits_fields x hsx
    have hfy := nonnegative_bits_fields y hsy
    have hfrac : x.frac < y.frac := by rw [heq] at hfx; omega
    unfold dyadicUnits
    rw [heq]
    exact Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right hfrac _) (Nat.two_pow_pos _)
  · exact dyadicUnits_exp_strict x y (by omega)

theorem dyadicUnits_eq_of_bits {f : Fmt} (x y : Fl f) (hxy : x.toBits = y.toBits) :
    dyadicUnits x = dyadicUnits y := by
  simp only [dyadicUnits, Fl.frac, Fl.expField, hxy]
  rfl

theorem dyadicUnits_le {f : Fmt} (x y : Fl f)
    (hsx : x.signbit = false) (hsy : y.signbit = false) (hxy : x.toBits ≤ y.toBits) :
    dyadicUnits x ≤ dyadicUnits y := by
  rcases Nat.lt_or_eq_of_le hxy with h | h
  · exact Nat.le_of_lt (dyadicUnits_strict x y hsx hsy h)
  · exact Nat.le_of_eq (dyadicUnits_eq_of_bits x y h)

end RemainderLoop
end JuliaLean.Proofs.RemainingGaps
