import JuliaLean.Proofs.RemainingGaps.Division.Bounds

namespace JuliaLean.Proofs.RemainingGaps.RemainderFast

open JuliaLean JuliaLean.base.float
open RemainderLoop

/-- The fast remainder branch of `rem_internal`, written verbatim as its source
arithmetic expression. Under the exponent-gap bound its initial word shift is
exact, and reconstruction preserves the mathematical remainder in subnormal
units. No loop invariant or floating approximation is assumed. -/
theorem fast_branch_units (T : FTy) (x y : FV T)
    (hxzero : x.iszero = false) (hyzero : y.iszero = false)
    (hy : y.isfinite = true) (hyexp : 0 < y.expField)
    (horder : y.expField ≤ x.expField) (hgap : x.expField - y.expField ≤ T.fmt.eb) :
    let mx := explicit_mantissa_noinfnan x
    let my := explicit_mantissa_noinfnan y
    let d := urem_int
      (JuliaLean.base.int.shl_BitInteger_BitUnsigned mx
        (JuliaLean.base.int.sub (unbiased_exponent x) (unbiased_exponent y))) my
    let r := if JuliaLean.base.int.eq d (JuliaLean.base.int.lit T.uintTy 0)
      then zero_float T
      else _to_float d (JuliaLean.base.int.sub (unbiased_exponent y) (JuliaLean.base.int.lit T.uintTy 1))
    r.isfinite = true ∧ r.signbit = false ∧
      dyadicUnits r = dyadicUnits x % dyadicUnits y := by
  let ex := unbiased_exponent x
  let ey := unbiased_exponent y
  let mx := explicit_mantissa_noinfnan x
  let my := explicit_mantissa_noinfnan y
  let diff := JuliaLean.base.int.sub ex ey
  let shifted := JuliaLean.base.int.shl_BitInteger_BitUnsigned mx diff
  let d := urem_int shifted my
  let ep := JuliaLean.base.int.sub ey (JuliaLean.base.int.lit T.uintTy 1)
  have ht := float_unsigned T
  have hex : ex.val.toNat = x.expField := unbiased_exponent_nat T x
  have hey : ey.val.toNat = y.expField := unbiased_exponent_nat T y
  have hdiff : diff.val.toNat = x.expField - y.expField := by
    rw [unsigned_sub_toNat ht ex ey (by rw [hex, hey]; exact horder), hex, hey]
  have hmx := explicit_mantissa_bounds T x hxzero
  have hmy := explicit_mantissa_bounds T y hyzero
  have hcap := significand_shift_fits T x hxzero
  have hcount : diff.val.toNat < T.uintTy.bits := by rw [hdiff]; omega
  have hfit : mx.val.toNat * 2 ^ diff.val.toNat < 2 ^ T.uintTy.bits := by
    apply Nat.lt_of_le_of_lt _ hcap.2
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by rw [hdiff]; exact hgap))
  have hshift : shifted.val.toNat = mx.val.toNat * 2 ^ diff.val.toNat :=
    unsigned_shift_toNat ht ht mx diff hcount hfit
  have hd : d.val.toNat = shifted.val.toNat % my.val.toNat := unsigned_rem_toNat ht shifted my hmy.1
  have hdlt : d.val.toNat < my.val.toNat := by rw [hd]; exact Nat.mod_lt _ hmy.1
  have hone : (JuliaLean.base.int.lit T.uintTy 1).val.toNat = 1 := by cases T <;> decide
  have hep : ep.val.toNat = y.expField - 1 := by
    rw [unsigned_sub_toNat ht ey _ (by rw [hey, hone]; exact hyexp), hey, hone]
  have hvalue : d.val.toNat * 2 ^ ep.val.toNat = dyadicUnits x % dyadicUnits y := by
    rw [hd, hshift, hdiff, hep, dyadicUnits_explicit T x hxzero,
      dyadicUnits_explicit T y hyzero, ← Nat.mul_mod_mul_right,
      Nat.mul_assoc, ← Nat.pow_add]
    have he : (x.expField - y.expField) + (y.expField - 1) = x.expField - 1 := by omega
    rw [he]
  have hv := finish_remainder_units T d ep
    (Nat.lt_trans hdlt hmy.2) (unsigned_bounds ht ep).1 y hy
    (by rw [hvalue]; exact Nat.mod_lt _ (dyadicUnits_positive y hyzero))
  exact ⟨hv.1, hv.2.1, hv.2.2.trans hvalue⟩

end JuliaLean.Proofs.RemainingGaps.RemainderFast
