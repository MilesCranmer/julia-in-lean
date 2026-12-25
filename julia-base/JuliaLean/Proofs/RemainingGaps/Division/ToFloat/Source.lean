import JuliaLean.Proofs.RemainingGaps.Division.ToFloat.Encode

namespace JuliaLean.Proofs.RemainingGaps

open JuliaLean JuliaLean.base.float
open JuliaLean.Promotion (Fl)

namespace RemainderLoop

theorem scaled_power_cancel (n l e : Nat) (he : e ≤ l) :
    (n * 2 ^ l) / 2 ^ (l - e) = n * 2 ^ e := by
  have hp : 2 ^ l = 2 ^ e * 2 ^ (l - e) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le he]
  rw [hp, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

theorem subnormal_scaled_bound (n sb e : Nat) (he : e + n.log2 < sb) :
    n * 2 ^ e < 2 ^ sb := by
  have h := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := n)) (Nat.two_pow_pos e)
  rw [← Nat.pow_add] at h
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))

/-- The complete source `_to_float` routine constructs the independent normal or
subnormal IEEE encoding of the specified positive dyadic value. Its integer
conversion wrappers are unfolded to their definitionally equal `remT` calls. -/
theorem to_float_encoding (T : FTy) {s : IntTy} (n : JInt T.uintTy) (ep : JInt s)
    (hn : 0 < n.val.toNat) (hbits : n.val.toNat < 2 ^ (T.fmt.sb + 1))
    (hep : 0 ≤ ep.val)
    (hemax : ep.val.toNat + n.val.toNat.log2 + 1 < T.fmt.emax + T.fmt.sb) :
    _to_float n ep =
      if ep.val.toNat + n.val.toNat.log2 < T.fmt.sb then
        Fl.ofBits (n.val.toNat * 2 ^ ep.val.toNat)
      else
        Fl.ofBits ((ep.val.toNat + n.val.toNat.log2 - T.fmt.sb + 1) * 2 ^ T.fmt.sb +
          (n.val.toNat * 2 ^ (T.fmt.sb - n.val.toNat.log2) - 2 ^ T.fmt.sb)) := by
  let lz := JuliaLean.base.int.remT T.intTy
    (JuliaLean.base.int.sub (JuliaLean.base.int.ctlz_int n)
      (JuliaLean.base.int.remT T.uintTy (exponent_bits T)))
  let shifted := JuliaLean.base.int.shl_Int n (JuliaLean.base.int.widenTo .i64 lz)
  let e := JuliaLean.base.int.sub (JuliaLean.base.int.remT T.intTy ep) lz
  have hbounds := float_work_bounds T
  have hev : (ep.val.toNat : Int) = ep.val := Int.toNat_of_nonneg hep
  have hlz : lz.val = ((T.fmt.sb - n.val.toNat.log2 : Nat) : Int) :=
    to_float_normalization_count T n hn hbits
  have hnorm := to_float_normalized_number T n hn hbits
  have hlog := (normalized_number_bounds T.fmt.sb n.val.toNat hn hbits).1
  have hshift : shifted.val.toNat = n.val.toNat * 2 ^ (T.fmt.sb - n.val.toNat.log2) := hnorm.1
  have hlow : 2 ^ T.fmt.sb ≤ shifted.val.toNat := hnorm.2.1
  have hhigh : shifted.val.toNat < 2 ^ (T.fmt.sb + 1) := hnorm.2.2
  have hecast : (JuliaLean.base.int.remT T.intTy ep).val = ep.val :=
    trunc_integer_nonnegative_val _ _ hep ⟨by omega, by omega⟩
  have he : e.val = ep.val - ((T.fmt.sb - n.val.toNat.log2 : Nat) : Int) := by
    change (JuliaLean.base.int.sub (JuliaLean.base.int.remT T.intTy ep) lz).val = _
    rw [integer_sub_val, hecast, hlz]
    apply wrapInt_of_inRange
    constructor <;> omega
  have hzero : (JuliaLean.base.int.lit T.intTy 0).val = 0 := by cases T <;> decide
  have hsign : JuliaLean.base.int.le_BitSigned (JuliaLean.base.int.lit T.intTy 0) e =
      decide (0 ≤ e.val) := by rw [signed_le (float_signed T), hzero]
  change reinterpret_Float_Int T (if JuliaLean.base.int.le_BitSigned (JuliaLean.base.int.lit T.intTy 0) e then
        (JuliaLean.base.int.bor (JuliaLean.base.int.band shifted (significand_mask T))
          (JuliaLean.base.int.band
            (JuliaLean.base.int.remT T.uintTy
              (JuliaLean.base.int.shl_Int (JuliaLean.base.int.add e (JuliaLean.base.int.lit T.intTy 1))
                (significand_bits T))) (exponent_mask T)))
    else (JuliaLean.base.int.band
        (JuliaLean.base.int.shr_Int shifted
          (JuliaLean.base.int.widenTo .i64 (JuliaLean.base.int.neg e))) (significand_mask T))) = _
  rw [apply_ite (reinterpret_Float_Int T), hsign]
  by_cases hsub : ep.val.toNat + n.val.toNat.log2 < T.fmt.sb
  · have heneg : e.val < 0 := by rw [he]; omega
    have hnegNat : (-e.val).toNat = (T.fmt.sb - n.val.toNat.log2) - ep.val.toNat := by rw [he]; omega
    have hquo : shifted.val.toNat / 2 ^ (-e.val).toNat = n.val.toNat * 2 ^ ep.val.toNat := by
      rw [hshift, hnegNat, scaled_power_cancel _ _ _ (by omega)]
    have hsmall : shifted.val.toNat / 2 ^ (-e.val).toNat < 2 ^ T.fmt.sb := by
      rw [hquo]
      exact subnormal_scaled_bound _ _ _ hsub
    simp only [Int.not_le.mpr heneg, decide_false, Bool.false_eq_true, ite_false, hsub, ite_true]
    rw [to_float_subnormal_branch T shifted e (by rw [he]; omega) heneg hsmall, hquo]
  · have henonneg : 0 ≤ e.val := by rw [he]; omega
    have henat : e.val.toNat = ep.val.toNat + n.val.toNat.log2 - T.fmt.sb := by rw [he]; omega
    have hefield : e.val.toNat + 1 < T.fmt.emax := by rw [henat]; omega
    simp only [henonneg, decide_true, ite_true, hsub, ite_false]
    rw [to_float_normal_branch T shifted e hlow hhigh henonneg hefield, henat, hshift]

end RemainderLoop
end JuliaLean.Proofs.RemainingGaps
