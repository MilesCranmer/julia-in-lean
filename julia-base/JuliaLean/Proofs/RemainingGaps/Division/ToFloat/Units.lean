import JuliaLean.Proofs.RemainingGaps.Division.Units

namespace JuliaLean.Proofs.RemainingGaps

open JuliaLean JuliaLean.base.float
open JuliaLean.Promotion (Fl Fmt)
open DecodedPacking

namespace RemainderLoop

theorem normal_bits_units {f : Fmt} (m e : Nat)
    (hmlo : 2 ^ f.sb ≤ m) (hmhi : m < 2 ^ (f.sb + 1))
    (hepos : 0 < e) (he : e < f.emax) :
    dyadicUnits (Fl.ofBits (e * 2 ^ f.sb + (m - 2 ^ f.sb)) : Fl f) = m * 2 ^ (e - 1) := by
  have he2 : e < 2 ^ f.eb := by
    have hp := Nat.two_pow_pos f.eb
    unfold Fmt.emax at he
    omega
  have hr : m - 2 ^ f.sb < 2 ^ f.sb := by rw [Nat.pow_succ] at hmhi; omega
  have hf := encoding_fields (f := f) false e (m - 2 ^ f.sb) he2 hr
  simp only [Bool.false_eq_true, ite_false, Nat.zero_add] at hf
  unfold dyadicUnits
  rw [hf.1, hf.2.1, ite_eq_right (by omega : e ≠ 0), Nat.sub_add_cancel hmlo]

theorem subnormal_bits_units {f : Fmt} (q : Nat) (hq : q < 2 ^ f.sb) :
    dyadicUnits (Fl.ofBits q : Fl f) = q := by
  have hf := encoding_fields (f := f) false 0 q (Nat.two_pow_pos _) hq
  simp only [Bool.false_eq_true, ite_false, Nat.zero_add, Nat.zero_mul] at hf
  simp only [dyadicUnits, hf.1, hf.2.1, ite_true, Nat.add_zero, Nat.zero_sub,
    Nat.pow_zero, Nat.mul_one]

/-- The source reconstruction returns exactly the given number of minimum
subnormal units, with a finite encoding and a clear sign bit. -/
theorem to_float_units (T : FTy) {s : IntTy} (n : JInt T.uintTy) (ep : JInt s)
    (hn : 0 < n.val.toNat) (hbits : n.val.toNat < 2 ^ (T.fmt.sb + 1))
    (hep : 0 ≤ ep.val)
    (hemax : ep.val.toNat + n.val.toNat.log2 + 1 < T.fmt.emax + T.fmt.sb) :
    let r := _to_float n ep
    r.isfinite = true ∧ r.signbit = false ∧
      dyadicUnits r = n.val.toNat * 2 ^ ep.val.toNat := by
  have hv := to_float_value T n ep hn hbits hep hemax
  refine ⟨hv.1, hv.2.1, ?_⟩
  rw [to_float_encoding T n ep hn hbits hep hemax]
  have hnorm := normalized_number_bounds T.fmt.sb n.val.toNat hn hbits
  by_cases hsub : ep.val.toNat + n.val.toNat.log2 < T.fmt.sb
  · rw [ite_eq_left hsub, subnormal_bits_units _ (subnormal_scaled_bound _ _ _ hsub)]
  · rw [ite_eq_right hsub, normal_bits_units _ _ hnorm.2.1 hnorm.2.2 (by omega) (by omega)]
    rw [Nat.add_sub_cancel, Nat.mul_assoc, ← Nat.pow_add]
    have he : T.fmt.sb - n.val.toNat.log2 +
        (ep.val.toNat + n.val.toNat.log2 - T.fmt.sb) = ep.val.toNat := by omega
    rw [he]

theorem zero_float_units (T : FTy) :
    (zero_float T).isfinite = true ∧ (zero_float T).signbit = false ∧
      dyadicUnits (zero_float T) = 0 := by cases T <;> decide

end RemainderLoop
end JuliaLean.Proofs.RemainingGaps
