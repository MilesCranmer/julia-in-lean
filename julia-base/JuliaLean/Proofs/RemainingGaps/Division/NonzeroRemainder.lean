import JuliaLean.Proofs.RemainingGaps.Division.Preprocess

namespace JuliaLean.Proofs.RemainingGaps

open JuliaLean JuliaLean.base.float

namespace RemainderLoop

/-- Removing exactly the trailing zeros leaves an odd divisor. -/
theorem firstOne_div_odd (w n : Nat) (hn : 0 < n) (hw : n < 2 ^ w) :
    (n / 2 ^ firstOne w n) % 2 = 1 := by
  have h := (firstOne_properties w n hn hw).2.1
  simpa only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] using h

/-- Doubling modulo an odd divisor cannot turn a positive proper residue into zero. -/
theorem scaled_residue_positive (m d e : Nat) (hm : 0 < m) (hmd : m < d)
    (hodd : d % 2 = 1) : 0 < (m * 2 ^ e) % d := by
  have hcop : Nat.Coprime 2 d := by
    change Nat.gcd 2 d = 1
    rw [Nat.gcd_rec, hodd, Nat.gcd_one_left]
  have hpow : Nat.Coprime d (2 ^ e) := Nat.Coprime.pow_right e hcop.symm
  have hn : (m * 2 ^ e) % d ≠ 0 := by
    intro hz
    have hdvd : d ∣ m := hpow.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hz)
    have hle := Nat.le_of_dvd hm hdvd
    omega
  omega

/-- The actual source right-shift produces an odd divisor once trailing zeros
are fully consumed. -/
theorem source_stripped_divisor_odd {t : IntTy} (ht : t.signed = false)
    (m : JInt t) (hm : 0 < m.val.toNat) :
    (JuliaLean.base.int.shr_BitUnsigned_BitUnsigned m
      (JuliaLean.base.int.cttz_int m)).val.toNat % 2 = 1 := by
  have hz := unsigned_cttz_toNat ht m hm
  have hb : (JuliaLean.base.int.cttz_int m).val.toNat < t.bits := by
    rw [hz]
    exact (firstOne_properties t.bits m.val.toNat hm (unsigned_bounds ht m).2).1
  rw [unsigned_shr_toNat ht ht m _ hb, hz]
  exact firstOne_div_odd t.bits m.val.toNat hm (unsigned_bounds ht m).2

/-- A source loop entered with a positive remainder and odd normalized divisor
returns a positive remainder, so its final `_to_float` call receives nonzero bits. -/
theorem rem_loop_result_positive (T : FTy) (e s m d : JInt T.uintTy)
    (hmpos : 0 < m.val.toNat) (hm : m.val.toNat < d.val.toNat)
    (hodd : d.val.toNat % 2 = 1)
    (hspos : 0 < s.val.toNat) (hswidth : s.val.toNat < T.uintTy.bits)
    (hfit : (d.val.toNat - 1) * 2 ^ s.val.toNat < 2 ^ T.uintTy.bits) :
    let out := rem_internal_loop e.val.toNat e s m d
    0 < (urem_int (JuliaLean.base.int.shl_BitInteger_BitUnsigned out.2 out.1) d).val.toNat := by
  dsimp only
  rw [rem_loop_result T e s m d (by omega) hm hspos hswidth hfit]
  exact scaled_residue_positive _ _ _ hmpos hm hodd

end RemainderLoop
end JuliaLean.Proofs.RemainingGaps
