import JuliaLean.Proofs.RemainingGaps.Division.PhaseBasics

namespace JuliaLean.Proofs.RemainingGaps

open JuliaLean JuliaLean.base.float

namespace RemainderLoop

/-- Both early exits and the source's repeated modular loop have the same exact
scaled integer remainder. Shift safety is needed only when the loop is reached. -/
theorem source_remainder_tail (T : FTy) (e sides m d : JInt T.uintTy)
    (hd : 0 < d.val.toNat) (hm : m.val.toNat < d.val.toNat)
    (hsafe : 0 < e.val.toNat → 0 < sides.val.toNat ∧ sides.val.toNat < T.uintTy.bits ∧
      (d.val.toNat - 1) * 2 ^ sides.val.toNat < 2 ^ T.uintTy.bits) :
    let result :=
      if JuliaLean.base.int.eq m (JuliaLean.base.int.lit T.uintTy 0) then m
      else if JuliaLean.base.int.eq e (JuliaLean.base.int.lit T.uintTy 0) then m
      else
        let out := rem_internal_loop e.val.toNat e sides m d
        urem_int (JuliaLean.base.int.shl_BitInteger_BitUnsigned out.2 out.1) d
    result.val.toNat = (m.val.toNat * 2 ^ e.val.toNat) % d.val.toNat := by
  dsimp only
  rw [unsigned_eq (float_unsigned T), unsigned_eq (float_unsigned T),
    unsigned_zero_nat (float_unsigned T)]
  by_cases hmzero : m.val.toNat = 0
  · simp only [hmzero, decide_true, ite_true, Nat.zero_mul, Nat.zero_mod]
  · simp only [hmzero, decide_false, Bool.false_eq_true, ite_false]
    by_cases hezero : e.val.toNat = 0
    · simp only [hezero, decide_true, ite_true, Nat.pow_zero, Nat.mul_one,
        Nat.mod_eq_of_lt hm]
    · simp only [hezero, decide_false, Bool.false_eq_true, ite_false]
      have hs := hsafe (by omega)
      exact rem_loop_result T e sides m d hd hm hs.1 hs.2.1 hs.2.2

/-- The complete unsigned arithmetic phase of `rem_internal` computes the
mathematical remainder. This includes both truncated preprocessing shifts, both
early exits, and the actual fuelled remainder loop; the power of two removed
from the divisor is restored in the conclusion. -/
theorem source_modular_phase (T : FTy) (e mx my cap : JInt T.uintTy)
    (hmy : 0 < my.val.toNat)
    (hlead : 0 < T.uintTy.bits - my.val.toNat.log2 - 1)
    (hcap : cap.val.toNat < T.uintTy.bits)
    (hfit : mx.val.toNat * 2 ^ cap.val.toNat < 2 ^ T.uintTy.bits) :
    let tz := JuliaLean.base.int.cttz_int my
    let sides := JuliaLean.base.int.add (JuliaLean.base.int.ctlz_int my) tz
    let right := JuliaLean.base.int.ifelse (JuliaLean.base.int.lt_BitUnsigned tz e) tz e
    let d := JuliaLean.base.int.shr_BitUnsigned_BitUnsigned my right
    let er := JuliaLean.base.int.sub e right
    let left := JuliaLean.base.int.ifelse (JuliaLean.base.int.lt_BitUnsigned cap er) cap er
    let shifted := JuliaLean.base.int.shl_BitInteger_BitUnsigned mx left
    let remaining := JuliaLean.base.int.sub er left
    let residue := urem_int shifted d
    let result :=
      if JuliaLean.base.int.eq residue (JuliaLean.base.int.lit T.uintTy 0) then residue
      else if JuliaLean.base.int.eq remaining (JuliaLean.base.int.lit T.uintTy 0) then residue
      else
        let out := rem_internal_loop remaining.val.toNat remaining sides residue d
        urem_int (JuliaLean.base.int.shl_BitInteger_BitUnsigned out.2 out.1) d
    result.val.toNat * 2 ^ right.val.toNat =
      (mx.val.toNat * 2 ^ e.val.toNat) % my.val.toNat := by
  let tz := JuliaLean.base.int.cttz_int my
  let sides := JuliaLean.base.int.add (JuliaLean.base.int.ctlz_int my) tz
  let right := JuliaLean.base.int.ifelse (JuliaLean.base.int.lt_BitUnsigned tz e) tz e
  let d := JuliaLean.base.int.shr_BitUnsigned_BitUnsigned my right
  let er := JuliaLean.base.int.sub e right
  let left := JuliaLean.base.int.ifelse (JuliaLean.base.int.lt_BitUnsigned cap er) cap er
  let shifted := JuliaLean.base.int.shl_BitInteger_BitUnsigned mx left
  let remaining := JuliaLean.base.int.sub er left
  let residue := urem_int shifted d
  have ht := float_unsigned T
  have hright : right.val.toNat = min e.val.toNat tz.val.toNat := source_min_toNat ht e tz
  have hrightE : right.val.toNat ≤ e.val.toNat := by rw [hright]; exact Nat.min_le_left _ _
  have hrightT : right.val.toNat ≤ tz.val.toNat := by rw [hright]; exact Nat.min_le_right _ _
  have hd := source_partial_divisor T my right hmy hrightT
  change 0 < d.val.toNat ∧ my.val.toNat = d.val.toNat * 2 ^ right.val.toNat at hd
  have her : er.val.toNat = e.val.toNat - right.val.toNat :=
    unsigned_sub_toNat ht e right hrightE
  have hleft : left.val.toNat = min er.val.toNat cap.val.toNat := source_min_toNat ht er cap
  have hleftE : left.val.toNat ≤ er.val.toNat := by rw [hleft]; exact Nat.min_le_left _ _
  have hleftC : left.val.toNat ≤ cap.val.toNat := by rw [hleft]; exact Nat.min_le_right _ _
  have hremaining : remaining.val.toNat = er.val.toNat - left.val.toNat :=
    unsigned_sub_toNat ht er left hleftE
  have hshift : shifted.val.toNat = mx.val.toNat * 2 ^ left.val.toNat := by
    apply unsigned_shift_toNat ht ht mx left (Nat.lt_of_le_of_lt hleftC hcap)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) hleftC)) hfit
  have hres : residue.val.toNat = shifted.val.toNat % d.val.toNat :=
    unsigned_rem_toNat ht shifted d hd.1
  have hreslt : residue.val.toNat < d.val.toNat := by rw [hres]; exact Nat.mod_lt _ hd.1
  have hsafe : 0 < remaining.val.toNat → 0 < sides.val.toNat ∧
      sides.val.toNat < T.uintTy.bits ∧
      (d.val.toNat - 1) * 2 ^ sides.val.toNat < 2 ^ T.uintTy.bits := by
    intro hrpos
    have herpos : 0 < er.val.toNat := by omega
    have hp := source_truncated_preprocessing ht e my hmy hlead herpos
    exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  have htail := source_remainder_tail T remaining sides residue d hd.1 hreslt hsafe
  change (if JuliaLean.base.int.eq residue (JuliaLean.base.int.lit T.uintTy 0) then residue
      else if JuliaLean.base.int.eq remaining (JuliaLean.base.int.lit T.uintTy 0) then residue
      else let out := rem_internal_loop remaining.val.toNat remaining sides residue d
           urem_int (JuliaLean.base.int.shl_BitInteger_BitUnsigned out.2 out.1) d).val.toNat *
      2 ^ right.val.toNat = _
  rw [htail, hres, hshift, hremaining, shift_mod_invariant _ _ _ _ hleftE, her]
  rw [scale_modulus _ _ _ _ hrightE, ← hd.2]

end RemainderLoop
end JuliaLean.Proofs.RemainingGaps
