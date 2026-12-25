import JuliaLean.Proofs.RemainingGaps.Division.Bounds
import JuliaLean.Proofs.RemainingGaps.Division.NonzeroRemainder

namespace JuliaLean.Proofs.RemainingGaps

open JuliaLean JuliaLean.base.float

namespace RemainderLoop

/-- Complete floating reconstruction of the source remainder-loop tail. The odd
divisor invariant explains why its final conversion needs no additional zero test. -/
theorem source_remainder_tail_units (T : FTy) (e sides m d ep : JInt T.uintTy)
    (hd : 0 < d.val.toNat) (hm : m.val.toNat < d.val.toNat)
    (hbits : d.val.toNat ≤ 2 ^ (T.fmt.sb + 1))
    (hsafe : 0 < e.val.toNat → 0 < sides.val.toNat ∧ sides.val.toNat < T.uintTy.bits ∧
      (d.val.toNat - 1) * 2 ^ sides.val.toNat < 2 ^ T.uintTy.bits ∧ d.val.toNat % 2 = 1)
    (y : FV T) (hy : y.isfinite = true)
    (hbelow : ((m.val.toNat * 2 ^ e.val.toNat) % d.val.toNat) * 2 ^ ep.val.toNat < dyadicUnits y) :
    let r :=
      if JuliaLean.base.int.eq m (JuliaLean.base.int.lit T.uintTy 0) then zero_float T
      else if JuliaLean.base.int.eq e (JuliaLean.base.int.lit T.uintTy 0) then _to_float m ep
      else
        let out := rem_internal_loop e.val.toNat e sides m d
        _to_float (urem_int (JuliaLean.base.int.shl_BitInteger_BitUnsigned out.2 out.1) d) ep
    r.isfinite = true ∧ r.signbit = false ∧
      dyadicUnits r = ((m.val.toNat * 2 ^ e.val.toNat) % d.val.toNat) * 2 ^ ep.val.toNat := by
  dsimp only
  rw [unsigned_eq (float_unsigned T), unsigned_eq (float_unsigned T),
    unsigned_zero_nat (float_unsigned T)]
  by_cases hmzero : m.val.toNat = 0
  · simp only [hmzero, decide_true, ite_true, Nat.zero_mul, Nat.zero_mod]
    exact zero_float_units T
  · simp only [hmzero, decide_false, Bool.false_eq_true, ite_false]
    by_cases hezero : e.val.toNat = 0
    · simp only [hezero, decide_true, ite_true, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hm] at hbelow ⊢
      exact to_float_units_below T m ep (by omega) (by omega)
        (unsigned_bounds (float_unsigned T) ep).1 y hy hbelow
    · simp only [hezero, decide_false, Bool.false_eq_true, ite_false]
      have hs := hsafe (by omega)
      have hout := rem_loop_result T e sides m d hd hm hs.1 hs.2.1 hs.2.2.1
      have hpos := rem_loop_result_positive T e sides m d (by omega) hm hs.2.2.2 hs.1 hs.2.1 hs.2.2.1
      let out := rem_internal_loop e.val.toNat e sides m d
      let n := urem_int (JuliaLean.base.int.shl_BitInteger_BitUnsigned out.2 out.1) d
      have hn : n.val.toNat = (m.val.toNat * 2 ^ e.val.toNat) % d.val.toNat := hout
      have hnlt : n.val.toNat < d.val.toNat := by rw [hn]; exact Nat.mod_lt _ hd
      have hv := to_float_units_below T n ep hpos (by omega)
        (unsigned_bounds (float_unsigned T) ep).1 y hy (by rw [hn]; exact hbelow)
      rw [hn] at hv
      exact hv

end RemainderLoop
end JuliaLean.Proofs.RemainingGaps
