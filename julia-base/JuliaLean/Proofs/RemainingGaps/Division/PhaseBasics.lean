import JuliaLean.Proofs.RemainingGaps.Division.Preprocess

namespace JuliaLean.Proofs.RemainingGaps

open JuliaLean JuliaLean.C JuliaLean.base.float

namespace RemainderLoop

theorem widen_same (t : IntTy) (x : JInt t) : JuliaLean.base.int.widenTo t x = x := by
  apply Subtype.ext
  exact wrapInt_of_inRange t x.val x.property

theorem unsigned_eq {t : IntTy} (ht : t.signed = false) (x y : JInt t) :
    JuliaLean.base.int.eq x y = decide (x.val.toNat = y.val.toNat) := by
  have hh : jlEqInt (fromJInt x) (fromJInt y) = decide (x.val.toNat = y.val.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp only [jlEqInt, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj,
      unsigned_from_toNat ht]
  have hh' : jlEqInt (fromJInt (JuliaLean.base.int.widenTo t x))
      (fromJInt (JuliaLean.base.int.widenTo t y)) = decide (x.val.toNat = y.val.toNat) := by
    rw [widen_same, widen_same]
    exact hh
  cases t <;> exact hh'

theorem unsigned_zero_nat {t : IntTy} (ht : t.signed = false) :
    (JuliaLean.base.int.lit t 0).val.toNat = 0 := by
  exact unsigned_wrap_toNat ht 0 (Nat.two_pow_pos _)

theorem firstOne_prefix_mod (w n r : Nat) (hn : 0 < n) (hw : n < 2 ^ w)
    (hr : r ≤ firstOne w n) : n % 2 ^ r = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < r
  · simp only [hi, decide_true, Bool.true_and,
      (firstOne_properties w n hn hw).2.2 i (by omega), Nat.zero_testBit]
  · simp only [hi, decide_false, Bool.false_and, Nat.zero_testBit]

/-- Every prefix of the divisor's trailing zero bits can be removed exactly. -/
theorem source_partial_divisor (T : FTy) (m r : JInt T.uintTy)
    (hm : 0 < m.val.toNat)
    (hr : r.val.toNat ≤ (JuliaLean.base.int.cttz_int m).val.toNat) :
    let d := JuliaLean.base.int.shr_BitUnsigned_BitUnsigned m r
    0 < d.val.toNat ∧ m.val.toNat = d.val.toNat * 2 ^ r.val.toNat := by
  have ht := float_unsigned T
  have hw := (unsigned_bounds ht m).2
  have htz := unsigned_cttz_toNat ht m hm
  have hcount : r.val.toNat < T.uintTy.bits := by
    have := (firstOne_properties T.uintTy.bits m.val.toNat hm hw).1
    omega
  have hdiv : 2 ^ r.val.toNat ≤ m.val.toNat := by
    apply Nat.le_trans (Nat.pow_le_pow_right (n := 2) (i := r.val.toNat)
      (j := firstOne T.uintTy.bits m.val.toNat) (by decide) (by omega))
    exact Nat.ge_two_pow_of_testBit (firstOne_properties T.uintTy.bits m.val.toNat hm hw).2.1
  have hmod := firstOne_prefix_mod T.uintTy.bits m.val.toNat r.val.toNat hm hw (by omega)
  dsimp only
  rw [unsigned_shr_toNat ht ht m r hcount]
  refine ⟨Nat.div_pos hdiv (Nat.two_pow_pos _), ?_⟩
  have h := Nat.mod_add_div m.val.toNat (2 ^ r.val.toNat)
  rw [hmod, Nat.zero_add, Nat.mul_comm] at h
  exact h.symm

/-- Scaling the divisor and dividend by an exactly removed power of two scales
their mathematical remainder by the same amount. -/
theorem scale_modulus (m d e r : Nat) (hr : r ≤ e) :
    ((m * 2 ^ (e - r)) % d) * 2 ^ r = (m * 2 ^ e) % (d * 2 ^ r) := by
  rw [← Nat.mul_mod_mul_right, Nat.mul_assoc, ← Nat.pow_add,
    Nat.sub_add_cancel hr]

end RemainderLoop
end JuliaLean.Proofs.RemainingGaps
