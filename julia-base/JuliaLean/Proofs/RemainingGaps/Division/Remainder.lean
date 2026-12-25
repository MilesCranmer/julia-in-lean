import JuliaLean.Proofs.RemainingGaps.Division.Unsigned

namespace JuliaLean.Proofs.RemainingGaps

open JuliaLean JuliaLean.base.float

namespace RemainderLoop

@[simp] theorem float_unsigned (T : FTy) : T.uintTy.signed = false := by
  cases T <;> rfl

/-- Removing one power-of-two block from an exponent and reducing the scaled
mantissa modulo the divisor preserves the mathematical remainder. -/
theorem shift_mod_invariant (m d e s : Nat) (hs : s ≤ e) :
    (((m * 2 ^ s) % d) * 2 ^ (e - s)) % d = (m * 2 ^ e) % d := by
  rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hs]

/-- Each iteration of the actual source loop preserves its scaled modular value.
With at least one fuel unit per remaining exponent unit, it exits with a final
shift bounded by `sides_zeroes_cnt`. The hypotheses are the unsigned shift-safety
invariants established before the source's `while` loop. -/
theorem rem_loop_invariant (T : FTy) (fuel : Nat)
    (e s m d : JInt T.uintTy)
    (hd : 0 < d.val.toNat) (hm : m.val.toNat < d.val.toNat)
    (hspos : 0 < s.val.toNat) (hswidth : s.val.toNat < T.uintTy.bits)
    (hfit : (d.val.toNat - 1) * 2 ^ s.val.toNat < 2 ^ T.uintTy.bits) :
    let out := rem_internal_loop fuel e s m d
    out.1.val.toNat ≤ e.val.toNat ∧
    out.2.val.toNat < d.val.toNat ∧
    (out.2.val.toNat * 2 ^ out.1.val.toNat) % d.val.toNat =
      (m.val.toNat * 2 ^ e.val.toNat) % d.val.toNat ∧
    (e.val.toNat ≤ fuel → out.1.val.toNat ≤ s.val.toNat) := by
  induction fuel generalizing e m with
  | zero =>
    simp only [rem_internal_loop]
    exact ⟨Nat.le_refl _, hm, True.intro, by omega⟩
  | succ fuel ih =>
    by_cases hstep : s.val.toNat < e.val.toNat
    · have hshift : m.val.toNat * 2 ^ s.val.toNat < 2 ^ T.uintTy.bits :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : m.val.toNat ≤ d.val.toNat - 1)) hfit
      have hsub := unsigned_sub_toNat (float_unsigned T) e s (Nat.le_of_lt hstep)
      have hsh := unsigned_shift_toNat (float_unsigned T) (float_unsigned T) m s hswidth hshift
      have hrem := unsigned_rem_toNat (float_unsigned T)
        (JuliaLean.base.int.shl_BitInteger_BitUnsigned m s) d hd
      rw [hsh] at hrem
      have hm' : (urem_int (JuliaLean.base.int.shl_BitInteger_BitUnsigned m s) d).val.toNat <
          d.val.toNat := by rw [hrem]; exact Nat.mod_lt _ hd
      have hind := ih (JuliaLean.base.int.sub e s)
        (urem_int (JuliaLean.base.int.shl_BitInteger_BitUnsigned m s) d) hm'
      simp only [rem_internal_loop, unsigned_lt (float_unsigned T), hstep, decide_true, ite_true]
      refine ⟨?_, hind.2.1, ?_, ?_⟩
      · exact Nat.le_trans hind.1 (by rw [hsub]; omega)
      · calc
          _ = ((urem_int (JuliaLean.base.int.shl_BitInteger_BitUnsigned m s) d).val.toNat *
              2 ^ (JuliaLean.base.int.sub e s).val.toNat) % d.val.toNat := hind.2.2.1
          _ = _ := by rw [hrem, hsub]; exact shift_mod_invariant _ _ _ _ (Nat.le_of_lt hstep)
      · intro hbudget
        apply hind.2.2.2
        rw [hsub]
        omega
    · simp only [rem_internal_loop, unsigned_lt (float_unsigned T), hstep, decide_false, Bool.false_eq_true, ite_false]
      exact ⟨Nat.le_refl _, hm, True.intro, by omega⟩

/-- The source's exact fuel choice is sufficient, and its final shift-and-remainder
computes the exact scaled natural remainder. -/
theorem rem_loop_result (T : FTy) (e s m d : JInt T.uintTy)
    (hd : 0 < d.val.toNat) (hm : m.val.toNat < d.val.toNat)
    (hspos : 0 < s.val.toNat) (hswidth : s.val.toNat < T.uintTy.bits)
    (hfit : (d.val.toNat - 1) * 2 ^ s.val.toNat < 2 ^ T.uintTy.bits) :
    let out := rem_internal_loop e.val.toNat e s m d
    (urem_int (JuliaLean.base.int.shl_BitInteger_BitUnsigned out.2 out.1) d).val.toNat =
      (m.val.toNat * 2 ^ e.val.toNat) % d.val.toNat := by
  let out := rem_internal_loop e.val.toNat e s m d
  have hi := rem_loop_invariant T e.val.toNat e s m d hd hm hspos hswidth hfit
  have he : out.1.val.toNat ≤ s.val.toNat := hi.2.2.2 (Nat.le_refl _)
  have hmout : out.2.val.toNat < d.val.toNat := hi.2.1
  have hpower : 2 ^ out.1.val.toNat ≤ 2 ^ s.val.toNat := Nat.pow_le_pow_right (by decide) he
  have hproduct : out.2.val.toNat * 2 ^ out.1.val.toNat < 2 ^ T.uintTy.bits := by
    apply Nat.lt_of_le_of_lt _ hfit
    exact Nat.mul_le_mul (by omega) hpower
  have hshift := unsigned_shift_toNat (float_unsigned T) (float_unsigned T)
    out.2 out.1 (by omega) hproduct
  change (urem_int (JuliaLean.base.int.shl_BitInteger_BitUnsigned out.2 out.1) d).val.toNat = _
  rw [unsigned_rem_toNat (float_unsigned T) _ d hd, hshift]
  exact hi.2.2.1

end RemainderLoop
end JuliaLean.Proofs.RemainingGaps
