import JuliaLean.Proofs.RemainingGaps.Division.Unsigned

namespace JuliaLean.Proofs.RemainingGaps

open JuliaLean JuliaLean.C

namespace RemainderLoop

/-- The index of the first set bit in a bounded natural number. -/
def firstOne (w n : Nat) : Nat := (List.range w).findIdx (fun i => n.testBit i)

/-- The selected bit exists, is set, and every lower bit is clear. -/
theorem firstOne_properties (w n : Nat) (hn : 0 < n) (hw : n < 2 ^ w) :
    firstOne w n < w ∧ n.testBit (firstOne w n) = true ∧
      ∀ i, i < firstOne w n → n.testBit i = false := by
  have hlog : n.log2 < w := (Nat.log2_lt (by omega)).mpr hw
  have hex : ∃ i ∈ List.range w, n.testBit i = true :=
    ⟨n.log2, List.mem_range.mpr hlog, Nat.testBit_log2 (by omega)⟩
  have hidx := List.findIdx_lt_length_of_exists hex
  have hp := List.findIdx_getElem (w := hidx)
  refine ⟨by simpa only [firstOne, List.length_range] using hidx, ?_, ?_⟩
  · simpa only [firstOne, List.getElem_range] using hp
  · intro i hi
    have hfalse := List.not_of_lt_findIdx hi
    simpa only [List.getElem_range] using hfalse

theorem firstOne_le_log2 (w n : Nat) (hn : 0 < n) (hw : n < 2 ^ w) :
    firstOne w n ≤ n.log2 := by
  exact (Nat.le_log2 (by omega)).mpr
    (Nat.ge_two_pow_of_testBit (firstOne_properties w n hn hw).2.1)

/-- Removing all trailing zero bits is an exact division by their power of two. -/
theorem firstOne_mod (w n : Nat) (hn : 0 < n) (hw : n < 2 ^ w) :
    n % 2 ^ firstOne w n = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < firstOne w n
  · simp only [hi, decide_true, Bool.true_and,
      (firstOne_properties w n hn hw).2.2 i hi, Nat.zero_testBit]
  · simp only [hi, decide_false, Bool.false_and, Nat.zero_testBit]

/-- The source's count-leading-zero intrinsic is the usual bit-length complement. -/
theorem unsigned_ctlz_toNat {t : IntTy} (ht : t.signed = false) (x : JInt t)
    (hx : 0 < x.val.toNat) :
    (JuliaLean.base.int.ctlz_int x).val.toNat = t.bits - x.val.toNat.log2 - 1 := by
  have hsmall : t.bits - x.val.toNat.log2 - 1 < 2 ^ t.bits :=
    Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  unfold JuliaLean.base.int.ctlz_int
  rw [unsigned_to_toNat ht]
  simp only [jlCtlzInt, unsigned_from_toNat ht, beq_iff_eq,
    Nat.ne_of_gt hx, ite_false, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsmall]

/-- The source's range search for trailing zeros selects the mathematical first set bit. -/
theorem unsigned_cttz_toNat {t : IntTy} (ht : t.signed = false) (x : JInt t)
    (hx : 0 < x.val.toNat) :
    (JuliaLean.base.int.cttz_int x).val.toNat = firstOne t.bits x.val.toNat := by
  have hp := firstOne_properties t.bits x.val.toNat hx (unsigned_bounds ht x).2
  have hidx : (List.range t.bits).findIdx (fun i => x.val.toNat.testBit i) <
      (List.range t.bits).length := by simpa only [List.length_range, firstOne] using hp.1
  have hpred : (fun i => x.val.toNat / 2 ^ i % 2 == 1) = (fun i => x.val.toNat.testBit i) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.testBit_eq_decide_div_mod_eq, beq_iff_eq, decide_eq_true_eq]
  unfold JuliaLean.base.int.cttz_int
  rw [unsigned_to_toNat ht]
  simp only [jlCttzInt, unsigned_from_toNat ht, hpred, List.find?_eq_getElem?_findIdx,
    List.getElem?_eq_getElem hidx, List.getElem_range, Option.getD_some, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans hp.1 Nat.lt_two_pow_self)

/-- After removing trailing zero bits, the combined empty high/low-bit count is a
safe repeated left-shift bound for every remainder smaller than the divisor. -/
theorem stripped_divisor_bounds (w n : Nat) (hn : 0 < n) (hw : n < 2 ^ w)
    (hlead : 0 < w - n.log2 - 1) :
    let tz := firstOne w n
    let sz := w - n.log2 - 1 + tz
    let d := n / 2 ^ tz
    0 < d ∧ 0 < sz ∧ sz < w ∧ (d - 1) * 2 ^ sz < 2 ^ w ∧ n = d * 2 ^ tz := by
  have hlog : n.log2 < w := (Nat.log2_lt (by omega)).mpr hw
  have htz := firstOne_le_log2 w n hn hw
  have hp := Nat.ge_two_pow_of_testBit (firstOne_properties w n hn hw).2.1
  have hd : 0 < n / 2 ^ firstOne w n := Nat.div_pos hp (Nat.two_pow_pos _)
  have hsz : w - n.log2 - 1 + firstOne w n < w := by omega
  have hnorm : n / 2 ^ firstOne w n < 2 ^ (w - (w - n.log2 - 1 + firstOne w n)) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [← Nat.pow_add]
    have he : w - (w - n.log2 - 1 + firstOne w n) + firstOne w n = n.log2 + 1 := by omega
    rw [he]
    exact Nat.lt_log2_self
  refine ⟨hd, by omega, hsz, ?_, ?_⟩
  · have hm := Nat.mul_lt_mul_of_pos_right hnorm (Nat.two_pow_pos (w - n.log2 - 1 + firstOne w n))
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hsz)] at hm
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hm
  · have hmod := firstOne_mod w n hn hw
    have hdiv := Nat.mod_add_div n (2 ^ firstOne w n)
    rw [hmod, Nat.zero_add, Nat.mul_comm] at hdiv
    exact hdiv.symm

end RemainderLoop
end JuliaLean.Proofs.RemainingGaps
