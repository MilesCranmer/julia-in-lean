import JuliaLean.Proofs.RemainingGaps.Division.Unsigned

namespace JuliaLean.Proofs.RemainingGaps

open JuliaLean JuliaLean.C

namespace RemainderLoop

/-- Every source integer bit width is positive. -/
theorem bits_positive (t : IntTy) : 0 < t.bits := by cases t <;> decide

/-- On nonnegative integers, the bit pattern has the same unsigned value. -/
theorem nonnegative_from_toNat {t : IntTy} (x : JInt t) (hx : 0 ≤ x.val) :
    (fromJInt x).toNat = x.val.toNat := by
  have hb : x.val < (2 : Int) ^ t.bits := by
    have hp := x.property.2
    cases t <;> simp only [IntTy.max, IntTy.signed, IntTy.bits,
      Bool.false_eq_true, ite_true, ite_false] at hp ⊢ <;> omega
  unfold fromJInt
  rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt hx (by simpa using hb)]

/-- On signed source types, reading the signed bit pattern preserves the value. -/
theorem signed_from_toInt {t : IntTy} (ht : t.signed = true) (x : JInt t) :
    (fromJInt x).toInt = x.val := by
  have hp := x.property
  simp only [IntTy.min, IntTy.max, ht, ite_true] at hp
  exact BitVec.toInt_ofInt_eq_self (bits_positive t) hp.1 (by omega)

/-- Same-width integer reinterpretation is mathematical wrapping. -/
theorem bitcast_eq_wrap {s t : IntTy} (x : JInt s) (h : s.bits = t.bits) :
    JuliaLean.base.int.bitcast t x h = JInt.wrap t x.val := by
  have hc : BitVec.cast h (fromJInt x) = BitVec.ofInt t.bits x.val := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_cast, fromJInt, BitVec.toNat_ofInt, h]
  unfold JuliaLean.base.int.bitcast jlBitcast
  rw [hc, ComplexArithmetic.toJInt_ofInt]

theorem okOf_eq {ε α : Type} (r : Except ε α) (h : ∀ e, r ≠ .error e)
    {x : α} (hr : r = .ok x) : JuliaLean.base.int.okOf r h = x := by
  subst r
  rfl

/-- Narrowing a nonnegative integer has the specified modular value. -/
theorem trunc_nonnegative_eq_wrap {s t : IntTy} (x : JInt s) (h : t.bits < s.bits)
    (hx : 0 ≤ x.val) : JuliaLean.base.int.trunc_int t x h = JInt.wrap t x.val := by
  have hop : jlTruncInt t.bits (fromJInt x) = .ok (BitVec.ofInt t.bits x.val) := by
    simp [jlTruncInt, Nat.not_le.mpr h, nonnegative_from_toNat x hx, Int.toNat_of_nonneg hx, pure, Except.pure]
  unfold JuliaLean.base.int.trunc_int
  rw [okOf_eq _ _ hop, ComplexArithmetic.toJInt_ofInt]

/-- Widening signed integers preserves their mathematical value before output wrapping. -/
theorem sext_signed_eq_wrap {s t : IntTy} (hs : s.signed = true) (x : JInt s)
    (h : s.bits < t.bits) : JuliaLean.base.int.sext_int t x h = JInt.wrap t x.val := by
  have hop : jlSextInt t.bits (fromJInt x) = .ok (BitVec.ofInt t.bits x.val) := by
    simp [jlSextInt, Nat.not_le.mpr h, signed_from_toInt hs x, pure, Except.pure]
  unfold JuliaLean.base.int.sext_int
  rw [okOf_eq _ _ hop, ComplexArithmetic.toJInt_ofInt]

/-- The source's full generated integer conversion dispatch is wrapping on
nonnegative values, including same-width signedness changes. -/
theorem remT_nonnegative_eq_wrap {s : IntTy} (t : IntTy) (x : JInt s)
    (hx : 0 ≤ x.val) : JuliaLean.base.int.remT t x = JInt.wrap t x.val := by
  unfold JuliaLean.base.int.remT
  split
  · rename_i h
    subst t
    apply Subtype.ext
    exact (wrapInt_of_inRange s x.val x.property).symm
  · unfold JuliaLean.base.int.rem_BitInteger_Type
    split
    · exact trunc_nonnegative_eq_wrap x _ hx
    · split
      · split
        · rename_i hs
          exact sext_signed_eq_wrap hs x _
        · rfl
      · exact bitcast_eq_wrap x _

/-- The source's truncating integer conversion is exact when a nonnegative value fits. -/
theorem trunc_integer_nonnegative_val {s : IntTy} (t : IntTy) (x : JInt s)
    (hx : 0 ≤ x.val) (hfit : t.min ≤ x.val ∧ x.val ≤ t.max) :
    (JuliaLean.base.int.remT t x).val = x.val := by
  change (JuliaLean.base.int.remT t x).val = x.val
  rw [remT_nonnegative_eq_wrap t x hx]
  exact wrapInt_of_inRange t x.val hfit

/-- Source subtraction corresponds to mathematical wrapping for all integer types. -/
theorem integer_sub_val {t : IntTy} (x y : JInt t) :
    (JuliaLean.base.int.sub x y).val = wrapInt t (x.val - y.val) := by
  unfold JuliaLean.base.int.sub JuliaLean.base.int.sub_int jlSubInt fromJInt
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add,
    ComplexArithmetic.toJInt_ofInt, ← Int.sub_eq_add_neg]
  rfl

/-- Signed comparison uses the mathematical source integer values. -/
theorem signed_le {t : IntTy} (ht : t.signed = true) (x y : JInt t) :
    JuliaLean.base.int.le_BitSigned x y = decide (x.val ≤ y.val) := by
  simp only [JuliaLean.base.int.le_BitSigned, JuliaLean.base.int.sle_int,
    jlSleInt, signed_from_toInt ht]

theorem unsigned_i64_nonnegative (x : JInt .i64) (hx : 0 ≤ x.val) :
    (JuliaLean.base.int.unsigned x).val.toNat = x.val.toNat := by
  have hb : x.val.toNat < 2 ^ IntTy.u64.bits := by
    have hp := x.property
    change -9223372036854775808 ≤ x.val ∧ x.val ≤ 9223372036854775807 at hp
    change x.val.toNat < 18446744073709551616
    omega
  have hbit : IntTy.i64.bits = IntTy.u64.bits := rfl
  change (JuliaLean.base.int.bitcast .u64 x hbit).val.toNat = x.val.toNat
  rw [bitcast_eq_wrap, ← Int.toNat_of_nonneg hx]
  exact unsigned_wrap_toNat rfl _ hb

/-- A nonnegative integer left shift is exact when the product fits its output type. -/
theorem nonnegative_shl_val {t u : IntTy} (hu : u.signed = false)
    (x : JInt t) (s : JInt u) (hx : 0 ≤ x.val) (hc : s.val.toNat < t.bits)
    (hfit : t.min ≤ ((x.val.toNat * 2 ^ s.val.toNat : Nat) : Int) ∧
      ((x.val.toNat * 2 ^ s.val.toNat : Nat) : Int) ≤ t.max) :
    (JuliaLean.base.int.shl_BitInteger_BitUnsigned x s).val =
      ((x.val.toNat * 2 ^ s.val.toNat : Nat) : Int) := by
  have hraw : jlShlInt (fromJInt x) (fromJInt s) =
      BitVec.ofInt t.bits ((x.val.toNat * 2 ^ s.val.toNat : Nat) : Int) := by
    simp only [jlShlInt, nonnegative_from_toNat x hx, unsigned_from_toNat hu,
      Nat.not_le.mpr hc, ite_false, BitVec.ofInt_natCast]
  unfold JuliaLean.base.int.shl_BitInteger_BitUnsigned JuliaLean.base.int.shl_int
  rw [hraw, ComplexArithmetic.toJInt_ofInt]
  exact wrapInt_of_inRange _ _ hfit

/-- The source's signed-count left shift is exact for nonnegative operands and
nonnegative counts whenever its result fits the selected integer type. -/
theorem nonnegative_shl_Int_val {t : IntTy} (x : JInt t) (s : JInt .i64)
    (hx : 0 ≤ x.val) (hs : 0 ≤ s.val) (hc : s.val.toNat < t.bits)
    (hfit : t.min ≤ ((x.val.toNat * 2 ^ s.val.toNat : Nat) : Int) ∧
      ((x.val.toNat * 2 ^ s.val.toNat : Nat) : Int) ≤ t.max) :
    (JuliaLean.base.int.shl_Int x s).val = ((x.val.toNat * 2 ^ s.val.toNat : Nat) : Int) := by
  have hsign : JuliaLean.base.int.le_BitSigned (JuliaLean.base.int.lit .i64 0) s = true := by
    rw [signed_le rfl]
    exact decide_eq_true hs
  simp only [JuliaLean.base.int.shl_Int, JuliaLean.base.int.ifelse, hsign, ite_true]
  have hcount := unsigned_i64_nonnegative s hs
  rw [nonnegative_shl_val rfl x _ hx (by rw [hcount]; exact hc)
    (by rw [hcount]; exact hfit), hcount]

/-- Positive signed shift counts select the exact unsigned left-shift operation. -/
theorem unsigned_shl_Int_toNat {t : IntTy} (ht : t.signed = false) (x : JInt t)
    (s : JInt .i64) (hs : 0 ≤ s.val) (hc : s.val.toNat < t.bits)
    (hfit : x.val.toNat * 2 ^ s.val.toNat < 2 ^ t.bits) :
    (JuliaLean.base.int.shl_Int x s).val.toNat = x.val.toNat * 2 ^ s.val.toNat := by
  have hsign : JuliaLean.base.int.le_BitSigned (JuliaLean.base.int.lit .i64 0) s = true := by
    rw [signed_le rfl]
    exact decide_eq_true hs
  simp only [JuliaLean.base.int.shl_Int, JuliaLean.base.int.ifelse, hsign, ite_true]
  have hcount := unsigned_i64_nonnegative s hs
  rw [unsigned_shift_toNat ht rfl x _ (by rw [hcount]; exact hc)
    (by rw [hcount]; exact hfit), hcount]

/-- Positive signed shift counts select the exact unsigned right-shift operation. -/
theorem unsigned_shr_Int_toNat {t : IntTy} (ht : t.signed = false) (x : JInt t)
    (s : JInt .i64) (hs : 0 ≤ s.val) (hc : s.val.toNat < t.bits) :
    (JuliaLean.base.int.shr_Int x s).val.toNat = x.val.toNat / 2 ^ s.val.toNat := by
  have hsign : JuliaLean.base.int.le_BitSigned (JuliaLean.base.int.lit .i64 0) s = true := by
    rw [signed_le rfl]
    exact decide_eq_true hs
  simp only [JuliaLean.base.int.shr_Int, JuliaLean.base.int.ifelse, hsign, ite_true,
    JuliaLean.base.int.shrU, ht, Bool.false_eq_true, ite_false]
  have hcount := unsigned_i64_nonnegative s hs
  rw [unsigned_shr_toNat ht rfl x _ (by rw [hcount]; exact hc), hcount]

end RemainderLoop
end JuliaLean.Proofs.RemainingGaps
