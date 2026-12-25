import JuliaLean.base.float
import JuliaLean.Proofs.RemainingGaps.Complex.Integers

namespace JuliaLean.Proofs.RemainingGaps

open JuliaLean JuliaLean.C

namespace RemainderLoop

/-- Every unsigned source integer denotes a natural number smaller than its modulus. -/
theorem unsigned_bounds {t : IntTy} (ht : t.signed = false) (x : JInt t) :
    0 ≤ x.val ∧ x.val.toNat < 2 ^ t.bits := by
  have hx := x.property
  simp only [IntTy.min, IntTy.max, ht, Bool.false_eq_true, ite_false] at hx
  constructor
  · exact hx.1
  · have hp : ((2 ^ t.bits : Nat) : Int) = (2 : Int) ^ t.bits := by simp
    omega

theorem unsigned_toInt {t : IntTy} (ht : t.signed = false) (x : JInt t) :
    (x.val.toNat : Int) = x.val := Int.toNat_of_nonneg (unsigned_bounds ht x).1

/-- Unsigned bit conversion preserves the mathematical value. -/
theorem unsigned_from_toNat {t : IntTy} (ht : t.signed = false) (x : JInt t) :
    (fromJInt x).toNat = x.val.toNat := by
  unfold fromJInt
  rw [← unsigned_toInt ht x, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (unsigned_bounds ht x).2

/-- Every in-range natural number survives wrapping to an unsigned source type. -/
theorem unsigned_wrap_toNat {t : IntTy} (ht : t.signed = false) (n : Nat)
    (hn : n < 2 ^ t.bits) : (JInt.wrap t (n : Int)).val.toNat = n := by
  change (wrapInt t (n : Int)).toNat = n
  rw [wrapInt, ht]
  simp only [Bool.false_eq_true, ite_false]
  have hp : ((2 ^ t.bits : Nat) : Int) = (2 : Int) ^ t.bits := by simp
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  rfl

theorem unsigned_to_toNat {t : IntTy} (ht : t.signed = false) (b : BitVec t.bits) :
    (toJInt t b).val.toNat = b.toNat := by
  simp only [toJInt, ht, Bool.false_eq_true, ite_false]
  exact unsigned_wrap_toNat ht b.toNat b.isLt

/-- Unsigned comparison is comparison of the corresponding natural numbers. -/
theorem unsigned_lt {t : IntTy} (ht : t.signed = false) (x y : JInt t) :
    JuliaLean.base.int.lt_BitUnsigned x y = decide (x.val.toNat < y.val.toNat) := by
  simp only [JuliaLean.base.int.lt_BitUnsigned, JuliaLean.base.int.ult_int,
    jlUltInt, unsigned_from_toNat ht]

/-- Subtraction with a bounded subtrahend is ordinary natural subtraction. -/
theorem unsigned_sub_toNat {t : IntTy} (ht : t.signed = false) (x y : JInt t)
    (hle : y.val.toNat ≤ x.val.toNat) :
    (JuliaLean.base.int.sub x y).val.toNat = x.val.toNat - y.val.toNat := by
  have hx := unsigned_bounds ht x
  have hy := unsigned_bounds ht y
  unfold JuliaLean.base.int.sub JuliaLean.base.int.sub_int jlSubInt fromJInt
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add,
    ComplexArithmetic.toJInt_ofInt, ← Int.sub_eq_add_neg]
  have hs : x.val - y.val = ((x.val.toNat - y.val.toNat : Nat) : Int) := by
    have := unsigned_toInt ht x
    have := unsigned_toInt ht y
    omega
  rw [hs]
  exact unsigned_wrap_toNat ht _ (by omega)

/-- Unsigned bitwise conjunction has the same natural-number bit pattern. -/
theorem unsigned_band_toNat {t : IntTy} (ht : t.signed = false) (x y : JInt t) :
    (JuliaLean.base.int.band x y).val.toNat = x.val.toNat &&& y.val.toNat := by
  unfold JuliaLean.base.int.band JuliaLean.base.int.and_int
  rw [unsigned_to_toNat ht]
  simp only [jlAndInt, BitVec.toNat_and, unsigned_from_toNat ht]

/-- Unsigned bitwise disjunction has the same natural-number bit pattern. -/
theorem unsigned_bor_toNat {t : IntTy} (ht : t.signed = false) (x y : JInt t) :
    (JuliaLean.base.int.bor x y).val.toNat = x.val.toNat ||| y.val.toNat := by
  unfold JuliaLean.base.int.bor JuliaLean.base.int.or_int
  rw [unsigned_to_toNat ht]
  simp only [jlOrInt, BitVec.toNat_or, unsigned_from_toNat ht]

/-- Addition that remains below the unsigned modulus is ordinary natural addition. -/
theorem unsigned_add_toNat {t : IntTy} (ht : t.signed = false) (x y : JInt t)
    (hfit : x.val.toNat + y.val.toNat < 2 ^ t.bits) :
    (JuliaLean.base.int.add x y).val.toNat = x.val.toNat + y.val.toNat := by
  change (JuliaLean.base.int.add x y).val.toNat = _
  rw [ComplexArithmetic.add_val, ← unsigned_toInt ht x, ← unsigned_toInt ht y,
    ← Int.natCast_add]
  exact unsigned_wrap_toNat ht _ hfit

/-- Logical right shifting an unsigned word is natural-number division. -/
theorem unsigned_shr_toNat {t u : IntTy} (ht : t.signed = false)
    (hu : u.signed = false) (x : JInt t) (s : JInt u)
    (hcount : s.val.toNat < t.bits) :
    (JuliaLean.base.int.shr_BitUnsigned_BitUnsigned x s).val.toNat =
      x.val.toNat / 2 ^ s.val.toNat := by
  have hfit : x.val.toNat / 2 ^ s.val.toNat < 2 ^ t.bits :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (unsigned_bounds ht x).2
  unfold JuliaLean.base.int.shr_BitUnsigned_BitUnsigned JuliaLean.base.int.lshr_int
  rw [unsigned_to_toNat ht]
  simp only [jlLshrInt, unsigned_from_toNat ht, unsigned_from_toNat hu,
    Nat.not_le.mpr hcount, ite_false, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]

/-- A shift that fits in the unsigned word is exact multiplication by a power of two. -/
theorem unsigned_shift_toNat {t u : IntTy} (ht : t.signed = false)
    (hu : u.signed = false) (x : JInt t) (s : JInt u)
    (hcount : s.val.toNat < t.bits)
    (hfits : x.val.toNat * 2 ^ s.val.toNat < 2 ^ t.bits) :
    (JuliaLean.base.int.shl_BitInteger_BitUnsigned x s).val.toNat =
      x.val.toNat * 2 ^ s.val.toNat := by
  unfold JuliaLean.base.int.shl_BitInteger_BitUnsigned JuliaLean.base.int.shl_int
  rw [unsigned_to_toNat ht]
  simp only [jlShlInt, unsigned_from_toNat ht, unsigned_from_toNat hu,
    Nat.not_le.mpr hcount, ite_false, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfits]

/-- The unsigned remainder intrinsic implements ordinary natural modulus for a
nonzero divisor, without taking its fallback branch. -/
theorem unsigned_rem_toNat {t : IntTy} (ht : t.signed = false) (x y : JInt t)
    (hy : 0 < y.val.toNat) :
    (JuliaLean.base.float.urem_int x y).val.toNat = x.val.toNat % y.val.toNat := by
  have hy0 : (y.val.toNat : Int) ≠ 0 := by omega
  have hmod : x.val.toNat % y.val.toNat < 2 ^ t.bits :=
    Nat.lt_trans (Nat.mod_lt _ hy) (unsigned_bounds ht y).2
  simp only [JuliaLean.base.float.urem_int, jlUremInt, integerDivide,
    Bool.false_eq_true, ite_false, ite_true, unsigned_from_toNat ht, beq_iff_eq, hy0,
    Bool.false_and, ← Int.ofNat_tmod, BitVec.ofInt_natCast, pure, Except.pure]
  rw [unsigned_to_toNat ht, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmod]

end RemainderLoop
end JuliaLean.Proofs.RemainingGaps
