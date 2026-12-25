import JuliaLean.Proofs.RemainingGaps.Division.PhaseBasics
import JuliaLean.Proofs.RemainingGaps.Division.ToFloat.Encode

namespace JuliaLean.Proofs.RemainingGaps.IntegerComparisons

open JuliaLean JuliaLean.C JuliaLean.base.float
open RemainderLoop

theorem unsigned_le {t : IntTy} (ht : t.signed = false) (x y : JInt t) :
    JuliaLean.base.int.le_BitUnsigned x y = decide (x.val.toNat ≤ y.val.toNat) := by
  simp only [JuliaLean.base.int.le_BitUnsigned, JuliaLean.base.int.ule_int,
    jlUleInt, unsigned_from_toNat ht]

theorem widenTo_val {s t : IntTy} (x : JInt s)
    (hfit : t.min ≤ x.val ∧ x.val ≤ t.max) :
    (JuliaLean.base.int.widenTo t x).val = x.val :=
  wrapInt_of_inRange t x.val hfit

theorem nonnegative_eqSame {t : IntTy} (x y : JInt t)
    (hx : 0 ≤ x.val) (hy : 0 ≤ y.val) :
    JuliaLean.base.int.eqSame x y = decide (x.val.toNat = y.val.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [JuliaLean.base.int.eqSame, JuliaLean.base.int.eq_int, jlEqInt,
    beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj,
    nonnegative_from_toNat x hx, nonnegative_from_toNat y hy]

theorem unsigned_small_le_i64 {u : IntTy} (x : JInt u) (y : JInt .i64)
    (hsize : JuliaLean.base.int.sizeofT u < JuliaLean.base.int.sizeofT .i64)
    (hx : 0 ≤ x.val) (hy : 0 ≤ y.val)
    (hfit : IntTy.i64.min ≤ x.val ∧ x.val ≤ IntTy.i64.max) :
    JuliaLean.base.int.le_BitUnsigned_BitSigned x y =
      decide (x.val.toNat ≤ y.val.toNat) := by
  simp only [JuliaLean.base.int.le_BitUnsigned_BitSigned, hsize, ite_true,
    JuliaLean.base.int.leSame, IntTy.signed, signed_le (t := .i64) rfl, widenTo_val x hfit]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem unsigned_small_eq_i64 {u : IntTy} (x : JInt u) (y : JInt .i64)
    (hsize : JuliaLean.base.int.sizeofT u < JuliaLean.base.int.sizeofT .i64)
    (hx : 0 ≤ x.val) (hy : 0 ≤ y.val)
    (hfit : IntTy.i64.min ≤ x.val ∧ x.val ≤ IntTy.i64.max) :
    JuliaLean.base.int.eq_BitUnsigned_BitSigned x y =
      decide (x.val.toNat = y.val.toNat) := by
  simp only [JuliaLean.base.int.eq_BitUnsigned_BitSigned, hsize, ite_true]
  rw [nonnegative_eqSame _ y (by rw [widenTo_val x hfit]; exact hx) hy,
    widenTo_val x hfit]

theorem zero_le_i64 (y : JInt .i64) (hy : 0 ≤ y.val) :
    JuliaLean.base.int.lePromote (JuliaLean.base.int.lit .i64 0) y = true := by
  change JuliaLean.base.int.le_BitSigned
    (JuliaLean.base.int.widenTo .i64 (JuliaLean.base.int.lit .i64 0))
    (JuliaLean.base.int.widenTo .i64 y) = true
  rw [widen_same, widen_same, signed_le rfl]
  exact decide_eq_true hy

/-- The actual mixed signed/unsigned comparison is mathematical comparison of
nonnegative values, including the special equal-width UInt64/Int64 path. -/
theorem unsigned_float_le_i64 (T : FTy) (x : JInt T.uintTy) (y : JInt .i64)
    (hy : 0 ≤ y.val) :
    JuliaLean.base.int.le x y = decide (x.val.toNat ≤ y.val.toNat) := by
  have hx := (unsigned_bounds (float_unsigned T) x).1
  cases T with
  | f16 =>
    change JuliaLean.base.int.le_BitUnsigned_BitSigned x y = _
    exact unsigned_small_le_i64 x y (by decide) hx hy (by
      have hp := x.property
      change 0 ≤ x.val ∧ x.val ≤ 65535 at hp
      change -9223372036854775808 ≤ x.val ∧ x.val ≤ 9223372036854775807
      omega)
  | f32 =>
    change JuliaLean.base.int.le_BitUnsigned_BitSigned x y = _
    exact unsigned_small_le_i64 x y (by decide) hx hy (by
      have hp := x.property
      change 0 ≤ x.val ∧ x.val ≤ 4294967295 at hp
      change -9223372036854775808 ≤ x.val ∧ x.val ≤ 9223372036854775807
      omega)
  | f64 =>
    change (JuliaLean.base.int.lePromote (JuliaLean.base.int.lit .i64 0) y &&
      JuliaLean.base.int.le_BitUnsigned x (JuliaLean.base.int.unsigned y)) = _
    rw [zero_le_i64 y hy, Bool.true_and]
    exact (unsigned_le (t := .u64) rfl x (JuliaLean.base.int.unsigned y)).trans
      (by rw [unsigned_i64_nonnegative y hy])

theorem unsigned_float_eq_i64 (T : FTy) (x : JInt T.uintTy) (y : JInt .i64)
    (hy : 0 ≤ y.val) :
    JuliaLean.base.int.eq x y = decide (x.val.toNat = y.val.toNat) := by
  have hx := (unsigned_bounds (float_unsigned T) x).1
  cases T with
  | f16 =>
    change JuliaLean.base.int.eq_BitUnsigned_BitSigned x y = _
    exact unsigned_small_eq_i64 x y (by decide) hx hy (by
      have hp := x.property
      change 0 ≤ x.val ∧ x.val ≤ 65535 at hp
      change -9223372036854775808 ≤ x.val ∧ x.val ≤ 9223372036854775807
      omega)
  | f32 =>
    change JuliaLean.base.int.eq_BitUnsigned_BitSigned x y = _
    exact unsigned_small_eq_i64 x y (by decide) hx hy (by
      have hp := x.property
      change 0 ≤ x.val ∧ x.val ≤ 4294967295 at hp
      change -9223372036854775808 ≤ x.val ∧ x.val ≤ 9223372036854775807
      omega)
  | f64 =>
    change (JuliaLean.base.int.lePromote (JuliaLean.base.int.lit .i64 0) y &&
      JuliaLean.base.int.eqSame x (JuliaLean.base.int.unsigned y)) = _
    rw [zero_le_i64 y hy, Bool.true_and]
    exact (nonnegative_eqSame (t := .u64) x _ hx (unsigned_bounds rfl _).1).trans
      (by rw [unsigned_i64_nonnegative y hy])

theorem i64_lt_unsigned_float (T : FTy) (y : JInt .i64) (x : JInt T.uintTy)
    (hy : 0 ≤ y.val) :
    JuliaLean.base.int.lt y x = decide (y.val.toNat < x.val.toNat) := by
  have he : JuliaLean.base.int.lt y x = !(JuliaLean.base.int.le x y) := by
    cases T <;> rfl
  rw [he, unsigned_float_le_i64 T x y hy]
  simp only [← decide_not, Nat.not_le]

theorem significand_lt_unsigned (T : FTy) (e : JInt T.uintTy) :
    JuliaLean.base.int.lt (significand_bits T) e = decide (T.fmt.sb < e.val.toNat) := by
  rw [i64_lt_unsigned_float T _ e (by rw [significand_bits_val]; omega), significand_bits_val]
  rfl

theorem unsigned_le_exponent_bits (T : FTy) (e : JInt T.uintTy) :
    JuliaLean.base.int.le e (exponent_bits T) = decide (e.val.toNat ≤ T.fmt.eb) := by
  rw [unsigned_float_le_i64 T e _ (by rw [exponent_bits_val]; omega), exponent_bits_val]
  rfl

theorem zero_lt_unsigned (T : FTy) (e : JInt T.uintTy) :
    JuliaLean.base.int.lt (JuliaLean.base.int.lit .i64 0) e = decide (0 < e.val.toNat) := by
  exact i64_lt_unsigned_float T _ e (by decide)

theorem unsigned_eq_zero (T : FTy) (e : JInt T.uintTy) :
    JuliaLean.base.int.eq e (JuliaLean.base.int.lit .i64 0) = decide (e.val.toNat = 0) := by
  exact unsigned_float_eq_i64 T e _ (by decide)

end JuliaLean.Proofs.RemainingGaps.IntegerComparisons
