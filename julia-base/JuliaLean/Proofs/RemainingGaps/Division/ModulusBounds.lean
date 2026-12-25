import JuliaLean.Proofs.RemainingGaps.Division.ModulusBasics
import JuliaLean.Proofs.RemainingGaps.Division.Maximum

namespace JuliaLean.Proofs.RemainingGaps

open JuliaLean JuliaLean.base.float
open JuliaLean.Promotion (Fl)

namespace RemainderLoop

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

/-- Adding opposite signs with the second operand larger in exact magnitude
has that operand's sign, is nonzero, and has no larger exact magnitude. -/
theorem opposite_sign_sum_bound (T : FTy) (x y : FV T)
    (hxf : x.isfinite = true) (hyf : y.isfinite = true)
    (hu : dyadicUnits x < dyadicUnits y) (hs : x.signbit ≠ y.signbit) :
    let n := x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int)
    n ≠ 0 ∧ decide (n < 0) = y.signbit ∧ n.natAbs ≤ y.toRat.1.natAbs * x.toRat.2 := by
  have hc := Int.ofNat_lt.mpr (units_strict_cross T x y hxf hyf hu)
  simp only [Int.natCast_mul] at hc
  dsimp only
  cases hxsign : x.signbit with
  | false =>
    have hysign : y.signbit = true := by cases hy : y.signbit <;> simp_all
    have hxn := (finite_numerator_sign x hxf).1 hxsign
    have hyn := (finite_numerator_sign y hyf).2 hysign
    have ha := Int.mul_nonneg hxn (Int.natCast_nonneg y.toRat.2)
    rw [Int.ofNat_natAbs_of_nonneg hxn, Int.ofNat_natAbs_of_nonpos hyn, Int.neg_mul] at hc
    have hn : x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int) < 0 := by omega
    refine ⟨by omega, by simp only [hn, decide_true, hysign], ?_⟩
    apply Int.ofNat_le.mp
    simp only [Int.natCast_mul, Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hn),
      Int.ofNat_natAbs_of_nonpos hyn, Int.neg_mul]
    omega
  | true =>
    have hysign : y.signbit = false := by cases hy : y.signbit <;> simp_all
    have hxn := (finite_numerator_sign x hxf).2 hxsign
    have hyn := (finite_numerator_sign y hyf).1 hysign
    have ha := Int.mul_nonpos_of_nonpos_of_nonneg hxn (Int.natCast_nonneg y.toRat.2)
    rw [Int.ofNat_natAbs_of_nonpos hxn, Int.ofNat_natAbs_of_nonneg hyn, Int.neg_mul] at hc
    have hn : 0 < x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int) := by omega
    refine ⟨by omega, by simp only [Int.not_lt.mpr (Int.le_of_lt hn), decide_false, hysign], ?_⟩
    apply Int.ofNat_le.mp
    simp only [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hn),
      Int.ofNat_natAbs_of_nonneg hyn]
    omega

/-- The source correction addition cannot overflow, even when the divisor is
in the highest finite binade. Its rounded result has the divisor's sign. -/
theorem opposite_sign_add_class (T : FTy) (x y : FV T)
    (hxf : x.isfinite = true) (hyf : y.isfinite = true)
    (hu : dyadicUnits x < dyadicUnits y) (hs : x.signbit ≠ y.signbit) :
    (add_float x y).isfinite = true ∧ (add_float x y).signbit = y.signbit := by
  let n := x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int)
  let d := x.toRat.2 * y.toRat.2
  have hd : 0 < d := Nat.mul_pos (finite_denominator_positive x hxf) (finite_denominator_positive y hyf)
  have hsum := opposite_sign_sum_bound T x y hxf hyf hu hs
  have hbound : n.natAbs ≤ d *
      ((2 ^ (T.fmt.sb + 1) - 1) * 2 ^ ((T.fmt.emax : Int) - T.fmt.bias - T.fmt.sb - 1).toNat) := by
    have hh := Nat.le_trans hsum.2.2
      (Nat.mul_le_mul_right x.toRat.2 (finite_numerator_maximum T y hyf))
    simpa only [n, d, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hh
  rw [add_float_rat T x y hxf hyf]
  change (Fl.roundRat n d (x.signbit && y.signbit) : FV T).isfinite = true ∧
    (Fl.roundRat n d (x.signbit && y.signbit) : FV T).signbit = y.signbit
  have hsign : (if n = 0 then x.signbit && y.signbit else decide (n < 0)) = y.signbit := by
    exact (ite_eq_right hsum.1).trans hsum.2.1
  cases T with
  | f16 => exact ⟨RationalFinite.roundRat_finite_of_maxFiniteBound .f16 n d _ hd hbound,
      (RationalRounding.roundRat_sign .f16 n d _ hd).trans hsign⟩
  | f32 => exact ⟨RationalFinite.roundRat_finite_of_maxFiniteBound .f32 n d _ hd hbound,
      (RationalRounding.roundRat_sign .f32 n d _ hd).trans hsign⟩
  | f64 => exact ⟨RationalFinite.roundRat_finite_of_maxFiniteBound .f64 n d _ hd hbound,
      (RationalRounding.roundRat_sign .f64 n d _ hd).trans hsign⟩

/-- The source modulo result is finite and carries the divisor's sign, for
finite nonzero inputs. The correction is permitted to round to that divisor. -/
theorem mod_finite_sign (T : FTy) (x y : FV T)
    (hxf : x.isfinite = true) (hyf : y.isfinite = true)
    (hxz : x.iszero = false) (hyz : y.iszero = false) :
    (mod_AbstractFloat x y).isfinite = true ∧ (mod_AbstractFloat x y).signbit = y.signbit := by
  have hr := RemainderSigned.rem_IEEEFloat_units T x y hxf hyf hxz hyz
  let r := rem_IEEEFloat x y
  have hrbelow : dyadicUnits r < dyadicUnits y := by
    rw [hr.2.2]
    exact Nat.mod_lt _ (dyadicUnits_positive y hyz)
  rw [mod_branches T x y hyf hyz hr.1]
  change (if r.iszero then Fl.zero y.signbit else
      if r.signbit != y.signbit then add_float r y else r).isfinite = true ∧
    (if r.iszero then Fl.zero y.signbit else
      if r.signbit != y.signbit then add_float r y else r).signbit = y.signbit
  cases hz : r.iszero with
  | true =>
    simp only [ite_true]
    exact ⟨DivisionZero.zero_finite T y.signbit, DivisionZero.zero_sign T y.signbit⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    by_cases hs : r.signbit = y.signbit
    · simp only [hs, bne_self_eq_false, Bool.false_eq_true, ite_false]
      exact ⟨hr.1, True.intro⟩
    · simp only [bne_iff_ne]
      rw [ite_eq_left hs]
      exact opposite_sign_add_class T r y hr.1 hyf hrbelow hs

end RemainderLoop
end JuliaLean.Proofs.RemainingGaps
