import JuliaLean.Proofs.RemainingGaps.Arithmetic.RemainderSigned
import JuliaLean.Proofs.RemainingGaps.Arithmetic.RatError

namespace JuliaLean.Proofs.RemainingGaps

open JuliaLean JuliaLean.C JuliaLean.base.float
open JuliaLean.Promotion (Fl)

namespace RemainderLoop

theorem source_eq_zero (T : FTy) (z : FV T) :
    eq_float z (zero_float T) = z.iszero := by
  cases hz : z.iszero with
  | false => exact DivisionZero.source_iszero_nonzero T z hz
  | true =>
    have he := DivisionZero.iszero_encoding z hz
    rw [he]
    exact DivisionZero.source_iszero_zero T z.signbit

/-- Positive comparison with zero is exactly the complement of the sign bit
for a finite nonzero source float. -/
theorem source_gt_zero (T : FTy) (z : FV T) (hf : z.isfinite = true) (hz : z.iszero = false) :
    lt_float (zero_float T) z = !z.signbit := by
  have hn := DivisionZero.finite_not_nan z hf
  have hzb : z.toBits ≠ 0 := by
    intro hh
    simp [Fl.iszero, Fl.magnitude, hh] at hz
  have hzeroBits : (Fl.zero false : FV T).toBits = 0 := by cases T <;> rfl
  change Fl.lt (Fl.zero false) z = _
  simp only [Fl.lt, DivisionZero.zero_not_nan T false, hn, DivisionZero.zero_iszero,
    hz, Bool.true_and, Bool.false_or, Bool.false_eq_true, ite_false,
    DivisionZero.zero_sign, hzeroBits]
  cases z.signbit <;> simp [show 0 < z.toBits by omega]

/-- The source modulus tests reduce to exact zero and sign tests once its
remainder and divisor are finite. -/
theorem mod_branches (T : FTy) (x y : FV T)
    (hyf : y.isfinite = true) (hyz : y.iszero = false)
    (hrf : (rem_IEEEFloat x y).isfinite = true) :
    let r := rem_IEEEFloat x y
    mod_AbstractFloat x y =
      if r.iszero then Fl.zero y.signbit
      else if r.signbit != y.signbit then add_float r y else r := by
  let r := rem_IEEEFloat x y
  change mod_AbstractFloat x y =
    if r.iszero then Fl.zero y.signbit else if r.signbit != y.signbit then add_float r y else r
  unfold mod_AbstractFloat mod_generic
  simp only [RemainderSigned.source_isinf_finite T y hyf, Bool.false_and,
    Bool.false_eq_true, ite_false]
  change (if eq_float r (zero_float T) then copysign_float r y
    else if xor (lt_float (zero_float T) r) (lt_float (zero_float T) y) then add_float r y else r) = _
  rw [source_eq_zero]
  cases hz : r.iszero with
  | true =>
    simp only [ite_true]
    rw [DivisionZero.iszero_encoding r hz, DivisionZero.copysign_zero]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [source_gt_zero T r hrf hz, source_gt_zero T y hyf hyz]
    have hb : xor (!r.signbit) (!y.signbit) = (r.signbit != y.signbit) := by
      cases r.signbit <;> cases y.signbit <;> rfl
    rw [hb]

/-- On finite operands, the actual addition intrinsic rounds their exact
rational sum once, with the source's specified sign for an exact zero. -/
theorem add_float_rat (T : FTy) (x y : FV T)
    (hxf : x.isfinite = true) (hyf : y.isfinite = true) :
    add_float x y = Fl.roundRat
      (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int))
      (x.toRat.2 * y.toRat.2) (x.signbit && y.signbit) := by
  simp only [add_float, jlAddFloat, floatAdd,
    DivisionZero.finite_not_nan x hxf, DivisionZero.finite_not_nan y hyf,
    DivisionZero.finite_not_inf x hxf, DivisionZero.finite_not_inf y hyf,
    Bool.false_eq_true, ite_false, DivisionZero.finish_ieee]

/-- The correction addition's rounding error is at most half the spacing
selected from its exact rational sum, including subnormal results. -/
theorem add_float_half_spacing (T : FTy) (x y : FV T)
    (hxf : x.isfinite = true) (hyf : y.isfinite = true)
    (hfinite : (add_float x y).isfinite = true) :
    let n := x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int)
    let d := x.toRat.2 * y.toRat.2
    RationalError.HalfSpacingError n d (add_float x y).toRat
      (RationalError.roundingScale T.fmt n d) := by
  rw [add_float_rat T x y hxf hyf] at hfinite ⊢
  have hd := Nat.mul_pos (finite_denominator_positive x hxf) (finite_denominator_positive y hyf)
  cases T with
  | f16 => exact RationalError.roundRat_half_spacing .f16 _ _ _ hd hfinite
  | f32 => exact RationalError.roundRat_half_spacing .f32 _ _ _ hd hfinite
  | f64 => exact RationalError.roundRat_half_spacing .f64 _ _ _ hd hfinite

end RemainderLoop
end JuliaLean.Proofs.RemainingGaps
