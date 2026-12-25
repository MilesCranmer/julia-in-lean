import JuliaLean.Proofs.RemainingGaps.Arithmetic.DivisionZero
import JuliaLean.Proofs.RemainingGaps.Arithmetic.RatFinite
import JuliaLean.Proofs.RemainingGaps.Arithmetic.RatError

namespace JuliaLean.Proofs.RemainingGaps.DivisionArguments

open JuliaLean
open JuliaLean.Promotion (Fl)
open JuliaLean.base.float JuliaLean.C
open JuliaLean.Proofs.base.div.gaps

def normalizedNumerator {T : FTy} (x y : FV T) : Int :=
  if y.toRat.1 < 0 then -(x.toRat.1 * (y.toRat.2 : Int))
  else x.toRat.1 * (y.toRat.2 : Int)

def normalizedDenominator {T : FTy} (x y : FV T) : Nat :=
  x.toRat.2 * y.toRat.1.natAbs

/-- The specification's positive-denominator normalization agrees with the
runtime intrinsic's normalization. Finiteness of the numerator supplies the
positive denominator needed to compare the two sign tests. -/
theorem quotParts_normalized (T : FTy) (x y : FV T) (hx : x.isfinite = true) :
    quotParts x y = (normalizedNumerator x y, (normalizedDenominator x y : Int)) := by
  have hxd : (0 : Int) < x.toRat.2 := Int.natCast_pos.mpr (finite_denominator_positive x hx)
  by_cases hs : y.toRat.1 < 0
  · have hp : (x.toRat.2 : Int) * y.toRat.1 < 0 := Int.mul_neg_of_pos_of_neg hxd hs
    simp only [quotParts, normalizedNumerator, normalizedDenominator, hs, hp,
      ite_true, Int.natCast_mul, Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hs), Int.mul_neg]
  · have hp : ¬ (x.toRat.2 : Int) * y.toRat.1 < 0 := by
      have h := Int.mul_nonneg (Int.le_of_lt hxd) (show 0 ≤ y.toRat.1 by omega)
      omega
    simp only [quotParts, normalizedNumerator, normalizedDenominator, hs, hp,
      ite_false, Int.natCast_mul, Int.ofNat_natAbs_of_nonneg (show 0 ≤ y.toRat.1 by omega)]

theorem denominator_positive (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : y.iszero = false) :
    0 < normalizedDenominator x y := by
  apply Nat.mul_pos (finite_denominator_positive x hx)
  have hyn := finite_nonzero_numerator y hy hz
  omega

/-- Finite source division with a nonzero divisor is precisely one rounding
of the normalized exact quotient; every exceptional runtime branch is absent. -/
theorem div_eq_roundRat (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : y.iszero = false) :
    div_IEEEFloat x y =
      Fl.roundRat (normalizedNumerator x y) (normalizedDenominator x y)
        (x.signbit != y.signbit) := by
  simp only [div_IEEEFloat, div_float, jlDivFloat, DivisionZero.finish_ieee,
    floatDiv, DivisionZero.finite_not_nan x hx, DivisionZero.finite_not_nan y hy,
    DivisionZero.finite_not_inf x hx, DivisionZero.finite_not_inf y hy, hz,
    Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false,
    normalizedNumerator, normalizedDenominator]

theorem div_eq_roundRat_quotParts (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : y.iszero = false) :
    div_IEEEFloat x y = Fl.roundRat (quotParts x y).1 (quotParts x y).2.toNat
      (x.signbit != y.signbit) := by
  rw [quotParts_normalized T x y hx]
  exact div_eq_roundRat T x y hx hy hz

/-- The original quotient-range hypothesis is an ordinary natural-number
cross-product bound for the exact runtime division arguments. -/
theorem range_normalized (T : FTy) (x y : FV T) (hx : x.isfinite = true)
    (hr : quotInIntRange x y) :
    (normalizedNumerator x y).natAbs <
      normalizedDenominator x y * 2 ^ (T.fmt.sb + 1) := by
  have hb := hr.2
  rw [quotParts_normalized T x y hx] at hb
  apply Int.ofNat_lt.mp
  simpa only [Int.natCast_mul, Int.natCast_pow, Int.mul_comm,
    show ((2 : Nat) : Int) = 2 from rfl] using hb

/-- The quotient-range threshold is safely below floating overflow, including
its possible significand carry, in every source float format. -/
theorem roundRat_finite_in_range (T : FTy) (n : Int) (d : Nat) (s : Bool)
    (hd : 0 < d) (hb : n.natAbs < d * 2 ^ (T.fmt.sb + 1)) :
    (Fl.roundRat n d s : FV T).isfinite = true := by
  have hfmt : (T.fmt.sb : Int) + 1 < (T.fmt.emax : Int) - T.fmt.bias := by
    cases T <;> decide
  have he : Fl.floorLog2Rat n.natAbs d + 1 < (T.fmt.emax : Int) - T.fmt.bias := by
    by_cases hn : n.natAbs = 0
    · have hl := RationalScale.floorLog2Rat_le n.natAbs d
      simp only [hn, Nat.log2_zero, Int.natCast_zero, Int.zero_sub] at hl
      rw [hn]
      omega
    · have hl := RationalFinite.floorLog2Rat_lt_of_lt_pow n.natAbs d
        (T.fmt.sb + 1) (by omega) hd hb
      omega
  cases T with
  | f16 => exact RationalRounding.roundRat_finite_of_exponent .f16 n d s hd he
  | f32 => exact RationalRounding.roundRat_finite_of_exponent .f32 n d s hd he
  | f64 => exact RationalRounding.roundRat_finite_of_exponent .f64 n d s hd he

theorem div_finite_of_quotInIntRange (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : y.iszero = false)
    (hr : quotInIntRange x y) : (div_IEEEFloat x y).isfinite = true := by
  rw [div_eq_roundRat T x y hx hy hz]
  exact roundRat_finite_in_range T _ _ _ (denominator_positive T x y hx hy hz)
    (range_normalized T x y hx hr)

/-- The exact, signed half-spacing theorem for the source's format indexing. -/
theorem roundRat_half_spacing_base (T : FTy) (n : Int) (d : Nat) (s : Bool)
    (hd : 0 < d) (hf : (Fl.roundRat n d s : FV T).isfinite = true) :
    RationalError.HalfSpacingError n d (Fl.roundRat n d s : FV T).toRat
      (RationalError.roundingScale T.fmt n d) := by
  cases T with
  | f16 => exact RationalError.roundRat_half_spacing .f16 n d s hd hf
  | f32 => exact RationalError.roundRat_half_spacing .f32 n d s hd hf
  | f64 => exact RationalError.roundRat_half_spacing .f64 n d s hd hf

theorem div_half_spacing (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : y.iszero = false)
    (hr : quotInIntRange x y) :
    RationalError.HalfSpacingError (normalizedNumerator x y) (normalizedDenominator x y)
      (div_IEEEFloat x y).toRat
      (RationalError.roundingScale T.fmt (normalizedNumerator x y) (normalizedDenominator x y)) := by
  have hf := div_finite_of_quotInIntRange T x y hx hy hz hr
  rw [div_eq_roundRat T x y hx hy hz] at hf ⊢
  exact roundRat_half_spacing_base T _ _ _ (denominator_positive T x y hx hy hz) hf

/-- The same error bound uses the specification's original quotient pair. -/
theorem div_half_spacing_quotParts (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : y.iszero = false)
    (hr : quotInIntRange x y) :
    RationalError.HalfSpacingError (quotParts x y).1 (quotParts x y).2.toNat
      (div_IEEEFloat x y).toRat
      (RationalError.roundingScale T.fmt (quotParts x y).1 (quotParts x y).2.toNat) := by
  rw [quotParts_normalized T x y hx]
  exact div_half_spacing T x y hx hy hz hr

theorem div_half_spacing_abs (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : y.iszero = false)
    (hr : quotInIntRange x y) :
    let n := (quotParts x y).1
    let d := (quotParts x y).2.toNat
    let r := (div_IEEEFloat x y).toRat
    let k := RationalError.roundingScale T.fmt n d
    2 * (r.1 * (d : Int) - n * r.2).natAbs * 2 ^ (-k).toNat ≤
      d * r.2 * 2 ^ k.toNat :=
  RationalError.halfSpacingError_abs _ _ _ _ (div_half_spacing_quotParts T x y hx hy hz hr)

end JuliaLean.Proofs.RemainingGaps.DivisionArguments
