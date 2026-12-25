import JuliaLean.Proofs.RemainingGaps.Arithmetic.RatError
import JuliaLean.Proofs.RemainingGaps.Arithmetic.DivisionZero
import JuliaLean.Proofs.RemainingGaps.Arithmetic.IntegerRounding

namespace JuliaLean.Proofs.RemainingGaps.NearestInteger

open JuliaLean
open JuliaLean.Promotion (Fl)
open JuliaLean.base.float JuliaLean.C
open RationalRounding RationalError DecodedPacking

/-- Signed nearest-integer selection, with the same even-tie rule as the
supplied rounding intrinsic. -/
def nearestInt (n : Int) (d : Nat) : Int :=
  if n < 0 then -(Fl.roundQuotient n.natAbs d : Int)
  else (Fl.roundQuotient n.natAbs d : Int)

/-- The signed nearest integer is within half a denominator of the numerator. -/
theorem nearestInt_half_error (n : Int) (d : Nat) (hd : 0 < d) :
    2 * (nearestInt n d * (d : Int) - n) ≤ d ∧
      2 * (n - nearestInt n d * (d : Int)) ≤ d := by
  have h := signed_half_error (decide (n < 0)) n.natAbs d
    (Fl.roundQuotient n.natAbs d) (roundQuotient_half_error n.natAbs d hd)
  rw [signedMantissa_natAbs] at h
  simpa only [nearestInt, signedMantissa, decide_eq_true_eq] using h

/-- No two distinct integers can both lie within half a unit of one rational
when one of the two distance bounds is strict. -/
theorem integer_unique_of_half_error (n d j z : Int) (hd : 0 < d)
    (hj₁ : 2 * (j * d - n) ≤ d) (hj₂ : 2 * (n - j * d) ≤ d)
    (hz₁ : 2 * (z * d - n) < d) (hz₂ : 2 * (n - z * d) < d) :
    j = z := by
  have hp : j * d < (z + 1) * d := by
    rw [Int.add_mul, Int.one_mul]
    omega
  have hm : z * d < (j + 1) * d := by
    rw [Int.add_mul, Int.one_mul]
    omega
  have h₁ := (Int.mul_lt_mul_right hd).mp hp
  have h₂ := (Int.mul_lt_mul_right hd).mp hm
  omega

/-- Every rational strictly less than half a unit away from an integer rounds
to that integer, including negative values and either side of zero. -/
theorem nearestInt_eq_of_half_error (n : Int) (d : Nat) (z : Int) (hd : 0 < d)
    (hz₁ : 2 * (z * (d : Int) - n) < d)
    (hz₂ : 2 * (n - z * (d : Int)) < d) : nearestInt n d = z := by
  have hj := nearestInt_half_error n d hd
  exact integer_unique_of_half_error n d (nearestInt n d) z
    (Int.natCast_pos.mpr hd) hj.1 hj.2 hz₁ hz₂

/-- Exact multiples are a special case of the strict half-distance theorem. -/
theorem nearestInt_exact (z : Int) (d : Nat) (hd : 0 < d) :
    nearestInt (z * (d : Int)) d = z := by
  apply nearestInt_eq_of_half_error _ _ _ hd <;>
    simpa only [Int.sub_self, Int.mul_zero] using Int.natCast_pos.mpr hd

/-- The source nearest-rounding operation selects the certified integer before
its final conversion back to the input format. This theorem applies to every
finite nonzero input with the stated exact rational distance. -/
theorem source_round_nearest_selects (T : FTy) (x : FV T) (z : Int)
    (hf : x.isfinite = true) (hz : x.iszero = false)
    (h₁ : 2 * (z * (x.toRat.2 : Int) - x.toRat.1) < x.toRat.2)
    (h₂ : 2 * (x.toRat.1 - z * (x.toRat.2 : Int)) < x.toRat.2) :
    JuliaLean.base.float.round_Nearest_llvm x = Fl.roundRat z 1 x.signbit := by
  have hnan := DivisionZero.finite_not_nan x hf
  have hden := finite_denominator_positive x hf
  have hsel := nearestInt_eq_of_half_error x.toRat.1 x.toRat.2 z hden h₁ h₂
  simp only [JuliaLean.base.float.round_Nearest_llvm, JuliaLean.base.float.rint_llvm,
    jlRintLlvm,
    unaryFloat, hnan, Bool.and_false,
    Bool.false_eq_true, ite_false, DivisionZero.finish_ieee,
    roundFloat, hf, Bool.not_true,
    hz, Bool.false_or]
  change Fl.roundRat (nearestInt x.toRat.1 x.toRat.2) 1 x.signbit = _
  rw [hsel]

/-- The same source selection guarantee also covers both zero encodings. -/
theorem source_round_nearest_selects_all (T : FTy) (x : FV T) (z : Int)
    (hf : x.isfinite = true)
    (h₁ : 2 * (z * (x.toRat.2 : Int) - x.toRat.1) < x.toRat.2)
    (h₂ : 2 * (x.toRat.1 - z * (x.toRat.2 : Int)) < x.toRat.2) :
    round_Nearest_llvm x = Fl.roundRat z 1 x.signbit := by
  cases hz : x.iszero with
  | false => exact source_round_nearest_selects T x z hf hz h₁ h₂
  | true =>
    have hn := DivisionZero.numerator_of_iszero T x hz
    have hd := finite_denominator_positive x hf
    have hsel := nearestInt_eq_of_half_error x.toRat.1 x.toRat.2 z hd h₁ h₂
    have hexact := nearestInt_exact 0 x.toRat.2 hd
    simp only [hn, Int.zero_mul] at hsel hexact
    have hz0 : z = 0 := hsel.symm.trans hexact
    rw [hz0]
    have hx := DivisionZero.iszero_encoding x hz
    calc
      round_Nearest_llvm x = round_Nearest_llvm (Fl.zero x.signbit : FV T) :=
        congrArg round_Nearest_llvm hx
      _ = Fl.zero x.signbit := DivisionZero.round_zero T x.signbit
      _ = Fl.roundRat 0 1 x.signbit := by rfl

/-- The final source nearest-rounding step returns the exact intended integer
whenever the input's exact rational value is strictly within half a unit and
that integer is in the consecutive exactly representable range. -/
theorem source_round_nearest_exact (T : FTy) (x : FV T) (z : Int)
    (hf : x.isfinite = true) (hz : z.natAbs ≤ 2 ^ (T.fmt.sb + 1))
    (h₁ : 2 * (z * (x.toRat.2 : Int) - x.toRat.1) < x.toRat.2)
    (h₂ : 2 * (x.toRat.1 - z * (x.toRat.2 : Int)) < x.toRat.2) :
    let r := round_Nearest_llvm x
    r.isfinite = true ∧ r.toRat.1 = z * r.toRat.2 := by
  dsimp only
  rw [source_round_nearest_selects_all T x z hf h₁ h₂]
  exact IntegerRounding.roundRat_integer_base T z x.signbit hz

/-- In particular, the final source rounding preserves every already integral
finite value in the representable integer range. -/
theorem source_round_integral_exact (T : FTy) (x : FV T) (z : Int)
    (hf : x.isfinite = true) (hz : z.natAbs ≤ 2 ^ (T.fmt.sb + 1))
    (hv : x.toRat.1 = z * (x.toRat.2 : Int)) :
    let r := round_Nearest_llvm x
    r.isfinite = true ∧ r.toRat.1 = z * r.toRat.2 := by
  have hd := Int.natCast_pos.mpr (finite_denominator_positive x hf)
  apply source_round_nearest_exact T x z hf hz <;>
    simpa only [hv, Int.sub_self, Int.mul_zero] using hd

end JuliaLean.Proofs.RemainingGaps.NearestInteger
