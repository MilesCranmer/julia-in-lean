import JuliaLean.Proofs.RemainingGaps.Division.Units

namespace JuliaLean.Proofs.RemainingGaps

open JuliaLean JuliaLean.base.float
open JuliaLean.Promotion (Fl)
open DecodedPacking

namespace RemainderLoop

theorem dyadicPair_negative (q : Nat) (k : Int) :
    dyadicPair true q k = (-(dyadicPair false q k).1, (dyadicPair false q k).2) := by
  unfold dyadicPair
  split <;> simp only [signedMantissa, ite_true, Bool.false_eq_true, ite_false,
    Int.neg_mul]

theorem dyadic_shift_value_signed (s : Bool) (n left e base : Nat) :
    let p := dyadicPair s (n * 2 ^ left) ((e : Int) - left - base)
    p.1 * (2 ^ base : Nat) = signedMantissa s (n * 2 ^ e) * p.2 := by
  cases s
  · exact dyadic_shift_value n left e base
  · dsimp only
    rw [dyadicPair_negative]
    have hv := congrArg (fun z : Int => -z) (dyadic_shift_value n left e base)
    simpa only [signedMantissa, ite_true, Int.neg_mul] using hv

/-- The minimum-subnormal unit interpretation gives the exact rational value
for either sign, including both signed zero encodings. -/
theorem dyadicUnits_signed_value (T : FTy) (x : FV T) (hf : x.isfinite = true) :
    x.toRat.1 * (2 ^ (T.fmt.bias + T.fmt.sb - 1) : Nat) =
      signedMantissa x.signbit (dyadicUnits x) * x.toRat.2 := by
  have hbase : 1 ≤ T.fmt.bias + T.fmt.sb := by cases T <;> decide
  have hk : (if x.expField = 0 then 1 - (T.fmt.bias : Int) - T.fmt.sb
      else (x.expField : Int) - T.fmt.bias - T.fmt.sb) = ((x.expField - 1 : Nat) : Int) -
      (T.fmt.bias + T.fmt.sb - 1 : Nat) := by split <;> omega
  have hp : x.toRat = dyadicPair x.signbit
      (x.frac + if x.expField = 0 then 0 else 2 ^ T.fmt.sb)
      (((x.expField - 1 : Nat) : Int) - (T.fmt.bias + T.fmt.sb - 1 : Nat)) := by
    simp only [Fl.toRat, hf, Bool.not_true, Bool.false_eq_true, ite_false,
      beq_iff_eq, hk, dyadicPair, signedMantissa]
  rw [hp]
  have hv := dyadic_shift_value_signed x.signbit
    (x.frac + if x.expField = 0 then 0 else 2 ^ T.fmt.sb) 0
    (x.expField - 1) (T.fmt.bias + T.fmt.sb - 1)
  simpa only [Nat.pow_zero, Nat.mul_one, Int.natCast_zero, Int.sub_zero, dyadicUnits] using hv

theorem dyadicUnits_abs_value (T : FTy) (x : FV T) (hf : x.isfinite = true) :
    x.toRat.1.natAbs * 2 ^ (T.fmt.bias + T.fmt.sb - 1) = dyadicUnits x * x.toRat.2 := by
  have h := congrArg Int.natAbs (dyadicUnits_signed_value T x hf)
  have hs : (signedMantissa x.signbit (dyadicUnits x)).natAbs = dyadicUnits x := by
    cases hsign : x.signbit <;> simp [signedMantissa]
  simpa only [Int.natAbs_mul, Int.natAbs_natCast, hs] using h

end RemainderLoop
end JuliaLean.Proofs.RemainingGaps
