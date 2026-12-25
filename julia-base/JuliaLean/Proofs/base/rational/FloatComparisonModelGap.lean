import JuliaLean.Proofs.base.rational.CoreContracts
import JuliaLean.Proofs.base.rational.FloatComparison

namespace JuliaLean.Proofs.base.rational

open JuliaLean JuliaLean.base.rational JuliaLean.base.float
open JuliaLean.Derived.Topic3.Group3

private theorem bigCmpFinite {t : IntTy} (q : Rat t) (x : FV .f64)
    (hq : 0 < q.den.val) (hf : x.isfinite = true) :
    rationalFloatBigCmp q x = intCmp (rationalFiniteLeft q x) (rationalFiniteRight q x) := by
  have hd := rationalFloatNormalizedDenominator x hf
  simp only [rationalFloatBigCmp, if_neg (Int.not_lt.mpr (Int.le_of_lt hq)),
    hd, Int.mul_one]
  let n := if (decompose x).2.2.val < 0 then -(decompose x).1.val else (decompose x).1.val
  let p := (decompose x).2.1.val
  change
    (if q.num.val == 0 && n * q.den.val == 0 then intCmp q.num.val n
     else if p < 0 then intCmp (q.num.val * (2 : Int)^(-p).toNat) (n * q.den.val)
     else intCmp q.num.val (n * q.den.val * (2 : Int)^p.toNat)) =
      intCmp (q.num.val * ((2 ^ (-p).toNat : Nat) : Int))
        (n * q.den.val * ((2 ^ p.toNat : Nat) : Int))
  by_cases hz : q.num.val = 0 ∧ n * q.den.val = 0
  · have hn : n = 0 := (Int.mul_eq_zero.mp hz.2).resolve_right (by omega)
    simp [hz.1, hn, intCmp]
  · simp only [Bool.and_eq_true, beq_iff_eq, if_neg hz]
    by_cases hp : p < 0
    · have hz' : p.toNat = 0 := by omega
      simp [Int.natCast_pow, hp, hz']
    · have hz' : (-p).toNat = 0 := by omega
      simp [Int.natCast_pow, hp, hz']

theorem rationalFloatComparisonsExact_proven : Layer22.rationalFloatComparisonsExact := by
  intro t q x hq
  by_cases ht : rationalFloatUsesBigInt t
  · refine ⟨rationalFloatNaNResults q x, ?_⟩
    intro hn hi
    have hb := bigCmpFinite q x hq (rationalFloatFinite x hn hi)
    let a := rationalFiniteLeft q x
    let b := rationalFiniteRight q x
    change
      cmpRatFloatSource q x = .ok (JInt.lit .i64 (intCmp a b)) ∧
      cmpFloatRatSource x q = .ok (JInt.lit .i64 (intCmp b a)) ∧
      ltRatFloatSource q x = .ok (decide (a < b)) ∧
      ltFloatRatSource x q = .ok (decide (b < a)) ∧
      leRatFloatSource q x = .ok (decide (a ≤ b)) ∧
      leFloatRatSource x q = .ok (decide (b ≤ a))
    change rationalFloatBigCmp q x = intCmp a b at hb
    have hs := (rationalIntCmpSwap a b).symm
    have hl : (0 < intCmp a b) ↔ b < a := by
      rw [← rationalIntCmpLtZero b a, rationalIntCmpSwap]
      omega
    have he : (0 ≤ intCmp a b) ↔ b ≤ a := by
      rw [← rationalIntCmpLeZero b a, rationalIntCmpSwap]
      omega
    simp [cmpRatFloatSource, cmpFloatRatSource, ltRatFloatSource, ltFloatRatSource,
      leRatFloatSource, leFloatRatSource, ht, hn, hb, hs, hl, he,
      rationalIntCmpLtZero, rationalIntCmpLeZero]
  · exact rationalFloatComparisonsSupported
      ⟨fun h => ht (Or.inl h), fun h => ht (Or.inr h)⟩ q x hq

theorem rationalFloatComparisonsExactReasonable_proven : RationalFloatComparisonsExactReasonable :=
  RationalFloatComparisonsExactReasonable_weaken rationalFloatComparisonsExact_proven

theorem rationalFloat128Equality :
    cmpRatFloatSource (⟨JInt.lit .i128 1, JInt.lit .i128 1⟩ : Rat .i128)
      (one_float .f64) = .ok (JInt.lit .i64 0) := by
  decide

theorem rationalFloatUInt128ProductExceedsInt128 :
    ltFloatRatSource (one_float .f64)
      (⟨JInt.lit .u128 (2^128 - 1), JInt.lit .u128 (2^127)⟩ : Rat .u128) = .ok true := by
  decide

end JuliaLean.Proofs.base.rational
