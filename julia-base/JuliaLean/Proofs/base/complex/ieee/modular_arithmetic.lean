import JuliaLean.Proofs.base.complex.ieee.specifications

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex

open JuliaLean.Registry

end JuliaLean.Proofs.base.complex


namespace JuliaLean.Proofs.base.complex.Models1Group19
open JuliaLean JuliaLean.base.complex JuliaLean.base.complex.Models1Group19

private theorem wrapDifferenceMod (t : IntTy) (a : Int) :
    (wrapInt t a - a) % (2 ^ t.bits : Int) = 0 := by
  have h : wrapInt t a % (2 ^ t.bits : Int) = a % (2 ^ t.bits : Int) := by
    simpa using wrapInt_emod_self t a
  simp [Int.sub_emod, h]

private theorem wrapNegativeSumMod (t : IntTy) (a : Int) :
    (wrapInt t (-a) + a) % (2 ^ t.bits : Int) = 0 := by
  simpa using wrapDifferenceMod t (-a)

theorem integerArithmetic_proven : IntegerArithmetic := by
  intro t z w
  simp [ModularCoordinates, positiveInt, negativeInt, addInt, subtractInt,
    multiplyInt, negativeWrapInt, addWrapInt, subtractWrapInt, multiplyWrapInt,
    pos_Complex, neg_Complex, add_Complex, sub_Complex, mul_Complex,
    negWrap_Complex, addWrap_Complex, subWrap_Complex, mulWrap_Complex,
    real_Complex, imag_Complex, pos_JInt, neg_JInt, add_JInt, sub_JInt, mul_JInt,
    wrapDifferenceMod, wrapNegativeSumMod]

end JuliaLean.Proofs.base.complex.Models1Group19
