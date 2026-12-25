import JuliaLean.Proofs.base.complex.ieee.specifications

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

section

set_option linter.unusedSimpArgs false

-- IntegerPart
namespace JuliaLean.Derived.Topic10.Group1

open JuliaLean JuliaLean.Float JuliaLean.base.complex JuliaLean.base.complex.Models1Group19
open JuliaLean.Proofs.base.complex JuliaLean.Proofs.base.complex.Models1Group19

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem intArithWrapMod (t : IntTy) (a : Int) :
    wrapInt t a % (2 ^ t.bits : Int) = a % (2 ^ t.bits : Int) := by
  simpa only [Int.natCast_pow, Int.cast_ofNat_Int] using wrapInt_emod_self t a

theorem intArithWrapDifference (t : IntTy) (a : Int) :
    (wrapInt t a - a) % (2 ^ t.bits : Int) = 0 := by
  rw [Int.sub_emod, intArithWrapMod, Int.sub_self, Int.zero_emod]

theorem Models1G19IntegerRealArithmetic_proven : JuliaLean.Proofs.base.complex.Models1Group19.IntegerRealArithmetic := by
  intro t x z
  simp only [ModularCoordinates, addRealInt, addIntReal, subtractRealInt, subtractIntReal,
    multiplyRealInt, multiplyIntReal, add_Real_Complex, add_Complex_Real,
    sub_Real_Complex, sub_Complex_Real, mul_Real_Complex, mul_Complex_Real,
    add_JInt, sub_JInt, mul_JInt, neg_JInt, oftype_JInt, promote_same,
    complexOfPromoted, real_Complex, imag_Complex, jint_add_val, jint_sub_val, jint_mul_val, jint_neg_val,
    intArithWrapDifference, Int.sub_self, Int.zero_emod, and_self]


theorem Models1G19IntegerCispi_proven : JuliaLean.Proofs.base.complex.Models1Group19.IntegerCispi := by
  intro t x
  by_cases he : x.val % 2 = 0 <;> by_cases hs : 0 ≤ x.val
  all_goals
    simp only [cispiInt, cispi_Real, cis_Real, Id.run, bind, pure, sincospiIntPrimitive, sinpiIntPrimitive,
      cospiIntPrimitive, he, hs, bne_iff_ne, ne_eq, not_true_eq_false,
      not_false_eq_true, ↓reduceIte, zero_F64, NumericalZero64]
  all_goals
    have hsign : decide (x.val < 0) = !decide (0 ≤ x.val) := by
      by_cases hn : x.val < 0 <;> simp only [hn, decide_true, decide_false]
      · have hn' : ¬ 0 ≤ x.val := by omega
        simp only [hn', decide_false, Bool.not_false]
      · have hn' : 0 ≤ x.val := by omega
        simp only [hn', decide_true, Bool.not_true]
    rw [hsign]
    simp only [hs, decide_true, decide_false, Bool.not_true, Bool.not_false]
    decide


theorem intArithBoolVal (t : IntTy) (b : Bool) :
    (ofBool_JInt t b).val = BoolInteger b := by
  cases t <;> cases b <;> decide

theorem intArithBoolRightDifference {t : IntTy} (x : JInt t) (b : Bool) :
    ((mul_JInt_Bool x b).val - x.val * BoolInteger b) % (2 ^ t.bits : Int) = 0 := by
  cases b <;>
    simp only [mul_JInt_Bool, BoolInteger, Bool.false_eq_true, ↓reduceIte,
      jint_lit_val, Int.mul_zero, Int.mul_one, intArithWrapDifference,
      Int.sub_self, Int.zero_emod]

theorem intArithBoolLeftDifference {t : IntTy} (b : Bool) (x : JInt t) :
    ((mul_Bool_JInt b x).val - BoolInteger b * x.val) % (2 ^ t.bits : Int) = 0 := by
  cases b <;>
    simp only [mul_Bool_JInt, BoolInteger, Bool.false_eq_true, ↓reduceIte,
      jint_lit_val, Int.zero_mul, Int.one_mul, intArithWrapDifference,
      Int.sub_self, Int.zero_emod]

theorem Models1G19IntegerBoolArithmetic_proven : JuliaLean.Proofs.base.complex.Models1Group19.IntegerBoolArithmetic := by
  intro t x z r b
  simp only [ModularCoordinates, addBoolInt, addIntBool, subtractBoolInt,
    subtractIntBool, multiplyIntBool, addRealIntComplexBool, addComplexBoolRealInt,
    subtractRealIntComplexBool, subtractComplexBoolRealInt, multiplyRealIntComplexBool,
    multiplyComplexBoolRealInt, add_Bool_Complex, add_Complex_Bool, sub_Bool_Complex,
    sub_Complex_Bool, mul_Complex_Bool, add_Real_ComplexBool, add_ComplexBool_Real,
    sub_Real_ComplexBool, sub_ComplexBool_Real, mul_Real_ComplexBool,
    mul_ComplexBool_Real, complexOfPromoted, real_Complex, imag_Complex,
    promote_same, add_Bool_JInt, add_JInt_Bool, sub_Bool_JInt, sub_JInt_Bool,
    oftype_JInt_Bool, neg_JInt, jint_add_val, jint_sub_val, jint_neg_val,
    intArithBoolVal, intArithWrapDifference, intArithBoolRightDifference,
    intArithBoolLeftDifference, Int.sub_self, Int.zero_emod, and_self]


theorem intArithWrapSubAddLeft (t : IntTy) (a b c : Int) :
    wrapInt t (wrapInt t a - b + c) = wrapInt t (a - b + c) := by
  calc
    wrapInt t (wrapInt t a - b + c) =
        wrapInt t (wrapInt t (wrapInt t a - b) + c) :=
      (wrapInt_add_left t (wrapInt t a - b) c).symm
    _ = wrapInt t (wrapInt t (a - b) + c) := by rw [wrapInt_sub_left]
    _ = wrapInt t (a - b + c) := wrapInt_add_left t (a - b) c

theorem intArithNestedMulsub (a b c : Int) : a + -(b + -c) = a - b + c := by
  omega

theorem Models1G19IntegerMuladd_proven : JuliaLean.Proofs.base.complex.Models1Group19.IntegerMuladd := by
  intro t x y z w
  simp only [ModularCoordinates, muladdIntRealReal, muladdIntRealComplex,
    muladdRealRealInt, muladdIntIntReal, muladdRealIntComplexUnion,
    muladd_Complex_Real_Real, muladd_Complex_Real_Complex, muladd_Real_Real_Complex,
    muladd_Complex_Complex_Real, muladd_Real_Complex_Union, complexOfPromoted,
    real_Complex, imag_Complex, promote_same, muladd_JInt, mul_JInt, neg_JInt,
    mulsubInt, _mulsub_Real, jint_add_val, jint_mul_val, jint_neg_val,
    wrapInt_add_left, wrapInt_add_right, wrapInt_neg, intArithNestedMulsub,
    intArithWrapSubAddLeft,
    Int.mul_comm, intArithWrapDifference, Int.sub_self, Int.zero_emod, and_self]


theorem Models1G19MixedIntegerResidual_proven : JuliaLean.Proofs.base.complex.Models1Group19.MixedIntegerResidual := by
  intro t s u a b c
  let r := IntTy.promote (IntTy.promote t s) u
  by_cases ha : r.min ≤ a.val ∧ a.val ≤ r.max <;>
    by_cases hb : r.min ≤ b.val ∧ b.val ≤ r.max <;>
    by_cases hc : r.min ≤ c.val ∧ c.val ≤ r.max
  all_goals
    dsimp only [r] at ha hb hc
    simp only [mulsubMixedInt, JInt.convert, ha, hb, hc, ↓reduceDIte,
      bind, Except.bind, pure, Except.pure, FitsInt, _mulsub_Real,
      muladd_JInt, neg_JInt, jint_add_val, jint_mul_val, jint_neg_val,
      wrapInt_add_left, wrapInt_add_right, wrapInt_sub_left, ← Int.sub_eq_add_neg,
      intArithWrapDifference, and_self, false_and, and_false,
      true_and, and_true, not_false_eq_true]

end JuliaLean.Derived.Topic10.Group1

end
