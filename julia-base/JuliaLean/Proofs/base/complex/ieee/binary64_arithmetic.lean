import JuliaLean.Proofs.base.complex.binary64
import JuliaLean.Proofs.base.complex.ieee.specifications

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

section

/-!
Proofs of 36 complex-number properties. Shared facts are
proved below under JuliaLean.Derived.Topic10.Group1 and its subnamespaces.
-/

set_option linter.unusedSimpArgs false

-- RootPart
namespace JuliaLean.Derived.Topic10.Group1

open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.base.complex
open JuliaLean.base.complex.Models1Group19
open JuliaLean.Proofs.base.complex
open JuliaLean.Proofs.base.complex.Models1Group19

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem rootAbsBits (x : F64) : F64.toBits (F64.abs x) = F64.toBits x % 2^63 := by
  unfold F64.abs F64.ofBits F64.toBits
  rw [BitVec.toNat_ofNat]
  omega

theorem rootNegMagnitude (x : F64) :
    F64.toBits (F64.neg x) % 2^63 = F64.toBits x % 2^63 := by
  rw [← rootAbsBits, abs_neg_f64, rootAbsBits]

theorem Models1G19FloatUnaryArithmetic_proven : JuliaLean.Proofs.base.complex.Models1Group19.FloatUnaryArithmetic := by
  intro z
  change z = z ∧
    F64.toBits (F64.neg z.re) % 2^63 = F64.toBits z.re % 2^63 ∧
    F64.toBits (F64.neg z.im) % 2^63 = F64.toBits z.im % 2^63 ∧
    F64.signbit (F64.neg z.re) = !F64.signbit z.re ∧
    F64.signbit (F64.neg z.im) = !F64.signbit z.im
  exact ⟨rfl, rootNegMagnitude z.re, rootNegMagnitude z.im,
    signbit_neg z.re, signbit_neg z.im⟩

theorem rootStrongZero (x : F64) :
    NumericalZero64 (Fl64.copysign Fl64.pzero x) ∧
    F64.signbit (Fl64.copysign Fl64.pzero x) = F64.signbit x := by
  cases h : F64.signbit x <;>
    simp only [Fl64.copysign, Fl64.pzero, h, Bool.false_eq_true,
      ite_false, ite_true]
  · unfold NumericalZero64
    decide
  · unfold NumericalZero64
    decide

theorem Models1G19FloatBoolStrongZero_proven : JuliaLean.Proofs.base.complex.Models1Group19.FloatBoolStrongZero := by
  intro z b
  cases b
  · change (false = true → _ = z) ∧ (false = false →
      NumericalZero64 (Fl64.copysign Fl64.pzero z.re) ∧
      NumericalZero64 (Fl64.copysign Fl64.pzero z.im) ∧
      F64.signbit (Fl64.copysign Fl64.pzero z.re) = F64.signbit z.re ∧
      F64.signbit (Fl64.copysign Fl64.pzero z.im) = F64.signbit z.im)
    constructor
    · intro h
      cases h
    · intro _
      exact ⟨(rootStrongZero z.re).1, (rootStrongZero z.im).1,
        (rootStrongZero z.re).2, (rootStrongZero z.im).2⟩
  · exact ⟨fun _ => rfl, by intro h; cases h⟩

theorem rootIsZero (x : F64) : F64.iszero x = true ↔ NumericalZero64 x := by
  unfold F64.iszero NumericalZero64
  rw [rootAbsBits]
  exact beq_iff_eq

theorem rootIsNaN (x : F64) : F64.isnan x = true ↔ NaN64 x := by
  simp only [F64.isnan, F64.exponentField, F64.fraction, NaN64,
    Bool.and_eq_true, beq_iff_eq, bne_iff_ne]

theorem rootNotNaN (x : F64) : F64.isnan x = false ↔ ¬NaN64 x := by
  rw [← rootIsNaN]
  cases F64.isnan x <;> decide

theorem rootBitsEq (x y : F64) : F64.toBits x = F64.toBits y ↔ x = y := by
  exact ⟨BitVec.eq_of_toNat_eq, fun h => congrArg F64.toBits h⟩

theorem rootNumericalEqual (x y : F64) : F64.eq x y = true ↔ NumericalEqual64 x y := by
  simp only [F64.eq, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
    beq_iff_eq, rootNotNaN, rootBitsEq, rootIsZero, NumericalEqual64,
    and_assoc]

theorem rootEqualSymm (x y : F64) : NumericalEqual64 x y ↔ NumericalEqual64 y x := by
  simp only [NumericalEqual64]
  constructor
  · rintro ⟨hx, hy, he | ⟨hx0, hy0⟩⟩
    · exact ⟨hy, hx, Or.inl he.symm⟩
    · exact ⟨hy, hx, Or.inr ⟨hy0, hx0⟩⟩
  · rintro ⟨hy, hx, he | ⟨hy0, hx0⟩⟩
    · exact ⟨hx, hy, Or.inl he.symm⟩
    · exact ⟨hx, hy, Or.inr ⟨hx0, hy0⟩⟩

theorem rootIsequal (x y : F64) :
    F64.isequal x y = true ↔ x = y ∨ (NaN64 x ∧ NaN64 y) := by
  simp only [F64.isequal, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, rootBitsEq, rootIsNaN, or_comm]

theorem rootIsequalZero (y : F64) :
    F64.isequal (F64.zero false) y = true ↔ F64.toBits y = 0 := by
  change ((false && F64.isnan y) || (0 == F64.toBits y)) = true ↔ _
  simp only [Bool.false_and, Bool.false_or, beq_iff_eq]
  exact eq_comm

theorem Models1G19PrimitiveEqualities_proven : JuliaLean.Proofs.base.complex.Models1Group19.PrimitiveEqualities := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t z w
    change (decide (z.re = w.re) && decide (z.im = w.im)) = true ↔ _
    simp only [Bool.and_eq_true, decide_eq_true_eq, Subtype.ext_iff]
  · intro z w
    change (F64.eq z.re w.re && F64.eq z.im w.im) = true ↔ _
    simp only [Bool.and_eq_true, rootNumericalEqual]
  · intro t x z
    change (decide (z.im.val = 0) && decide (z.re = x)) = true ↔ _
    simp only [Bool.and_eq_true, decide_eq_true_eq, Subtype.ext_iff, and_comm]
  · intro x z
    change (F64.iszero z.im && F64.eq z.re x) = true ↔ _
    rw [Bool.and_eq_true, rootIsZero, rootNumericalEqual, rootEqualSymm]
    exact and_comm
  · intro t x z
    change (decide (x = z.re) && decide (zero_JInt x = z.im)) = true ↔ _
    have hz : (zero_JInt x).val = 0 := by
      unfold zero_JInt
      cases t <;> decide
    simp only [Bool.and_eq_true, decide_eq_true_eq, Subtype.ext_iff, hz]
    exact and_congr eq_comm eq_comm
  · intro x z
    change (F64.isequal x z.re && F64.isequal (F64.zero false) z.im) = true ↔ _
    rw [Bool.and_eq_true, rootIsequalZero, rootIsequal]

theorem rootNegSum {t : IntTy} (x : JInt t) :
    ((neg_JInt x).val + x.val) % (2 ^ t.bits : Int) = 0 := by
  have h : wrapInt t (-x.val) % (2 ^ t.bits : Int) =
      (-x.val) % (2 ^ t.bits : Int) := by
    have he : ((2 ^ t.bits : Nat) : Int) = (2 ^ t.bits : Int) := by
      rw [Int.natCast_pow]
      rfl
    simpa only [he] using wrapInt_emod_self t (-x.val)
  change (wrapInt t (-x.val) + x.val) % (2 ^ t.bits : Int) = 0
  rw [Int.add_emod, h, ← Int.add_emod]
  have he : -x.val + x.val = 0 := by omega
  rw [he, Int.zero_emod]

theorem Models1G19PrimitiveFlipsign_proven : JuliaLean.Proofs.base.complex.Models1Group19.PrimitiveFlipsign := by
  refine ⟨?_, ?_, ?_⟩
  · intro t s z y
    change (y.val < 0 → _ ∧ _) ∧ (0 ≤ y.val → _)
    constructor
    · intro h
      simp only [flipsignInt, signbit_JInt, h, decide_true, ite_true]
      exact ⟨rootNegSum z.re, rootNegSum z.im⟩
    · intro h
      have hn : ¬y.val < 0 := by omega
      simp only [flipsignInt, signbit_JInt, hn, decide_false, Bool.false_eq_true, ite_false]
  · intro z y
    cases h : F64.signbit y
    · simp only [flipsignF64, h, Bool.false_eq_true, ite_false]
      exact ⟨trivial, trivial, by cases F64.signbit z.re <;> rfl,
        by cases F64.signbit z.im <;> rfl⟩
    · simp only [flipsignF64, h, ite_true]
      change _ ∧ _ ∧ F64.signbit (F64.neg z.re) = (F64.signbit z.re != true) ∧
        F64.signbit (F64.neg z.im) = (F64.signbit z.im != true)
      rw [signbit_neg, signbit_neg]
      exact ⟨rootNegMagnitude z.re, rootNegMagnitude z.im,
        by cases F64.signbit z.re <;> rfl,
        by cases F64.signbit z.im <;> rfl⟩
  · intro z y
    cases h : F64.signbit y
    · simp only [flipsignBoolF64, h, Bool.false_eq_true, ite_false]
      exact ⟨trivial, trivial⟩
    · simp only [flipsignBoolF64, h, ite_true]
      refine ⟨trivial, ?_, ?_⟩
      · change (neg_Bool_val z.re).val = -(if z.re then 1 else 0)
        cases z.re <;> decide
      · change (neg_Bool_val z.im).val = -(if z.im then 1 else 0)
        cases z.im <;> decide

end JuliaLean.Derived.Topic10.Group1


end
