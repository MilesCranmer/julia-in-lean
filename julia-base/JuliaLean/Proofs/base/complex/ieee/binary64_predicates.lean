import JuliaLean.Proofs.base.complex.ieee.specifications
import JuliaLean.Proofs.base.complex.ieee.binary64_bits

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

section

set_option linter.unusedSimpArgs false

-- BitClassPart
namespace JuliaLean.Derived.Topic10.Group1

open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.base.complex
open JuliaLean.base.complex.Models1Group19
open JuliaLean.Proofs.base.complex
open JuliaLean.Proofs.base.complex.Models1Group19

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem bitClassIsIntegerRat (x : F64) :
    F64.isinteger x = true ↔ F64.isfinite x = true ∧
      ∃ n : Int, (F64.toRat x).1 = n * ((F64.toRat x).2 : Int) := by
  rw [Scalar.isintegerExact_proven]
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hf, hr⟩
    refine ⟨hf, (F64.toRat x).1 / ((F64.toRat x).2 : Int), ?_⟩
    have he := Int.emod_add_ediv_mul (F64.toRat x).1 ((F64.toRat x).2 : Int)
    rw [hr, Int.zero_add] at he
    exact he.symm
  · rintro ⟨hf, n, hn⟩
    exact ⟨hf, by rw [hn, Int.mul_emod_left]⟩

theorem bitClassIsFinite (x : F64) :
    F64.isfinite x = true ↔ ¬ NaN64 x ∧ ¬ Infinite64 x := by
  rw [isfinite_iff_not_nan_not_inf]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Scalar.ProofsBits.isnan_iff,
    Bool.eq_false_iff, ne_eq, Scalar.ProofsBits.isinf_iff, NaN64, Infinite64]

theorem bitClassIsOne (x : F64) :
    F64.eq x F64.one = true ↔ F64.toBits x = 0x3ff0000000000000 := by
  have hn : F64.isnan F64.one = false := by decide
  have hz : F64.iszero F64.one = false := by decide
  have hb : F64.toBits F64.one = 0x3ff0000000000000 := by decide
  constructor
  · intro h
    simp only [F64.eq, hn, hz, Bool.not_false, Bool.and_true,
      Bool.and_false, Bool.or_false, Bool.and_eq_true, beq_iff_eq, hb] at h
    exact h.2
  · intro h
    have he : x = F64.one := BitVec.eq_of_toNat_eq (h.trans hb.symm)
    rw [he]
    decide

theorem Models1G19FloatPredicates_proven : JuliaLean.Proofs.base.complex.Models1Group19.FloatPredicates := by
  intro z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [integerF64, isinteger_Complex, isreal_Complex, real_Complex,
      imag_Complex, Bool.and_eq_true, Scalar.ProofsBits.iszero_iff,
      bitClassIsIntegerRat, NumericalZero64]
  · simp only [finiteF64, isfinite_Complex, real_Complex, imag_Complex,
      Bool.and_eq_true, bitClassIsFinite]
    exact ⟨fun ⟨⟨hrn, hri⟩, himn, himi⟩ => ⟨hrn, himn, hri, himi⟩,
      fun ⟨hrn, himn, hri, himi⟩ => ⟨⟨hrn, hri⟩, himn, himi⟩⟩
  · simp only [nanF64, isnan_Complex, real_Complex, imag_Complex,
      Bool.or_eq_true, Scalar.ProofsBits.isnan_iff, NaN64]
  · simp only [infiniteF64, isinf_Complex, real_Complex, imag_Complex,
      Bool.or_eq_true, Scalar.ProofsBits.isinf_iff, Infinite64]
  · simp only [zeroF64, iszero_Complex, real_Complex, imag_Complex,
      Bool.and_eq_true, Scalar.ProofsBits.iszero_iff, NumericalZero64]
  · simp only [oneF64, isone_Complex, isone_F64, real_Complex, imag_Complex,
      Bool.and_eq_true, bitClassIsOne, Scalar.ProofsBits.iszero_iff, NumericalZero64]

end JuliaLean.Derived.Topic10.Group1

end
