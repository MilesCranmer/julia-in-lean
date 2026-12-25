import JuliaLean.Proofs.base.multidimensional.cartesian_arithmetic

namespace JuliaLean.Proofs.base.multidimensional.Models1Group6
open JuliaLean JuliaLean.base.multidimensional

/-- `isassigned(falses(2,2), 1, typemin(Int)+1)` returns true although the second index is out of bounds. -/
theorem bitAssignedBoundsCorrect_refuted : ¬ BitAssignedBoundsCorrect := by
  intro h
  let B : BitArrayFields 2 := ⟨int 4, ⟨[int 2, int 2], rfl⟩⟩
  let I : CI := [int (-9223372036854775807)]
  have arity : (I.length : Int) ≤ IntTy.max .i64 := by decide
  have metadata : BitConstructorMetadata B := by
    refine ⟨by decide, ?_, by decide⟩
    change ∀ n ∈ ([2, 2] : List Int), 0 ≤ n
    simp
  have expected : BitDocumentedBounds B (int 1) I = false := by decide
  have computed : JuliaLean.base.multidimensional.Models1Group6.bitArrayIsassigned B (int 1) I = .ok true := by
    rw [Topic9Group19.Models1G6BitassignedModularProtocol_proven 2 B (int 1) I metadata.1 arity]
    decide
  have contradiction := h 2 B (int 1) I metadata arity
  rw [expected, computed] at contradiction
  cases contradiction

end JuliaLean.Proofs.base.multidimensional.Models1Group6
