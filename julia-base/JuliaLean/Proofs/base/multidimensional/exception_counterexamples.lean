import JuliaLean.Proofs.base.multidimensional.except_decidability

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean JuliaLean.base.multidimensional
open AliasData
/-! ## Exception projections for runtime counterexamples -/

/-- Circular copying must succeed for distinct equal-size arrays, including empty axes. -/
def CirccopyCorrect : Prop :=
  ∀ (V : Type) (showSize : CI → String) (dest src : CellArray V), dest.identity ≠ src.identity →
    dest.axes.length = src.axes.length →
    (∀ r ∈ dest.axes, r.WF) → (∀ r ∈ src.axes, r.WF) →
    dest.axes.map (·.len) = src.axes.map (·.len) →
    dest.cells.length = (dest.axes.map (·.len)).prod →
    src.cells.length = (src.axes.map (·.len)).prod →
    ∃ out, circcopyOutcome showSize dest src = .ok out

theorem circcopyCorrect_refuted : ¬ CirccopyCorrect := by
  intro h
  let dest : CellArray I64 := ⟨0, [⟨int 3, int 1, 0⟩], []⟩
  let src : CellArray I64 := ⟨1, [⟨int 1, int 1, 0⟩], []⟩
  obtain ⟨out, bad⟩ := h I64 (fun _ => "") dest src (by decide) rfl
    (by intro r hr; simp [dest] at hr; subst r; decide)
    (by intro r hr; simp [src] at hr; subst r; decide) rfl rfl rfl
  have counter : circcopyOutcome (fun _ => "") dest src = .error .divideError := by
    decide +kernel
  rw [counter] at bad
  contradiction

/-- Every valid permutation of a strided finite array succeeds, including offset axes. -/
def PermutedimsOffsetCorrect : Prop :=
  ∀ (V : Type) (source : CellArray V), (∀ r ∈ source.axes, r.WF) →
    source.cells.length = (source.axes.map (·.len)).prod →
    ∀ perm : CI, perm.length = source.axes.length → permutationValid perm = true →
      ∃ output, permutedArrayOutcome source perm = .ok output

theorem permutedimsOffsetCorrect_refuted : ¬ PermutedimsOffsetCorrect := by
  intro h
  let source : CellArray I64 := ⟨0, [⟨int 2, int 1, 2⟩], [some (int 7), some (int 8)]⟩
  obtain ⟨out, bad⟩ := h I64 source
    (by
      intro r hr
      simp [source] at hr
      subst r
      simp [JuliaLean.base.multidimensional.Rng.WF, JuliaLean.base.multidimensional.Rng.elem, int,
        JInt.wrap, wrapInt, IntTy.bits, IntTy.signed, IntTy.min, IntTy.max]
      omega) rfl
    [int 1] rfl (by decide)
  have counter : permutedArrayOutcome source [int 1] =
      .error (.dimensionMismatch "destination tensor of incorrect size") := by decide +kernel
  rw [counter] at bad
  contradiction


/-- Aliasing detection must report a shared parent position, including one selected
through an array of CartesianIndex values. This is the condition that permits
assignment to preserve the original right-hand side. -/
def AliasAssignFresh : Prop :=
  ∀ (V : Type) (parent : CellArray V) (I J : List AliasData.Idx) (position : List Int),
    position ∈ AliasData.positions I → position ∈ AliasData.positions J →
    Alias.mightalias (parent, I) (parent, J) = .ok true

theorem aliasAssignFresh_refuted : ¬ AliasAssignFresh := by
  intro h
  let parent : CellArray I64 := ⟨0, [⟨int 1, int 1, 3⟩, ⟨int 1, int 1, 3⟩],
    ([1, 4, 7, 2, 5, 8, 3, 6, 9] : List Int).map (fun x => some (int x))⟩
  have bad := h I64 parent [.scalar 1, .urange 1 3]
    [.carts 2 [[3, 3], [2, 2], [1, 1]]] [1, 1] (by decide) (by decide)
  have counter :
      Alias.mightalias (parent, [.scalar 1, .urange 1 3])
        (parent, [.carts 2 [[3, 3], [2, 2], [1, 1]]]) = .ok false := by decide +kernel
  rw [counter] at bad
  contradiction

end JuliaLean.Proofs.base.multidimensional
