import JuliaLean.Proofs.base.multidimensional.cartesian_arithmetic
import JuliaLean.Proofs.base.multidimensional.access_and_display

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.Reasonable

private def novemberNegativeOneTo : OrdinalRange64 := .oneTo ⟨int (-1)⟩

private theorem novemberNegativeOneTo_check :
    JuliaLean.base.abstractarray.checkindexOneTo (int (-1)) (int 1) = true := by
  rw [Models1Group5.Topic9.scalar7_checkindex]
  change decide ((1 - 1 : Int) % 18446744073709551616 <
    (-1 : Int) % 18446744073709551616) = true
  apply decide_eq_true
  omega

private theorem novemberNegativeOneTo_get :
    rangeGetindex novemberNegativeOneTo (int 1) = .ok (int 1) := by
  unfold rangeGetindex novemberNegativeOneTo JuliaLean.base.range._getindex_AbstractRange
  change (do
    rangeCheckbounds (.oneTo ⟨int (-1)⟩) (int 1)
    rangeUnsafeGetindex (.oneTo ⟨int (-1)⟩) (int 1)) = .ok (int 1)
  simp only [rangeCheckbounds, rangeCheckboundsBool, novemberNegativeOneTo_check,
    Bind.bind, Except.bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Pure.pure, Except.pure] <;> rfl

private theorem novemberNegativeOneTo_rejected :
    ¬ UtilityNativeIndexAdmitted novemberNegativeOneTo (int 0) := by
  have residue : utilitySignedResidue 1 = 1 := by
    unfold utilitySignedResidue
    rw [Int.emod_eq_of_lt (by decide) (by decide)]
    omega
  simp only [UtilityNativeIndexAdmitted, novemberNegativeOneTo, Int.zero_add, residue]
  change ¬ (0 < (1 : Int) ∧ (1 : Int) ≤ -1)
  omega

private theorem novemberNegativeOneTo_result :
    (simdIndexGeneric nativeUtilityIndexOps true novemberNegativeOneTo [] [] (int 0)).run =
      .ok (.ok [int 1]) := by
  have first : regionRangeFirstindex novemberNegativeOneTo = .ok (int 1) :=
    Models1Group5.Topic9.scalar7_firstindex_eq novemberNegativeOneTo (int (-1)) rfl
  unfold simdIndexGeneric nativeUtilityIndexOps
  have head : JuliaLean.base.tuple.getindexInt [novemberNegativeOneTo] (int 1) =
      .ok novemberNegativeOneTo := by rfl
  have addOne : JuliaLean.base.int.add (int 0) (int 1) = int 1 := by rfl
  have mixed :
      constructMixed
        [MixedArg.scalar (JuliaLean.base.tuple.Index.integer IntTy.i64 (int 1)),
          MixedArg.cartesian []] = .ok [int 1] := by
    simp [constructMixed, cartesianMixed, flattenMixed, flattenCons, flattenSingle,
      argumentTuple, cartesianToTuple, constructTuple, cartesianTuple, constructIntegers,
      cartesianInner, JuliaLean.base.tuple.convertIndex, Bind.bind, Except.bind,
      Except.mapError]
  simp only [head, liftResult, utilityLiftRange, first, addOne, if_true,
    novemberNegativeOneTo_get, mixed, Bind.bind, Pure.pure, Except.bind, Except.pure,
    Except.map, Except.mapError, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, MonadExceptOf.throw]

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional

open JuliaLean JuliaLean.base.multidimensional JuliaLean.Reasonable

private def novemberReasonableRng (range : Rng) : Prop :=
  ReasonableJInt range.start ∧ ReasonableJInt range.step ∧
    ReasonableInt (range.len : Int)

private def novemberReasonableRanges (ranges : CIs) : Prop :=
  ReasonableInt (ranges.length : Int) ∧ ∀ range ∈ ranges, novemberReasonableRng range

private def novemberReasonableCellArray {V : Type} (array : CellArray V) : Prop :=
  ReasonableInt (array.identity : Int) ∧ novemberReasonableRanges array.axes ∧
    ReasonableInt (array.cells.length : Int)

def CartesianEqArraysReasonable : Prop :=
  ∀ ranges other : CIs,
    novemberReasonableRanges ranges → novemberReasonableRanges other →
    ranges.length = other.length →
    (∀ r ∈ ranges, r.WF) → (∀ r ∈ other, r.WF) →
    cartesianIndicesEq ordinalRangeEq ranges other =
      (cartesianIndicesSize (fun r => int r.len) ranges ==
        cartesianIndicesSize (fun r => int r.len) other &&
        columnMajor (ranges.map Rng.elems) == columnMajor (other.map Rng.elems))

def CopytoSizeCheckedReasonable : Prop :=
  ∀ (V : Type) (dest src : CellArray V) (Rd Rs : CIs),
    novemberReasonableCellArray dest → novemberReasonableCellArray src →
    novemberReasonableRanges Rd → novemberReasonableRanges Rs →
    Rd.length = Rs.length →
    cartesianIndicesSize (fun r => int r.len) Rd ≠
      cartesianIndicesSize (fun r => int r.len) Rs →
    ∃ msg, CellArray.copyRegion dest Rd src Rs = .error (.argumentError msg)

end JuliaLean.Proofs.base.multidimensional

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.Reasonable

theorem NativeSimdIndexCorrectReasonable_refuted :
    ¬ NativeSimdIndexCorrectReasonable := by
  intro claimed
  have consequence := claimed true novemberNegativeOneTo [] [] (int 0)
    (by
      constructor
      · change ReasonableInt (1 : Int)
        decide
      · intro range present
        have same : range = novemberNegativeOneTo := List.mem_singleton.mp present
        subst range
        change ReasonableJInt (int (-1))
        decide)
    (by
      constructor
      · change ReasonableInt (0 : Int)
        decide
      · intro coordinate present
        cases present)
    (by decide)
    (by unfold TupleArity; decide)
    (by unfold TupleArity; decide)
    True.intro
  have rejected := consequence.2 novemberNegativeOneTo_rejected
  rw [novemberNegativeOneTo_result] at rejected
  cases rejected

private def wideSubscript : JInt .i128 := JInt.lit .i128 (2 ^ 63)

private theorem wideSubscriptTupleFailure :
    (JuliaLean.base.tuple.getindexInteger ([] : CI)
        (JuliaLean.base.tuple.Index.integer .i128 wideSubscript)).mapError Models1Group5.adaptTupleError =
      .error (.inexactError "trunc") := by
  have outside : ¬ (IntTy.i64.min ≤ wideSubscript.val ∧ wideSubscript.val ≤ IntTy.i64.max) := by
    decide
  simp [JuliaLean.base.tuple.getindexInteger, JuliaLean.base.tuple.convertIndex,
    JuliaLean.base.int.convert, JInt.convert, outside, JuliaLean.base.tuple.liftJ,
    IntTy.bits, Models1Group5.adaptTupleError, fromCoreError, Except.mapError,
    Bind.bind, Except.bind]

theorem PrimitiveCoordinateAccessCorrect_refuted : ¬ PrimitiveCoordinateAccessCorrect := by
  intro claimed
  have outcome := claimed [] (.bits .i128 wideSubscript) (by unfold AccessTupleArity; decide)
  have actual : coordinateGet primitiveAccessOps [] (.bits .i128 wideSubscript) =
      .error (.inexactError "trunc") := by
    change ((do
      let value ← liftResult ((JuliaLean.base.tuple.getindexInteger ([] : CI)
        (JuliaLean.base.tuple.Index.integer .i128 wideSubscript)).mapError Models1Group5.adaptTupleError)
      pure (Sum.inl value)) : Result (Sum I64 Empty)) = _
    rw [wideSubscriptTupleFailure]
    rfl
  rw [actual] at outcome
  exact (by decide : "trunc" ≠ "Int64") outcome.1

private def emptyAccessOps : AccessOps (AccessEffects Unit Empty) Empty Empty Empty Empty where
  bigReads := { readSize := Empty.elim, readData := Empty.elim, loadLimb := Empty.elim }
  customGetindex := fun _ impossible => nomatch impossible

theorem CoordinateAccessObservations_refuted : ¬ CoordinateAccessObservations := by
  intro claimed
  have outcome := claimed Unit Empty Empty Empty Empty Empty
    emptyAccessOps [] (.bits .i128 wideSubscript) () (by unfold AccessTupleArity; decide)
  have actual : accessRun (coordinateGet (observeAccessOps emptyAccessOps) []
      (.bits .i128 wideSubscript)) ((), []) =
      some (.error (.inl (.inexactError "trunc")), ((), [])) := by
    change accessRun (do
      let value ← liftResult ((JuliaLean.base.tuple.getindexInteger ([] : CI)
        (JuliaLean.base.tuple.Index.integer .i128 wideSubscript)).mapError Models1Group5.adaptTupleError)
      pure (Sum.inl value)) ((), []) = _
    rw [wideSubscriptTupleFailure]
    rfl
  rw [actual] at outcome
  exact (by decide : "trunc" ≠ "Int64") outcome.2.2.2.1

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional

open JuliaLean JuliaLean.base.multidimensional JuliaLean.Reasonable

theorem CartesianEqArraysReasonable_weaken :
    CartesianEqArrays → CartesianEqArraysReasonable := by
  intro full ranges other _ _ same left right
  apply full ranges other same left right

theorem CartesianEqArraysReasonable_refuted : ¬ CartesianEqArraysReasonable := by
  intro claimed
  let empty : Rng := ⟨int 1, int 1, 0⟩
  let two : Rng := ⟨int 1, int 1, 2⟩
  let other : Rng := ⟨int 3, int 1, 2⟩
  have bad := claimed [empty, two] [empty, other]
    (by
      constructor
      · decide
      · intro range present
        simp only [List.mem_cons, List.not_mem_nil, or_false] at present
        rcases present with rfl | rfl <;>
          change ReasonableJInt _ ∧ ReasonableJInt _ ∧ ReasonableInt _ <;> decide)
    (by
      constructor
      · decide
      · intro range present
        simp only [List.mem_cons, List.not_mem_nil, or_false] at present
        rcases present with rfl | rfl <;>
          change ReasonableJInt _ ∧ ReasonableJInt _ ∧ ReasonableInt _ <;> decide)
    rfl
    (by
      intro range present
      simp [empty, two] at present
      rcases present with rfl | rfl <;>
        simp [Rng.WF, Rng.elem, int, JInt.wrap, wrapInt,
          IntTy.bits, IntTy.signed, IntTy.min, IntTy.max] <;> omega)
    (by
      intro range present
      simp [empty, other] at present
      rcases present with rfl | rfl <;>
        simp [Rng.WF, Rng.elem, int, JInt.wrap, wrapInt,
          IntTy.bits, IntTy.signed, IntTy.min, IntTy.max] <;> omega)
  have actual : cartesianIndicesEq ordinalRangeEq [empty, two] [empty, other] = false :=
    by decide
  have expected :
      ((cartesianIndicesSize (fun r => int r.len) [empty, two] ==
        cartesianIndicesSize (fun r => int r.len) [empty, other]) &&
        columnMajor ([empty, two].map Rng.elems) ==
          columnMajor ([empty, other].map Rng.elems)) = true := by decide
  rw [actual, expected] at bad
  cases bad

theorem CopytoSizeCheckedReasonable_weaken :
    CopytoSizeChecked → CopytoSizeCheckedReasonable := by
  intro full V dest src Rd Rs _ _ _ _ rank different
  apply full V dest src Rd Rs rank different

theorem CopytoSizeCheckedReasonable_refuted : ¬ CopytoSizeCheckedReasonable := by
  intro claimed
  let dest : CellArray I64 := ⟨0, [⟨int 1, int 1, 2⟩], [some (int 0), some (int 0)]⟩
  let src : CellArray I64 := ⟨1, [⟨int 1, int 1, 3⟩],
    [some (int 1), some (int 2), some (int 3)]⟩
  obtain ⟨msg, bad⟩ := claimed I64 dest src [⟨int 1, int 1, 0⟩] [⟨int 1, int 1, 3⟩]
    (by
      refine ⟨by decide, ⟨by decide, ?_⟩, by decide⟩
      intro range present
      have same : range = ⟨int 1, int 1, 2⟩ := List.mem_singleton.mp present
      subst range
      change ReasonableJInt (int 1) ∧ ReasonableJInt (int 1) ∧ ReasonableInt (2 : Int)
      decide)
    (by
      refine ⟨by decide, ⟨by decide, ?_⟩, by decide⟩
      intro range present
      have same : range = ⟨int 1, int 1, 3⟩ := List.mem_singleton.mp present
      subst range
      change ReasonableJInt (int 1) ∧ ReasonableJInt (int 1) ∧ ReasonableInt (3 : Int)
      decide)
    (by
      refine ⟨by decide, ?_⟩
      intro range present
      have same : range = ⟨int 1, int 1, 0⟩ := List.mem_singleton.mp present
      subst range
      change ReasonableJInt (int 1) ∧ ReasonableJInt (int 1) ∧ ReasonableInt (0 : Int)
      decide)
    (by
      refine ⟨by decide, ?_⟩
      intro range present
      have same : range = ⟨int 1, int 1, 3⟩ := List.mem_singleton.mp present
      subst range
      change ReasonableJInt (int 1) ∧ ReasonableJInt (int 1) ∧ ReasonableInt (3 : Int)
      decide)
    rfl (by decide)
  have actual : CellArray.copyRegion dest [⟨int 1, int 1, 0⟩]
      src [⟨int 1, int 1, 3⟩] = .ok dest := by decide
  rw [actual] at bad
  cases bad

end JuliaLean.Proofs.base.multidimensional
