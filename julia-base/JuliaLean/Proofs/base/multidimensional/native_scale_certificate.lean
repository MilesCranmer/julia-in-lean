import JuliaLean.Proofs.base.multidimensional.predicate_contracts

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

private theorem constructNativeFields (rank : I64) (fields : CI)
    (rankValue : rank.val = (fields.length : Int)) :
    Models1Group5.constructSizedIntegers rank (fields.map (.integer .i64)) = .ok fields := by
  let indices := fields.map (JuliaLean.base.tuple.Index.integer .i64)
  have same : rank.val = (indices.length : Int) := by
    simpa only [indices, List.length_map] using rankValue
  have padded : Models1Group5.fillTupleDispatch indices (.integer .i64 (int 1)) rank =
      .ok indices := by
    unfold Models1Group5.fillTupleDispatch
    simp only [same, ite_true, JuliaLean.base.tuple.fillToLengthSame]
  unfold Models1Group5.constructSizedIntegers cartesianSizedIntegers Models1Group5.constructPadded
  change (Models1Group5.fillTupleDispatch indices (.integer .i64 (int 1)) rank >>=
    Models1Group5.constructIntegers) = .ok fields
  rw [padded]
  exact Models1Group5.Topic9.rev7_construct_i64 fields

private theorem scaleNativeLeft (scalar : I64) (index : CI) (arity : TupleArity index) :
    scaleCartesianLeftOpen nativeEarlyScaleOps scalar index =
      .ok (index.map (JuliaLean.base.int.mul scalar)) := by
  let multiply := JuliaLean.base.int.mul scalar
  let mapOps : TupleMapOps Result I64 I64 Empty := {
    element := nativeEarlyScaleOps.multiply scalar
    selected := nativeEarlyScaleOps.selectedMap scalar
    applyIterateOther := nativeEarlyScaleOps.applyIterateOther }
  have mapped := tupleMapDispatch_ok mapOps multiply (by intros; rfl) index (by intros; rfl)
  have rankValue : (int (index.length : Int)).val = ((index.map multiply).length : Int) := by
    rw [List.length_map]
    exact wrapInt_of_inRange .i64 _ ⟨Int.le_trans (by decide) (Int.natCast_nonneg _), arity⟩
  have run : scaleCartesianLeftOpen nativeEarlyScaleOps scalar index =
      nativeEarlyScaleOps.construct (int (index.length : Int)) (.inl (index.map multiply)) := by
    unfold scaleCartesianLeftOpen
    cases index with
    | nil =>
      change (pure (Sum.inl []) >>= nativeEarlyScaleOps.construct (int 0) :
        Result CI) = nativeEarlyScaleOps.construct (int 0) (Sum.inl [])
      simp only [pure_bind]
    | cons head tail =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      change (tupleMapDispatch mapOps (head :: tail) >>=
        nativeEarlyScaleOps.construct (int ((head :: tail).length : Int))) = _
      simp only [mapped, Bind.bind, Except.bind]
  exact run.trans (constructNativeFields (int (index.length : Int)) (index.map multiply) rankValue)

private theorem scaleNative (scalar : I64) (index : CI) (arity : TupleArity index) :
    ∃ output : CI,
      scaleCartesianLeftOpen nativeEarlyScaleOps scalar index = .ok output ∧
      scaleCartesianRightOpen nativeEarlyScaleOps index scalar = .ok output ∧
      output.length = index.length ∧
      ∀ (position : Nat) (original : I64), index[position]? = some original →
        ∃ returned : I64, output[position]? = some returned ∧
          (returned.val - scalar.val * original.val) % (2 ^ 64 : Int) = 0 := by
  have left := scaleNativeLeft scalar index arity
  refine ⟨index.map (JuliaLean.base.int.mul scalar), left, left, List.length_map .., ?_⟩
  intro position original present
  refine ⟨JuliaLean.base.int.mul scalar original, ?_, ?_⟩
  · simp only [List.getElem?_map, present, Option.map_some]
  · rw [Models1Group6.Topic9Group19.bit_mul_val]
    exact wrapInt_sub_self_mod (scalar.val * original.val)

theorem NativeCartesianScaleConservationReasonable_proven :
    NativeCartesianScaleConservationReasonable := by
  intro scalar index _ arity
  exact scaleNative scalar index arity

theorem NativeCartesianScaleConservation_proven : NativeCartesianScaleConservation :=
  scaleNative

end JuliaLean.Proofs.base.multidimensional.Models2Group3
