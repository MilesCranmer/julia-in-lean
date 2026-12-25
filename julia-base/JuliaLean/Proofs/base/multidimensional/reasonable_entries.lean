import JuliaLean.Proofs.base.multidimensional.native_and_index_proofs
import JuliaLean.Proofs.base.multidimensional.coordinate_proofs
import JuliaLean.Proofs.base.multidimensional.atomic_linearization_certificate
import JuliaLean.Proofs.base.multidimensional.native_scale_certificate
import JuliaLean.Proofs.base.multidimensional.region_observation_proofs
import JuliaLean.Proofs.base.multidimensional.region_size_certificate
import JuliaLean.Proofs.base.multidimensional.region_axes_certificate
import JuliaLean.Proofs.base.multidimensional.sized_integer_certificate
import JuliaLean.Proofs.base.multidimensional.display_certificate
import JuliaLean.Proofs.base.multidimensional.native_dimension_proofs
import JuliaLean.Proofs.base.multidimensional.simd_observation_proofs
import JuliaLean.Proofs.base.multidimensional.prechecked_next_certificate
import JuliaLean.Proofs.base.multidimensional.partition_native_certificate
import JuliaLean.Proofs.base.multidimensional.partition_observation_certificate
import JuliaLean.Proofs.base.multidimensional.integer_assigned_certificate
import JuliaLean.Proofs.base.multidimensional.circshift_certificate
import JuliaLean.Proofs.base.multidimensional.index_rank_native_certificate
import JuliaLean.Proofs.base.multidimensional.overlap_native_certificate
import JuliaLean.Proofs.base.multidimensional.overlap_own_head_certificate
import JuliaLean.Proofs.base.multidimensional.circular_copy_certificate
import JuliaLean.Proofs.base.multidimensional.logical_array_certificate
import JuliaLean.Proofs.base.multidimensional.region_assigned_certificate
import JuliaLean.Proofs.base.multidimensional.region_offset_certificate
import JuliaLean.Proofs.base.multidimensional.region_conversion_certificate
import JuliaLean.Proofs.base.multidimensional.region_unit_conversion_certificate
import JuliaLean.Proofs.base.multidimensional.parent_match_certificate
import JuliaLean.Proofs.base.multidimensional.region_all_default_certificate
import JuliaLean.Proofs.base.multidimensional.region_all_observation_certificate
import JuliaLean.Proofs.base.multidimensional.region_equality_certificate
import JuliaLean.Proofs.base.multidimensional.region_membership_certificate
import JuliaLean.Proofs.base.multidimensional.predicate_contracts
import JuliaLean.Proofs.base.multidimensional.partition_dispatch_contracts
import JuliaLean.Proofs.base.multidimensional.index_overlap_contracts
import JuliaLean.Proofs.base.multidimensional.index_metadata_protocol_certificate
import JuliaLean.Proofs.base.multidimensional.index_metadata_values_certificate
import JuliaLean.Proofs.base.multidimensional.verified_witnesses
import JuliaLean.Proofs.base.multidimensional.region_show

namespace JuliaLean.Proofs.base.multidimensional

open JuliaLean.Registry

namespace Models2Group3
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.Reasonable

private theorem reasonableMembershipCoordinate {value : I64} (h : ReasonableJInt value) :
    -2147483648 ≤ value.val ∧ value.val ≤ 2147483648 := by
  change value.val.natAbs ≤ 2147483648 at h
  omega

theorem RangeMembershipConcreteGeometryReasonable_proven :
    RangeMembershipConcreteGeometryReasonable := by
  intro x range bounds valid arity
  obtain ⟨answer, ran, correct⟩ := membershipNativeGeometry x range valid arity
    (fun v mem => reasonableMembershipCoordinate (bounds.1.2 v mem))
    (fun v mem => reasonableMembershipCoordinate (bounds.2.1.2 v mem))
    (fun v mem => reasonableMembershipCoordinate (bounds.2.2.1.2 v mem))
    (reasonableMembershipCoordinate bounds.2.2.2.1).2
  rw [ran]
  exact correct

theorem AtomicWrapperObservationsReasonable_proven : AtomicWrapperObservationsReasonable :=
  AtomicWrapperObservationsReasonable_weaken AtomicWrapperObservations_proven

theorem IntegerConstructorObservationsReasonable_proven : IntegerConstructorObservationsReasonable :=
  IntegerConstructorObservationsReasonable_weaken IntegerConstructorObservations_proven

theorem UnitRegionCollectObservationsReasonable_proven : UnitRegionCollectObservationsReasonable :=
  UnitRegionCollectObservationsReasonable_weaken UnitRegionCollectObservations_proven

theorem RangeMembershipObservationsReasonable_proven : RangeMembershipObservationsReasonable :=
  RangeMembershipObservationsReasonable_weaken RangeMembershipObservations_proven

theorem RegionConversionObservations_proven : RegionConversionObservations :=
  regionConversionObservationsOfNative RegionConversionNativeCorrect_proven

theorem RegionConversionObservationsReasonable_proven : RegionConversionObservationsReasonable :=
  RegionConversionObservationsReasonable_weaken RegionConversionObservations_proven

theorem RegionUnitConversionObservations_proven : RegionUnitConversionObservations :=
  regionUnitConversionObservationsOfNative RegionUnitConversionNativeCorrect_proven

theorem RegionUnitConversionObservationsReasonable_proven : RegionUnitConversionObservationsReasonable :=
  RegionUnitConversionObservationsReasonable_weaken RegionUnitConversionObservations_proven

theorem RegionEqualityObservations_proven : RegionEqualityObservations :=
  regionEqualityObservations_ofAll RegionAllTupleTrace_proven

theorem RegionEqualityObservationsReasonable_proven : RegionEqualityObservationsReasonable :=
  RegionEqualityObservationsReasonable_weaken RegionEqualityObservations_proven

theorem RegionMembershipObservations_proven : RegionMembershipObservations :=
  regionMembershipObservations_ofAll RegionAllTupleTrace_proven

theorem RegionMembershipObservationsReasonable_proven : RegionMembershipObservationsReasonable :=
  RegionMembershipObservationsReasonable_weaken RegionMembershipObservations_proven

/-- The tuple entry uses the mixed body only for an unoverridden input that
contains a CartesianIndex. Its other dispatch paths each have a fixed trace. -/
theorem mixedTupleConstructorOfMixed (mixed : MixedConstructorObservations) :
    MixedTupleConstructorObservations := by
  intro W E I V O ops input world bounded
  simp only [constructMixedTupleOpen]
  generalize hValues : input.map (mixedConstructorInputValue (V := V)) = values
  have dispatch : (if mixedConstructorHasOpen values then
      (observeEarlyMixedOps ops).selectedVarargs input else none) =
      (if mixedConstructorHasOpen values then ops.selectedVarargs input else none).map
        (fun action => observeAccessAction action (.varargs input)) := by
    by_cases h : mixedConstructorHasOpen values <;> simp [h, observeEarlyMixedOps]
  rw [dispatch]
  cases selected : (if mixedConstructorHasOpen values then ops.selectedVarargs input else none) with
  | some action =>
      simp only [Option.map_some, accessRun, observeAccessAction, ExceptT.run_mk, StateT.run]
      cases ran : action.run.run world with
      | none => trivial
      | some pair => obtain ⟨reply, final⟩ := pair; rfl
  | none =>
      simp only [Option.map_none]
      let predicate : MixedConstructorArgument I → Bool
        | .cartesian _ => true
        | .integer _ => false
      have modelPredicate : (fun value =>
          constructMixedTupleOpen.match_1 (fun _ => Bool) value (fun _ => true) (fun _ => false)) =
          predicate := by
        funext value
        cases value <;> rfl
      have contractPredicate : (fun value =>
          MixedTupleConstructorObservations.match_1 I (fun _ => Bool) value
            (fun _ => true) (fun _ => false)) = predicate := by
        funext value
        cases value <;> rfl
      simp only [modelPredicate, contractPredicate]
      generalize containsIndex : input.any predicate = hasIndex
      cases hasIndex
      · simp only [Bool.false_eq_true, if_false]
        subst values
        cases input with
        | nil =>
            simp only [List.isEmpty_nil, if_true]
            exact ⟨rfl, rfl, rfl⟩
        | cons head tail =>
            cases head with
            | cartesian fields => simp [predicate] at containsIndex
            | integer value =>
                simp only [List.isEmpty_cons, Bool.false_eq_true, if_false, List.map_cons,
                  mixedConstructorInputValue, mixedConstructorFinish, mixedConstructorNativeFields,
                  observeEarlyMixedOps, accessRun, observeAccessAction, ExceptT.run_mk, StateT.run]
                cases ran : (ops.construct (.tuple (.integer value ::
                  tail.map mixedConstructorInputValue))).run.run world with
                | none => trivial
                | some pair => obtain ⟨reply, final⟩ := pair; rfl
      · exact mixed W E I V O ops input world bounded

private theorem mixedStoredFields {I V : Type} (values : List (MixedConstructorValue I V))
    (fields : CI) :
    mixedConstructorNativeFields values = some fields ↔
      values = fields.map MixedConstructorValue.native := by
  constructor
  · induction values generalizing fields with
    | nil =>
        intro found
        cases found
        rfl
    | cons value tail ih =>
        cases value <;> intro found <;> try cases found
        case native head =>
          change (mixedConstructorNativeFields tail).map (head :: ·) = some fields at found
          cases read : mixedConstructorNativeFields tail with
          | none => rw [read] at found; cases found
          | some rest =>
              rw [read] at found
              cases found
              exact congrArg (MixedConstructorValue.native head :: ·) (ih rest read)
  · intro eq
    subst values
    induction fields with
    | nil => rfl
    | cons head tail ih =>
        change (mixedConstructorNativeFields (tail.map MixedConstructorValue.native)).map
          (head :: ·) = some (head :: tail)
        rw [ih]
        rfl

private theorem mixedNativeOutputOfFields {I V : Type}
    (values : List (MixedConstructorValue I V)) (fields : CI) :
    mixedConstructorNativeFields values = some fields ↔
      EarlyMixedNativeOutput (.tuple values) fields := by
  rw [mixedStoredFields]
  constructor
  · intro same
    rw [same]
    refine ⟨List.length_map _, ?_⟩
    intro k field read
    simp [List.getElem?_map, read]
  · intro h
    apply List.ext_getElem?
    intro k
    rw [List.getElem?_map]
    cases read : fields[k]? with
    | none =>
        have beyond : fields.length ≤ k := List.getElem?_eq_none_iff.mp read
        exact List.getElem?_eq_none_iff.mpr (by rw [h.1]; exact beyond)
    | some field => exact h.2 k field read

private theorem mixedKnownConstructor {W E I V O : Type}
    (ops : MixedConstructionOps (AccessEffects W E) I V O)
    (value : MixedConstructorValue I V) (fields : CI)
    (known : EarlyMixedNativeOutput value fields) :
    mixedConstructorFinish ops value = pure (.inl fields) := by
  have tupleResult (xs : CI) : Models1Group5.constructTuple (xs.map (.integer .i64)) =
      .ok xs := Models1Group5.Topic9.rev7_construct_i64 xs
  cases value with
  | native field =>
      change fields = [field] at known
      rw [known]
      simp only [mixedConstructorFinish, Models1Group5.constructVarargs, cartesianVarargs]
      rw [show Models1Group5.constructTuple [.integer .i64 field] = .ok [field] from
        tupleResult [field]]
      rfl
  | cartesian coords =>
      change fields = coords at known
      rw [known]
      simp only [mixedConstructorFinish]
      rw [tupleResult]
      rfl
  | tuple values =>
      simp only [mixedConstructorFinish, (mixedNativeOutputOfFields values fields).mpr known, tupleResult]
      rfl
  | integer _ | other _ => cases known

private theorem mixedOpenConstructor {W E I V O : Type}
    (ops : MixedConstructionOps (AccessEffects W E) I V O) (value : MixedConstructorValue I V)
    (openResult : ¬ ∃ fields, EarlyMixedNativeOutput value fields) :
    mixedConstructorFinish ops value = ops.construct value := by
  cases value with
  | native field => exact False.elim (openResult ⟨[field], rfl⟩)
  | cartesian fields => exact False.elim (openResult ⟨fields, rfl⟩)
  | integer _ | other _ => rfl
  | tuple values =>
      simp only [mixedConstructorFinish]
      cases read : mixedConstructorNativeFields values with
      | none => rfl
      | some fields =>
          exact False.elim (openResult ⟨fields, (mixedNativeOutputOfFields values fields).mp read⟩)

/-- Final construction either retains all native coordinates or makes one
observed constructor call with the exact returned flatten value. -/
theorem mixedFinishObservation {W E I V O : Type}
    (ops : MixedConstructionOps (AccessEffects W E) I V O)
    (value : MixedConstructorValue I V) (world : W) :
    match accessRun (mixedConstructorFinish (observeEarlyMixedOps ops) value) (world, []) with
    | none => True
    | some (reply, (final, records)) =>
        AccessStateThread world final records ∧
        EarlyMixedFinishObservation value (earlyMixedConstructors (records.map fun r => r.2.2)) reply := by
  classical
  by_cases native : ∃ fields, EarlyMixedNativeOutput value fields
  · obtain ⟨fields, known⟩ := native
    rw [mixedKnownConstructor _ _ fields known]
    refine ⟨?_, Or.inl ⟨fields, known, rfl, rfl⟩⟩
    simp [AccessStateThread]
  · rw [mixedOpenConstructor _ _ native]
    simp only [observeEarlyMixedOps, accessRun, observeAccessAction, ExceptT.run_mk]
    cases run : (ops.construct value).run.run world with
    | none => trivial
    | some pair =>
        obtain ⟨result, final⟩ := pair
        exact ⟨dimensionStateThread_one world final _, Or.inr ⟨native, rfl⟩⟩

private theorem mixedObservedBindRun {E S Event A B : Type}
    (action : AccessEffects S E A) (event : AccessResult E A → Event)
    (next : A → AccessEffects (S × List (S × S × Event)) E B)
    (state : S) (records : List (S × S × Event)) :
    accessRun (observeAccessAction action event >>= next) (state, records) =
      match accessRun action state with
      | none => none
      | some (.error error, final) =>
          some (.error error, (final, records ++ [(state, final, event (.error error))]))
      | some (.ok value, final) =>
          accessRun (next value) (final, records ++ [(state, final, event (.ok value))]) := by
  simp only [accessRun, observeAccessAction, ExceptT.run, ExceptT.mk, Bind.bind,
    ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind]
  cases action state with
  | none => rfl
  | some pair =>
      obtain ⟨reply, _⟩ := pair
      cases reply with
      | error _ => rfl
      | ok reply => cases reply <;> rfl

/-- A selected flatten for the whole input receives the unchanged tuple,
and final construction uses that call's actual return. -/
theorem mixedRootFlattenObservation {W E I V O : Type}
    (ops : MixedConstructionOps (AccessEffects W E) I V O)
    (input : List (MixedConstructorArgument I)) (world : W)
    (action : AccessEffects W E (MixedConstructorValue I V))
    (openInput : mixedConstructorHasOpen (input.map (mixedConstructorInputValue (V := V))) = true)
    (selected : ops.selectedFlatten (input.map mixedConstructorInputValue) = some action) :
    match accessRun (constructMixedOpen (observeEarlyMixedOps ops) input) (world, []) with
    | none => True
    | some (reply, (final, records)) => EarlyMixedTerminal ops input world final reply records := by
  let values : List (MixedConstructorValue I V) := input.map mixedConstructorInputValue
  have depth : 0 < input.length := by
    cases input with
    | nil => cases openInput
    | cons _ _ => exact Nat.zero_lt_succ _
  have selectedObserved : (observeEarlyMixedOps ops).selectedFlatten values =
      some (observeAccessAction action (.flatten values)) := by
    change (ops.selectedFlatten values).map
      (fun f => observeAccessAction f (EarlyMixedEvent.flatten (O := O) values)) = _
    rw [show ops.selectedFlatten values = some action from selected]
    rfl
  have opened : mixedConstructorHasOpen values = true := openInput
  unfold constructMixedOpen
  dsimp only
  rw [show mixedConstructorHasOpen (input.map (mixedConstructorInputValue (V := V))) = true from opened]
  simp only [if_true]
  rw [show (observeEarlyMixedOps ops).selectedFlatten
    (input.map mixedConstructorInputValue) = _ from selectedObserved]
  simp only [mixedObservedBindRun, List.nil_append]
  cases actual : accessRun action world with
  | none => trivial
  | some pair =>
      obtain ⟨reply, middle⟩ := pair
      cases reply with
      | error error =>
          change EarlyMixedTerminal ops input world middle (.error error)
            [(world, middle, .flatten values (.error error))]
          refine ⟨dimensionStateThread_one _ _ _, ?_⟩
          simp [EarlyMixedTerminal, EarlyMixedSplatArguments, earlyMixedTupleCalls,
            earlyMixedFlattenCalls, earlyMixedSplats, earlyMixedConstructors, earlyMixedError,
            depth, values]
          exact ⟨0, depth, rfl, rfl⟩
      | ok value =>
          change (match accessRun (mixedConstructorFinish (observeEarlyMixedOps ops) value)
            (middle, [(world, middle, .flatten values (.ok value))]) with
            | none => True
            | some (result, (final, events)) => EarlyMixedTerminal ops input world final result events)
          classical
          by_cases known : ∃ fields, EarlyMixedNativeOutput value fields
          · obtain ⟨fields, native⟩ := known
            rw [mixedKnownConstructor _ _ fields native]
            change EarlyMixedTerminal ops input world middle (.ok (.inl fields))
              [(world, middle, .flatten values (.ok value))]
            refine ⟨dimensionStateThread_one _ _ _, ?_⟩
            simp [EarlyMixedTerminal, EarlyMixedSplatArguments, earlyMixedTupleCalls,
              earlyMixedFlattenCalls, earlyMixedSplats, earlyMixedConstructors, earlyMixedError,
              earlyMixedFlattenReturn, EarlyMixedFinishObservation, depth, values, native]
            exact ⟨0, depth, rfl, rfl⟩
          · rw [mixedOpenConstructor _ _ known]
            simp only [observeEarlyMixedOps, accessRun, observeAccessAction, ExceptT.run_mk]
            cases ran : (ops.construct value).run.run middle with
            | none => trivial
            | some pair =>
                obtain ⟨returned, final⟩ := pair
                let answer := accessResult returned
                change EarlyMixedTerminal ops input world final answer
                  [(world, middle, .flatten values (.ok value)), (middle, final, .construct value answer)]
                have state := dimensionStateThread_two world middle final
                  (EarlyMixedEvent.flatten (O := O) values (.ok value)) (.construct value answer)
                refine ⟨state, ?_⟩
                cases answer <;>
                  simp [EarlyMixedTerminal, EarlyMixedSplatArguments, earlyMixedTupleCalls,
                    earlyMixedFlattenCalls, earlyMixedSplats, earlyMixedConstructors, earlyMixedError,
                    earlyMixedFlattenReturn, EarlyMixedFinishObservation, depth, values, known]
                all_goals exact ⟨⟨0, depth, rfl, rfl⟩, fun fields has => known ⟨fields, has⟩⟩

/-- Empty flatten and a single native CartesianIndex perform no open calls. -/
theorem mixedNativeTrivialObservation {W E I V O : Type}
    (ops : MixedConstructionOps (AccessEffects W E) I V O) (world : W) :
    (match accessRun (constructMixedOpen (observeEarlyMixedOps ops) []) (world, []) with
      | none => True
      | some (reply, (final, records)) => EarlyMixedTerminal ops [] world final reply records) ∧
    ∀ fields : CI,
      match accessRun (constructMixedOpen (observeEarlyMixedOps ops) [.cartesian fields]) (world, []) with
      | none => True
      | some (reply, (final, records)) =>
          EarlyMixedTerminal ops [.cartesian fields] world final reply records := by
  constructor
  · have run : constructMixedOpen (observeEarlyMixedOps ops) [] =
        mixedConstructorFinish (observeEarlyMixedOps ops) (.tuple []) := by
      simp only [constructMixedOpen, List.map_nil, mixedConstructorHasOpen, List.any_nil,
        Bool.false_eq_true, if_false, flattenLoop.eq_def, mixedConstructorFlattenOps, pure_bind]
    rw [run, mixedKnownConstructor _ _ [] (by simp [EarlyMixedNativeOutput])]
    change EarlyMixedTerminal ops [] world world (.ok (.inl [])) []
    simp [EarlyMixedTerminal, AccessStateThread, earlyMixedTupleCalls, earlyMixedFlattenCalls,
      earlyMixedSplats, earlyMixedConstructors, EarlyMixedSplatArguments, earlyMixedError,
      earlyMixedFlattenReturn, EarlyMixedFinishObservation, EarlyMixedNativeOutput, earlyMixedIntegers]
  · intro fields
    let value : MixedConstructorValue I V := .tuple (fields.map MixedConstructorValue.native)
    have run : constructMixedOpen (observeEarlyMixedOps ops) [.cartesian fields] =
        mixedConstructorFinish (observeEarlyMixedOps ops) value := by
      simp only [constructMixedOpen, List.map_cons, List.map_nil, mixedConstructorInputValue,
        mixedConstructorHasOpen, List.any_cons, List.any_nil, Bool.false_or, Bool.false_eq_true,
        if_false, flattenLoop.eq_def, flattenSingleton, mixedConstructorFlattenOps,
        cartesianToTuple, pure_bind, value]
    have known : EarlyMixedNativeOutput value fields := by
      apply (mixedNativeOutputOfFields _ fields).mp
      exact (mixedStoredFields _ fields).mpr rfl
    rw [run, mixedKnownConstructor _ _ fields known]
    change EarlyMixedTerminal ops [.cartesian fields] world world (.ok (.inl fields)) []
    simp [EarlyMixedTerminal, AccessStateThread, earlyMixedTupleCalls, earlyMixedFlattenCalls,
      earlyMixedSplats, earlyMixedConstructors, EarlyMixedSplatArguments, earlyMixedError,
      earlyMixedFlattenReturn, EarlyMixedFinishObservation, earlyMixedTupleAt,
      earlyMixedIntegers, ← show value = .tuple (fields.map MixedConstructorValue.native) from rfl,
      known]

/-- A singleton Integer with no flatten override first calls Tuple, then
dispatches on its actual returned value. -/
theorem mixedIntegerSingletonObservation {W E I V O : Type}
    (ops : MixedConstructionOps (AccessEffects W E) I V O) (world : W) (integer : I)
    (selected : ops.selectedFlatten [.integer integer] = none) :
    match accessRun (constructMixedOpen (observeEarlyMixedOps ops) [.integer integer]) (world, []) with
    | none => True
    | some (reply, (final, records)) =>
        EarlyMixedTerminal ops [.integer integer] world final reply records := by
  have run : constructMixedOpen (observeEarlyMixedOps ops) [.integer integer] =
      (observeAccessAction (ops.integerTuple integer) (.integerTuple integer) >>=
        mixedConstructorFinish (observeEarlyMixedOps ops)) := by
    simp only [constructMixedOpen, List.map_cons, List.map_nil, mixedConstructorInputValue,
      mixedConstructorHasOpen, List.any_cons, Bool.true_or, if_true,
      flattenLoop.eq_def, flattenSingleton, mixedConstructorFlattenOps, observeEarlyMixedOps,
      selected, Option.map_none]
  rw [run, mixedObservedBindRun]
  simp only [List.nil_append]
  cases actual : accessRun (ops.integerTuple integer) world with
  | none => trivial
  | some pair =>
      obtain ⟨reply, middle⟩ := pair
      cases reply with
      | error error =>
          change EarlyMixedTerminal ops [.integer integer] world middle (.error error)
            [(world, middle, .integerTuple integer (.error error))]
          refine ⟨dimensionStateThread_one _ _ _, ?_⟩
          simp [EarlyMixedTerminal, EarlyMixedSplatArguments, earlyMixedTupleCalls,
            earlyMixedFlattenCalls, earlyMixedSplats, earlyMixedConstructors, earlyMixedError,
            earlyMixedIntegers]
      | ok value =>
          change (match accessRun (mixedConstructorFinish (observeEarlyMixedOps ops) value)
            (middle, [(world, middle, .integerTuple integer (.ok value))]) with
            | none => True
            | some (result, (final, records)) =>
                EarlyMixedTerminal ops [.integer integer] world final result records)
          classical
          by_cases known : ∃ fields, EarlyMixedNativeOutput value fields
          · obtain ⟨fields, native⟩ := known
            rw [mixedKnownConstructor _ _ fields native]
            change EarlyMixedTerminal ops [.integer integer] world middle (.ok (.inl fields))
              [(world, middle, .integerTuple integer (.ok value))]
            refine ⟨dimensionStateThread_one _ _ _, ?_⟩
            simp [EarlyMixedTerminal, EarlyMixedSplatArguments, earlyMixedTupleCalls,
              earlyMixedFlattenCalls, earlyMixedSplats, earlyMixedConstructors, earlyMixedError,
              earlyMixedIntegers, earlyMixedFlattenReturn, earlyMixedTupleAt,
              EarlyMixedFinishObservation, native]
          · rw [mixedOpenConstructor _ _ known]
            simp only [observeEarlyMixedOps, accessRun, observeAccessAction, ExceptT.run_mk]
            cases ran : (ops.construct value).run.run middle with
            | none => trivial
            | some pair =>
                obtain ⟨returned, final⟩ := pair
                let answer := accessResult returned
                change EarlyMixedTerminal ops [.integer integer] world final answer
                  [(world, middle, .integerTuple integer (.ok value)),
                    (middle, final, .construct value answer)]
                have state := dimensionStateThread_two world middle final
                  (EarlyMixedEvent.integerTuple (O := O) integer (.ok value)) (.construct value answer)
                have noFields (fields : CI) : ¬ EarlyMixedNativeOutput value fields :=
                  fun has => known ⟨fields, has⟩
                refine ⟨state, ?_⟩
                cases answer <;>
                  simp [EarlyMixedTerminal, EarlyMixedSplatArguments, earlyMixedTupleCalls,
                    earlyMixedFlattenCalls, earlyMixedSplats, earlyMixedConstructors, earlyMixedError,
                    earlyMixedIntegers, earlyMixedFlattenReturn, earlyMixedTupleAt,
                    EarlyMixedFinishObservation, noFields]

private theorem mixedTupleAtIntegerTail {I V O E : Type} (head : I)
    (tail : List (MixedConstructorArgument I))
    (reply : AccessResult E (MixedConstructorValue I V))
    (events : List (EarlyMixedEvent I V O E)) (position : Nat) :
    earlyMixedTupleAt (.integer head :: tail) (.integerTuple head reply :: events) (position + 1) =
      earlyMixedTupleAt tail events position := by
  unfold earlyMixedTupleAt
  rw [List.getElem?_cons_succ, List.take_succ_cons]
  cases tail[position]? with
  | none => rfl
  | some value =>
      cases value with
      | cartesian _ => rfl
      | integer _ =>
          simp only [earlyMixedIntegers, earlyMixedTupleCalls, List.filterMap_cons,
            List.length_cons, List.getElem?_cons_succ]

private theorem mixedTupleAtCartesianTail {I V O E : Type} (head : CI)
    (tail : List (MixedConstructorArgument I))
    (events : List (EarlyMixedEvent I V O E)) (position : Nat) :
    earlyMixedTupleAt (.cartesian head :: tail) events (position + 1) =
      earlyMixedTupleAt tail events position := by
  unfold earlyMixedTupleAt
  rw [List.getElem?_cons_succ, List.take_succ_cons]
  rfl

private theorem mixedTupleAtAfterLaterCalls {I V O E : Type}
    (input : List (MixedConstructorArgument I)) (events later : List (EarlyMixedEvent I V O E))
    (noConversions : earlyMixedTupleCalls later = []) (position : Nat) :
    earlyMixedTupleAt input (events ++ later) position = earlyMixedTupleAt input events position := by
  have projections : earlyMixedTupleCalls (events ++ later) = earlyMixedTupleCalls events := by
    rw [show earlyMixedTupleCalls (events ++ later) =
      earlyMixedTupleCalls events ++ earlyMixedTupleCalls later from List.filterMap_append]
    rw [noConversions, List.append_nil]
  unfold earlyMixedTupleAt
  rw [projections]

private theorem mixedSplatHeadPosition {I : Type}
    (head : MixedConstructorArgument I) (tail : List (MixedConstructorArgument I))
    (suffixLength count k : Nat) (delegated : Bool)
    (fits : k < count)
    (countFits : count ≤ if delegated then tail.length - suffixLength else tail.length - 1)
    (suffixFits : suffixLength ≤ tail.length) :
    (if delegated then (head :: tail).length - suffixLength - 1 - k
      else (head :: tail).length - 2 - k) =
      (if delegated then tail.length - suffixLength - 1 - k else tail.length - 2 - k) + 1 := by
  cases delegated <;> simp only [List.length_cons, Bool.false_eq_true, if_false, if_true] at * <;> omega

private inductive MixedHeadTrace :
    MixedConstructorArgument I → List (EarlyMixedEvent I V O E) →
      AccessResult E (MixedConstructorValue I V) → Prop
  | integer (value : I) (reply : AccessResult E (MixedConstructorValue I V)) :
      MixedHeadTrace (.integer value) [.integerTuple value reply] reply
  | cartesian (fields : CI) :
      MixedHeadTrace (.cartesian fields) [] (.ok (.tuple (fields.map .native)))

private inductive MixedFlattenTrace {I V O E : Type}
    (tuple iterate : MixedConstructorValue I V) :
    List (MixedConstructorArgument I) → List (EarlyMixedEvent I V O E) →
      AccessResult E (MixedConstructorValue I V) → Prop
  | empty : MixedFlattenTrace tuple iterate [] [] (.ok (.tuple []))
  | single {head events reply} (call : MixedHeadTrace head events reply) :
      MixedFlattenTrace tuple iterate [head] events reply
  | headError {head events error} (tail : List (MixedConstructorArgument I))
      (call : MixedHeadTrace head events (.error error)) :
      MixedFlattenTrace tuple iterate (head :: tail) events (.error error)
  | delegate (tail : List (MixedConstructorArgument I)) (reply : AccessResult E (MixedConstructorValue I V))
      (nonempty : tail ≠ []) :
      MixedFlattenTrace tuple iterate tail [.flatten (tail.map mixedConstructorInputValue) reply] reply
  | tailError {head tail first events after error}
      (call : MixedHeadTrace head events (.ok first))
      (continued : MixedFlattenTrace tuple iterate tail after (.error error)) :
      MixedFlattenTrace tuple iterate (head :: tail) (events ++ after) (.error error)
  | splat {head next tail first last events after}
      (call : MixedHeadTrace head events (.ok first))
      (continued : MixedFlattenTrace tuple iterate (next :: tail) after (.ok last))
      (reply : AccessResult E (MixedConstructorValue I V)) :
      MixedFlattenTrace tuple iterate (head :: next :: tail)
        (events ++ after ++ [.splat iterate [tuple, first, last] reply]) reply

private theorem mixedAccessBindRun {E S A B : Type}
    (action : AccessEffects S E A) (next : A → AccessEffects S E B) (state : S) :
    accessRun (action >>= next) state =
      match accessRun action state with
      | none => none
      | some (.error error, final) => some (.error error, final)
      | some (.ok value, final) => accessRun (next value) final := by
  simp only [accessRun, ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind,
    ExceptT.bindCont, StateT.bind, Option.bind]
  cases action state with
  | none => rfl
  | some pair =>
      obtain ⟨reply, _⟩ := pair
      cases reply with
      | error _ => rfl
      | ok reply => cases reply <;> rfl

private theorem mixedAccessObserveRun {E S Event A : Type}
    (action : AccessEffects S E A) (event : AccessResult E A → Event)
    (state : S) (records : List (S × S × Event)) :
    accessRun (observeAccessAction action event) (state, records) =
      (accessRun action state).map (fun (reply, final) =>
        (reply, (final, records ++ [(state, final, event reply)]))) := by
  simp only [accessRun, observeAccessAction, ExceptT.run, ExceptT.mk]
  cases action state <;> rfl

private theorem mixedHeadTrace {W E I V O : Type}
    (ops : MixedConstructionOps (AccessEffects W E) I V O)
    (head : MixedConstructorArgument I) (initial final : W)
    (past records : List (W × W × EarlyMixedEvent I V O E))
    (reply : AccessResult E (MixedConstructorValue I V))
    (ran : accessRun ((mixedConstructorFlattenOps (observeEarlyMixedOps ops)).tupleConstructor
      (mixedConstructorInputValue head)) (initial, past) = some (reply, (final, records))) :
    ∃ fresh, records = past ++ fresh ∧ AccessStateThread initial final fresh ∧
      MixedHeadTrace head (fresh.map fun r => r.2.2) reply := by
  cases head with
  | cartesian fields =>
      change some ((Except.ok (.tuple (fields.map .native)) :
        AccessResult E (MixedConstructorValue I V)), (initial, past)) = _ at ran
      cases ran
      refine ⟨[], by simp, ?_, .cartesian fields⟩
      simp [AccessStateThread]
  | integer value =>
      change accessRun (observeAccessAction (ops.integerTuple value) (.integerTuple value))
        (initial, past) = _ at ran
      rw [mixedAccessObserveRun] at ran
      cases actual : accessRun (ops.integerTuple value) initial with
      | none => rw [actual] at ran; cases ran
      | some pair =>
          obtain ⟨result, middle⟩ := pair
          rw [actual] at ran
          cases ran
          exact ⟨_, rfl, dimensionStateThread_one _ _ _, .integer value _⟩

private theorem mixedStateCons {S Event : Type}
    (initial middle final : S) (event : Event) (records : List (S × S × Event))
    (thread : AccessStateThread middle final records) :
    AccessStateThread initial final ((initial, middle, event) :: records) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro record last
    cases records with
    | nil =>
        have same : (initial, middle, event) = record := Option.some.inj last
        subst record
        exact thread.1
    | cons _ _ => exact thread.2.1 record last
  · intro k left right leftAt rightAt
    cases k with
    | zero =>
        have same : (initial, middle, event) = left := Option.some.inj leftAt
        subst left
        cases records with
        | nil => cases rightAt
        | cons next _ =>
            have same : next = right := Option.some.inj rightAt
            subst right
            exact thread.1.symm
    | succ k => exact thread.2.2 k left right leftAt rightAt

private theorem mixedStateAppend {S Event : Type}
    (initial middle final : S) (before after : List (S × S × Event))
    (first : AccessStateThread initial middle before)
    (second : AccessStateThread middle final after) :
    AccessStateThread initial final (before ++ after) := by
  induction before generalizing initial with
  | nil =>
      have same : middle = initial := first.1
      subst initial
      exact second
  | cons head rest ih =>
      obtain ⟨start, next, event⟩ := head
      have same : start = initial := first.1
      subst start
      apply mixedStateCons initial next final event
      apply ih next
      refine ⟨?_, ?_, ?_⟩
      · cases rest with
        | nil => exact first.2.1 (initial, next, event) rfl
        | cons head tail => exact (first.2.2 0 (initial, next, event) head rfl rfl).symm
      · intro record last
        have nonempty : rest ≠ [] := by intro h; simp [h] at last
        apply first.2.1
        rw [List.getLast?_cons_of_ne_nil nonempty]
        exact last
      · intro k left right leftAt rightAt
        exact first.2.2 (k + 1) left right leftAt rightAt

private theorem mixedFlattenBodyTrace {W E I V O : Type}
    (ops : MixedConstructionOps (AccessEffects W E) I V O)
    (input : List (MixedConstructorArgument I)) (initial final : W)
    (prior records : List (W × W × EarlyMixedEvent I V O E))
    (reply : AccessResult E (MixedConstructorValue I V))
    (ran : accessRun (flattenLoop (mixedConstructorFlattenOps (observeEarlyMixedOps ops))
      (input.map mixedConstructorInputValue)) (initial, prior) = some (reply, (final, records))) :
    ∃ fresh, records = prior ++ fresh ∧ AccessStateThread initial final fresh ∧
      MixedFlattenTrace ops.coreTuple ops.baseIterate input (fresh.map fun r => r.2.2) reply := by
  let observed := mixedConstructorFlattenOps (observeEarlyMixedOps ops)
  induction input generalizing initial final prior records reply with
  | nil =>
      simp only [List.map_nil, flattenLoop.eq_def] at ran
      change some ((.ok (.tuple []) : AccessResult E (MixedConstructorValue I V)),
        (initial, prior)) = _ at ran
      cases ran
      exact ⟨[], by simp, by simp [AccessStateThread], .empty⟩
  | cons head tail ih =>
      let convert := observed.tupleConstructor (mixedConstructorInputValue head)
      cases tail with
      | nil =>
          simp only [List.map_cons, List.map_nil, flattenLoop.eq_def, flattenSingleton] at ran
          obtain ⟨fresh, recorded, state, converted⟩ :=
            mixedHeadTrace ops head initial final prior records reply ran
          exact ⟨fresh, recorded, state, .single converted⟩
      | cons next rest =>
          let tail := next :: rest
          let values := tail.map (mixedConstructorInputValue (V := V))
          let recurse : AccessEffects (W × List (W × W × EarlyMixedEvent I V O E)) E
              (MixedConstructorValue I V) :=
            match observed.recursiveExtension values with
            | some action => action
            | none => flattenLoop observed values
          let splat := fun first last => observed.applyIterate observed.baseIterate
            [observed.coreTuple, first, last]
          have body : flattenLoop observed (mixedConstructorInputValue head :: values) =
              (convert >>= fun first => recurse >>= splat first) := by
            rw [flattenLoop.eq_def]
            dsimp only [tail, values, convert, recurse, splat]
            simp only [List.map_cons]
            congr 1
            funext first
            cases observed.recursiveExtension
              (mixedConstructorInputValue next :: rest.map mixedConstructorInputValue) <;> rfl
          change accessRun (flattenLoop observed (mixedConstructorInputValue head :: values))
            (initial, prior) = _ at ran
          rw [body, mixedAccessBindRun] at ran
          cases headRun : accessRun convert (initial, prior) with
          | none => rw [headRun] at ran; cases ran
          | some pair =>
              obtain ⟨headReply, middle, afterHead⟩ := pair
              obtain ⟨headCalls, headEvents, headState, headTrace⟩ :=
                mixedHeadTrace ops head initial middle prior afterHead headReply headRun
              cases headReply with
              | error error =>
                  rw [headRun] at ran
                  cases ran
                  exact ⟨headCalls, headEvents, headState, .headError tail headTrace⟩
              | ok first =>
                  rw [headRun] at ran
                  change accessRun (recurse >>= splat first) (middle, afterHead) = _ at ran
                  rw [mixedAccessBindRun] at ran
                  cases tailRun : accessRun recurse (middle, afterHead) with
                  | none => rw [tailRun] at ran; cases ran
                  | some pair =>
                      obtain ⟨tailReply, afterWorld, afterTail⟩ := pair
                      have observedTail : ∃ fresh, afterTail = afterHead ++ fresh ∧
                          AccessStateThread middle afterWorld fresh ∧
                          MixedFlattenTrace ops.coreTuple ops.baseIterate tail
                            (fresh.map fun r => r.2.2) tailReply := by
                        let selected := if mixedConstructorHasOpen values then
                          ops.selectedFlatten values else none
                        have dispatch : observed.recursiveExtension values =
                            selected.map (fun action => observeAccessAction action
                              (EarlyMixedEvent.flatten (O := O) values)) := by
                          by_cases choose : mixedConstructorHasOpen values <;>
                            simp [observed, mixedConstructorFlattenOps, observeEarlyMixedOps, selected, choose]
                        have resolved : accessRun
                            (match selected.map (fun action => observeAccessAction action
                              (EarlyMixedEvent.flatten (O := O) values)) with
                             | some action => action
                             | none => flattenLoop observed values) (middle, afterHead) =
                            some (tailReply, (afterWorld, afterTail)) := by
                          simpa only [recurse, dispatch] using tailRun
                        cases chosen : selected with
                        | none =>
                            simp only [chosen, Option.map_none] at resolved
                            exact ih middle afterWorld afterHead afterTail tailReply resolved
                        | some action =>
                            simp only [chosen, Option.map_some, mixedAccessObserveRun] at resolved
                            cases actual : accessRun action middle with
                            | none => rw [actual] at resolved; cases resolved
                            | some pair =>
                                obtain ⟨result, world⟩ := pair
                                rw [actual] at resolved
                                cases resolved
                                exact ⟨_, rfl, dimensionStateThread_one _ _ _,
                                  .delegate tail _ (List.cons_ne_nil next rest)⟩
                      obtain ⟨tailCalls, tailEvents, tailState, tailTrace⟩ := observedTail
                      have together := mixedStateAppend _ _ _ _ _ headState tailState
                      rw [tailRun] at ran
                      cases tailReply with
                      | error error =>
                          cases ran
                          refine ⟨headCalls ++ tailCalls, by rw [tailEvents, headEvents, List.append_assoc],
                            together, ?_⟩
                          rw [List.map_append]
                          exact .tailError headTrace tailTrace
                      | ok last =>
                          change accessRun (observeAccessAction
                            (ops.applyIterate ops.baseIterate [ops.coreTuple, first, last])
                            (.splat ops.baseIterate [ops.coreTuple, first, last]))
                            (afterWorld, afterTail) = _ at ran
                          rw [mixedAccessObserveRun] at ran
                          cases actual : accessRun
                              (ops.applyIterate ops.baseIterate [ops.coreTuple, first, last]) afterWorld with
                          | none => rw [actual] at ran; cases ran
                          | some pair =>
                              obtain ⟨result, world⟩ := pair
                              rw [actual] at ran
                              cases ran
                              refine ⟨(headCalls ++ tailCalls) ++
                                [(afterWorld, final, .splat ops.baseIterate [ops.coreTuple, first, last] reply)],
                                ?_, mixedStateAppend _ _ _ _ _ together (dimensionStateThread_one _ _ _), ?_⟩
                              · rw [tailEvents, headEvents]
                                simp only [List.append_assoc]
                              · rw [List.map_append, List.map_append]
                                exact .splat headTrace tailTrace _

private def MixedTraceLayout {I V O E : Type} (input : List (MixedConstructorArgument I))
    (events : List (EarlyMixedEvent I V O E)) : Prop :=
  let tuples := earlyMixedTupleCalls events
  let selected := earlyMixedFlattenCalls events
  let splats := earlyMixedSplats events
  (tuples.map Prod.fst).IsPrefix (earlyMixedIntegers input) ∧
  selected.length ≤ 1 ∧ earlyMixedConstructors events = [] ∧
  events = (tuples.map fun call => .integerTuple call.1 call.2) ++
    (selected.map fun call => .flatten call.1 call.2) ++
    (splats.map fun call => .splat call.1 call.2.1 call.2.2) ∧
  ∀ suffix reply, selected = [(suffix, reply)] →
    ∃ depth, depth < input.length ∧ suffix = (input.map mixedConstructorInputValue).drop depth ∧
      tuples.map Prod.fst = earlyMixedIntegers (input.take depth)

private theorem mixedLayoutPrepend {I V O E : Type}
    {head : MixedConstructorArgument I} {headCalls events : List (EarlyMixedEvent I V O E)}
    {reply : AccessResult E (MixedConstructorValue I V)}
    (call : MixedHeadTrace head headCalls reply) (tail : List (MixedConstructorArgument I))
    (h : MixedTraceLayout tail events) : MixedTraceLayout (head :: tail) (headCalls ++ events) := by
  obtain ⟨prefixOf, depthLimit, noConstruct, order, suffix⟩ := h
  cases call with
  | integer value reply =>
      refine ⟨List.cons_prefix_cons.mpr ⟨rfl, prefixOf⟩, depthLimit, noConstruct,
        congrArg (EarlyMixedEvent.integerTuple value reply :: ·) order, ?_⟩
      intro args returned selected
      obtain ⟨depth, inTail, atDepth, calls⟩ := suffix args returned selected
      refine ⟨depth + 1, Nat.succ_lt_succ inTail, atDepth, ?_⟩
      exact congrArg (value :: ·) calls
  | cartesian fields =>
      refine ⟨prefixOf, depthLimit, noConstruct, order, ?_⟩
      intro args returned selected
      obtain ⟨depth, inTail, atDepth, calls⟩ := suffix args returned selected
      exact ⟨depth + 1, Nat.succ_lt_succ inTail, atDepth, calls⟩

private theorem mixedLayoutAppendSplat {I V O E : Type}
    (input : List (MixedConstructorArgument I)) (events : List (EarlyMixedEvent I V O E))
    (iterate : MixedConstructorValue I V) (args : List (MixedConstructorValue I V))
    (reply : AccessResult E (MixedConstructorValue I V)) (h : MixedTraceLayout input events) :
    MixedTraceLayout input (events ++ [.splat iterate args reply]) := by
  unfold MixedTraceLayout
  simp only [earlyMixedTupleCalls, earlyMixedFlattenCalls, earlyMixedSplats, earlyMixedConstructors,
    List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.append_nil,
    List.map_append, List.map_cons, List.map_nil]
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
  simpa only [earlyMixedTupleCalls, earlyMixedFlattenCalls, earlyMixedSplats, List.append_assoc] using
    congrArg (· ++ [EarlyMixedEvent.splat iterate args reply]) h.2.2.2.1

private theorem mixedTraceLayout {I V O E : Type}
    {tuple iterate : MixedConstructorValue I V} {input : List (MixedConstructorArgument I)}
    {events : List (EarlyMixedEvent I V O E)} {reply : AccessResult E (MixedConstructorValue I V)}
    (trace : MixedFlattenTrace tuple iterate input events reply) :
    MixedTraceLayout input events := by
  induction trace with
  | empty =>
      simp [MixedTraceLayout, earlyMixedTupleCalls, earlyMixedFlattenCalls, earlyMixedSplats,
        earlyMixedConstructors, earlyMixedIntegers]
  | single call =>
      cases call <;> simp [MixedTraceLayout, earlyMixedTupleCalls, earlyMixedFlattenCalls,
        earlyMixedSplats, earlyMixedConstructors, earlyMixedIntegers]
  | headError tail call =>
      cases call
      simp [MixedTraceLayout, earlyMixedTupleCalls, earlyMixedFlattenCalls, earlyMixedSplats,
        earlyMixedConstructors, earlyMixedIntegers]
  | delegate tail reply nonempty =>
      simp [MixedTraceLayout, earlyMixedTupleCalls, earlyMixedFlattenCalls, earlyMixedSplats,
        earlyMixedConstructors]
      refine ⟨0, List.length_pos_iff.mpr nonempty, rfl, rfl⟩
  | tailError call _ ih => exact mixedLayoutPrepend call _ ih
  | splat call _ result ih => exact mixedLayoutAppendSplat _ _ _ _ result (mixedLayoutPrepend call _ ih)

private theorem mixedHeadClean {I V O E : Type}
    {head : MixedConstructorArgument I} {events : List (EarlyMixedEvent I V O E)}
    {value : MixedConstructorValue I V}
    (call : MixedHeadTrace head events (.ok value)) :
    ∀ event ∈ events, earlyMixedError event = none := by
  cases call <;> simp [earlyMixedError]

private theorem mixedTraceErrors {I V O E : Type}
    {tuple iterate : MixedConstructorValue I V} {input : List (MixedConstructorArgument I)}
    {events : List (EarlyMixedEvent I V O E)} {reply : AccessResult E (MixedConstructorValue I V)}
    (trace : MixedFlattenTrace tuple iterate input events reply) :
    (∀ event ∈ events, ∀ error, earlyMixedError event = some error →
      events.getLast? = some event ∧ reply = .error error) ∧
    match reply with
    | .ok _ => ∀ event ∈ events, earlyMixedError event = none
    | .error error => ∃ event, events.getLast? = some event ∧ earlyMixedError event = some error := by
  induction trace with
  | empty => simp
  | @single head events actual call =>
      cases actual <;> cases call <;> simp [earlyMixedError]
  | headError tail call => cases call; simp [earlyMixedError]
  | delegate tail reply nonempty => cases reply <;> simp [earlyMixedError]
  | @tailError head tail first headEvents tailEvents error call continued ih =>
      obtain ⟨last, atEnd, failed⟩ := ih.2
      have ended : (headEvents ++ tailEvents).getLast? = some last := by
        rw [List.getLast?_append, atEnd]
        rfl
      refine ⟨?_, last, ended, failed⟩
      intro event member error received
      rcases List.mem_append.mp member with head | tail
      · rw [mixedHeadClean call event head] at received
        cases received
      · obtain ⟨same, result⟩ := ih.1 event tail error received
        exact ⟨ended.trans (atEnd.symm.trans same), result⟩
  | @splat head next tail first last headEvents tailEvents call continued reply ih =>
      have before := ih.2
      have ended : (headEvents ++ tailEvents ++
          [EarlyMixedEvent.splat iterate [tuple, first, last] reply]).getLast? =
          some (.splat iterate [tuple, first, last] reply) := List.getLast?_concat
      refine ⟨?_, ?_⟩
      · intro event member error failed
        rcases List.mem_append.mp member with member | member
        · rcases List.mem_append.mp member with head | tail
          · rw [mixedHeadClean call event head] at failed
            cases failed
          · rw [before event tail] at failed
            cases failed
        · obtain rfl := List.mem_singleton.mp member
          refine ⟨ended, ?_⟩
          cases reply with
          | ok value => cases failed
          | error err => exact congrArg Except.error (Option.some.inj failed)
      · cases reply with
        | ok result =>
            intro event member
            rcases List.mem_append.mp member with member | member
            · exact (List.mem_append.mp member).elim (mixedHeadClean call event) (before event)
            · obtain rfl := List.mem_singleton.mp member
              rfl
        | error err => exact ⟨_, List.getLast?_concat, rfl⟩

private def MixedSuccessCount {I V O E : Type}
    (input : List (MixedConstructorArgument I)) (events : List (EarlyMixedEvent I V O E)) : Prop :=
  let count := (earlyMixedSplats events).length
  match earlyMixedFlattenCalls events with
  | [] => (earlyMixedTupleCalls events).map Prod.fst = earlyMixedIntegers input ∧
      count = input.length - 1
  | [(suffix, _)] => count = input.length - suffix.length
  | _ => False

private def MixedTraceCount {I V O E : Type}
    (input : List (MixedConstructorArgument I)) (events : List (EarlyMixedEvent I V O E))
    (reply : AccessResult E (MixedConstructorValue I V)) : Prop :=
  let selected := earlyMixedFlattenCalls events
  let count := (earlyMixedSplats events).length
  count ≤ input.length - 1 ∧
  (∀ suffix result, selected = [(suffix, result)] → count ≤ input.length - suffix.length) ∧
  match reply with
  | .error _ => True
  | .ok _ => MixedSuccessCount input events

private theorem mixedTraceCounts {I V O E : Type}
    {tuple iterate : MixedConstructorValue I V} {input : List (MixedConstructorArgument I)}
    {events : List (EarlyMixedEvent I V O E)} {reply : AccessResult E (MixedConstructorValue I V)}
    (trace : MixedFlattenTrace tuple iterate input events reply) :
    MixedTraceCount input events reply := by
  induction trace with
  | empty =>
      simp [MixedTraceCount, MixedSuccessCount, earlyMixedFlattenCalls, earlyMixedSplats,
        earlyMixedTupleCalls, earlyMixedIntegers]
  | @single head events actual call =>
      cases actual <;> cases call <;>
        simp [MixedTraceCount, MixedSuccessCount, earlyMixedFlattenCalls, earlyMixedSplats,
          earlyMixedTupleCalls, earlyMixedIntegers]
  | headError tail call =>
      cases call
      simp [MixedTraceCount, earlyMixedFlattenCalls, earlyMixedSplats]
  | delegate tail reply nonempty =>
      cases reply <;> simp [MixedTraceCount, MixedSuccessCount, earlyMixedFlattenCalls, earlyMixedSplats]
  | @tailError head tail first headEvents tailEvents error call continued ih =>
      have count := ih.1
      have selected := ih.2.1
      cases call <;>
        refine ⟨Nat.le_trans count (by simp only [List.length_cons]; omega), ?_, trivial⟩ <;>
        intro suffix returned actual <;>
        exact Nat.le_trans (selected suffix returned actual) (by simp only [List.length_cons]; omega)
  | @splat head next tail first last headEvents tailEvents call continued reply ih =>
      have bounds := ih.1
      have aligned := ih.2.1
      let calls := earlyMixedFlattenCalls tailEvents
      have selectedBounds : calls.length ≤ 1 := (mixedTraceLayout continued).2.1
      have count (suffix : List (MixedConstructorValue I V)) (returned : AccessResult E (MixedConstructorValue I V))
          (selected : calls = [(suffix, returned)]) :
          (earlyMixedSplats tailEvents).length = (next :: tail).length - suffix.length := by
        have success : MixedSuccessCount (next :: tail) tailEvents := ih.2.2
        unfold MixedSuccessCount at success
        rw [show earlyMixedFlattenCalls tailEvents = _ from selected] at success
        exact success
      have nonempty (suffix : List (MixedConstructorValue I V)) (returned : AccessResult E (MixedConstructorValue I V))
          (selected : calls = [(suffix, returned)]) : suffix.length ≤ (next :: tail).length := by
        obtain ⟨depth, _, eq, _⟩ := (mixedTraceLayout continued).2.2.2.2 suffix returned selected
        rw [eq, List.length_drop, List.length_map]
        omega
      have noOverride (selected : calls = []) :
          (earlyMixedTupleCalls tailEvents).map Prod.fst = earlyMixedIntegers (next :: tail) ∧
            (earlyMixedSplats tailEvents).length = tail.length := by
        have success : MixedSuccessCount (next :: tail) tailEvents := ih.2.2
        unfold MixedSuccessCount at success
        rw [show earlyMixedFlattenCalls tailEvents = [] from selected] at success
        simpa using success
      cases call <;>
        simp only [MixedTraceCount, earlyMixedSplats, earlyMixedFlattenCalls, earlyMixedTupleCalls,
          List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.nil_append, List.append_nil,
          List.length_append, List.length_cons, List.length_nil, List.map_cons, List.cons_append] <;>
        refine ⟨?_, ?_, ?_⟩
      all_goals try
        first
        | (change (earlyMixedSplats tailEvents).length + 1 ≤ _; simp only [List.length_cons] at bounds ⊢; omega)
        | (intro suffix returned actual
           have fit := aligned suffix returned actual
           have len := nonempty suffix returned actual
           change (earlyMixedSplats tailEvents).length + 1 ≤ _
           simp only [List.length_cons] at fit len ⊢
           omega)
      all_goals
        cases reply with
        | error _ => trivial
        | ok result =>
            simp only [MixedSuccessCount, earlyMixedSplats, earlyMixedFlattenCalls, earlyMixedTupleCalls,
              List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.nil_append,
              List.append_nil, List.length_append, List.length_cons, List.length_nil,
              List.map_cons, List.cons_append]
            cases selected : calls with
            | nil =>
                have h := noOverride selected
                have eq : earlyMixedFlattenCalls tailEvents = [] := selected
                simp only [earlyMixedFlattenCalls] at eq
                simp only [eq]
                constructor
                · first | exact congrArg (_ :: ·) h.1 | exact h.1
                · exact congrArg (· + 1) h.2
            | cons pair remaining =>
                obtain ⟨suffix, returned⟩ := pair
                have alone : remaining = [] := by
                  rw [selected] at selectedBounds
                  simpa using selectedBounds
                subst remaining
                have eq : earlyMixedFlattenCalls tailEvents = [(suffix, returned)] := selected
                simp only [earlyMixedFlattenCalls] at eq
                simp only [eq]
                have ran := count suffix returned selected
                have len := nonempty suffix returned selected
                change (earlyMixedSplats tailEvents).length + 1 = _
                simp only [List.length_cons] at ran len ⊢
                omega

private theorem mixedHeadProjections {I V O E : Type}
    {head : MixedConstructorArgument I} {calls : List (EarlyMixedEvent I V O E)}
    {value : MixedConstructorValue I V}
    (ran : MixedHeadTrace head calls (.ok value)) (tail : List (MixedConstructorArgument I))
    (events : List (EarlyMixedEvent I V O E)) :
    earlyMixedFlattenCalls (calls ++ events) = earlyMixedFlattenCalls events ∧
    earlyMixedSplats (calls ++ events) = earlyMixedSplats events ∧
    earlyMixedTupleAt (head :: tail) (calls ++ events) 0 = some value ∧
    ∀ k, earlyMixedTupleAt (head :: tail) (calls ++ events) (k + 1) =
      earlyMixedTupleAt tail events k := by
  cases ran with
  | integer integer _ => exact ⟨rfl, rfl, rfl, mixedTupleAtIntegerTail integer tail _ events⟩
  | cartesian fields => exact ⟨rfl, rfl, rfl, mixedTupleAtCartesianTail fields tail events⟩

private theorem mixedLastFlattenReturn {I V O E : Type}
    {tuple iterate : MixedConstructorValue I V} {input : List (MixedConstructorArgument I)}
    {events : List (EarlyMixedEvent I V O E)} {value : MixedConstructorValue I V}
    (trace : MixedFlattenTrace tuple iterate input events (.ok value)) :
    earlyMixedFlattenReturn input events = some value := by
  cases trace with
  | empty => rfl
  | single call => cases call <;> rfl
  | delegate _ _ _ => rfl
  | @splat head next tail first last headEvents tailEvents call continued reply =>
      simp [earlyMixedFlattenReturn, earlyMixedSplats, List.filterMap_append, List.getLast?_append]

private theorem mixedSplatAppend {I V O E : Type} (events : List (EarlyMixedEvent I V O E))
    (iterator : MixedConstructorValue I V) (args : List (MixedConstructorValue I V))
    (reply : AccessResult E (MixedConstructorValue I V)) :
    earlyMixedFlattenCalls (events ++ [.splat iterator args reply]) = earlyMixedFlattenCalls events ∧
    earlyMixedSplats (events ++ [.splat iterator args reply]) =
      earlyMixedSplats events ++ [(iterator, args, reply)] ∧
    earlyMixedTupleCalls [.splat (O := O) iterator args reply] = [] := by
  simp [earlyMixedFlattenCalls, earlyMixedSplats, earlyMixedTupleCalls, List.filterMap_append]

private theorem mixedLiftSplatHead {I V O E : Type}
    (head : MixedConstructorArgument I) (tail : List (MixedConstructorArgument I))
    (events : List (EarlyMixedEvent I V O E))
    (selected : List (List (MixedConstructorValue I V) × AccessResult E (MixedConstructorValue I V)))
    (k : Nat) (inside : k < (earlyMixedSplats events).length)
    (noOverride : selected = [] → (earlyMixedSplats events).length ≤ tail.length - 1)
    (delegated : ∀ suffix result, selected = [(suffix, result)] →
      (earlyMixedSplats events).length ≤ tail.length - suffix.length)
    (atMostOne : selected.length ≤ 1) :
    (if selected.isEmpty then (head :: tail).length - 2 - k
      else (head :: tail).length -
        (match selected with | [(suffix, _)] => suffix.length | _ => 0) - 1 - k) =
    (if selected.isEmpty then tail.length - 2 - k
      else tail.length -
        (match selected with | [(suffix, _)] => suffix.length | _ => 0) - 1 - k) + 1 := by
  cases selected with
  | nil =>
      exact mixedSplatHeadPosition head tail 0 _ k false inside (noOverride rfl) (Nat.zero_le _)
  | cons entry remaining =>
      obtain ⟨suffix, result⟩ := entry
      have one : remaining = [] := by simpa using atMostOne
      subst remaining
      have count := delegated suffix result rfl
      exact mixedSplatHeadPosition head tail suffix.length _ k true inside count (by omega)

private theorem mixedPrependSplatArguments {I V O E W : Type}
    (ops : MixedConstructionOps (AccessEffects W E) I V O)
    {head : MixedConstructorArgument I} {headEvents : List (EarlyMixedEvent I V O E)}
    {first : MixedConstructorValue I V}
    (converted : MixedHeadTrace head headEvents (.ok first))
    {tail : List (MixedConstructorArgument I)} {events : List (EarlyMixedEvent I V O E)}
    {reply : AccessResult E (MixedConstructorValue I V)}
    (body : MixedFlattenTrace ops.coreTuple ops.baseIterate tail events reply)
    (args : EarlyMixedSplatArguments ops tail events) :
    EarlyMixedSplatArguments ops (head :: tail) (headEvents ++ events) := by
  obtain ⟨selected, splats, _, shifted⟩ := mixedHeadProjections converted tail events
  have count := mixedTraceCounts body
  have limit := (mixedTraceLayout body).2.1
  unfold EarlyMixedSplatArguments at args ⊢
  dsimp only at args ⊢
  rw [selected, splats]
  intro k iterator operands returned index
  have inside := (List.getElem?_eq_some_iff.mp index).1
  obtain ⟨value, last, headAt, iter, actualArgs, previous⟩ := args k iterator operands returned index
  refine ⟨value, last, ?_, iter, actualArgs, ?_⟩
  · cases delegates : earlyMixedFlattenCalls events with
    | nil =>
        simp only [List.isEmpty_nil, if_true]
        simp only [delegates, List.isEmpty_nil, if_true] at headAt
        have position := mixedSplatHeadPosition head tail 0 _ k false inside count.1 (Nat.zero_le _)
        simp only [Bool.false_eq_true, if_false] at position
        rw [position, shifted]
        exact headAt
    | cons p rest =>
        have single : rest = [] := by rw [delegates] at limit; simpa using limit
        subst rest
        obtain ⟨suffix, result⟩ := p
        simp only [List.isEmpty_cons, Bool.false_eq_true, if_false]
        simp only [delegates, List.isEmpty_cons, Bool.false_eq_true, if_false] at headAt
        have bound := count.2.1 suffix result delegates
        have position := mixedSplatHeadPosition head tail suffix.length _ k true inside bound (by omega)
        simp only [if_true] at position
        rw [position, shifted]
        exact headAt
  · by_cases zero : k = 0
    · simp only [zero, if_true] at previous ⊢
      by_cases noSelection : (earlyMixedFlattenCalls events).isEmpty = true
      · rw [if_pos noSelection] at previous ⊢
        have enough : 0 < tail.length := by have := count.1; omega
        rw [show (head :: tail).length - 1 = (tail.length - 1) + 1 by
          simp only [List.length_cons]; omega, shifted]
        exact previous
      · rw [if_neg noSelection] at previous ⊢
        exact previous
    · simpa only [zero, if_false] using previous

private theorem mixedAppendSplatArguments {I V O E W : Type}
    (ops : MixedConstructionOps (AccessEffects W E) I V O)
    {head next : MixedConstructorArgument I} {tail : List (MixedConstructorArgument I)}
    {headEvents events : List (EarlyMixedEvent I V O E)}
    {first last : MixedConstructorValue I V}
    (converted : MixedHeadTrace head headEvents (.ok first))
    (body : MixedFlattenTrace ops.coreTuple ops.baseIterate (next :: tail) events (.ok last))
    (args : EarlyMixedSplatArguments ops (next :: tail) events)
    (result : AccessResult E (MixedConstructorValue I V)) :
    EarlyMixedSplatArguments ops (head :: next :: tail) (headEvents ++ events ++
      [.splat ops.baseIterate [ops.coreTuple, first, last] result]) := by
  let input := next :: tail
  let before := headEvents ++ events
  let call := (ops.baseIterate, [ops.coreTuple, first, last], result)
  obtain ⟨selected, splats, atHead, shifted⟩ := mixedHeadProjections converted input events
  obtain ⟨selectedAppend, splatsAppend, conversionsAppend⟩ :=
    mixedSplatAppend before call.1 call.2.1 call.2.2
  have prefixArgs := mixedPrependSplatArguments ops converted body args
  unfold EarlyMixedSplatArguments at prefixArgs ⊢
  dsimp only at prefixArgs ⊢
  rw [selected, splats] at prefixArgs
  rw [selectedAppend, splatsAppend, selected, splats]
  intro k iterator operands returned found
  by_cases earlier : k < (earlyMixedSplats events).length
  · rw [List.getElem?_append_left earlier] at found
    obtain ⟨value, valueTail, atValue, iter, actualArgs, previous⟩ :=
      prefixArgs k iterator operands returned found
    refine ⟨value, valueTail, ?_, iter, actualArgs, ?_⟩
    · rw [mixedTupleAtAfterLaterCalls _ _ _ conversionsAppend]
      exact atValue
    · by_cases zero : k = 0
      · simp only [zero, if_true] at previous ⊢
        by_cases noSelected : (earlyMixedFlattenCalls events).isEmpty = true
        · rw [if_pos noSelected] at previous ⊢
          rw [mixedTupleAtAfterLaterCalls _ _ _ conversionsAppend]
          exact previous
        · rwa [if_neg noSelected] at previous ⊢
      · simp only [zero, if_false] at previous ⊢
        obtain ⟨prevIterator, prevArgs, prevAt⟩ := previous
        exact ⟨prevIterator, prevArgs, by rw [List.getElem?_append_left (by omega)]; exact prevAt⟩
  · have inside := (List.getElem?_eq_some_iff.mp found).1
    simp only [List.length_append, List.length_singleton] at inside
    have atEnd : k = (earlyMixedSplats events).length := by omega
    rw [List.getElem?_append_right (by omega), atEnd, Nat.sub_self] at found
    change some call = some (iterator, operands, returned) at found
    have same := Option.some.inj found
    have itEq : ops.baseIterate = iterator := congrArg Prod.fst same
    have argEq : [ops.coreTuple, first, last] = operands := congrArg (fun c => c.2.1) same
    have count : MixedSuccessCount input events := (mixedTraceCounts body).2.2
    have limit := (mixedTraceLayout body).2.1
    have returnValue := mixedLastFlattenReturn body
    refine ⟨first, last, ?_, itEq.symm, argEq.symm, ?_⟩
    · rw [mixedTupleAtAfterLaterCalls _ _ _ conversionsAppend]
      unfold MixedSuccessCount at count
      cases choice : earlyMixedFlattenCalls events with
      | nil =>
          rw [choice] at count
          simp only [List.isEmpty_nil, if_true]
          have arithmetic : (head :: input).length - 2 - k = 0 := by
            have n := count.2
            simp only [input, List.length_cons] at n ⊢
            omega
          rw [arithmetic]
          exact atHead
      | cons pair rest =>
          have empty : rest = [] := by rw [choice] at limit; simpa using limit
          subst rest
          obtain ⟨suffix, reply⟩ := pair
          rw [choice] at count
          simp only [List.isEmpty_cons, Bool.false_eq_true, if_false]
          have arithmetic : (head :: input).length - suffix.length - 1 - k = 0 := by
            simp only [List.length_cons] at count ⊢
            omega
          rw [arithmetic]
          exact atHead
    · by_cases zero : k = 0
      · have emptySplats : earlyMixedSplats events = [] := List.length_eq_zero_iff.mp (by omega)
        simp only [zero, if_true]
        unfold earlyMixedFlattenReturn at returnValue
        rw [emptySplats] at returnValue
        cases choice : earlyMixedFlattenCalls events with
        | nil =>
            unfold MixedSuccessCount at count
            rw [choice] at count returnValue
            simp only [List.isEmpty_nil, if_true]
            have one : input.length = 1 := by
              have n := count.2
              simp only [input, List.length_cons] at n ⊢
              omega
            have tailAt : earlyMixedTupleAt input events 0 = some last := returnValue
            rw [mixedTupleAtAfterLaterCalls _ _ _ conversionsAppend]
            rw [show (head :: input).length - 1 = 0 + 1 by simp [one], shifted]
            exact tailAt
        | cons pair rest =>
            have empty : rest = [] := by rw [choice] at limit; simpa using limit
            subst rest
            obtain ⟨suffix, reply⟩ := pair
            rw [choice] at returnValue
            simp only [List.isEmpty_cons, Bool.false_eq_true, if_false]
            cases reply with
            | error _ => cases returnValue
            | ok value =>
                have same : value = last := Option.some.inj returnValue
                subst value
                exact ⟨suffix, rfl⟩
      · simp only [zero, if_false]
        have notEmpty : earlyMixedSplats events ≠ [] := by intro h; simp [h] at atEnd; omega
        generalize prior : (earlyMixedSplats events).getLast notEmpty = p
        obtain ⟨it, ops', rep⟩ := p
        have previous : (earlyMixedSplats events).getLast? = some (it, ops', rep) := by
          rw [List.getLast?_eq_some_getLast notEmpty, prior]
        unfold earlyMixedFlattenReturn at returnValue
        rw [previous] at returnValue
        cases rep with
        | error _ => cases returnValue
        | ok value =>
            have same : value = last := Option.some.inj returnValue
            subst value
            refine ⟨it, ops', ?_⟩
            rw [List.getElem?_append_left (by omega), atEnd, ← List.getLast?_eq_getElem?]
            exact previous

private theorem mixedTraceSplatArguments {I V O E W : Type}
    (ops : MixedConstructionOps (AccessEffects W E) I V O)
    {input : List (MixedConstructorArgument I)}
    {events : List (EarlyMixedEvent I V O E)}
    {reply : AccessResult E (MixedConstructorValue I V)}
    (trace : MixedFlattenTrace ops.coreTuple ops.baseIterate input events reply) :
    EarlyMixedSplatArguments ops input events := by
  induction trace with
  | empty | delegate =>
      intro k iterator operands reply found
      change ([] : List (MixedConstructorValue I V × List (MixedConstructorValue I V) ×
        AccessResult E (MixedConstructorValue I V)))[k]? = _ at found
      simp at found
  | headError _ call =>
      cases call
      intro k iterator operands reply found
      change ([] : List (MixedConstructorValue I V × List (MixedConstructorValue I V) ×
        AccessResult E (MixedConstructorValue I V)))[k]? = _ at found
      simp at found
  | single call =>
      cases call <;> intro k iterator operands reply found <;>
        change ([] : List (MixedConstructorValue I V × List (MixedConstructorValue I V) ×
          AccessResult E (MixedConstructorValue I V)))[k]? = _ at found <;> simp at found
  | tailError call continued ih => exact mixedPrependSplatArguments ops call continued ih
  | splat call continued result ih => exact mixedAppendSplatArguments ops call continued ih result

private theorem mixedTerminalFailed {W E I V O : Type}
    (ops : MixedConstructionOps (AccessEffects W E) I V O)
    (input : List (MixedConstructorArgument I)) (initial final : W)
    (records : List (W × W × EarlyMixedEvent I V O E)) (error : Sum Error E)
    (state : AccessStateThread initial final records)
    (trace : MixedFlattenTrace ops.coreTuple ops.baseIterate input
      (records.map fun r => r.2.2) (.error error)) :
    EarlyMixedTerminal ops input initial final (.error error) records := by
  obtain ⟨prefixOf, selected, empty, layout, suffix⟩ := mixedTraceLayout trace
  obtain ⟨lastError, terminal⟩ := mixedTraceErrors trace
  unfold EarlyMixedTerminal
  dsimp only
  rw [empty]
  refine ⟨state, prefixOf, selected, Nat.zero_le _, (mixedTraceCounts trace).1,
    ?_, suffix, mixedTraceSplatArguments ops trace, ?_, terminal, ?_⟩
  · simpa only [List.map_nil, List.append_nil] using layout
  · intro event member failed h
    obtain ⟨atLast, reply⟩ := lastError event member failed h
    exact ⟨atLast, congrArg (fun r : AccessResult E (MixedConstructorValue I V) =>
      r.map (fun _ => (Sum.inl [] : Sum CI O))) reply⟩
  · intro _ _ impossible
    cases impossible

private theorem mixedFinishedTerminal {W E I V O : Type}
    (ops : MixedConstructionOps (AccessEffects W E) I V O)
    (input : List (MixedConstructorArgument I)) (initial final : W)
    (records extra : List (W × W × EarlyMixedEvent I V O E))
    (value : MixedConstructorValue I V) (reply : AccessResult E (Sum CI O))
    (state : AccessStateThread initial final (records ++ extra))
    (trace : MixedFlattenTrace ops.coreTuple ops.baseIterate input
      (records.map fun r => r.2.2) (.ok value))
    (finish : (∃ fields, EarlyMixedNativeOutput value fields ∧ extra = [] ∧ reply = .ok (.inl fields)) ∨
      ((¬ ∃ fields, EarlyMixedNativeOutput value fields) ∧
        ∃ before, extra = [(before, final, .construct value reply)])) :
    EarlyMixedTerminal ops input initial final reply (records ++ extra) := by
  let events := records.map fun r => r.2.2
  let later := extra.map fun r => r.2.2
  let constructors := earlyMixedConstructors later
  have preserved : earlyMixedTupleCalls (events ++ later) = earlyMixedTupleCalls events ∧
      earlyMixedFlattenCalls (events ++ later) = earlyMixedFlattenCalls events ∧
      earlyMixedSplats (events ++ later) = earlyMixedSplats events ∧
      earlyMixedConstructors (events ++ later) = constructors ∧
      earlyMixedTupleCalls later = [] ∧
      later = constructors.map (fun c => .construct c.1 c.2) := by
    have none := (mixedTraceLayout trace).2.2.1
    change earlyMixedConstructors events = [] at none
    rcases finish with ⟨fields, native, empty, result⟩ | ⟨unknown, before, call⟩
    · simp [later, empty, constructors, earlyMixedTupleCalls, earlyMixedFlattenCalls,
        earlyMixedSplats, earlyMixedConstructors]
      simpa [earlyMixedConstructors] using none
    · simp [later, call, constructors, earlyMixedTupleCalls, earlyMixedFlattenCalls,
        earlyMixedSplats, earlyMixedConstructors, List.filterMap_append]
      simp [earlyMixedConstructors] at none
      exact none
  obtain ⟨tuples, overrides, splats, built, noConversions, laterShape⟩ := preserved
  obtain ⟨prefixOf, selected, _, layout, suffix⟩ := mixedTraceLayout trace
  have args : EarlyMixedSplatArguments ops input (events ++ later) := by
    have prior := mixedTraceSplatArguments ops trace
    unfold EarlyMixedSplatArguments at prior ⊢
    dsimp only at prior ⊢
    rw [overrides, splats]
    intro k it operands returned found
    obtain ⟨head, tail, ht, i, a, prev⟩ := prior k it operands returned found
    refine ⟨head, tail, ?_, i, a, ?_⟩
    · rw [mixedTupleAtAfterLaterCalls _ _ _ noConversions]
      exact ht
    · by_cases zero : k = 0
      · simp only [zero, if_true] at prev ⊢
        by_cases override : (earlyMixedFlattenCalls events).isEmpty = true
        · rw [if_pos override] at prev ⊢
          rw [mixedTupleAtAfterLaterCalls _ _ _ noConversions]
          exact prev
        · rw [if_neg override] at prev ⊢
          exact prev
      · simpa only [zero, if_false] using prev
  have returned : earlyMixedFlattenReturn input (events ++ later) = some value := by
    unfold earlyMixedFlattenReturn
    rw [splats, overrides]
    simp only [mixedTupleAtAfterLaterCalls _ _ _ noConversions]
    exact mixedLastFlattenReturn trace
  have path : EarlyMixedFinishObservation value constructors reply ∧ constructors.length ≤ 1 := by
    rcases finish with ⟨fields, native, empty, result⟩ | ⟨unknown, before, call⟩
    · exact ⟨Or.inl ⟨fields, native, by simp [constructors, later, empty, earlyMixedConstructors],
        result⟩, by simp [constructors, later, empty, earlyMixedConstructors]⟩
    · exact ⟨Or.inr ⟨unknown, by simp [constructors, later, call, earlyMixedConstructors]⟩,
        by simp [constructors, later, call, earlyMixedConstructors]⟩
  have clean : ∀ event ∈ events, earlyMixedError event = none := (mixedTraceErrors trace).2
  have terminal : ∀ event ∈ events ++ later, ∀ error,
      earlyMixedError event = some error →
      (events ++ later).getLast? = some event ∧ reply = .error error := by
    intro event member error failed
    rcases List.mem_append.mp member with prior | now
    · rw [clean event prior] at failed
      cases failed
    · rcases finish with ⟨fields, native, empty, result⟩ | ⟨unknown, before, call⟩
      · simp [later, empty] at now
      · have onlyCall : later = [.construct value reply] := by simp [later, call]
        rw [onlyCall] at now
        obtain rfl := List.mem_singleton.mp now
        rw [onlyCall]
        refine ⟨List.getLast?_concat, ?_⟩
        cases reply with
        | ok _ => cases failed
        | error _ => exact congrArg Except.error (Option.some.inj failed)
  unfold EarlyMixedTerminal
  dsimp only
  rw [List.map_append]
  change AccessStateThread initial final (records ++ extra) ∧ _
  refine ⟨state, ?_⟩
  simp only [show (records.map fun r => r.2.2) ++ (extra.map fun r => r.2.2) =
    events ++ later from rfl, tuples, overrides, splats, built]
  refine ⟨prefixOf, selected, path.2, (mixedTraceCounts trace).1, ?_, suffix, args, terminal, ?_, ?_⟩
  · have eq := congrArg (· ++ later) layout
    rw [← laterShape]
    exact eq
  · cases reply with
    | ok result =>
        refine ⟨?_, ?_, value, returned, path.1⟩
        · intro event member
          rcases List.mem_append.mp member with prior | now
          · exact clean event prior
          · rcases finish with ⟨fields, native, empty, result⟩ | ⟨unknown, before, call⟩
            · simp [later, empty] at now
            · have onlyCall : later = [.construct value (.ok result)] := by simp [later, call]
              rw [onlyCall] at now
              obtain rfl := List.mem_singleton.mp now
              rfl
        · have count : MixedSuccessCount input events := (mixedTraceCounts trace).2.2
          cases choice : earlyMixedFlattenCalls events with
          | nil => simpa only [MixedSuccessCount, choice] using count
          | cons pair rest =>
              obtain ⟨suffix, result⟩ := pair
              cases rest <;> simpa only [MixedSuccessCount, choice] using count
    | error error =>
        rcases finish with ⟨fields, native, empty, mismatch⟩ | ⟨unknown, before, call⟩
        · cases mismatch
        · have onlyCall : later = [.construct value (.error error)] := by simp [later, call]
          rw [onlyCall]
          exact ⟨_, List.getLast?_concat, rfl⟩
  · intro builtValue result observed
    have eq : builtValue = value := by
      rcases finish with ⟨fields, native, empty, result⟩ | ⟨unknown, before, call⟩
      · simp [constructors, later, empty, earlyMixedConstructors] at observed
      · simpa [constructors, later, call, earlyMixedConstructors] using congrArg (List.map Prod.fst) observed.symm
    subst builtValue
    exact ⟨returned, path.1⟩

private theorem mixedDefaultConstructorTerminal {W E I V O : Type}
    (ops : MixedConstructionOps (AccessEffects W E) I V O)
    (input : List (MixedConstructorArgument I)) (initial : W) :
    match accessRun
      (flattenLoop (mixedConstructorFlattenOps (observeEarlyMixedOps ops))
        (input.map mixedConstructorInputValue) >>= mixedConstructorFinish (observeEarlyMixedOps ops))
      (initial, []) with
    | none => True
    | some (reply, (final, records)) => EarlyMixedTerminal ops input initial final reply records := by
  classical
  rw [mixedAccessBindRun]
  cases flattened : accessRun (flattenLoop (mixedConstructorFlattenOps (observeEarlyMixedOps ops))
      (input.map mixedConstructorInputValue)) (initial, []) with
  | none => trivial
  | some pair =>
      obtain ⟨reply, middle, records⟩ := pair
      obtain ⟨fresh, recorded, state, trace⟩ := mixedFlattenBodyTrace ops input initial middle [] records reply flattened
      simp only [List.nil_append] at recorded
      subst fresh
      cases reply with
      | error error => exact mixedTerminalFailed ops input initial middle records error state trace
      | ok value =>
          change match accessRun (mixedConstructorFinish (observeEarlyMixedOps ops) value)
            (middle, records) with
          | none => True
          | some (reply, (final, allRecords)) => EarlyMixedTerminal ops input initial final reply allRecords
          by_cases native : ∃ fields, EarlyMixedNativeOutput value fields
          · obtain ⟨fields, known⟩ := native
            rw [mixedKnownConstructor _ _ fields known]
            change EarlyMixedTerminal ops input initial middle (.ok (.inl fields)) records
            simpa only [List.append_nil] using
              mixedFinishedTerminal ops input initial middle records [] value (.ok (.inl fields))
                (by simpa using state) trace (.inl ⟨fields, known, rfl, rfl⟩)
          · rw [mixedOpenConstructor _ _ native]
            change match accessRun (observeAccessAction (ops.construct value) (.construct value))
              (middle, records) with
            | none => True
            | some (reply, (final, allRecords)) => EarlyMixedTerminal ops input initial final reply allRecords
            rw [mixedAccessObserveRun]
            cases constructed : accessRun (ops.construct value) middle with
            | none => trivial
            | some pair =>
                obtain ⟨reply, final⟩ := pair
                exact mixedFinishedTerminal ops input initial final records
                  [(middle, final, .construct value reply)] value reply
                  (mixedStateAppend _ _ _ _ _ state (dimensionStateThread_one _ _ _))
                  trace (.inr ⟨native, middle, rfl⟩)

theorem MixedConstructorObservations_proven : MixedConstructorObservations := by
  intro W E I V O ops input initial _
  let observed := observeEarlyMixedOps ops
  let values : List (MixedConstructorValue I V) := input.map mixedConstructorInputValue
  have default
      (dispatch : (if mixedConstructorHasOpen values then observed.selectedFlatten values else none) = none) :
      match accessRun (constructMixedOpen observed input) (initial, []) with
      | none => True
      | some (reply, (final, records)) => EarlyMixedTerminal ops input initial final reply records := by
    unfold constructMixedOpen
    dsimp only
    rw [show (if mixedConstructorHasOpen (input.map mixedConstructorInputValue) then
      observed.selectedFlatten (input.map mixedConstructorInputValue) else none) = none from dispatch]
    exact mixedDefaultConstructorTerminal ops input initial
  by_cases hasOpen : mixedConstructorHasOpen values = true
  · cases selected : ops.selectedFlatten values with
    | some action => exact mixedRootFlattenObservation ops input initial action hasOpen selected
    | none =>
        apply default
        simp [hasOpen, observed, observeEarlyMixedOps, selected]
  · exact default (if_neg hasOpen)

theorem MixedTupleConstructorObservations_proven : MixedTupleConstructorObservations :=
  mixedTupleConstructorOfMixed MixedConstructorObservations_proven

theorem MixedConstructorObservationsReasonable_proven : MixedConstructorObservationsReasonable :=
  MixedConstructorObservationsReasonable_weaken MixedConstructorObservations_proven

theorem MixedTupleConstructorObservationsReasonable_proven : MixedTupleConstructorObservationsReasonable :=
  MixedTupleConstructorObservationsReasonable_weaken MixedTupleConstructorObservations_proven

/-- A terminal trace of the recursive body, with the tail dispatch kept at
the point where it was selected and the splat consuming its actual result. -/
private inductive FlattenBodyTrace {W V : Type} (ops : FlattenOps (FlattenPrimitive W V) V) :
    List V → List (FlattenEvent V) → Except V V → Prop
  | empty : FlattenBodyTrace ops [] [] (.ok ops.emptyTuple)
  | singleton (value : V) (reply : Except V V) :
      FlattenBodyTrace ops [value] [.constructor value reply] reply
  | headError (head next : V) (rest : List V) (error : V) :
      FlattenBodyTrace ops (head :: next :: rest) [.constructor head (.error error)] (.error error)
  | delegate (next : V) (rest : List V) (reply : Except V V) :
      FlattenBodyTrace ops (next :: rest) [.customTail (next :: rest) reply] reply
  | tailError (head next value error : V) (rest : List V) (trace : List (FlattenEvent V))
      (tailTrace : FlattenBodyTrace ops (next :: rest) trace (.error error)) :
      FlattenBodyTrace ops (head :: next :: rest) (.constructor head (.ok value) :: trace)
        (.error error)
  | splat (head next first last : V) (rest : List V) (trace : List (FlattenEvent V))
      (tailTrace : FlattenBodyTrace ops (next :: rest) trace (.ok last))
      (reply : Except V V) :
      FlattenBodyTrace ops (head :: next :: rest)
        (.constructor head (.ok first) :: (trace ++ [.splat ops.baseIterate [ops.coreTuple, first, last] reply]))
        reply

private theorem flattenObservedBindRun {W V A B : Type}
    (action : FlattenObserved W V A) (next : A → FlattenObserved W V B)
    (audit : FlattenAudit W V) :
    (action >>= next).run audit = (do
      let (reply, after) ← action.run audit
      match reply with
      | .ok value => (next value).run after
      | .error error => some (.error error, after)) := by
  change (do
    let (reply, after) ← action.run audit
    ExceptT.bindCont next reply after) = _
  cases ran : action.run audit with
  | none => rfl
  | some pair =>
      obtain ⟨reply, after⟩ := pair
      cases reply <;> rfl

private theorem flattenObservedCallRun {W V A : Type}
    (action : FlattenPrimitive W V A) (event : Except V A → FlattenEvent V)
    (audit : FlattenAudit W V) :
    (flattenObserve action event).run audit =
      (action.run audit.world).map (fun (reply, next) =>
        (reply, {world := next, events := audit.events ++ [event reply], lastWorld := some next})) := by
  unfold flattenObserve
  simp only [ExceptT.run_mk, Option.map_eq_bind]
  cases action.run audit.world <;> rfl

private theorem flattenLoopBodyTrace {W V : Type}
    (ops : FlattenOps (FlattenPrimitive W V) V) (input : List V)
    (audit after : FlattenAudit W V) (reply : Except V V)
    (ran : (flattenLoop (flattenObserveOps ops) input).run audit = some (reply, after)) :
    ∃ trace, after.events = audit.events ++ trace ∧
      (if trace.isEmpty then after.world = audit.world ∧ after.lastWorld = audit.lastWorld
        else after.lastWorld = some after.world) ∧ FlattenBodyTrace ops input trace reply ∧
      (input ≠ [] → 0 < (flattenConstructorObservations trace).length) := by
  induction input generalizing audit reply after with
  | nil =>
      rw [flattenLoop.eq_def] at ran
      change some (.ok ops.emptyTuple, audit) = some (reply, after) at ran
      cases ran
      exact ⟨[], by simp, ⟨rfl, rfl⟩, .empty, fun nonempty => False.elim (nonempty rfl)⟩
  | cons head tail ih =>
      cases tail with
      | nil =>
          rw [flattenLoop.eq_def] at ran
          change (flattenObserve (ops.tupleConstructor head) (.constructor head)).run audit = _ at ran
          rw [flattenObservedCallRun] at ran
          cases call : (ops.tupleConstructor head).run audit.world with
          | none => simp [call] at ran
          | some pair =>
              obtain ⟨result, next⟩ := pair
              rw [call] at ran
              cases ran
              exact ⟨_, rfl, rfl, .singleton head _, fun _ => Nat.zero_lt_succ _⟩
      | cons next rest =>
          let observed := flattenObserveOps ops
          let suffix := next :: rest
          let runTail : FlattenObserved W V V := match ops.recursiveExtension suffix with
            | none => flattenLoop observed suffix
            | some action => flattenObserve action (.customTail suffix)
          have loop : flattenLoop observed (head :: suffix) =
              ((flattenObserve (ops.tupleConstructor head) (.constructor head)) >>= fun first =>
                runTail >>= fun last =>
                  flattenObserve (ops.applyIterate ops.baseIterate [ops.coreTuple, first, last])
                    (.splat ops.baseIterate [ops.coreTuple, first, last])) := by
            rw [flattenLoop.eq_def]
            dsimp only [suffix, observed, flattenObserveOps, runTail]
            congr 1
            funext first
            cases ops.recursiveExtension (next :: rest) <;> rfl
          change (flattenLoop observed (head :: suffix)).run audit = _ at ran
          rw [loop, flattenObservedBindRun, flattenObservedCallRun] at ran
          cases headRun : (ops.tupleConstructor head).run audit.world with
          | none => simp [headRun] at ran
          | some pair =>
              obtain ⟨result, world⟩ := pair
              cases result with
              | error e =>
                  simp only [headRun, Option.map_some, Bind.bind, Option.bind] at ran
                  cases ran
                  exact ⟨[.constructor head (.error e)], rfl, rfl, .headError head next rest e,
                    fun _ => Nat.zero_lt_succ _⟩
              | ok first =>
                  simp only [headRun, Option.map_some, Bind.bind, Option.bind] at ran
                  let entered : FlattenAudit W V := ⟨world, audit.events ++ [.constructor head (.ok first)], some world⟩
                  change (runTail >>= fun last =>
                    flattenObserve (ops.applyIterate ops.baseIterate [ops.coreTuple, first, last])
                      (.splat ops.baseIterate [ops.coreTuple, first, last])).run entered = _ at ran
                  rw [flattenObservedBindRun] at ran
                  cases tailRun : runTail.run entered with
                  | none => simp [tailRun] at ran
                  | some pair =>
                      obtain ⟨tailReply, returned⟩ := pair
                      have tailDetails : ∃ trace, returned.events = entered.events ++ trace ∧
                          returned.lastWorld = some returned.world ∧
                          FlattenBodyTrace ops suffix trace tailReply := by
                        cases chosen : ops.recursiveExtension suffix with
                        | none =>
                            have recRun : (flattenLoop observed suffix).run entered =
                                some (tailReply, returned) := by
                              simpa only [runTail, chosen] using tailRun
                            obtain ⟨trace, events, state, body, _⟩ := ih entered returned tailReply recRun
                            refine ⟨trace, events, ?_, body⟩
                            cases trace with
                            | nil =>
                                obtain ⟨worldEq, lastEq⟩ := state
                                rw [lastEq, worldEq]
                            | cons event remaining => exact state
                        | some action =>
                            have customRun : (flattenObserve action (.customTail suffix)).run entered =
                                some (tailReply, returned) := by
                              simpa only [runTail, chosen] using tailRun
                            rw [flattenObservedCallRun] at customRun
                            cases actual : action.run entered.world with
                            | none => simp [actual] at customRun
                            | some pair =>
                                obtain ⟨actualReply, lastWorld⟩ := pair
                                rw [actual] at customRun
                                cases customRun
                                exact ⟨_, rfl, rfl, .delegate next rest _⟩
                      obtain ⟨trace, events, state, body⟩ := tailDetails
                      cases tailReply with
                      | error e =>
                          simp only [tailRun, Bind.bind, Option.bind] at ran
                          cases ran
                          exact ⟨.constructor head (.ok first) :: trace,
                            by simpa [entered, List.append_assoc] using events,
                            state, .tailError head next first e rest trace body, fun _ => by
                              exact Nat.zero_lt_succ _⟩
                      | ok last =>
                          simp only [tailRun, Bind.bind, Option.bind, flattenObservedCallRun] at ran
                          cases splatRun : (ops.applyIterate ops.baseIterate
                              [ops.coreTuple, first, last]).run returned.world with
                          | none => simp [splatRun] at ran
                          | some pair =>
                              obtain ⟨result, world'⟩ := pair
                              rw [splatRun] at ran
                              cases ran
                              refine ⟨.constructor head (.ok first) ::
                                (trace ++ [.splat ops.baseIterate [ops.coreTuple, first, last] _]),
                                ?_, rfl, .splat head next first last rest trace body _, fun _ => by
                                  exact Nat.zero_lt_succ _⟩
                              simp [events, entered, List.append_assoc]

private theorem flattenTraceErrors {W V : Type} {ops : FlattenOps (FlattenPrimitive W V) V}
    {input : List V} {trace : List (FlattenEvent V)} {reply : Except V V}
    (body : FlattenBodyTrace ops input trace reply) :
    (∀ event ∈ trace, ∀ error, flattenEventReply event = .error error →
      trace.getLast? = some event ∧ reply = .error error) ∧
    match reply with
    | .ok _ => ∀ event ∈ trace, ∃ value, flattenEventReply event = .ok value
    | .error error =>
        ∃ event, trace.getLast? = some event ∧ flattenEventReply event = .error error := by
  induction body with
  | empty => simp
  | singleton value reply => cases reply <;> simp [flattenEventReply]
  | headError head next rest error => simp [flattenEventReply]
  | delegate next rest reply => cases reply <;> simp [flattenEventReply]
  | tailError head next value error rest trace body ih =>
      obtain ⟨last, ended, failed⟩ := ih.2
      have nonempty : trace ≠ [] := by intro empty; simp [empty] at ended
      rw [show (.constructor head (.ok value) :: trace).getLast? = trace.getLast? from
        List.getLast?_cons_of_ne_nil nonempty]
      refine ⟨?_, last, ended, failed⟩
      intro event member error' failed'
      rcases List.mem_cons.mp member with rfl | member
      · cases failed'
      · exact ih.1 event member error' failed'
  | splat head next first last rest trace body reply ih =>
      let call : FlattenEvent V := .splat ops.baseIterate [ops.coreTuple, first, last] reply
      have ended : (.constructor head (.ok first) :: (trace ++ [call])).getLast? =
          some call := by
        rw [← List.cons_append, List.getLast?_concat]
      have before : ∀ event ∈ trace, ∃ value, flattenEventReply event = .ok value := ih.2
      refine ⟨?_, ?_⟩
      · intro event member error failed
        rcases List.mem_cons.mp member with rfl | member
        · cases failed
        rcases List.mem_append.mp member with member | member
        · obtain ⟨value, succeeded⟩ := before event member
          rw [succeeded] at failed
          cases failed
        · have same : event = call := List.mem_singleton.mp member
          subst event
          exact ⟨ended, failed⟩
      · cases reply with
        | ok value =>
            intro event member
            rcases List.mem_cons.mp member with rfl | member
            · exact ⟨first, rfl⟩
            rcases List.mem_append.mp member with member | member
            · exact before event member
            · have same : event = call := List.mem_singleton.mp member
              subst event
              exact ⟨value, rfl⟩
        | error error => exact ⟨call, ended, rfl⟩

private def FlattenTracePhases {V : Type} (input : List V) (trace : List (FlattenEvent V)) : Prop :=
  let conversions := flattenConstructorObservations trace
  let delegates := flattenTailObservations trace
  let splats := flattenSplatObservations trace
  (conversions.map Prod.fst).IsPrefix input ∧
  delegates.length ≤ 1 ∧
  (∀ arguments result, delegates = [(arguments, result)] →
    arguments = input.drop conversions.length ∧ conversions.length < input.length) ∧
  trace = (conversions.map fun call => .constructor call.1 call.2) ++
    (delegates.map fun call => .customTail call.1 call.2) ++
    (splats.map fun call => .splat call.iterator call.arguments call.reply)

private theorem flattenPhasesPrepend {V : Type} (head : V) (value : Except V V)
    (tail : List V) (trace : List (FlattenEvent V)) (h : FlattenTracePhases tail trace) :
    FlattenTracePhases (head :: tail) (.constructor head value :: trace) := by
  obtain ⟨prefixOf, calls, suffix, order⟩ := h
  refine ⟨List.cons_prefix_cons.mpr ⟨rfl, prefixOf⟩, calls, ?_, ?_⟩
  · intro args result selected
    obtain ⟨argsEq, positive⟩ := suffix args result selected
    exact ⟨argsEq, Nat.succ_lt_succ positive⟩
  · exact congrArg (FlattenEvent.constructor head value :: ·) order

private theorem flattenPhasesAppend {V : Type} (input : List V) (trace : List (FlattenEvent V))
    (iterator : V) (arguments : List V) (reply : Except V V) (h : FlattenTracePhases input trace) :
    FlattenTracePhases input (trace ++ [.splat iterator arguments reply]) := by
  unfold FlattenTracePhases
  simp only [flattenConstructorObservations, flattenTailObservations, flattenSplatObservations,
    List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.append_nil,
    List.map_append, List.map_cons, List.map_nil]
  exact ⟨h.1, h.2.1, h.2.2.1, by
    simpa only [flattenConstructorObservations, flattenTailObservations, flattenSplatObservations,
      List.append_assoc] using
      congrArg (· ++ [.splat iterator arguments reply]) h.2.2.2⟩

private theorem flattenTracePhases {W V : Type} {ops : FlattenOps (FlattenPrimitive W V) V}
    {input : List V} {trace : List (FlattenEvent V)} {reply : Except V V}
    (body : FlattenBodyTrace ops input trace reply) : FlattenTracePhases input trace := by
  induction body with
  | empty => simp [FlattenTracePhases, flattenConstructorObservations, flattenTailObservations,
      flattenSplatObservations]
  | singleton value reply => simp [FlattenTracePhases, flattenConstructorObservations,
      flattenTailObservations, flattenSplatObservations]
  | headError head next rest error => simp [FlattenTracePhases, flattenConstructorObservations,
      flattenTailObservations, flattenSplatObservations]
  | delegate next rest reply => simp [FlattenTracePhases, flattenConstructorObservations,
      flattenTailObservations, flattenSplatObservations]
  | tailError head next value error rest trace body ih =>
      exact flattenPhasesPrepend head (.ok value) _ _ ih
  | splat head next first last rest trace body reply ih =>
      exact flattenPhasesPrepend head (.ok first) _ _
        (flattenPhasesAppend _ _ ops.baseIterate [ops.coreTuple, first, last] reply ih)

private def FlattenTraceBalance {V : Type} (empty : V) (input : List V)
    (trace : List (FlattenEvent V)) (reply : Except V V) : Prop :=
  let conversions := flattenConstructorObservations trace
  let delegates := flattenTailObservations trace
  let splats := flattenSplatObservations trace
  splats.length ≤ input.length - 1 ∧
  (splats ≠ [] → delegates = [] → conversions.map Prod.fst = input) ∧
  match reply with
  | .error _ => True
  | .ok value =>
      (if delegates.isEmpty then
        conversions.map Prod.fst = input ∧ splats.length = input.length - 1
      else splats.length = conversions.length) ∧
      match splats.getLast? with
      | some call => call.reply = .ok value
      | none =>
          match delegates with
          | [] =>
              if input.isEmpty then value = empty
              else ∃ original, conversions.getLast? = some (original, .ok value)
          | [(args, result)] => result = .ok value
          | _ => False

private theorem flattenTraceBalance {W V : Type} {ops : FlattenOps (FlattenPrimitive W V) V}
    {input : List V} {trace : List (FlattenEvent V)} {reply : Except V V}
    (body : FlattenBodyTrace ops input trace reply) : FlattenTraceBalance ops.emptyTuple input trace reply := by
  induction body with
  | empty => simp [FlattenTraceBalance, flattenConstructorObservations, flattenTailObservations,
      flattenSplatObservations]
  | singleton value reply => cases reply <;>
      simp [FlattenTraceBalance, flattenConstructorObservations, flattenTailObservations,
        flattenSplatObservations]
  | headError head next rest error =>
      simp [FlattenTraceBalance, flattenConstructorObservations, flattenTailObservations,
        flattenSplatObservations]
  | delegate next rest reply => cases reply <;>
      simp [FlattenTraceBalance, flattenConstructorObservations, flattenTailObservations,
        flattenSplatObservations]
  | tailError head next value error rest trace body ih =>
      refine ⟨?_, ?_, trivial⟩
      · change (flattenSplatObservations trace).length ≤ rest.length + 1
        have count : (flattenSplatObservations trace).length ≤ (next :: rest).length - 1 := ih.1
        simp only [List.length_cons, Nat.add_sub_cancel] at count
        omega
      · intro splats delegates
        exact congrArg (head :: ·) (ih.2.1 splats delegates)
  | splat head next first last rest trace body reply ih =>
      let conversions := flattenConstructorObservations trace
      let delegates := flattenTailObservations trace
      let splats := flattenSplatObservations trace
      let call : FlattenSplatObservation V := ⟨ops.baseIterate, [ops.coreTuple, first, last], reply⟩
      have c : flattenConstructorObservations
          (.constructor head (.ok first) :: (trace ++ [.splat call.iterator call.arguments reply])) =
          (head, .ok first) :: conversions := by
        simp [flattenConstructorObservations, List.filterMap_append, conversions]
      have d : flattenTailObservations
          (.constructor head (.ok first) :: (trace ++ [.splat call.iterator call.arguments reply])) =
          delegates := by
        simp [flattenTailObservations, List.filterMap_append, delegates]
      have s : flattenSplatObservations
          (.constructor head (.ok first) :: (trace ++ [.splat call.iterator call.arguments reply])) =
          splats ++ [call] := by
        simp [flattenSplatObservations, List.filterMap_append, splats, call]
      have count : splats.length ≤ (next :: rest).length - 1 := ih.1
      have success := ih.2.2
      change ((if delegates.isEmpty then conversions.map Prod.fst = next :: rest ∧
          splats.length = (next :: rest).length - 1 else splats.length = conversions.length)
          ∧ _) at success
      unfold FlattenTraceBalance
      rw [c, d, s]
      have full (none : delegates = []) :
          conversions.map Prod.fst = next :: rest ∧ splats.length = rest.length := by
        simpa [none] using success.1
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton, List.length_cons,
          List.length_nil] at *
        omega
      · intro _ none
        exact congrArg (head :: ·) (full none).1
      · cases reply with
        | error error => trivial
        | ok value =>
            refine ⟨?_, ?_⟩
            · cases eq : delegates with
              | nil =>
                  obtain ⟨arguments, length⟩ := full eq
                  simp [arguments, length]
              | cons first rest =>
                  have length : splats.length = conversions.length := by
                    simpa [eq] using success.1
                  simp [length]
            · simp only [List.getLast?_concat]
              rfl

private abbrev flattenSplatCapacity {V : Type} (conversions : List (V × Except V V))
    (delegates : List (List V × Except V V)) : Nat :=
  match delegates with
  | [] => conversions.length - 1
  | _ :: _ => conversions.length

private theorem flattenSplatsShift {V : Type}
    (tuple iterate : V) (head : V × Except V V)
    (conversions : List (V × Except V V)) (delegates : List (List V × Except V V))
    (splats : List (FlattenSplatObservation V))
    (fits : splats.length ≤ flattenSplatCapacity conversions delegates)
    (args : FlattenSplatArguments tuple iterate conversions delegates splats) :
    FlattenSplatArguments tuple iterate (head :: conversions) delegates splats := by
  intro k call atK
  have inside : k < splats.length := (List.getElem?_eq_some_iff.mp atK).1
  obtain ⟨iterator, value, tail, original, actualArgs, converted, previous⟩ := args k call atK
  have shift : flattenSplatCapacity (head :: conversions) delegates - (k + 1) =
      flattenSplatCapacity conversions delegates - (k + 1) + 1 := by
    cases delegates <;> simp only [flattenSplatCapacity, List.length_cons] at * <;> omega
  refine ⟨iterator, value, tail, original, actualArgs, ?_, ?_⟩
  · change (head :: conversions)[flattenSplatCapacity (head :: conversions) delegates - (k + 1)]? =
      some (original, .ok value)
    rw [shift]
    exact converted
  · by_cases zero : k = 0
    · simp only [zero, if_true] at previous ⊢
      cases delegates with
      | nil =>
          have nonempty : conversions ≠ [] := by
            intro empty
            have emptySplats : splats = [] := by simpa [empty, flattenSplatCapacity] using fits
            rw [emptySplats] at inside
            simp only [List.length_nil] at inside
            omega
          rw [List.getLast?_cons_of_ne_nil nonempty]
          exact previous
      | cons _ remaining => cases remaining <;> exact previous
    · simpa only [zero, if_false] using previous

private def FlattenFirstTail {V : Type} (c : List (V × Except V V))
    (d : List (List V × Except V V)) (last : V) : Prop :=
  match d with
  | [] => ∃ origin, c.getLast? = some (origin, .ok last)
  | [call] => call.2 = .ok last
  | _ => False

private theorem flattenSplatsExtend {V : Type}
    (tuple iterate original first last : V) (reply : Except V V)
    (conversions : List (V × Except V V)) (delegates : List (List V × Except V V))
    (splats : List (FlattenSplatObservation V))
    (old : FlattenSplatArguments tuple iterate conversions delegates splats)
    (count : splats.length = flattenSplatCapacity conversions delegates)
    (converted : delegates = [] → conversions ≠ [])
    (link : match splats.getLast? with
      | some call => call.reply = .ok last
      | none => FlattenFirstTail conversions delegates last) :
    FlattenSplatArguments tuple iterate ((original, .ok first) :: conversions) delegates
      (splats ++ [⟨iterate, [tuple, first, last], reply⟩]) := by
  let fresh : FlattenSplatObservation V := ⟨iterate, [tuple, first, last], reply⟩
  let heads := (original, Except.ok first) :: conversions
  have shifted := flattenSplatsShift tuple iterate (original, .ok first) conversions delegates
    splats (Nat.le_of_eq count) old
  intro k call atK
  change (splats ++ [fresh])[k]? = some call at atK
  by_cases early : k < splats.length
  · rw [List.getElem?_append_left early] at atK
    obtain ⟨iterator, value, tail, orig, arguments, headAt, previous⟩ := shifted k call atK
    refine ⟨iterator, value, tail, orig, arguments, headAt, ?_⟩
    by_cases zero : k = 0
    · simpa only [zero, if_true] using previous
    · simp only [zero, if_false] at previous ⊢
      obtain ⟨prior, read, ran⟩ := previous
      exact ⟨prior, by rw [List.getElem?_append_left (by omega)]; exact read, ran⟩
  · have bound := (List.getElem?_eq_some_iff.mp atK).1
    simp only [List.length_append, List.length_singleton] at bound
    have atEnd : k = splats.length := by omega
    rw [List.getElem?_append_right (by omega), atEnd, Nat.sub_self] at atK
    have same : fresh = call := Option.some.inj atK
    subst call
    have capacity : flattenSplatCapacity heads delegates = splats.length + 1 := by
      cases selected : delegates with
      | nil =>
          have positive := List.length_pos_iff.mpr (converted selected)
          simp [selected, flattenSplatCapacity, heads] at count ⊢
          omega
      | cons _ _ =>
          simp [selected, flattenSplatCapacity, heads] at count ⊢
          omega
    refine ⟨rfl, first, last, original, rfl, ?_, ?_⟩
    · change heads[flattenSplatCapacity heads delegates - (k + 1)]? = _
      rw [capacity, atEnd, Nat.sub_self]
      rfl
    · by_cases zero : k = 0
      · have empty : splats = [] := List.length_eq_zero_iff.mp (by omega)
        simp only [empty, List.getLast?_nil] at link
        simp only [zero, if_true]
        cases selected : delegates with
        | nil =>
            change ∃ origin, heads.getLast? = some (origin, .ok last)
            rw [List.getLast?_cons_of_ne_nil (converted selected)]
            simpa only [selected, FlattenFirstTail] using link
        | cons _ remaining => cases remaining <;> simpa only [selected, FlattenFirstTail] using link
      · have nonempty : splats ≠ [] := by intro empty; simp [empty] at atEnd; omega
        let prior := splats.getLast nonempty
        have lastAt : splats.getLast? = some prior := List.getLast?_eq_getLast nonempty
        rw [lastAt] at link
        simp only [zero, if_false]
        refine ⟨prior, ?_, link⟩
        rw [List.getElem?_append_left (by omega), atEnd, ← List.getLast?_eq_getElem?]
        exact lastAt

private theorem flattenTraceSplatArguments {W V : Type}
    {ops : FlattenOps (FlattenPrimitive W V) V}
    {input : List V} {trace : List (FlattenEvent V)} {reply : Except V V}
    (body : FlattenBodyTrace ops input trace reply) :
    let c := flattenConstructorObservations trace
    let d := flattenTailObservations trace
    let s := flattenSplatObservations trace
    s.length ≤ flattenSplatCapacity c d ∧ FlattenSplatArguments ops.coreTuple ops.baseIterate c d s := by
  induction body with
  | empty | singleton | headError | delegate =>
      refine ⟨Nat.zero_le _, ?_⟩
      intro k call read
      change ([] : List (FlattenSplatObservation V))[k]? = some call at read
      simp at read
  | tailError head next value error rest trace body ih =>
      let c := flattenConstructorObservations trace
      let d := flattenTailObservations trace
      let s := flattenSplatObservations trace
      change s.length ≤ flattenSplatCapacity ((head, .ok value) :: c) d ∧
        FlattenSplatArguments ops.coreTuple ops.baseIterate ((head, .ok value) :: c) d s
      have fit : s.length ≤ flattenSplatCapacity c d := ih.1
      refine ⟨?_, flattenSplatsShift _ _ _ _ _ _ fit ih.2⟩
      have monotone : flattenSplatCapacity c d ≤ flattenSplatCapacity ((head, .ok value) :: c) d := by
        cases d <;> simp only [flattenSplatCapacity, List.length_cons] <;> omega
      exact Nat.le_trans fit monotone
  | splat head next first last rest trace body reply ih =>
      let c := flattenConstructorObservations trace
      let d := flattenTailObservations trace
      let s := flattenSplatObservations trace
      let fresh : FlattenSplatObservation V := ⟨ops.baseIterate, [ops.coreTuple, first, last], reply⟩
      have success := (flattenTraceBalance body).2.2
      change ((if d.isEmpty then c.map Prod.fst = next :: rest ∧ s.length = (next :: rest).length - 1
        else s.length = c.length) ∧
        match s.getLast? with
        | some call => call.reply = .ok last
        | none => match d with
          | [] => if (next :: rest).isEmpty then last = ops.emptyTuple
              else ∃ original, c.getLast? = some (original, .ok last)
          | [(_, result)] => result = .ok last
          | _ => False) at success
      have noDelegate (none : d = []) : c.map Prod.fst = next :: rest ∧ s.length = rest.length := by
        simpa [none] using success.1
      have converted (none : d = []) : c ≠ [] := by
        have fields := (noDelegate none).1
        intro h
        simp [h] at fields
      have count : s.length = flattenSplatCapacity c d := by
        cases selected : d with
        | nil =>
            obtain ⟨fields, len⟩ := noDelegate selected
            have convertedLength := congrArg List.length fields
            simp only [List.length_map, List.length_cons] at convertedLength
            simp [flattenSplatCapacity, len, convertedLength]
        | cons _ _ => simpa [selected, flattenSplatCapacity] using success.1
      have fit : (s ++ [fresh]).length ≤ flattenSplatCapacity ((head, .ok first) :: c) d := by
        cases selected : d with
        | nil =>
            have positive := List.length_pos_iff.mpr (converted selected)
            simp only [selected, flattenSplatCapacity, List.length_cons, List.length_append,
              List.length_nil] at count ⊢
            omega
        | cons _ _ =>
            simp [selected, flattenSplatCapacity] at count ⊢
            omega
      have linked : match s.getLast? with
        | some call => call.reply = .ok last
        | none => FlattenFirstTail c d last := by
        have actual := success.2
        cases found : s.getLast? with
        | some call => simpa only [found] using actual
        | none =>
            cases selected : d with
            | nil =>
                simpa only [found, selected, FlattenFirstTail, List.isEmpty_cons,
                  Bool.false_eq_true, if_false] using actual
            | cons call remaining =>
                cases remaining <;> simpa only [found, selected, FlattenFirstTail] using actual
      have checked := flattenSplatsExtend ops.coreTuple ops.baseIterate head first last
        reply c d s ih.2 count converted linked
      simpa [flattenConstructorObservations, flattenTailObservations, flattenSplatObservations,
        List.filterMap_append, c, d, s, fresh] using And.intro fit checked

theorem FlattenRecursiveRuntime_proven : FlattenRecursiveRuntime := by
  intro W V ops input world
  let initial : FlattenAudit W V := {world := world}
  change (match (flattenLoop (flattenObserveOps ops) input.values).run initial with
    | none => True
    | some (reply, audit) => FlattenTerminalObservation ops input.values world reply audit)
  cases run : (flattenLoop (flattenObserveOps ops) input.values).run initial with
  | none => trivial
  | some pair =>
      obtain ⟨reply, audit⟩ := pair
      obtain ⟨trace, events, state, body, started⟩ :=
        flattenLoopBodyTrace ops input.values initial audit reply run
      have recorded : audit.events = trace := by simpa [initial] using events
      let c := flattenConstructorObservations trace
      let d := flattenTailObservations trace
      let s := flattenSplatObservations trace
      obtain ⟨prefixOf, delegates, suffix, order⟩ := flattenTracePhases body
      have balance := flattenTraceBalance body
      have errors := flattenTraceErrors body
      have stateOK : match audit.lastWorld with
        | none => audit.world = world ∧ trace = []
        | some lastWorld => audit.world = lastWorld := by
        cases trace with
        | nil =>
            obtain ⟨final, lastNone⟩ := state
            change audit.lastWorld = none at lastNone
            rw [lastNone]
            exact ⟨final, rfl⟩
        | cons event remaining =>
            change audit.lastWorld = some audit.world at state
            rw [state]
      change FlattenTerminalObservation ops input.values world reply audit
      unfold FlattenTerminalObservation
      rw [recorded]
      refine ⟨prefixOf, delegates, ?_, order, balance.1, balance.2.1,
        (flattenTraceSplatArguments body).2, errors.1, stateOK, ?_⟩
      · intro args result selected
        obtain ⟨argsEq, depth⟩ := suffix args result selected
        have nonempty : input.values ≠ [] := by
          intro nil
          rw [nil] at depth
          exact Nat.not_lt_zero _ depth
        exact ⟨argsEq, started nonempty, depth⟩
      · cases reply with
        | error error => exact errors.2
        | ok value =>
            refine ⟨errors.2, ?_⟩
            have good := balance.2.2
            change ((if d.isEmpty then c.map Prod.fst = input.values ∧
              s.length = input.values.length - 1 else s.length = c.length) ∧
              match s.getLast? with
              | some call => call.reply = .ok value
              | none => match d with
                | [] => if input.values.isEmpty then value = ops.emptyTuple
                    else ∃ original, c.getLast? = some (original, .ok value)
                | [(_, result)] => result = .ok value
                | _ => False) at good
            cases selected : d with
            | nil =>
                rw [show flattenTailObservations trace = [] from selected]
                have complete : c.map Prod.fst = input.values ∧
                    s.length = input.values.length - 1 := by simpa [selected] using good.1
                refine ⟨complete.1, complete.2, ?_⟩
                cases values : input.values with
                | nil =>
                    have noConversions : c = [] := by simpa [values] using complete.1
                    have noSplats : s = [] := by simpa [values] using complete.2
                    refine ⟨?_, ?_⟩
                    · simpa [selected, noSplats, values] using good.2
                    · rw [show flattenConstructorObservations trace = [] from noConversions,
                        show flattenTailObservations trace = [] from selected,
                        show flattenSplatObservations trace = [] from noSplats] at order
                      exact order
                | cons head tail =>
                    cases splats : s with
                    | nil =>
                        rw [show flattenSplatObservations trace = [] from splats]
                        simpa [splats, selected, values] using good.2
                    | cons call rest =>
                        rw [show flattenSplatObservations trace = call :: rest from splats]
                        have nonempty : s ≠ [] := by rw [splats]; simp
                        let last := s.getLast nonempty
                        have atEnd : s.getLast? = some last := List.getLast?_eq_getLast nonempty
                        exact ⟨last, by simpa [splats] using atEnd, by simpa [atEnd] using good.2⟩
            | cons first rest =>
                have lone : rest = [] := by
                  have count : d.length ≤ 1 := delegates
                  rw [selected] at count
                  simpa using count
                subst rest
                rw [show flattenTailObservations trace = [first] from selected]
                have count : s.length = c.length := by simpa [selected] using good.1
                obtain ⟨_, depth⟩ := suffix first.1 first.2 (by simpa using selected)
                have nonemptyInput : input.values ≠ [] := by
                  intro nil
                  rw [nil] at depth
                  exact Nat.not_lt_zero _ depth
                have nonempty : s ≠ [] := List.length_pos_iff.mp (count ▸ started nonemptyInput)
                let last := s.getLast nonempty
                have atEnd : s.getLast? = some last := List.getLast?_eq_getLast nonempty
                exact ⟨count, last, atEnd, by simpa [atEnd] using good.2⟩

theorem FlattenRecursiveRuntimeReasonable_proven : FlattenRecursiveRuntimeReasonable :=
  FlattenRecursiveRuntimeReasonable_weaken FlattenRecursiveRuntime_proven

end Models2Group3

def withReasonableTier (entry : Entry) : Entry :=
  match entry.id with
  | "multidimensional-flatten-recursive-runtime" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.FlattenRecursiveRuntimeReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.FlattenRecursiveRuntimeReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.FlattenRecursiveRuntimeReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.FlattenRecursiveRuntime_proven }
  | "multidimensional-cartesian-show-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CartesianShowObservationsCorrectReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CartesianShowObservationsCorrectReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CartesianShowObservationsCorrectReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CartesianShowObservationsCorrect_proven }
  | "multidimensional-cartesian-coordinate-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CoordinateAccessObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CoordinateAccessObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CoordinateAccessObservationsReasonable_proven,
      status := .refuted,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CoordinateAccessObservations_refuted,
      issue := "The runtime throws the correct :trunc error; the statement expects :Int64.",
      notes := "Runtime witness: bundle_multidimensional_witnesses.jl, CartesianIndex()[Int128(typemax(Int64)) + 1]." }
  | "multidimensional-cartesian-primitive-coordinate-access" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PrimitiveCoordinateAccessCorrectReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PrimitiveCoordinateAccessCorrectReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PrimitiveCoordinateAccessCorrectReasonable_proven,
      status := .refuted,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PrimitiveCoordinateAccessCorrect_refuted,
      issue := "The runtime throws the correct :trunc error; the statement expects :Int64.",
      notes := "Runtime witness: bundle_multidimensional_witnesses.jl, CartesianIndex()[Int128(typemax(Int64)) + 1]." }
  | "multidimensional-cartesian-bigint-coordinate-access" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.BigIntegerCoordinateAccessCorrectReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.BigIntegerCoordinateAccessCorrectReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.BigIntegerCoordinateAccessCorrectReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.BigIntegerCoordinateAccessCorrect_proven }
  | "multidimensional-region-show-runtime" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionShowRuntimeReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionShowRuntimeReasonable_weaken,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionShowRuntime_proven }
  | "multidimensional-region-plain-show-runtime" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionPlainShowRuntimeReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionPlainShowRuntimeReasonable_weaken,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionPlainShowRuntime_proven }
  | "multidimensional-atomic-wrapper-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.AtomicWrapperObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.AtomicWrapperObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.AtomicWrapperObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.AtomicWrapperObservations_proven }
  | "multidimensional-atomic-cartesian-linearization" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.AtomicCartesianLinearizationCorrectReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.AtomicCartesianLinearizationCorrectReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.AtomicCartesianLinearizationCorrectReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.AtomicCartesianLinearizationCorrect_proven }
  | "multidimensional-cartesian-integer-constructor-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.IntegerConstructorObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.IntegerConstructorObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.IntegerConstructorObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.IntegerConstructorObservations_proven }
  | "multidimensional-cartesian-primitive-integer-coordinates" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PrimitiveIntegerConstructorsCorrectReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PrimitiveIntegerConstructorsCorrectReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PrimitiveIntegerConstructorsCorrectReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PrimitiveIntegerConstructorsCorrect_proven }
  | "multidimensional-cartesian-primitive-number-conversion" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CartesianPrimitiveNumberConversionCorrectReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CartesianPrimitiveNumberConversionCorrectReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CartesianPrimitiveNumberConversionCorrectReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CartesianPrimitiveNumberConversionCorrect_proven }
  | "multidimensional-cartesian-primitive-tuple-conversion" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CartesianPrimitiveTupleConversionCorrectReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CartesianPrimitiveTupleConversionCorrectReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CartesianPrimitiveTupleConversionCorrectReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CartesianPrimitiveTupleConversionCorrect_proven }
  | "multidimensional-ordinal-region-constructor-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.OrdinalRegionObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.OrdinalRegionObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.OrdinalRegionObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.OrdinalRegionObservations_proven }
  | "multidimensional-dimension-normalization-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.DimensionNormalizationObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.DimensionNormalizationObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.DimensionNormalizationObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.DimensionNormalizationObservations_proven }
  | "multidimensional-native-dimension-normalization" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.NativeDimensionNormalizationCorrectReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.NativeDimensionNormalizationCorrectReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.NativeDimensionNormalizationCorrectReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.NativeDimensionNormalizationCorrect_proven }
  | "multidimensional-region-size-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionSizeObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionSizeObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionSizeObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionSizeObservations_proven }
  | "multidimensional-mapped-constructor-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.MappedConstructorObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.MappedConstructorObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.MappedConstructorObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.MappedConstructorObservations_proven }
  | "multidimensional-region-equality-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionEqualityObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionEqualityObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionEqualityObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionEqualityObservations_proven }
  | "multidimensional-region-membership-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionMembershipObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionMembershipObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionMembershipObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionMembershipObservations_proven }
  | "multidimensional-region-equality-native" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionEqualityNativeCorrectReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionEqualityNativeCorrectReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionEqualityNativeCorrectReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionEqualityNativeCorrect_proven }
  | "multidimensional-region-membership-native" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionMembershipNativeCorrectReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionMembershipNativeCorrectReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionMembershipNativeCorrectReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionMembershipNativeCorrect_proven }
  | "multidimensional-region-all-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionAllObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionAllObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionAllObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionAllObservations_proven }
  | "multidimensional-region-all-default-truth" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionAllDefaultTruthCorrectReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionAllDefaultTruthCorrectReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionAllDefaultTruthCorrectReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionAllDefaultTruthCorrect_proven }
  | "multidimensional-simd-outer-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.SimdOuterObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.SimdOuterObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.SimdOuterObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.SimdOuterObservations_proven }
  | "multidimensional-simd-index-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.SimdIndexObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.SimdIndexObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.SimdIndexObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.SimdIndexObservations_proven }
  | "multidimensional-partition-indexed-helper-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PartitionIndexedObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PartitionIndexedObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PartitionIndexedObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PartitionIndexedObservations_proven }
  | "multidimensional-partition-cartesian-helper-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PartitionCartesianObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PartitionCartesianObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PartitionCartesianObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PartitionCartesianObservations_proven }
  | "multidimensional-partition-native-endpoint-conservation" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PartitionNativeIndexedConservationReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PartitionNativeIndexedConservationReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PartitionNativeIndexedConservationReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PartitionNativeIndexedConservation_proven }
  | "multidimensional-partition-native-cartesian-conservation" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PartitionNativeCartesianConservationReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PartitionNativeCartesianConservationReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PartitionNativeCartesianConservationReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PartitionNativeCartesianConservation_proven }
  | "multidimensional-partition-simd-index-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PartitionSimdIndexObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PartitionSimdIndexObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PartitionSimdIndexObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PartitionSimdIndexObservations_proven }
  | "multidimensional-dense-parent-match-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.ParentMatchDenseObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.ParentMatchDenseObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.ParentMatchDenseObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.ParentMatchDenseObservations_proven }
  | "multidimensional-strided-parent-match-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.ParentMatchStridedObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.ParentMatchStridedObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.ParentMatchStridedObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.ParentMatchStridedObservations_proven }
  | "multidimensional-prechecked-cartesian-first-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PrecheckedCartesianFirstObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PrecheckedCartesianFirstObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PrecheckedCartesianFirstObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PrecheckedCartesianFirstObservations_proven }
  | "multidimensional-prechecked-special-next-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PrecheckedSpecialNextObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PrecheckedSpecialNextObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PrecheckedSpecialNextObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.PrecheckedSpecialNextObservations_proven }
  | "multidimensional-integer-assigned-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.IntegerAssignedObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.IntegerAssignedObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.IntegerAssignedObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.IntegerAssignedObservations_proven }
  | "multidimensional-circshift-generic-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CircshiftGenericObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CircshiftGenericObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CircshiftGenericObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CircshiftGenericObservations_proven }
  | "multidimensional-colon-indices-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.ColonIndicesObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.ColonIndicesObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.ColonIndicesObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.ColonIndicesObservations_proven }
  | "multidimensional-index-rank-protocol" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.IndexRankCompleteProtocolReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.IndexRankCompleteProtocolReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.IndexRankCompleteProtocolReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.IndexRankCompleteProtocol_proven }
  | "multidimensional-index-rank-native-counts" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.IndexRankNativeAccountingReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.IndexRankNativeAccountingReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.IndexRankNativeAccountingReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.IndexRankNativeAccounting_proven }
  | "multidimensional-index-metadata-protocol" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.IndexMetadataCompleteProtocolReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.IndexMetadataCompleteProtocolReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.IndexMetadataCompleteProtocolReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.IndexMetadataCompleteProtocol_proven,
      notes := "Covers ordinary recursion, selected recursive methods, and dynamic splatting over arbitrary effectful callees." }
  | "multidimensional-index-metadata-values" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.IndexMetadataTupleValuesCorrectReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.IndexMetadataTupleValuesCorrectReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.IndexMetadataTupleValuesCorrectReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.IndexMetadataTupleValuesCorrect_proven,
      notes := "Uses an independent positional specification and covers arbitrary tuple metadata, getter errors, unsupported tails, and state changes." }
  | "multidimensional-logical-array-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.LogicalArrayObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.LogicalArrayObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.LogicalArrayObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.LogicalArrayObservations_proven }
  | "multidimensional-overlap-complete-protocol" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.OverlapCompleteProtocolReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.OverlapCompleteProtocolReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.OverlapCompleteProtocolReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.OverlapCompleteProtocol_proven }
  | "multidimensional-overlap-native-scalars" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.OverlapNativeScalarsCorrectReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.OverlapNativeScalarsCorrectReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.OverlapNativeScalarsCorrectReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.OverlapNativeScalarsCorrect_proven }
  | "multidimensional-overlap-own-head" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.OverlapOwnHeadProtocolReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.OverlapOwnHeadProtocolReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.OverlapOwnHeadProtocolReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.OverlapOwnHeadProtocol_proven }
  | "multidimensional-cartesian-range-membership-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RangeMembershipObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RangeMembershipObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RangeMembershipObservationsReasonable_proven }
  | "multidimensional-cartesian-range-membership-native-geometry" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RangeMembershipConcreteGeometryReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RangeMembershipConcreteGeometryReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RangeMembershipConcreteGeometryReasonable_proven }
  | "multidimensional-sized-integer-native-padding" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.NativeSizedIntegerForwardCorrectReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.NativeSizedIntegerForwardCorrectReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.NativeSizedIntegerForwardCorrectReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.NativeSizedIntegerForwardCorrect_proven }
  | "multidimensional-mixed-constructor-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.MixedConstructorObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.MixedConstructorObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.MixedConstructorObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.MixedConstructorObservations_proven }
  | "multidimensional-mixed-tuple-forward-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.MixedTupleConstructorObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.MixedTupleConstructorObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.MixedTupleConstructorObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.MixedTupleConstructorObservations_proven }
  | "multidimensional-cartesian-scale-left-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CartesianScaleLeftObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CartesianScaleLeftObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CartesianScaleLeftObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CartesianScaleLeftObservations_proven }
  | "multidimensional-cartesian-scale-right-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CartesianScaleRightObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CartesianScaleRightObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CartesianScaleRightObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CartesianScaleRightObservations_proven }
  | "multidimensional-cartesian-scale-native-conservation" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.NativeCartesianScaleConservationReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.NativeCartesianScaleConservationReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.NativeCartesianScaleConservationReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.NativeCartesianScaleConservation_proven }
  | "multidimensional-unit-region-collect-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.UnitRegionCollectObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.UnitRegionCollectObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.UnitRegionCollectObservationsReasonable_proven }
  | "multidimensional-region-conversion-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionConversionObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionConversionObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionConversionObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionConversionObservations_proven }
  | "multidimensional-region-conversion-native" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionConversionNativeCorrectReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionConversionNativeCorrectReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionConversionNativeCorrectReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionConversionNativeCorrect_proven }
  | "multidimensional-region-unit-conversion-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionUnitConversionObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionUnitConversionObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionUnitConversionObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionUnitConversionObservations_proven }
  | "multidimensional-region-unit-conversion-native" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionUnitConversionNativeCorrectReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionUnitConversionNativeCorrectReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionUnitConversionNativeCorrectReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionUnitConversionNativeCorrect_proven }
  | "multidimensional-region-axes-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionAxesObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionAxesObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionAxesObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionAxesObservations_proven }
  | "multidimensional-region-offset-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionOffsetObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionOffsetObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionOffsetObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionOffsetObservations_proven }
  | "multidimensional-region-assigned-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionAssignedObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionAssignedObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionAssignedObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.RegionAssignedObservations_proven }
  | "multidimensional-circular-copy-observations" => { entry with
      rprop := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CircularCopyObservationsReasonable,
      rweaken := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CircularCopyObservationsReasonable_weaken,
      rstatus := .proven,
      rthm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CircularCopyObservationsReasonable_proven,
      status := .proven,
      thm := some ``JuliaLean.Proofs.base.multidimensional.Models2Group3.CircularCopyObservations_proven }
  | _ => entry

end JuliaLean.Proofs.base.multidimensional
