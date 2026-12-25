import JuliaLean.Proofs.base.multidimensional.index_iteration_contracts
import JuliaLean.Proofs.base.multidimensional.construction_contracts
import JuliaLean.Proofs.base.multidimensional.cartesian_numeric_conversion

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

local instance novemberObservationError {E S : Type} :
    MonadExceptOf Error (ConstructorObservationM E S) := constructorObservationError

private def novemberColonReturned {E A Axes Tail Selector Value : Type} :
    ColonEvent E A Axes Tail Selector Value → Option (Except E Value)
  | .splat _ reply => some reply
  | _ => none

private def novemberColonArguments {E A Axes Tail Selector Value : Type}
    (array : A) (axes : Axes) (selectors : List Selector)
    (events : List (ColonEvent E A Axes Tail Selector Value)) : Prop :=
  ∀ event ∈ events, match event with
    | .uncolon actual _ | .tail actual _ => actual = axes
    | .indices actual remaining actualSelectors _ =>
        actual = array ∧ actualSelectors = selectors ∧ .tail axes (.ok remaining) ∈ events
    | .splat operands _ =>
        ∃ head remainingAxes remaining,
          .uncolon axes (.ok head) ∈ events ∧
          .indices array remainingAxes selectors (.ok remaining) ∈ events ∧
          operands = [.inl [head], .inr remaining]

private theorem novemberColonTrace {E S A Axes Tail Selector Value : Type}
    (ops : ColonIndicesOps (DimensionObservationM E S) A Axes Tail Selector Value)
    (array : A) (axes : Axes) (selectors : List Selector) (initial : S) :
    EarlySequenceObservation [0, 1, 2, 3] colonEventPhase colonEventError
      novemberColonReturned (novemberColonArguments array axes selectors) initial
      ((toIndicesColonOpen (observeColonOps ops) array axes selectors).run (initial, [])) := by
  exact earlySequence_four
    (phase := colonEventPhase) (error := colonEventError)
    (returned := novemberColonReturned)
    (coherent := novemberColonArguments array axes selectors)
    (a1 := ops.uncolon axes) (ev1 := ColonEvent.uncolon axes)
    (a2 := fun _ => ops.safeTail axes) (ev2 := fun _ => ColonEvent.tail axes)
    (a3 := fun _ remainingAxes => ops.toIndices array remainingAxes selectors)
    (ev3 := fun _ remainingAxes => ColonEvent.indices array remainingAxes selectors)
    (a4 := fun head _ remaining => ops.applyTupleSplat [.inl [head], .inr remaining])
    (ev4 := fun head _ remaining => ColonEvent.splat [.inl [head], .inr remaining])
    (hp1 := by intro reply; rfl) (hp2 := by intro head reply; rfl)
    (hp3 := by intro head axes reply; rfl) (hp4 := by intro head axes tail reply; rfl)
    (he1_ok := by intro head; rfl) (he1_err := by intro error; rfl)
    (he2_ok := by intro head axes; rfl) (he2_err := by intro head error; rfl)
    (he3_ok := by intro head axes tail; rfl) (he3_err := by intro head axes error; rfl)
    (he4_ok := by intro head axes tail value; rfl)
    (he4_err := by intro head axes tail error; rfl)
    (hret := by intro head axes tail reply; rfl)
    (hc1 := by intro error; simp [novemberColonArguments])
    (hc2 := by intro head error; simp [novemberColonArguments])
    (hc3 := by intro head axes error; simp [novemberColonArguments])
    (hc4 := by intro head axes tail reply; simp [novemberColonArguments])
    initial

private theorem novemberColonConclusion {E S A Axes Tail Selector Value : Type}
    (array : A) (axes : Axes) (selectors : List Selector) (initial : S)
    (outcome : Option (Except E Value ×
      (S × List (S × S × ColonEvent E A Axes Tail Selector Value))))
    : EarlySequenceObservation [0, 1, 2, 3] colonEventPhase colonEventError
      novemberColonReturned (novemberColonArguments array axes selectors) initial outcome →
    match outcome with
    | none => True
    | some (result, (final, records)) =>
        let events := records.map (fun record => record.2.2)
        ConstructorStateThread initial final records ∧
        (∃ suffix, events.map colonEventPhase ++ suffix = [0, 1, 2, 3]) ∧
        novemberColonArguments array axes selectors events ∧
        (∀ (k : Nat) (event : ColonEvent E A Axes Tail Selector Value),
          events[k]? = some event → ∀ error,
            colonEventError event = some error → k + 1 = events.length ∧ result = .error error) ∧
        (match result with
         | .ok value => ∃ operands, events.length = 4 ∧
             events.getLast? = some (.splat operands (.ok value))
         | .error error => ∃ event, events.getLast? = some event ∧ colonEventError event = some error) := by
  intro trace
  cases outcome with
  | none => trivial
  | some outcome =>
      rcases outcome with ⟨result, final, records⟩
      rcases trace with ⟨thread, arguments, phases, errors, terminal⟩
      refine ⟨thread, phases, arguments, errors, ?_⟩
      cases result with
      | error error => exact terminal
      | ok value =>
          rcases terminal with ⟨phases, event, last, returned⟩
          have length : (records.map (fun record => record.2.2)).length = 4 := by
            have equal := congrArg List.length phases
            simpa using equal
          cases event with
          | uncolon actual reply => cases returned
          | tail actual reply => cases returned
          | indices actual remaining actualSelectors reply => cases returned
          | splat operands reply =>
              have same : reply = .ok value := Option.some.inj returned
              subst reply
              exact ⟨operands, length, last⟩

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
attribute [local instance] novemberObservationError

theorem ColonIndicesObservationsReasonable_proven : ColonIndicesObservationsReasonable := by
  intro E S A Axes Tail Selector Value ops array axes selectors initial _ _
  exact novemberColonConclusion array axes selectors initial _
    (novemberColonTrace ops array axes selectors initial)

theorem ColonIndicesObservations_proven : ColonIndicesObservations := by
  intro E S A Axes Tail Selector Value ops array axes selectors initial _
  exact novemberColonConclusion array axes selectors initial _
    (novemberColonTrace ops array axes selectors initial)

private theorem primitiveNumberOutcome (target : PrimitiveNumberTarget) (x : I64) :
    PrimitiveNumberOutcome target x (convertCartesianNumber primitiveNumberConversionOps target x) := by
  have field : Models1Group5.coordinates [x] (.integer .i64 (int 1)) = .ok x := rfl
  simp only [convertCartesianNumber, field, liftResult, pure_bind]
  cases target with
  | bits ty =>
    have fact := Models1Group5.cartesianNumericConversionsCorrect_proven.1 ty x
    change (match (Models1Group5.CartesianConversion.bitsFromInt64 ty x).mapError fromCoreError with
      | .ok value => value.val = x.val
      | .error (.inexactError _) => ¬ Models1Group5.ConversionValueFits ty x.val
      | .error _ => False) at fact
    simp only [primitiveNumberConversionOps]
    cases h : (Models1Group5.CartesianConversion.bitsFromInt64 ty x).mapError fromCoreError with
    | ok value =>
      rw [h] at fact
      have fits : PrimitiveNumberFits (.bits ty) x.val := by
        change value.val = x.val at fact
        rw [← fact]
        exact value.property
      simp [Except.map, PrimitiveNumberOutcome, PrimitiveNumberHasType,
        JuliaLean.base.tuple.Index.value, fact, fits]
    | error error =>
      rw [h] at fact
      cases error <;> simp_all [Except.map, PrimitiveNumberOutcome, PrimitiveNumberFits,
        Models1Group5.ConversionValueFits]
  | boolean =>
    have fact := Models1Group5.cartesianNumericConversionsCorrect_proven.2 x
    change (match (Models1Group5.CartesianConversion.boolFromInt64 x).mapError fromCoreError with
      | .ok value => x.val = if value then 1 else 0
      | .error (.inexactError _) => x.val ≠ 0 ∧ x.val ≠ 1
      | .error _ => False) at fact
    simp only [primitiveNumberConversionOps]
    cases h : (Models1Group5.CartesianConversion.boolFromInt64 x).mapError fromCoreError with
    | ok value =>
      rw [h] at fact
      cases value <;> simp_all [Except.map, PrimitiveNumberOutcome, PrimitiveNumberFits,
        PrimitiveNumberHasType, JuliaLean.base.tuple.Index.value]
    | error error =>
      rw [h] at fact
      cases error <;> simp_all [Except.map, PrimitiveNumberOutcome, PrimitiveNumberFits]

theorem CartesianPrimitiveNumberConversionCorrectReasonable_proven :
    CartesianPrimitiveNumberConversionCorrectReasonable := by
  intro target coordinate _
  exact primitiveNumberOutcome target coordinate

theorem CartesianPrimitiveNumberConversionCorrect_proven :
    CartesianPrimitiveNumberConversionCorrect := primitiveNumberOutcome

private theorem typedTupleFieldFits (target : Models1Group5.TupleScalarTarget)
    (value : JuliaLean.base.tuple.Index) (typed : PrimitiveTupleFieldHasType target value) :
    PrimitiveTupleFieldFits target value.value := by
  cases target <;> cases value <;>
    simp [PrimitiveTupleFieldHasType] at typed
  all_goals first
    | exact True.intro
    | subst_vars; exact Subtype.property _
    | rename_i b; cases b <;> simp [PrimitiveTupleFieldFits, JuliaLean.base.tuple.Index.value]

private theorem primitiveTupleOutcome (target : Models1Group5.TupleTarget64) (index : CI)
    (targetArity : PrimitiveTupleTargetArity target) (indexArity : TupleArity index) :
    PrimitiveTupleOutcome target index
      (convertCartesianTuple primitiveTupleConversionOps target index) := by
  cases target with
  | tuple =>
    change (index.map (JuliaLean.base.tuple.Index.integer .i64)).length = index.length ∧
      ∀ (k : Nat) (coordinate : I64), index[k]? = some coordinate →
        (index.map (JuliaLean.base.tuple.Index.integer .i64))[k]? =
          some (.integer .i64 coordinate)
    exact ⟨List.length_map _, fun _ _ present => by
      simp only [List.getElem?_map, present, Option.map_some]⟩
  | fixed fields =>
    have checked := Models1Group5.cartesianTupleConversionsCorrect_proven
      (.fixed fields) index targetArity indexArity
    change Models1Group5.TupleFixedConversionOutcome fields index
      (Models1Group5.convertIndexTuple (.fixed fields) index) at checked
    change PrimitiveTupleOutcome (.fixed fields) index
      (Models1Group5.convertIndexTuple (.fixed fields) index)
    by_cases arity : fields.length = index.length
    · have same : ¬ fields.length ≠ index.length := fun ne => ne arity
      simp only [PrimitiveTupleOutcome, Models1Group5.TupleFixedConversionOutcome,
        if_neg same] at checked ⊢
      split at checked <;> rename_i heq <;> rw [heq]
      · rename_i values
        obtain ⟨mathematics, types⟩ := checked
        have positions : PrimitiveTuplePositions fields index values := by
          refine ⟨by simpa only [List.length_map] using congrArg List.length mathematics, ?_⟩
          intro k field coordinate hf hc
          obtain ⟨value, hv, htype⟩ := types k field hf
          refine ⟨value, hv, htype, ?_⟩
          have atK := congrArg (fun xs : List Int => xs[k]?) mathematics
          simpa only [List.getElem?_map, hv, hc, Option.map_some, Option.some.injEq] using atK
        have noBad : ¬ PrimitiveTupleBadField fields index := by
          rintro ⟨k, field, coordinate, hf, hc, bad⟩
          obtain ⟨value, _, typed, equal⟩ := positions.2 k field coordinate hf hc
          exact bad (equal ▸ typedTupleFieldFits field value typed)
        simp [positions, noBad]
      · have bad : PrimitiveTupleBadField fields index := by
          obtain ⟨k, field, coordinate, hf, hc, rejected⟩ := checked
          exact ⟨k, field, coordinate, hf, hc, by cases field <;> exact rejected⟩
        simp [bad]
      · exact False.elim checked
    · simpa only [PrimitiveTupleOutcome, Models1Group5.TupleFixedConversionOutcome,
        if_pos arity] using checked

theorem CartesianPrimitiveTupleConversionCorrectReasonable_proven :
    CartesianPrimitiveTupleConversionCorrectReasonable := by
  intro target index _ _ targetArity indexArity
  exact primitiveTupleOutcome target index targetArity indexArity

theorem CartesianPrimitiveTupleConversionCorrect_proven :
    CartesianPrimitiveTupleConversionCorrect := primitiveTupleOutcome

end JuliaLean.Proofs.base.multidimensional.Models2Group3
