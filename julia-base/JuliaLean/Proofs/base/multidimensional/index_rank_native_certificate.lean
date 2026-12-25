import JuliaLean.Proofs.base.multidimensional.index_overlap_contracts

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.Reasonable

private def middleReasonableCI (xs : CI) : Prop :=
  ReasonableInt (xs.length : Int) ∧ ∀ x ∈ xs, ReasonableJInt x

private def middleReasonableTypeRank : Models1Group6.TypeRank → Prop
  | .machineInt value => ReasonableJInt value
  | .other => True

private def middleReasonableMetadata : Models1Group6.IndexMetadata → Prop
  | .cartesian coordinates => middleReasonableCI coordinates
  | .array rank | .boolArray rank => middleReasonableTypeRank rank
  | .cartesianArray rank elementRank =>
      middleReasonableTypeRank rank ∧ middleReasonableTypeRank elementRank
  | .other | .colon => True

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

attribute [local instance] indexObservationError

private theorem middle_map_constant {A B : Type} (values : List A) (value : B) :
    values.map (fun _ => value) = List.replicate values.length value := by
  induction values with
  | nil => rfl
  | cons head tail ih => simpa only [List.map_cons, List.length_cons, List.replicate_succ] using congrArg (value :: ·) ih

private theorem middle_map_replicate {A B : Type} (function : A → B) (count : Nat) (value : A) :
    (List.replicate count value).map function = List.replicate count (function value) := by
  induction count with
  | zero => rfl
  | succ count ih => simp only [List.replicate_succ, List.map_cons, ih]

private theorem middle_replicate_append {A : Type} (left right : Nat) (value : A) :
    List.replicate left value ++ List.replicate right value = List.replicate (left + right) value := by
  induction left with
  | zero => simp
  | succ left ih => simp [List.replicate_succ, ih, Nat.succ_add]

private theorem middle_rank_checked (generated : Bool) (rank : Models1Group6.TypeRank) :
    match indexRankFailure (.checked rank) with
    | some failure => ∃ error, Models1Group6.ntupleTrueTypeRank rank generated = .error error ∧
        indexRankFailureClass failure error
    | none => Models1Group6.ntupleTrueTypeRank rank generated =
        .ok (List.replicate (indexRankContributionCount (.checked rank)) true) := by
  cases rank with
  | other => exact ⟨.typeError, rfl, Or.inl ⟨rfl, rfl⟩⟩
  | machineInt value =>
      have zero : (int 0).val = 0 := by decide
      by_cases negative : value.val < 0
      · simp only [indexRankFailure, negative, ↓reduceIte]
        refine ⟨.argumentError ("tuple length should be ≥ 0, got " ++ toString value.val), ?_, ?_⟩
        · simp [Models1Group6.ntupleTrueTypeRank, Models1Group6.assertTypeRank,
            JuliaLean.Proofs.base.int.le_eq, zero, negative,
            Bind.bind, Except.bind, Pure.pure, Except.pure]
          rfl
        · exact Or.inr ⟨rfl, _, rfl⟩
      · simp only [indexRankFailure, negative, ↓reduceIte, indexRankContributionCount]
        cases generated <;>
          simp [Models1Group6.ntupleTrueTypeRank, Models1Group6.assertTypeRank,
            JuliaLean.Proofs.base.int.le_eq, zero, negative, middle_map_constant,
            Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem middle_rank_markers (mode : IndexRankMode) (generated : Bool)
    (metadata : Models1Group6.IndexMetadata) :
    match indexRankFailure (indexRankContribution mode metadata) with
    | some failure => ∃ error, indexRankMarkers mode generated metadata = .error error ∧
        indexRankFailureClass failure error
    | none => indexRankMarkers mode generated metadata =
        .ok (List.replicate (indexRankContributionCount (indexRankContribution mode metadata)) true) := by
  cases mode with
  | consumed =>
      cases metadata with
      | cartesian coordinates =>
          simp [indexRankMarkers, indexRankContribution, indexRankFailure,
            indexRankContributionCount, indexNdimsCartesian, middle_map_constant]
      | cartesianArray rank elementRank => exact middle_rank_checked generated elementRank
      | array rank => rfl
      | boolArray rank => rfl
      | colon => rfl
      | other => rfl
  | retained =>
      cases metadata with
      | cartesian coordinates => rfl
      | cartesianArray rank elementRank => exact middle_rank_checked generated rank
      | array rank => exact middle_rank_checked generated rank
      | boolArray rank => rfl
      | colon => rfl
      | other => rfl

private theorem middle_rank_closed {C : Type} (inputs : List Models1Group6.IndexMetadata) :
    indexRankHasCustom (inputs.map (IndexRankInput.native (Custom := C))) = false := by
  induction inputs with
  | nil => rfl
  | cons head tail ih =>
      simpa only [List.map_cons, indexRankHasCustom, List.any_cons, Bool.false_or] using ih

private theorem middle_index_bind_run {E S A B : Type}
    (action : IndexObservationM E S A) (next : A → IndexObservationM E S B)
    (initial : S) :
    (action >>= next).run initial =
      match action.run initial with
      | none => none
      | some (.error error, final) => some (.error error, final)
      | some (.ok value, final) => (next value).run final := by
  simp only [ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind,
    ExceptT.bindCont, StateT.bind, Option.bind, Pure.pure, StateT.pure]
  cases action initial with
  | none => rfl
  | some pair =>
      rcases pair with ⟨reply, final⟩
      cases reply <;> rfl

private theorem middle_rank_run {E S C V T : Type}
    (ops : IndexRankOps (IndexObservationM E S) C V T)
    (mode : IndexRankMode) (generated : Bool)
    (inputs : List Models1Group6.IndexMetadata) (initial : S) :
    match ((inputs.map (indexRankContribution mode)).filterMap indexRankFailure).head? with
    | some failure => ∃ error,
        (indexRankDispatch ops mode generated (inputs.map IndexRankInput.native)).run initial =
          some (.error (.inl error), initial) ∧ indexRankFailureClass failure error
    | none =>
        (indexRankDispatch ops mode generated (inputs.map IndexRankInput.native)).run initial =
          some (.ok (.inl (List.replicate
            (((inputs.map (indexRankContribution mode)).map indexRankContributionCount).sum)
            (.inl true))), initial) := by
  induction inputs with
  | nil => rfl
  | cons head tail ih =>
      have closed := middle_rank_closed (C := C) (head :: tail)
      simp only [List.map_cons] at closed
      have markers := middle_rank_markers mode generated head
      cases failure : indexRankFailure (indexRankContribution mode head) with
      | some failureValue =>
          rw [failure] at markers
          rcases markers with ⟨error, evaluated, classified⟩
          simp only [List.map_cons, List.filterMap_cons, failure, List.head?_cons]
          refine ⟨error, ?_, classified⟩
          rw [indexRankDispatch]
          simp only [closed, Bool.false_eq_true, ↓reduceIte, indexRankMetadata, evaluated]
          rfl
      | none =>
          rw [failure] at markers
          simp only [List.map_cons, List.filterMap_cons, failure, List.sum_cons]
          cases tailFailure : ((tail.map (indexRankContribution mode)).filterMap indexRankFailure).head? with
          | some failureValue =>
              rw [tailFailure] at ih
              rcases ih with ⟨error, evaluated, classified⟩
              refine ⟨error, ?_, classified⟩
              rw [indexRankDispatch]
              simp only [closed, Bool.false_eq_true, ↓reduceIte, indexRankMetadata, markers, pure_bind]
              rw [middle_index_bind_run, evaluated]
          | none =>
              rw [tailFailure] at ih
              rw [indexRankDispatch]
              simp only [closed, Bool.false_eq_true, ↓reduceIte, indexRankMetadata, markers, pure_bind]
              rw [middle_index_bind_run, ih]
              simp [indexRankAppend, middle_map_constant, middle_map_replicate, middle_replicate_append,
                ExceptT.run, ExceptT.mk, Pure.pure, ExceptT.pure, StateT.pure]

private theorem middle_rank_method_dispatch {E S C V T : Type}
    (ops : IndexRankOps (IndexObservationM E S) C V T)
    (mode : IndexRankMode) (generated : Bool)
    (head : Models1Group6.IndexMetadata) (tail : List Models1Group6.IndexMetadata) :
    indexRankMethod ops mode generated (.native head) (tail.map IndexRankInput.native) =
      indexRankDispatch ops mode generated ((head :: tail).map IndexRankInput.native) := by
  have closed := middle_rank_closed (C := C) (head :: tail)
  simp only [List.map_cons] at closed
  rw [List.map_cons, indexRankDispatch]
  simp only [closed, Bool.false_eq_true, ↓reduceIte, indexRankMetadata, indexRankMethod]

private theorem middle_rank_native : IndexRankNativeAccounting := by
  intro mode generated head tail inputs constructible
  dsimp only
  let ops : IndexRankOps (IndexObservationM Empty Unit) Empty Empty Empty := {
    applyIterateOther := fun _ impossible => nomatch impossible }
  change (match (indexRankMethod ops mode generated (.native head)
      (tail.map IndexRankInput.native)).run () with
    | some (result, ()) => IndexRankMathematicalOutcome mode
        ((head :: tail).map IndexRankInput.native) result
    | none => False)
  rw [middle_rank_method_dispatch]
  have outcome := middle_rank_run ops mode generated (head :: tail) ()
  cases failed : ((((head :: tail).map (indexRankContribution mode)).filterMap indexRankFailure).head?) with
  | some failure =>
      rw [failed] at outcome
      rcases outcome with ⟨error, evaluated, classified⟩
      rw [evaluated]
      simp only [IndexRankMathematicalOutcome, indexRankRequirements, List.map_map,
        Function.comp_def, indexRankMetadata, failed]
      exact ⟨error, rfl, classified⟩
  | none =>
      rw [failed] at outcome
      rw [outcome]
      simp only [IndexRankMathematicalOutcome, indexRankRequirements, indexRankCount,
        List.map_map, Function.comp_def, indexRankMetadata, failed]


private theorem middle_forall_get_cons {A : Type} (head : A) (tail : List A)
    (property : Nat → A → Prop) :
    (∀ k value, (head :: tail)[k]? = some value → property k value) ↔
      property 0 head ∧ (∀ k value, tail[k]? = some value → property (k + 1) value) := by
  constructor
  · intro all
    exact ⟨all 0 head rfl, fun k value present => all (k + 1) value present⟩
  · rintro ⟨first, remaining⟩ k value present
    cases k with
    | zero =>
        have same : head = value := Option.some.inj present
        subst value
        exact first
    | succ k => exact remaining k value present

private theorem middle_region_thread_nil {S Event : Type} (state : S) :
    RegionConversionStateThread (Event := Event) state state [] := by
  simp [RegionConversionStateThread]

private theorem middle_region_thread_one {S Event : Type}
    (initial final : S) (event : Event) :
    RegionConversionStateThread initial final [(initial, final, event)] := by
  simp [RegionConversionStateThread, middle_forall_get_cons]

private theorem middle_region_thread_two {S Event : Type}
    (initial middle final : S) (first second : Event) :
    RegionConversionStateThread initial final
      [(initial, middle, first), (middle, final, second)] := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro record present
    have same : (initial, middle, first) = record := Option.some.inj present
    subst record
    rfl
  · intro position left right leftAt rightAt
    cases position with
    | zero =>
        have leftSame : (initial, middle, first) = left := Option.some.inj leftAt
        have rightSame : (middle, final, second) = right := Option.some.inj rightAt
        subst left right
        rfl
    | succ position =>
        cases position with
        | zero => cases rightAt
        | succ position => cases leftAt
  · intro record present
    have same : (middle, final, second) = record := Option.some.inj present
    subst record
    rfl

private def middle_rank_prefix {V T : Type} (count : Nat) : IndexRankResult V T → IndexRankResult V T
  | .inl fields => .inl (List.replicate count (.inl true) ++ fields)
  | .inr other => .inr other

private theorem middle_rank_count_cons {C : Type} (mode : IndexRankMode)
    (head : IndexRankInput C) (tail : List (IndexRankInput C)) :
    indexRankCount mode (head :: tail) =
      indexRankContributionCount (indexRankContribution mode (indexRankMetadata head)) +
        indexRankCount mode tail := by
  rfl

@[simp] private theorem middle_rank_count_singleton {C : Type} (mode : IndexRankMode)
    (head : IndexRankInput C) :
    indexRankCount mode [head] =
      indexRankContributionCount (indexRankContribution mode (indexRankMetadata head)) := by
  simp [indexRankCount, indexRankRequirements]

private theorem middle_rank_valid_cons {C : Type} (mode : IndexRankMode)
    (head : IndexRankInput C) (tail : List (IndexRankInput C))
    (headValid : indexRankFailure (indexRankContribution mode (indexRankMetadata head)) = none)
    (tailValid : IndexRankValid mode tail) : IndexRankValid mode (head :: tail) := by
  simpa only [IndexRankValid, indexRankRequirements, List.map_cons,
    List.filterMap_cons, headValid] using tailValid

private theorem middle_rank_math_cons {C V T E : Type} (mode : IndexRankMode)
    (head : IndexRankInput C) (tail : List (IndexRankInput C))
    (headValid : indexRankFailure (indexRankContribution mode (indexRankMetadata head)) = none)
    (actual : Except (Sum Error E) (IndexRankResult V T))
    (meaning : IndexRankMathematicalOutcome mode tail actual) :
    IndexRankMathematicalOutcome mode (head :: tail)
      (actual.map (middle_rank_prefix (indexRankCount mode [head]))) := by
  simp only [IndexRankMathematicalOutcome, indexRankRequirements,
    List.map_cons, List.filterMap_cons, headValid] at meaning ⊢
  cases failure : ((tail.map (fun input => indexRankContribution mode (indexRankMetadata input))).filterMap
      indexRankFailure).head? with
  | some code =>
      simp only [failure] at meaning ⊢
      obtain ⟨error, rfl, classified⟩ := meaning
      exact ⟨error, rfl, classified⟩
  | none =>
      simp only [failure] at meaning ⊢
      subst actual
      simp only [Except.map, middle_rank_prefix, middle_rank_count_cons,
        show indexRankCount mode ([] : List (IndexRankInput C)) = 0 from rfl, Nat.add_zero,
        middle_replicate_append]

private theorem middle_rank_math_not_other {C V T E : Type} (mode : IndexRankMode)
    (inputs : List (IndexRankInput C)) (other : T) :
    ¬ IndexRankMathematicalOutcome (V := V) (E := E) mode inputs (.ok (.inr other)) := by
  unfold IndexRankMathematicalOutcome
  cases failure : ((indexRankRequirements mode inputs).filterMap indexRankFailure).head? <;> simp

private theorem middle_rank_trace_not_other {C V T E : Type} (mode : IndexRankMode)
    (inputs : List (IndexRankInput C)) (events : List (IndexRankEvent E C V T)) (other : T) :
    ¬ IndexRankTraceMeaning mode inputs events (.ok (.inr other)) := by
  cases events with
  | nil => exact middle_rank_math_not_other mode inputs other
  | cons first rest =>
      cases rest with
      | nil =>
          cases first with
          | splat markers iterable reply => simp [IndexRankTraceMeaning]
          | selected observed suffix reply =>
              cases reply with
              | error error => simp [IndexRankTraceMeaning]
              | ok value => cases value <;> simp [IndexRankTraceMeaning]
      | cons second rest =>
          cases rest with
          | cons third rest => simp [IndexRankTraceMeaning]
          | nil =>
              cases first with
              | splat markers iterable reply => simp [IndexRankTraceMeaning]
              | selected observed suffix reply =>
                  cases reply with
                  | error error => simp [IndexRankTraceMeaning]
                  | ok value =>
                      cases value with
                      | inl fields => simp [IndexRankTraceMeaning]
                      | inr iterable =>
                          cases second with
                          | selected observed suffix reply => simp [IndexRankTraceMeaning]
                          | splat markers argument reply => cases reply <;> simp [IndexRankTraceMeaning]

private theorem middle_rank_trace_cons {C V T E : Type} (mode : IndexRankMode)
    (head : IndexRankInput C) (tail : List (IndexRankInput C))
    (headValid : indexRankFailure (indexRankContribution mode (indexRankMetadata head)) = none)
    (events : List (IndexRankEvent E C V T))
    (actual : Except (Sum Error E) (IndexRankResult V T))
    (meaning : IndexRankTraceMeaning mode tail events actual) :
    IndexRankTraceMeaning mode (head :: tail) events
      (actual.map (middle_rank_prefix (indexRankCount mode [head]))) := by
  cases events with
  | nil => exact middle_rank_math_cons mode head tail headValid actual meaning
  | cons first rest =>
      cases rest with
      | nil =>
          cases first with
          | splat markers iterable reply => cases meaning
          | selected observed suffix reply =>
              rcases meaning with ⟨modeIs, nonempty, custom, prior, prefixNonempty, inputs, valid, result⟩
              refine ⟨modeIs, nonempty, custom, head :: prior, by simp,
                congrArg (head :: ·) inputs, middle_rank_valid_cons mode head prior headValid valid, ?_⟩
              cases reply with
              | error error =>
                  subst actual
                  rfl
              | ok value =>
                  cases value with
                  | inr other => cases result
                  | inl fields =>
                      subst actual
                      simp only [Except.map, middle_rank_prefix, middle_rank_count_cons,
                        show indexRankCount mode ([] : List (IndexRankInput C)) = 0 from rfl,
                        Nat.add_zero, ← List.append_assoc, middle_replicate_append]
      | cons second rest =>
          cases rest with
          | cons third rest =>
              cases first with
              | splat => cases meaning
              | selected observed suffix reply =>
                  cases reply with
                  | error => cases second <;> cases meaning
                  | ok value => cases value <;> cases second <;> cases meaning
          | nil =>
              cases first with
              | splat markers iterable reply => cases meaning
              | selected observed suffix reply =>
                  cases reply with
                  | error error => cases second <;> cases meaning
                  | ok value =>
                      cases value with
                      | inl fields => cases second <;> cases meaning
                      | inr iterable =>
                          cases second with
                          | selected observed suffix reply => cases meaning
                          | splat markers argument reply =>
                              rcases meaning with ⟨modeIs, nonempty, custom, argumentIs,
                                prior, parent, inputs, valid, markerIs, result⟩
                              refine ⟨modeIs, nonempty, custom, argumentIs, head :: prior, parent,
                                congrArg (head :: ·) inputs,
                                middle_rank_valid_cons mode head (prior ++ [parent]) headValid valid,
                                markerIs, ?_⟩
                              cases reply with
                              | error error => subst actual; rfl
                              | ok fields =>
                                  subst actual
                                  simp only [Except.map, middle_rank_prefix, middle_rank_count_cons,
                                    show indexRankCount mode ([] : List (IndexRankInput C)) = 0 from rfl,
                                    Nat.add_zero, ← List.append_assoc, middle_replicate_append]

private theorem rankObservation_eq {E S Event A : Type}
    (action : IndexObservationM E S A) (event : Except (Sum Error E) A → Event) :
    observeIndexAction action event = observeConstructorAction action event := rfl

private def middle_rank_dispatch_terminal {E S C V T : Type} (mode : IndexRankMode)
    (inputs : List (IndexRankInput C)) (initial final : S)
    (actual : Except (Sum Error E) (IndexRankResult V T))
    (records : List (S × S × IndexRankEvent E C V T)) : Prop :=
  (RegionConversionStateThread initial final records ∧
    IndexRankTraceMeaning mode inputs (records.map fun record => record.2.2) actual) ∨
  (inputs ≠ [] ∧ indexRankHasCustom inputs = true ∧
    records = [(initial, final, .selected mode inputs actual)])

private theorem middle_rank_head_outcome {E S C V T : Type}
    (ops : IndexRankOps (IndexObservationM E S) C V T)
    (mode : IndexRankMode) (generated : Bool) (head : IndexRankInput C)
    (tail : List (IndexRankInput C)) (initial : S)
    (tailOutcome :
      match (indexRankDispatch (observeIndexRankOps ops) mode generated tail).run (initial, []) with
      | none => True
      | some (actual, (final, records)) =>
          middle_rank_dispatch_terminal mode tail initial final actual records) :
    match (indexRankMethod (observeIndexRankOps ops) mode generated head tail).run (initial, []) with
    | none => True
    | some (actual, (final, records)) =>
        RegionConversionStateThread initial final records ∧
        IndexRankTraceMeaning mode (head :: tail) (records.map fun record => record.2.2) actual := by
  have headMeaning := middle_rank_markers mode generated (indexRankMetadata head)
  cases failure : indexRankFailure (indexRankContribution mode (indexRankMetadata head)) with
  | some code =>
      rw [failure] at headMeaning
      obtain ⟨error, evaluated, classified⟩ := headMeaning
      simp only [indexRankMethod, evaluated]
      refine ⟨middle_region_thread_nil initial, ?_⟩
      simp only [IndexRankTraceMeaning, IndexRankMathematicalOutcome, indexRankRequirements,
        List.map_cons, List.filterMap_cons, failure, List.head?_cons]
      exact ⟨error, rfl, classified⟩
  | none =>
      rw [failure] at headMeaning
      have markers : indexRankMarkers mode generated (indexRankMetadata head) =
          .ok (List.replicate (indexRankCount mode [head]) true) := by
        simpa [indexRankCount, indexRankRequirements] using headMeaning
      simp only [indexRankMethod, markers, pure_bind]
      rw [middle_index_bind_run]
      cases called : (indexRankDispatch (observeIndexRankOps ops) mode generated tail).run (initial, []) with
      | none => trivial
      | some pair =>
          rcases pair with ⟨reply, middle, records⟩
          rw [called] at tailOutcome
          rcases tailOutcome with closed | selected
          · rcases closed with ⟨thread, meaning⟩
            have extended := middle_rank_trace_cons mode head tail failure _ reply meaning
            cases reply with
            | error error => exact ⟨thread, extended⟩
            | ok value =>
                cases value with
                | inr other => exact False.elim (middle_rank_trace_not_other mode tail _ other meaning)
                | inl fields =>
                    simpa [indexRankAppend, middle_map_replicate, middle_rank_prefix,
                      ExceptT.run, ExceptT.mk, Pure.pure, ExceptT.pure, StateT.pure]
                      using (show RegionConversionStateThread initial middle records ∧
                        IndexRankTraceMeaning mode (head :: tail) (records.map fun record => record.2.2)
                          (.ok (middle_rank_prefix (indexRankCount mode [head]) (.inl fields))) from
                        ⟨thread, extended⟩)
          · rcases selected with ⟨nonempty, custom, rfl⟩
            have valid : IndexRankValid mode [head] :=
              middle_rank_valid_cons mode head [] failure rfl
            cases reply with
            | error error =>
                refine ⟨middle_region_thread_one _ _ _, ?_⟩
                exact ⟨rfl, nonempty, custom, [head], by simp, rfl, valid, rfl⟩
            | ok value =>
                cases value with
                | inl fields =>
                    simp only [indexRankAppend, middle_map_replicate, List.length_replicate]
                    refine ⟨middle_region_thread_one _ _ _, ?_⟩
                    exact ⟨rfl, nonempty, custom, [head], by simp, rfl, valid, rfl⟩
                | inr iterable =>
                    simp only [indexRankAppend, middle_map_replicate, List.length_replicate,
                      observeIndexRankOps]
                    rw [rankObservation_eq, observeConstructorAction_bind_run]
                    cases splatted : (ops.applyIterateOther
                        (List.replicate (indexRankCount mode [head]) (.inl true)) iterable).run middle with
                    | none => trivial
                    | some pair =>
                        rcases pair with ⟨reply, final⟩
                        cases reply <;>
                          refine ⟨middle_region_thread_two _ _ _ _ _, ?_⟩ <;>
                          exact ⟨rfl, nonempty, custom, rfl, [], head, rfl, valid, rfl, rfl⟩

private theorem middle_rank_dispatch_outcome {E S C V T : Type}
    (ops : IndexRankOps (IndexObservationM E S) C V T)
    (mode : IndexRankMode) (generated : Bool) (inputs : List (IndexRankInput C))
    (initial : S) :
    match (indexRankDispatch (observeIndexRankOps ops) mode generated inputs).run (initial, []) with
    | none => True
    | some (actual, (final, records)) =>
        middle_rank_dispatch_terminal mode inputs initial final actual records := by
  induction inputs with
  | nil => exact Or.inl ⟨middle_region_thread_nil initial, rfl⟩
  | cons head tail ih =>
      by_cases custom : indexRankHasCustom (head :: tail) = true
      · cases selected : ops.selected mode (head :: tail) with
        | some action =>
            rw [indexRankDispatch]
            simp only [observeIndexRankOps, custom, selected, ↓reduceIte, Option.map_some]
            rw [rankObservation_eq, observeConstructorAction_run]
            cases action.run initial with
            | none => trivial
            | some pair =>
                rcases pair with ⟨reply, final⟩
                exact Or.inr ⟨by simp, custom, rfl⟩
        | none =>
            have headOutcome := middle_rank_head_outcome ops mode generated head tail initial ih
            rw [indexRankDispatch]
            simp only [observeIndexRankOps, custom, selected, ↓reduceIte, Option.map_none]
            change (match (indexRankMethod (observeIndexRankOps ops) mode generated head tail).run
                (initial, []) with
              | none => True
              | some (actual, (final, records)) =>
                  middle_rank_dispatch_terminal mode (head :: tail) initial final actual records)
            cases executed : (indexRankMethod (observeIndexRankOps ops) mode generated head tail).run (initial, []) with
            | none => trivial
            | some pair =>
                rcases pair with ⟨actual, final, records⟩
                rw [executed] at headOutcome
                exact Or.inl headOutcome
      · have headOutcome := middle_rank_head_outcome ops mode generated head tail initial ih
        rw [indexRankDispatch]
        simp only [custom, Bool.false_eq_true, ↓reduceIte]
        change (match (indexRankMethod (observeIndexRankOps ops) mode generated head tail).run
            (initial, []) with
          | none => True
          | some (actual, (final, records)) =>
              middle_rank_dispatch_terminal mode (head :: tail) initial final actual records)
        cases executed : (indexRankMethod (observeIndexRankOps ops) mode generated head tail).run (initial, []) with
        | none => trivial
        | some pair =>
            rcases pair with ⟨actual, final, records⟩
            rw [executed] at headOutcome
            exact Or.inl headOutcome

private theorem middle_rank_complete : IndexRankCompleteProtocol := by
  intro E S C V T ops mode generated head tail initial _
  exact middle_rank_head_outcome ops mode generated head tail initial
    (middle_rank_dispatch_outcome ops mode generated tail initial)

theorem IndexRankCompleteProtocolReasonable_proven : IndexRankCompleteProtocolReasonable :=
  IndexRankCompleteProtocolReasonable_weaken middle_rank_complete

theorem IndexRankCompleteProtocol_proven : IndexRankCompleteProtocol :=
  middle_rank_complete

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

theorem IndexRankNativeAccountingReasonable_proven : IndexRankNativeAccountingReasonable :=
  IndexRankNativeAccountingReasonable_weaken middle_rank_native

theorem IndexRankNativeAccounting_proven : IndexRankNativeAccounting :=
  middle_rank_native

end JuliaLean.Proofs.base.multidimensional.Models2Group3
