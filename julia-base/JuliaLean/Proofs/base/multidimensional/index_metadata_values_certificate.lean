import JuliaLean.Proofs.base.multidimensional.index_overlap_contracts

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Reasonable

private theorem earlyGetLastCons {A : Type} (head : A) (tail : List A) (value : A)
    (last : tail.getLast? = some value) : (head :: tail).getLast? = some value := by
  cases tail with
  | nil => cases last
  | cons _ _ => exact last

private theorem earlyConstructorThreadCons {S Event : Type}
    (initial middle final : S) (event : Event) (records : List (S × S × Event))
    (thread : ConstructorStateThread middle final records) :
    ConstructorStateThread initial final ((initial, middle, event) :: records) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro record last
    cases records with
    | nil =>
        have same : (initial, middle, event) = record := Option.some.inj last
        subst record
        exact thread.1
    | cons next remaining => exact thread.2.1 record last
  · intro k left right leftAt rightAt
    cases k with
    | zero =>
        have same : (initial, middle, event) = left := Option.some.inj leftAt
        subst left
        cases records with
        | nil => cases rightAt
        | cons next remaining =>
            have same : next = right := Option.some.inj rightAt
            subst right
            exact thread.1.symm
    | succ k => exact thread.2.2 k left right leftAt rightAt

private theorem earlyConstructorBindRun {E S A B : Type}
    (action : ConstructorObservationM E S A) (next : A → ConstructorObservationM E S B)
    (state : S) :
    (action >>= next).run state =
      match action.run state with
      | none => none
      | some (.error error, final) => some (.error error, final)
      | some (.ok value, final) => (next value).run final := by
  simp only [ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
    StateT.bind, Option.bind, Pure.pure, StateT.pure]
  cases action state with
  | none => rfl
  | some pair => rcases pair with ⟨result, final⟩; cases result <;> rfl

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

attribute [local instance] indexObservationError

private theorem metadataIndexAction_eq {E S Event A : Type}
    (action : IndexObservationM E S A) (event : Except (Sum Error E) A → Event) :
    observeIndexAction action event = observeConstructorAction action event := rfl

private theorem novemberRegionThreadCtor {S Event : Type} (initial final : S)
    (records : List (S × S × Event)) :
    RegionConversionStateThread initial final records ↔ ConstructorStateThread initial final records := by
  constructor
  · intro thread
    refine ⟨?_, ?_, thread.2.2.1⟩
    · cases records with
      | nil => exact thread.1 rfl
      | cons first rest => exact thread.2.1 first rfl
    · intro record last
      exact (thread.2.2.2 record last).symm
  · intro thread
    refine ⟨?_, ?_, thread.2.2, ?_⟩
    · intro empty
      subst records
      exact thread.1
    · intro record atHead
      cases records with
      | nil => cases atHead
      | cons first rest =>
          have same : first = record := Option.some.inj atHead
          subst record
          exact thread.1
    · intro record last
      exact (thread.2.1 record last).symm

private theorem novemberMetadataRealValues {R A C V : Type} (mode : IndexMetadataMode)
    (value : R) (inputs : List (Models1Group6.MetadataInput R A C))
    (chunks : List (List (Models1Group6.MetadataValue V))) :
    IndexMetadataPositionalValues mode (.real value :: inputs) chunks =
      (if mode = .lengths then [.integer (int 1)] else []) ++
        IndexMetadataPositionalValues mode inputs chunks := by
  unfold IndexMetadataPositionalValues
  rw [List.zipIdx_cons, List.flatMap_cons, List.zipIdx_succ]
  simp [List.flatMap_map, Function.comp_def, List.take_succ_cons, indexMetadataArrays]

private theorem novemberMetadataArrayValues {R A C V : Type} (mode : IndexMetadataMode)
    (reference : A) (inputs : List (Models1Group6.MetadataInput R A C))
    (chunk : List (Models1Group6.MetadataValue V))
    (chunks : List (List (Models1Group6.MetadataValue V))) :
    IndexMetadataPositionalValues mode (.array reference :: inputs) (chunk :: chunks) =
      chunk ++ IndexMetadataPositionalValues mode inputs chunks := by
  unfold IndexMetadataPositionalValues
  rw [List.zipIdx_cons, List.flatMap_cons, List.zipIdx_succ]
  simp [List.flatMap_map, Function.comp_def, List.take_succ_cons, indexMetadataArrays]

private def novemberMetadataTupleOutcome {E S R A C V : Type}
    (mode : IndexMetadataMode) (inputs : List (Models1Group6.MetadataInput R A C))
    (initial final : S) (records : List (S × S × IndexMetadataEvent E R A C V Empty))
    (result : Except (Sum Error E) (IndexMetadataResult V Empty)) : Prop :=
  let events := records.map (fun record => record.2.2)
  RegionConversionStateThread initial final records ∧
  (∀ event ∈ events, indexMetadataEventStage event = 0) ∧
  (match result with
  | .ok (.inl values) =>
      (∀ input ∈ inputs, ∀ other, input ≠ Models1Group6.MetadataInput.unsupported other) ∧
      indexMetadataReadReferences events = indexMetadataArrays inputs ∧
      values = IndexMetadataPositionalValues mode inputs (indexMetadataObservedChunks events)
  | .ok (.inr impossible) => nomatch impossible
  | .error error =>
      (∃ event, events.getLast? = some event ∧ indexMetadataEventError event = some error) ∨
      (∃ other, Models1Group6.MetadataInput.unsupported other ∈ inputs) ∧
        error = .inl (.methodError (match mode with
          | .lengths => "index_lengths" | .shape => "index_shape" | .sizes => "index_sizes")))

private theorem novemberMetadataRealPrepend {E S R A C V : Type}
    (mode : IndexMetadataMode) (value : R) (inputs : List (Models1Group6.MetadataInput R A C))
    (initial final : S) (records : List (S × S × IndexMetadataEvent E R A C V Empty))
    (result : Except (Sum Error E) (IndexMetadataResult V Empty))
    (observed : novemberMetadataTupleOutcome mode inputs initial final records result) :
    novemberMetadataTupleOutcome mode (.real value :: inputs) initial final records
      (result.map fun mapped => match mapped with
        | .inl values => .inl ((if mode = .lengths then [.integer (int 1)] else []) ++ values)
        | .inr impossible => nomatch impossible) := by
  rcases observed with ⟨thread, stages, terminal⟩
  refine ⟨thread, stages, ?_⟩
  cases result with
  | error error =>
      rcases terminal with failed | ⟨⟨other, present⟩, same⟩
      · exact Or.inl failed
      · exact Or.inr ⟨⟨other, List.mem_cons_of_mem _ present⟩, same⟩
  | ok mapped =>
      cases mapped with
      | inr impossible => nomatch impossible
      | inl values =>
          rcases terminal with ⟨supported, reads, valuesEqual⟩
          refine ⟨?_, ?_, ?_⟩
          · intro input present other
            rcases List.mem_cons.mp present with same | remaining
            · subst input
              intro impossible
              cases impossible
            · exact supported input remaining other
          · simpa only [indexMetadataArrays, List.filterMap_cons] using reads
          · rw [novemberMetadataRealValues, valuesEqual]

private theorem novemberMetadataArrayPrepend {E S R A C V : Type}
    (mode : IndexMetadataMode) (reference : A) (inputs : List (Models1Group6.MetadataInput R A C))
    (initial middle final : S)
    (event : IndexMetadataEvent E R A C V Empty)
    (chunk : List (Models1Group6.MetadataValue V))
    (stage : indexMetadataEventStage event = 0)
    (read : indexMetadataReadReferences [event] = [reference])
    (chunked : indexMetadataObservedChunks [event] = [chunk])
    (records : List (S × S × IndexMetadataEvent E R A C V Empty))
    (result : Except (Sum Error E) (IndexMetadataResult V Empty))
    (observed : novemberMetadataTupleOutcome mode inputs middle final records result) :
    novemberMetadataTupleOutcome mode (.array reference :: inputs) initial final
      ((initial, middle, event) :: records)
      (result.map fun mapped => match mapped with
        | .inl values => .inl (chunk ++ values)
        | .inr impossible => nomatch impossible) := by
  have readsCons : indexMetadataReadReferences
      (event :: records.map (fun record => record.2.2)) =
      reference :: indexMetadataReadReferences (records.map (fun record => record.2.2)) := by
    change indexMetadataReadReferences ([event] ++ records.map (fun record => record.2.2)) = _
    unfold indexMetadataReadReferences at read ⊢
    rw [List.filterMap_append, read]
    rfl
  have chunksCons : indexMetadataObservedChunks
      (event :: records.map (fun record => record.2.2)) =
      chunk :: indexMetadataObservedChunks (records.map (fun record => record.2.2)) := by
    change indexMetadataObservedChunks ([event] ++ records.map (fun record => record.2.2)) = _
    unfold indexMetadataObservedChunks at chunked ⊢
    rw [List.filterMap_append, chunked]
    rfl
  rcases observed with ⟨thread, stages, terminal⟩
  refine ⟨(novemberRegionThreadCtor _ _ _).mpr
    (earlyConstructorThreadCons initial middle final event records
      ((novemberRegionThreadCtor _ _ _).mp thread)), ?_, ?_⟩
  · intro observedEvent present
    rcases List.mem_cons.mp present with same | remaining
    · subst observedEvent
      exact stage
    · exact stages observedEvent remaining
  · cases result with
    | error error =>
        rcases terminal with ⟨last, atEnd, failed⟩ | ⟨⟨other, present⟩, same⟩
        · exact Or.inl ⟨last, earlyGetLastCons event _ _ atEnd, failed⟩
        · exact Or.inr ⟨⟨other, List.mem_cons_of_mem _ present⟩, same⟩
    | ok mapped =>
        cases mapped with
        | inr impossible => nomatch impossible
        | inl values =>
            rcases terminal with ⟨supported, reads, valuesEqual⟩
            refine ⟨?_, ?_, ?_⟩
            · intro input present other
              rcases List.mem_cons.mp present with same | remaining
              · subst input
                intro impossible
                cases impossible
              · exact supported input remaining other
            · change indexMetadataReadReferences (event :: records.map (fun record => record.2.2)) = _
              rw [readsCons, reads]
              rfl
            · change chunk ++ values =
                IndexMetadataPositionalValues mode (.array reference :: inputs)
                  (indexMetadataObservedChunks (event :: records.map (fun record => record.2.2)))
              rw [chunksCons, novemberMetadataArrayValues, valuesEqual]

private theorem novemberMetadataReadFailure {E S R A C V : Type}
    (mode : IndexMetadataMode) (reference : A) (inputs : List (Models1Group6.MetadataInput R A C))
    (initial final : S) (event : IndexMetadataEvent E R A C V Empty) (error : Sum Error E)
    (stage : indexMetadataEventStage event = 0)
    (failed : indexMetadataEventError event = some error) :
    novemberMetadataTupleOutcome mode (.array reference :: inputs) initial final
      [(initial, final, event)] (.error error) := by
  refine ⟨(novemberRegionThreadCtor _ _ _).mpr (dimensionStateThread_one _ _ _),
    ?_, Or.inl ⟨event, rfl, failed⟩⟩
  simpa using stage

private theorem novemberMetadataDispatchRun {E S R A C V : Type}
    (ops : IndexMetadataOps (IndexObservationM E S) R A C V Empty)
    (selected : ∀ mode inputs, ops.selected mode inputs = none)
    (mode : IndexMetadataMode) (inputs : List (Models1Group6.MetadataInput R A C))
    (state : S) (prior : List (S × S × IndexMetadataEvent E R A C V Empty)) :
    match (indexMetadataDispatch (observeIndexMetadataOps ops) mode inputs).run (state, prior) with
    | none => True
    | some (result, (final, records)) =>
        ∃ fresh, records = prior ++ fresh ∧
          novemberMetadataTupleOutcome mode inputs state final fresh result := by
  induction inputs generalizing state prior with
  | nil =>
      refine ⟨[], by simp, ?_⟩
      simp [novemberMetadataTupleOutcome, RegionConversionStateThread,
        IndexMetadataPositionalValues, indexMetadataArrays, indexMetadataReadReferences,
        indexMetadataObservedChunks]
  | cons input inputs ih =>
      rw [indexMetadataDispatch.eq_def]
      have unselected : (observeIndexMetadataOps ops).selected mode (input :: inputs) = none := by
        simp only [observeIndexMetadataOps, selected, Option.map_none]
      simp only [unselected]
      cases input with
      | unsupported other =>
          refine ⟨[], by simp, ?_⟩
          refine ⟨?_, by simp, Or.inr ⟨⟨other, List.mem_cons_self⟩, rfl⟩⟩
          simp [RegionConversionStateThread]
      | real value =>
          rw [earlyConstructorBindRun]
          have invariant := ih state prior
          cases tailRun : (indexMetadataDispatch (observeIndexMetadataOps ops) mode inputs).run (state, prior) with
          | none => trivial
          | some pair =>
              rcases pair with ⟨result, final, records⟩
              rw [tailRun] at invariant
              obtain ⟨fresh, assembly, observation⟩ := invariant
              cases result with
              | error error =>
                  exact ⟨fresh, assembly,
                    novemberMetadataRealPrepend mode value inputs state final fresh (.error error) observation⟩
              | ok mapped =>
                  cases mapped with
                  | inr impossible => nomatch impossible
                  | inl values =>
                      cases mode <;>
                        simp only [indexMetadataAppend] <;>
                        exact ⟨fresh, assembly,
                          novemberMetadataRealPrepend _ value inputs state final fresh (.ok (.inl values)) observation⟩
      | array reference =>
          cases mode with
          | lengths =>
              dsimp only
              rw [show (observeIndexMetadataOps ops).length reference =
                observeIndexAction (ops.length reference) (.length reference) from rfl]
              simp only [bind_assoc, pure_bind]
              rw [metadataIndexAction_eq, observeConstructorAction_bind_run]
              cases readRun : (ops.length reference).run state with
              | none => trivial
              | some pair =>
                  rcases pair with ⟨reply, middle⟩
                  cases reply with
                  | error error =>
                      exact ⟨[(state, middle, .length reference (.error error))], rfl,
                        novemberMetadataReadFailure .lengths reference inputs state middle (.length reference (.error error)) error rfl rfl⟩
                  | ok value =>
                      simp only [pure_bind]
                      rw [earlyConstructorBindRun]
                      have invariant := ih middle (prior ++ [(state, middle, .length reference (.ok value))])
                      cases tailRun : (indexMetadataDispatch (observeIndexMetadataOps ops) .lengths inputs).run
                          (middle, prior ++ [(state, middle, .length reference (.ok value))]) with
                      | none => trivial
                      | some pair =>
                          rcases pair with ⟨result, final, records⟩
                          rw [tailRun] at invariant
                          obtain ⟨fresh, assembly, observation⟩ := invariant
                          cases result with
                          | error error =>
                              refine ⟨(state, middle, .length reference (.ok value)) :: fresh, ?_, ?_⟩
                              · rw [assembly, List.append_assoc]
                                rfl
                              · exact novemberMetadataArrayPrepend .lengths reference inputs state middle final
                                  (.length reference (.ok value)) [value] rfl rfl rfl fresh (.error error) observation
                          | ok mapped =>
                              cases mapped with
                              | inr impossible => nomatch impossible
                              | inl values =>
                                  simp only [indexMetadataAppend]
                                  refine ⟨(state, middle, .length reference (.ok value)) :: fresh, ?_, ?_⟩
                                  · rw [assembly, List.append_assoc]
                                    rfl
                                  · exact novemberMetadataArrayPrepend .lengths reference inputs state middle final
                                      (.length reference (.ok value)) [value] rfl rfl rfl fresh (.ok (.inl values)) observation
          | shape =>
              dsimp only
              rw [show (observeIndexMetadataOps ops).axes reference =
                observeIndexAction (ops.axes reference) (.fields .shape reference) from rfl]
              rw [metadataIndexAction_eq, observeConstructorAction_bind_run]
              cases readRun : (ops.axes reference).run state with
              | none => trivial
              | some pair =>
                  rcases pair with ⟨reply, middle⟩
                  cases reply with
                  | error error =>
                      exact ⟨[(state, middle, .fields .shape reference (.error error))], rfl,
                        novemberMetadataReadFailure .shape reference inputs state middle (.fields .shape reference (.error error)) error rfl rfl⟩
                  | ok mapped =>
                      cases mapped with
                      | inr impossible => nomatch impossible
                      | inl chunk =>
                          dsimp only
                          rw [earlyConstructorBindRun]
                          have invariant := ih middle (prior ++ [(state, middle, .fields .shape reference (.ok (.inl chunk)))])
                          cases tailRun : (indexMetadataDispatch (observeIndexMetadataOps ops) .shape inputs).run
                              (middle, prior ++ [(state, middle, .fields .shape reference (.ok (.inl chunk)))]) with
                          | none => trivial
                          | some pair =>
                              rcases pair with ⟨result, final, records⟩
                              rw [tailRun] at invariant
                              obtain ⟨fresh, assembly, observation⟩ := invariant
                              cases result with
                              | error error =>
                                  refine ⟨(state, middle, .fields .shape reference (.ok (.inl chunk))) :: fresh, ?_, ?_⟩
                                  · rw [assembly, List.append_assoc]
                                    rfl
                                  · exact novemberMetadataArrayPrepend .shape reference inputs state middle final
                                      (.fields .shape reference (.ok (.inl chunk))) chunk rfl rfl rfl fresh (.error error) observation
                              | ok mapped =>
                                  cases mapped with
                                  | inr impossible => nomatch impossible
                                  | inl values =>
                                      simp only [indexMetadataAppend]
                                      refine ⟨(state, middle, .fields .shape reference (.ok (.inl chunk))) :: fresh, ?_, ?_⟩
                                      · rw [assembly, List.append_assoc]
                                        rfl
                                      · exact novemberMetadataArrayPrepend .shape reference inputs state middle final
                                          (.fields .shape reference (.ok (.inl chunk))) chunk rfl rfl rfl fresh (.ok (.inl values)) observation
          | sizes =>
              dsimp only
              rw [show (observeIndexMetadataOps ops).size reference =
                observeIndexAction (ops.size reference) (.fields .sizes reference) from rfl]
              rw [metadataIndexAction_eq, observeConstructorAction_bind_run]
              cases readRun : (ops.size reference).run state with
              | none => trivial
              | some pair =>
                  rcases pair with ⟨reply, middle⟩
                  cases reply with
                  | error error =>
                      exact ⟨[(state, middle, .fields .sizes reference (.error error))], rfl,
                        novemberMetadataReadFailure .sizes reference inputs state middle (.fields .sizes reference (.error error)) error rfl rfl⟩
                  | ok mapped =>
                      cases mapped with
                      | inr impossible => nomatch impossible
                      | inl chunk =>
                          dsimp only
                          rw [earlyConstructorBindRun]
                          have invariant := ih middle (prior ++ [(state, middle, .fields .sizes reference (.ok (.inl chunk)))])
                          cases tailRun : (indexMetadataDispatch (observeIndexMetadataOps ops) .sizes inputs).run
                              (middle, prior ++ [(state, middle, .fields .sizes reference (.ok (.inl chunk)))]) with
                          | none => trivial
                          | some pair =>
                              rcases pair with ⟨result, final, records⟩
                              rw [tailRun] at invariant
                              obtain ⟨fresh, assembly, observation⟩ := invariant
                              cases result with
                              | error error =>
                                  refine ⟨(state, middle, .fields .sizes reference (.ok (.inl chunk))) :: fresh, ?_, ?_⟩
                                  · rw [assembly, List.append_assoc]
                                    rfl
                                  · exact novemberMetadataArrayPrepend .sizes reference inputs state middle final
                                      (.fields .sizes reference (.ok (.inl chunk))) chunk rfl rfl rfl fresh (.error error) observation
                              | ok mapped =>
                                  cases mapped with
                                  | inr impossible => nomatch impossible
                                  | inl values =>
                                      simp only [indexMetadataAppend]
                                      refine ⟨(state, middle, .fields .sizes reference (.ok (.inl chunk))) :: fresh, ?_, ?_⟩
                                      · rw [assembly, List.append_assoc]
                                        rfl
                                      · exact novemberMetadataArrayPrepend .sizes reference inputs state middle final
                                          (.fields .sizes reference (.ok (.inl chunk))) chunk rfl rfl rfl fresh (.ok (.inl values)) observation
private theorem novemberMetadataMethodDispatch {E S R A C V : Type}
    (ops : IndexMetadataOps (IndexObservationM E S) R A C V Empty)
    (selected : ∀ mode inputs, ops.selected mode inputs = none)
    (mode : IndexMetadataMode) (head : Sum R A)
    (tail : List (Models1Group6.MetadataInput R A C)) :
    runIndexMetadataMethod (observeIndexMetadataOps ops) mode head tail =
      indexMetadataDispatch (observeIndexMetadataOps ops) mode (indexMetadataHead head :: tail) := by
  cases mode <;> cases head <;>
    rw [indexMetadataDispatch.eq_def] <;>
    simp only [runIndexMetadataMethod, indexLengthsMethod, indexShapeMethod, indexSizesMethod,
      indexMetadataHead, observeIndexMetadataOps, selected, Option.map_none,
      pure_bind, bind_pure, bind_assoc]

theorem IndexMetadataTupleValuesCorrect_proven : IndexMetadataTupleValuesCorrect := by
  intro E S R A C V runtime mode head tail initial _
  let ops := indexMetadataTupleOps (R := R) (C := C) runtime
  have unselected : ∀ mode inputs, ops.selected mode inputs = none := by
    intro mode inputs
    rfl
  rw [novemberMetadataMethodDispatch ops unselected]
  have invariant := novemberMetadataDispatchRun ops unselected mode (indexMetadataHead head :: tail) initial []
  cases actual : (indexMetadataDispatch (observeIndexMetadataOps ops) mode (indexMetadataHead head :: tail)).run (initial, []) with
  | none => trivial
  | some pair =>
      rcases pair with ⟨result, final, records⟩
      rw [actual] at invariant
      obtain ⟨fresh, assembly, observation⟩ := invariant
      simp only [List.nil_append] at assembly
      subst records
      exact observation

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
attribute [local instance] indexObservationError

theorem IndexMetadataTupleValuesCorrectReasonable_proven : IndexMetadataTupleValuesCorrectReasonable :=
  IndexMetadataTupleValuesCorrectReasonable_weaken IndexMetadataTupleValuesCorrect_proven

end JuliaLean.Proofs.base.multidimensional.Models2Group3
