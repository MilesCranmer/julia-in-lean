import JuliaLean.Proofs.base.multidimensional.index_overlap_contracts
import JuliaLean.Proofs.base.multidimensional.access_and_display

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

attribute [local instance] indexObservationError

private theorem metadataIndexAction_eq {E S Event A : Type}
    (action : IndexObservationM E S A) (event : Except (Sum Error E) A → Event) :
    observeIndexAction action event = observeConstructorAction action event := rfl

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

private theorem middle_access_thread_cons {S Event : Type} (initial middle final : S)
    (event : Event) (records : List (S × S × Event))
    (thread : AccessStateThread middle final records) :
    AccessStateThread initial final ((initial, middle, event) :: records) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro record last
    cases records with
    | nil =>
        have same : (initial, middle, event) = record := Option.some.inj last
        subst record
        exact thread.1
    | cons first rest => exact thread.2.1 record last
  · intro k left right hleft hright
    cases k with
    | zero =>
        have same : (initial, middle, event) = left := Option.some.inj hleft
        subst left
        cases records with
        | nil => cases hright
        | cons first rest =>
            have same : first = right := Option.some.inj hright
            subst right
            exact thread.1.symm
    | succ k => exact thread.2.2 k left right hleft hright

private theorem middle_access_thread_one {S Event : Type} (initial final : S) (event : Event) :
    AccessStateThread initial final [(initial, final, event)] := by
  refine ⟨rfl, ?_, ?_⟩
  · intro record last
    cases Option.some.inj last
    rfl
  · intro k left right leftAt rightAt
    cases k <;> cases rightAt

private theorem middle_region_thread_nil {S Event : Type} (state : S) :
    RegionConversionStateThread (Event := Event) state state [] := by
  simp [RegionConversionStateThread]

private theorem middle_region_thread_one {S Event : Type}
    (initial final : S) (event : Event) :
    RegionConversionStateThread initial final [(initial, final, event)] := by
  refine ⟨(by intro h; cases h), ?_, ?_, ?_⟩
  · intro record first
    cases Option.some.inj first
    rfl
  · intro k left right leftAt rightAt
    cases k <;> cases rightAt
  · intro record last
    cases Option.some.inj last
    rfl

private theorem middle_snoc_get {A : Type} (values : List A) (last : A)
    (position : Nat) (value : A)
    (present : (values ++ [last])[position]? = some value) :
    (position < values.length ∧ values[position]? = some value) ∨
      (position = values.length ∧ value = last) := by
  induction values generalizing position with
  | nil =>
      cases position with
      | zero => exact Or.inr ⟨rfl, (Option.some.inj present).symm⟩
      | succ position => cases present
  | cons head tail ih =>
      cases position with
      | zero => exact Or.inl ⟨by simp, present⟩
      | succ position =>
          rcases ih position present with ⟨bound, presentAt⟩ | ⟨index, equal⟩
          · exact Or.inl ⟨by simpa only [List.length_cons] using Nat.succ_lt_succ bound, presentAt⟩
          · exact Or.inr ⟨by simpa only [List.length_cons] using congrArg Nat.succ index, equal⟩

private theorem middle_region_access {S Event : Type} (initial final : S)
    (records : List (S × S × Event)) :
    RegionConversionStateThread initial final records ↔ AccessStateThread initial final records := by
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
    · intro record present
      cases records with
      | nil => cases present
      | cons first rest =>
          have same : first = record := Option.some.inj present
          subst record
          exact thread.1
    · intro record last
      exact (thread.2.1 record last).symm

private theorem middle_access_tail {S Event : Type} (initial final : S)
    (record : S × S × Event) (records : List (S × S × Event))
    (thread : AccessStateThread initial final (record :: records)) :
    AccessStateThread record.2.1 final records := by
  refine ⟨?_, ?_, ?_⟩
  · cases records with
    | nil => exact thread.2.1 record rfl
    | cons next rest => exact (thread.2.2 0 record next rfl rfl).symm
  · intro last present
    cases records with
    | nil => cases present
    | cons first rest => exact thread.2.1 last present
  · intro k left right leftAt rightAt
    exact thread.2.2 (k + 1) left right leftAt (by simpa [Nat.add_assoc] using rightAt)

private theorem middle_region_cons {S Event : Type} (initial middle final : S)
    (event : Event) (records : List (S × S × Event))
    (thread : RegionConversionStateThread middle final records) :
    RegionConversionStateThread initial final ((initial, middle, event) :: records) := by
  apply (middle_region_access _ _ _).mpr
  exact middle_access_thread_cons initial middle final event records
    ((middle_region_access _ _ _).mp thread)

private theorem middle_region_snoc {S Event : Type} (initial middle final : S)
    (records : List (S × S × Event)) (event : Event)
    (thread : RegionConversionStateThread initial middle records) :
    RegionConversionStateThread initial final (records ++ [(middle, final, event)]) := by
  have access := (middle_region_access _ _ _).mp thread
  apply (middle_region_access _ _ _).mpr
  clear thread
  induction records generalizing initial with
  | nil =>
      have equal : middle = initial := access.1
      subst middle
      exact middle_access_thread_one _ _ _
  | cons record records ih =>
      rcases record with ⟨before, after, observed⟩
      have equal : before = initial := access.1
      subst before
      exact middle_access_thread_cons initial after final observed _
        (ih after (middle_access_tail _ _ _ _ access))

private def middle_metadata_arg {E R A C V T : Type} (proper : Prop)
    (mode : IndexMetadataMode) (inputs : List (Models1Group6.MetadataInput R A C))
    (events : List (IndexMetadataEvent E R A C V T)) : IndexMetadataEvent E R A C V T → Prop
  | .length _ _ => mode = .lengths
  | .fields observed _ _ => observed = mode ∧ mode ≠ .lengths
  | .selected observed suffix _ => observed = mode ∧ suffix ≠ [] ∧
      ∃ prior, (proper → prior ≠ []) ∧ inputs = prior ++ suffix ∧
        indexMetadataArrays prior = indexMetadataReadReferences events
  | .splat observed head tail _ => observed = mode ∧
      ¬ (∃ left right, head = .inl left ∧ tail = .inl right)

private def middle_metadata_core {E R A C V T : Type} (proper : Prop)
    (mode : IndexMetadataMode) (inputs : List (Models1Group6.MetadataInput R A C))
    (events : List (IndexMetadataEvent E R A C V T)) : Prop :=
  (∃ rest, indexMetadataArrays inputs = indexMetadataReadReferences events ++ rest) ∧
  (events.filterMap (fun event => match event with | .selected _ _ _ => some () | _ => none)).length ≤ 1 ∧
  (∀ (i j : Nat) left right, i < j → events[i]? = some left → events[j]? = some right →
    indexMetadataEventStage left ≤ indexMetadataEventStage right) ∧
  (∀ event ∈ events, middle_metadata_arg proper mode inputs events event)

private def middle_metadata_errors {E R A C V T : Type}
    (events : List (IndexMetadataEvent E R A C V T))
    (actual : Except (Sum Error E) (IndexMetadataResult V T)) : Prop :=
  ∀ (position : Nat) event error, events[position]? = some event →
    indexMetadataEventError event = some error →
      position + 1 = events.length ∧ actual = .error error

private def middle_metadata_origin {E R A C V T : Type}
    (events : List (IndexMetadataEvent E R A C V T))
    (value : Models1Group6.MetadataValue V) : Prop :=
  value = .integer (int 1) ∨ value ∈ events.flatMap indexMetadataEventValues

private def middle_metadata_return {E R A C V T : Type} (proper : Prop)
    (mode : IndexMetadataMode) (events : List (IndexMetadataEvent E R A C V T))
    (actual : Except (Sum Error E) (IndexMetadataResult V T)) : Prop :=
  match actual with
  | .error _ => True
  | .ok (.inl values) => ∀ value ∈ values, middle_metadata_origin events value
  | .ok (.inr value) => (proper → mode ≠ .lengths) ∧
      indexMetadataReadReferences events = [] ∧
      ∃ suffix, events = [.selected mode suffix (.ok (.inr value))]

private def middle_metadata_terminal {E S R A C V T : Type} (proper : Prop)
    (mode : IndexMetadataMode) (inputs : List (Models1Group6.MetadataInput R A C))
    (initial final : S) (records : List (S × S × IndexMetadataEvent E R A C V T))
    (actual : Except (Sum Error E) (IndexMetadataResult V T)) : Prop :=
  RegionConversionStateThread initial final records ∧
  middle_metadata_core proper mode inputs (records.map fun record => record.2.2) ∧
  middle_metadata_errors (records.map fun record => record.2.2) actual ∧
  middle_metadata_return proper mode (records.map fun record => record.2.2) actual

private theorem middle_metadata_public {E S R A C V T : Type}
    (mode : IndexMetadataMode) (inputs : List (Models1Group6.MetadataInput R A C))
    (initial final : S) (records : List (S × S × IndexMetadataEvent E R A C V T))
    (actual : Except (Sum Error E) (IndexMetadataResult V T))
    (observed : middle_metadata_terminal True mode inputs initial final records actual) :
    RegionConversionStateThread initial final records ∧
      IndexMetadataTraceMeaning mode inputs (records.map fun record => record.2.2) actual := by
  rcases observed with ⟨thread, ⟨prior, count, phases, arguments⟩, failures, returned⟩
  refine ⟨thread, prior, count, phases, ?_, failures, ?_⟩
  · intro event present
    have allowed := arguments event present
    cases event with
    | length reference result => exact allowed
    | fields observed reference result => exact allowed
    | splat observed head tail result => exact allowed
    | selected observed suffix result =>
        rcases allowed with ⟨same, nonempty, before, proper, inputs, reads⟩
        exact ⟨same, nonempty, before, proper trivial, inputs, reads⟩
  · cases actual with
    | error error => trivial
    | ok value =>
        cases value with
        | inl values => exact returned
        | inr value => exact ⟨returned.1 trivial, returned.2⟩

private theorem middle_metadata_relax {E S R A C V T : Type}
    (mode : IndexMetadataMode) (inputs : List (Models1Group6.MetadataInput R A C))
    (initial final : S) (records : List (S × S × IndexMetadataEvent E R A C V T))
    (actual : Except (Sum Error E) (IndexMetadataResult V T))
    (observed : middle_metadata_terminal True mode inputs initial final records actual) :
    middle_metadata_terminal False mode inputs initial final records actual := by
  rcases observed with ⟨thread, ⟨prior, count, phases, arguments⟩, failures, returned⟩
  refine ⟨thread, ⟨prior, count, phases, ?_⟩, failures, ?_⟩
  · intro event present
    have allowed := arguments event present
    cases event with
    | length reference result => exact allowed
    | fields observed reference result => exact allowed
    | splat observed head tail result => exact allowed
    | selected observed suffix result =>
        rcases allowed with ⟨same, nonempty, before, proper, inputs, reads⟩
        exact ⟨same, nonempty, before, (by intro impossible; cases impossible), inputs, reads⟩
  · cases actual with
    | error error => trivial
    | ok value =>
        cases value with
        | inl values => exact returned
        | inr value => exact ⟨(by intro impossible; cases impossible), returned.2⟩

private theorem middle_metadata_real_core {E R A C V T : Type}
    (mode : IndexMetadataMode) (value : R) (inputs : List (Models1Group6.MetadataInput R A C))
    (events : List (IndexMetadataEvent E R A C V T))
    (core : middle_metadata_core False mode inputs events) :
    middle_metadata_core True mode (.real value :: inputs) events := by
  rcases core with ⟨prior, count, phases, arguments⟩
  refine ⟨prior, count, phases, ?_⟩
  intro event present
  have allowed := arguments event present
  cases event with
  | length reference result => exact allowed
  | fields observed reference result => exact allowed
  | splat observed head tail result => exact allowed
  | selected observed suffix result =>
      rcases allowed with ⟨same, nonempty, before, _, inputs, reads⟩
      exact ⟨same, nonempty, .real value :: before, (by intro _; simp),
        congrArg (.real value :: ·) inputs, reads⟩

private theorem middle_metadata_zero_selected {E R A C V T : Type}
    (event : IndexMetadataEvent E R A C V T) (zero : indexMetadataEventStage event = 0) :
    (match event with | .selected _ _ _ => some () | _ => none) = none := by
  cases event <;> simp [indexMetadataEventStage] at zero ⊢

private theorem middle_metadata_read_cons {E R A C V T : Type}
    (reference : A) (event : IndexMetadataEvent E R A C V T)
    (events : List (IndexMetadataEvent E R A C V T))
    (read : indexMetadataReadReferences [event] = [reference]) :
    indexMetadataReadReferences (event :: events) = reference :: indexMetadataReadReferences events := by
  change indexMetadataReadReferences ([event] ++ events) = _
  unfold indexMetadataReadReferences at read ⊢
  rw [List.filterMap_append, read]
  rfl

private theorem middle_metadata_array_core {E R A C V T : Type}
    (mode : IndexMetadataMode) (reference : A)
    (inputs : List (Models1Group6.MetadataInput R A C))
    (head : IndexMetadataEvent E R A C V T) (events : List (IndexMetadataEvent E R A C V T))
    (zero : indexMetadataEventStage head = 0)
    (read : indexMetadataReadReferences [head] = [reference])
    (headValid : middle_metadata_arg True mode (.array reference :: inputs) (head :: events) head)
    (core : middle_metadata_core False mode inputs events) :
    middle_metadata_core True mode (.array reference :: inputs) (head :: events) := by
  rcases core with ⟨⟨rest, prior⟩, count, phases, arguments⟩
  have reads := middle_metadata_read_cons reference head events read
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨rest, ?_⟩
    rw [reads]
    exact congrArg (reference :: ·) prior
  · simpa only [List.filterMap_cons, middle_metadata_zero_selected head zero] using count
  · intro i j left right before leftAt rightAt
    cases i with
    | zero =>
        have equal : head = left := Option.some.inj leftAt
        subst left
        rw [zero]
        omega
    | succ i =>
        cases j with
        | zero => omega
        | succ j => exact phases i j left right (by omega) leftAt rightAt
  · intro event present
    rcases List.mem_cons.mp present with equal | present
    · subst event
      exact headValid
    · have allowed := arguments event present
      cases event with
      | length actual result => exact allowed
      | fields observed actual result => exact allowed
      | splat observed first tail result => exact allowed
      | selected observed suffix result =>
          rcases allowed with ⟨same, nonempty, before, _, inputs, observedReads⟩
          refine ⟨same, nonempty, .array reference :: before, (by intro _; simp),
            congrArg (.array reference :: ·) inputs, ?_⟩
          rw [reads]
          exact congrArg (reference :: ·) observedReads

private theorem middle_metadata_errors_cons {E R A C V T : Type}
    (head : IndexMetadataEvent E R A C V T) (events : List (IndexMetadataEvent E R A C V T))
    (actual : Except (Sum Error E) (IndexMetadataResult V T))
    (good : indexMetadataEventError head = none) (errors : middle_metadata_errors events actual) :
    middle_metadata_errors (head :: events) actual := by
  intro position event error present failed
  cases position with
  | zero =>
      have equal : head = event := Option.some.inj present
      subst event
      rw [good] at failed
      cases failed
  | succ position =>
      have prior := errors position event error present failed
      exact ⟨by simpa only [List.length_cons] using congrArg Nat.succ prior.1, prior.2⟩

private theorem middle_metadata_no_errors {E R A C V T : Type}
    (events : List (IndexMetadataEvent E R A C V T)) (value : IndexMetadataResult V T)
    (errors : middle_metadata_errors events (.ok value)) :
    ∀ (position : Nat) event, events[position]? = some event → indexMetadataEventError event = none := by
  intro position event present
  cases failure : indexMetadataEventError event with
  | none => rfl
  | some error =>
      have impossible := (errors position event error present failure).2
      cases impossible

private theorem middle_metadata_phase_bound {E R A C V T : Type}
    (event : IndexMetadataEvent E R A C V T) : indexMetadataEventStage event ≤ 2 := by
  cases event <;> simp [indexMetadataEventStage]

private theorem middle_metadata_splat_core {E R A C V T : Type} (proper : Prop)
    (mode : IndexMetadataMode) (inputs : List (Models1Group6.MetadataInput R A C))
    (events : List (IndexMetadataEvent E R A C V T))
    (head tail : IndexMetadataResult V T)
    (result : Except (Sum Error E) (List (Models1Group6.MetadataValue V)))
    (dynamic : ¬ (∃ left right, head = .inl left ∧ tail = .inl right))
    (core : middle_metadata_core proper mode inputs events) :
    middle_metadata_core proper mode inputs (events ++ [.splat mode head tail result]) := by
  rcases core with ⟨prior, count, phases, arguments⟩
  have reads : indexMetadataReadReferences (events ++ [.splat mode head tail result]) =
      indexMetadataReadReferences events := by
    simp [indexMetadataReadReferences, List.filterMap_append]
  refine ⟨by simpa only [reads] using prior, ?_, ?_, ?_⟩
  · simpa only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.append_nil] using count
  · intro i j left right before leftAt rightAt
    rcases middle_snoc_get events (.splat mode head tail result) j right rightAt with
      ⟨rightBound, rightAt⟩ | ⟨rightIndex, rightIs⟩
    · rcases middle_snoc_get events (.splat mode head tail result) i left leftAt with
        ⟨leftBound, leftAt⟩ | ⟨leftIndex, leftIs⟩
      · exact phases i j left right before leftAt rightAt
      · omega
    · subst right
      exact middle_metadata_phase_bound left
  · intro event present
    rcases List.mem_append.mp present with present | present
    · have allowed := arguments event present
      cases event with
      | length reference result => exact allowed
      | fields observed reference result => exact allowed
      | splat observed first rest result => exact allowed
      | selected observed suffix result => simpa only [middle_metadata_arg, reads] using allowed
    · have equal : event = .splat mode head tail result := List.mem_singleton.mp present
      subst event
      exact ⟨rfl, dynamic⟩

private theorem middle_metadata_splat_errors {E R A C V T : Type}
    (mode : IndexMetadataMode) (events : List (IndexMetadataEvent E R A C V T))
    (head tail : IndexMetadataResult V T)
    (result : Except (Sum Error E) (List (Models1Group6.MetadataValue V)))
    (good : ∀ (position : Nat) event, events[position]? = some event → indexMetadataEventError event = none) :
    middle_metadata_errors (events ++ [.splat mode head tail result]) (result.map Sum.inl) := by
  intro position event error present failed
  rcases middle_snoc_get events (.splat mode head tail result) position event present with
    ⟨bound, presentAt⟩ | ⟨index, equal⟩
  · rw [good position event presentAt] at failed
    cases failed
  · subst event
    cases result with
    | ok fields => cases failed
    | error failure =>
        have equal : failure = error := Option.some.inj failed
        subst failure
        exact ⟨by simp only [List.length_append, List.length_singleton]; omega, rfl⟩

private theorem middle_metadata_origin_cons {E R A C V T : Type}
    (head : IndexMetadataEvent E R A C V T) (events : List (IndexMetadataEvent E R A C V T))
    (value : Models1Group6.MetadataValue V) (origin : middle_metadata_origin events value) :
    middle_metadata_origin (head :: events) value := by
  rcases origin with one | present
  · exact Or.inl one
  · exact Or.inr (List.mem_append_right _ present)

private theorem middle_metadata_origin_splat {E R A C V T : Type}
    (mode : IndexMetadataMode) (events : List (IndexMetadataEvent E R A C V T))
    (head tail : IndexMetadataResult V T) (values : List (Models1Group6.MetadataValue V)) :
    middle_metadata_return True mode (events ++ [.splat mode head tail (.ok values)]) (.ok (.inl values)) := by
  intro value present
  apply Or.inr
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    indexMetadataEventValues, List.append_nil]
  exact List.mem_append_right _ present

private theorem middle_metadata_empty_core {E R A C V T : Type} (proper : Prop)
    (mode : IndexMetadataMode) (inputs : List (Models1Group6.MetadataInput R A C)) :
    middle_metadata_core (E := E) (V := V) (T := T) proper mode inputs [] := by
  simp [middle_metadata_core, indexMetadataReadReferences]

private theorem middle_metadata_errors_good {E R A C V T : Type}
    (events : List (IndexMetadataEvent E R A C V T))
    (actual : Except (Sum Error E) (IndexMetadataResult V T))
    (good : ∀ (position : Nat) event, events[position]? = some event → indexMetadataEventError event = none) :
    middle_metadata_errors events actual := by
  intro position event error present failed
  rw [good position event present] at failed
  cases failed

private theorem middle_observed_index_map_run {E S Event A B : Type}
    (action : IndexObservationM E S A) (event : Except (Sum Error E) A → Event)
    (mapValue : A → B) (initial : S) (prior : List (S × S × Event)) :
    (do let value ← observeIndexAction action event
        pure (mapValue value)).run (initial, prior) =
      match action.run initial with
      | none => none
      | some (reply, final) =>
          some (reply.map mapValue, (final, prior ++ [(initial, final, event reply)])) := by
  rw [metadataIndexAction_eq, observeConstructorAction_bind_run]
  cases action.run initial with
  | none => rfl
  | some pair =>
      rcases pair with ⟨reply, final⟩
      cases reply <;> rfl

private theorem middle_metadata_append {E S R A C V T : Type}
    (ops : IndexMetadataOps (IndexObservationM E S) R A C V T)
    (mode : IndexMetadataMode) (inputs : List (Models1Group6.MetadataInput R A C))
    (initial middle : S) (prior records : List (S × S × IndexMetadataEvent E R A C V T))
    (head tail : IndexMetadataResult V T)
    (thread : RegionConversionStateThread initial middle records)
    (core : middle_metadata_core True mode inputs (records.map fun record => record.2.2))
    (good : ∀ (position : Nat) event, (records.map fun record => record.2.2)[position]? = some event →
      indexMetadataEventError event = none)
    (headOrigin : ∀ values, head = .inl values →
      ∀ value ∈ values, middle_metadata_origin (records.map fun record => record.2.2) value)
    (tailOrigin : ∀ values, tail = .inl values →
      ∀ value ∈ values, middle_metadata_origin (records.map fun record => record.2.2) value) :
    match (indexMetadataAppend (observeIndexMetadataOps ops) mode head tail).run
        (middle, prior ++ records) with
    | none => True
    | some (actual, (final, allRecords)) =>
        ∃ fresh, allRecords = prior ++ fresh ∧
          middle_metadata_terminal True mode inputs initial final fresh actual := by
  cases head with
  | inl headFields =>
      cases tail with
      | inl tailFields =>
          refine ⟨records, rfl, thread, core, middle_metadata_errors_good _ _ good, ?_⟩
          intro value present
          rcases List.mem_append.mp present with left | right
          · exact headOrigin headFields rfl value left
          · exact tailOrigin tailFields rfl value right
      | inr other =>
          unfold indexMetadataAppend
          simp only [observeIndexMetadataOps]
          rw [middle_observed_index_map_run]
          cases action : (ops.applyIterate mode (.inl headFields) (.inr other)).run middle with
          | none => trivial
          | some pair =>
              rcases pair with ⟨reply, final⟩
              refine ⟨records ++ [(middle, final, .splat mode (.inl headFields) (.inr other) reply)],
                List.append_assoc .., middle_region_snoc initial middle final records _ thread, ?_, ?_, ?_⟩
              · simpa only [List.map_append, List.map_cons, List.map_nil] using
                  middle_metadata_splat_core True mode inputs _ (.inl headFields) (.inr other) reply
                    (by rintro ⟨left, right, _, impossible⟩; cases impossible) core
              · simpa only [List.map_append, List.map_cons, List.map_nil] using
                  middle_metadata_splat_errors mode _ (.inl headFields) (.inr other) reply good
              · cases reply with
                | error error => trivial
                | ok fields =>
                    simpa only [List.map_append, List.map_cons, List.map_nil, Except.map] using
                      middle_metadata_origin_splat mode _ (.inl headFields) (.inr other) fields
  | inr other =>
      unfold indexMetadataAppend
      simp only [observeIndexMetadataOps]
      rw [middle_observed_index_map_run]
      cases action : (ops.applyIterate mode (.inr other) tail).run middle with
      | none => trivial
      | some pair =>
          rcases pair with ⟨reply, final⟩
          refine ⟨records ++ [(middle, final, .splat mode (.inr other) tail reply)],
            List.append_assoc .., middle_region_snoc initial middle final records _ thread, ?_, ?_, ?_⟩
          · simpa only [List.map_append, List.map_cons, List.map_nil] using
              middle_metadata_splat_core True mode inputs _ (.inr other) tail reply
                (by rintro ⟨left, right, impossible, _⟩; cases impossible) core
          · simpa only [List.map_append, List.map_cons, List.map_nil] using
              middle_metadata_splat_errors mode _ (.inr other) tail reply good
          · cases reply with
            | error error => trivial
            | ok fields =>
                simpa only [List.map_append, List.map_cons, List.map_nil, Except.map] using
                  middle_metadata_origin_splat mode _ (.inr other) tail fields

private theorem middle_metadata_selected {E S R A C V T : Type}
    (mode : IndexMetadataMode) (inputs : List (Models1Group6.MetadataInput R A C))
    (nonempty : inputs ≠ []) (initial final : S)
    (reply : Except (Sum Error E) (IndexMetadataResult V T)) :
    middle_metadata_terminal False mode inputs initial final
      [(initial, final, .selected mode inputs reply)] reply := by
  refine ⟨middle_region_thread_one _ _ _, ?_, ?_, ?_⟩
  · refine ⟨⟨indexMetadataArrays inputs, rfl⟩, Nat.le_refl 1, ?_, ?_⟩
    · intro i j left right before leftAt rightAt
      cases i with
      | zero =>
          cases j with
          | zero => omega
          | succ j => cases rightAt
      | succ i => cases leftAt
    · intro event present
      have equal : event = .selected mode inputs reply := List.mem_singleton.mp present
      subst event
      exact ⟨rfl, nonempty, [], (by intro impossible; cases impossible), rfl, rfl⟩
  · intro position event error present failed
    cases position with
    | succ position => cases present
    | zero =>
        have equal : IndexMetadataEvent.selected mode inputs reply = event := Option.some.inj present
        subst event
        cases reply with
        | ok value => cases failed
        | error failure =>
            have equal : failure = error := Option.some.inj failed
            subst failure
            exact ⟨rfl, rfl⟩
  · cases reply with
    | error error => trivial
    | ok value =>
        cases value with
        | inl fields =>
            intro value present
            exact Or.inr (List.mem_append_left [] present)
        | inr value => exact ⟨(by intro impossible; cases impossible), rfl, inputs, rfl⟩

private theorem middle_metadata_head_failure {E S R A C V T : Type}
    (mode : IndexMetadataMode) (reference : A) (inputs : List (Models1Group6.MetadataInput R A C))
    (initial final : S) (event : IndexMetadataEvent E R A C V T) (error : Sum Error E)
    (zero : indexMetadataEventStage event = 0)
    (read : indexMetadataReadReferences [event] = [reference])
    (valid : middle_metadata_arg True mode (.array reference :: inputs) [event] event)
    (failed : indexMetadataEventError event = some error) :
    middle_metadata_terminal True mode (.array reference :: inputs) initial final
      [(initial, final, event)] (.error error) := by
  refine ⟨middle_region_thread_one _ _ _,
    middle_metadata_array_core mode reference inputs event [] zero read valid
      (middle_metadata_empty_core False mode inputs), ?_, trivial⟩
  intro position actual failure present first
  cases position with
  | succ position => cases present
  | zero =>
      have equal : event = actual := Option.some.inj present
      subst actual
      rw [failed] at first
      have equal : error = failure := Option.some.inj first
      subst failure
      exact ⟨rfl, rfl⟩

private theorem middle_metadata_read_outcome {E S R A C V T D : Type}
    (ops : IndexMetadataOps (IndexObservationM E S) R A C V T)
    (mode : IndexMetadataMode) (reference : A) (inputs : List (Models1Group6.MetadataInput R A C))
    (reader : IndexObservationM E S D) (encode : D → IndexMetadataResult V T)
    (event : Except (Sum Error E) D → IndexMetadataEvent E R A C V T)
    (zero : ∀ reply, indexMetadataEventStage (event reply) = 0)
    (read : ∀ reply, indexMetadataReadReferences [event reply] = [reference])
    (valid : ∀ reply original events, middle_metadata_arg True mode original events (event reply))
    (eventError : ∀ reply, indexMetadataEventError (event reply) =
      match reply with | .error error => some error | .ok _ => none)
    (valueOrigin : ∀ value fields, encode value = .inl fields →
      ∀ field ∈ fields, field ∈ indexMetadataEventValues (event (.ok value)))
    (tailRun : ∀ state prior,
      match (indexMetadataDispatch (observeIndexMetadataOps ops) mode inputs).run (state, prior) with
      | none => True
      | some (actual, (final, records)) =>
          ∃ fresh, records = prior ++ fresh ∧
            middle_metadata_terminal False mode inputs state final fresh actual)
    (initial : S) (prior : List (S × S × IndexMetadataEvent E R A C V T)) :
    match (do
      let value ← observeIndexAction reader event
      let tail ← indexMetadataDispatch (observeIndexMetadataOps ops) mode inputs
      indexMetadataAppend (observeIndexMetadataOps ops) mode (encode value) tail).run
        (initial, prior) with
    | none => True
    | some (actual, (final, records)) =>
        ∃ fresh, records = prior ++ fresh ∧
          middle_metadata_terminal True mode (.array reference :: inputs) initial final fresh actual := by
  rw [metadataIndexAction_eq, observeConstructorAction_bind_run]
  cases observed : reader.run initial with
  | none => trivial
  | some pair =>
      rcases pair with ⟨reply, middle⟩
      cases reply with
      | error error =>
          exact ⟨[(initial, middle, event (.error error))], rfl,
            middle_metadata_head_failure mode reference inputs initial middle _ error
              (zero _) (read _) (valid _ _ _) (eventError _)⟩
      | ok value =>
          dsimp only
          rw [middle_index_bind_run]
          have remaining := tailRun middle (prior ++ [(initial, middle, event (.ok value))])
          cases tailAction : (indexMetadataDispatch (observeIndexMetadataOps ops) mode inputs).run
              (middle, prior ++ [(initial, middle, event (.ok value))]) with
          | none => trivial
          | some pair =>
              rcases pair with ⟨reply, afterTail, records⟩
              rw [tailAction] at remaining
              obtain ⟨fresh, assembly, terminal⟩ := remaining
              rcases terminal with ⟨thread, core, errors, returned⟩
              have threaded := middle_region_cons initial middle afterTail (event (.ok value)) fresh thread
              have assembled := middle_metadata_array_core mode reference inputs (event (.ok value))
                (fresh.map fun record => record.2.2) (zero _) (read _) (valid _ _ _) core
              have failures := middle_metadata_errors_cons (event (.ok value))
                (fresh.map fun record => record.2.2) reply (eventError _) errors
              cases reply with
              | error error =>
                  refine ⟨(initial, middle, event (.ok value)) :: fresh, ?_, threaded, assembled, failures, trivial⟩
                  rw [assembly, List.append_assoc]
                  rfl
              | ok tail =>
                  rw [assembly, List.append_assoc]
                  apply middle_metadata_append ops mode (.array reference :: inputs)
                    initial afterTail prior ((initial, middle, event (.ok value)) :: fresh)
                    (encode value) tail threaded assembled
                  · exact middle_metadata_no_errors _ tail failures
                  · intro fields equal field present
                    exact Or.inr (List.mem_append_left _ (valueOrigin value fields equal field present))
                  · intro fields equal field present
                    subst tail
                    exact middle_metadata_origin_cons (event (.ok value)) _ field (returned field present)

private theorem middle_metadata_real_outcome {E S R A C V T : Type}
    (ops : IndexMetadataOps (IndexObservationM E S) R A C V T)
    (mode : IndexMetadataMode) (value : R) (inputs : List (Models1Group6.MetadataInput R A C))
    (tailRun : ∀ state prior,
      match (indexMetadataDispatch (observeIndexMetadataOps ops) mode inputs).run (state, prior) with
      | none => True
      | some (actual, (final, records)) =>
          ∃ fresh, records = prior ++ fresh ∧
            middle_metadata_terminal False mode inputs state final fresh actual)
    (initial : S) (prior : List (S × S × IndexMetadataEvent E R A C V T)) :
    match (runIndexMetadataMethod (observeIndexMetadataOps ops) mode (.inl value) inputs).run
        (initial, prior) with
    | none => True
    | some (actual, (final, records)) =>
        ∃ fresh, records = prior ++ fresh ∧
          middle_metadata_terminal True mode (.real value :: inputs) initial final fresh actual := by
  have remaining := tailRun initial prior
  cases mode with
  | lengths =>
      simp only [runIndexMetadataMethod, indexLengthsMethod, pure_bind]
      rw [middle_index_bind_run]
      cases tailAction : (indexMetadataDispatch (observeIndexMetadataOps ops) .lengths inputs).run
          (initial, prior) with
      | none => trivial
      | some pair =>
          rcases pair with ⟨reply, afterTail, records⟩
          rw [tailAction] at remaining
          obtain ⟨fresh, assembly, terminal⟩ := remaining
          rcases terminal with ⟨thread, core, errors, returned⟩
          have assembled := middle_metadata_real_core .lengths value inputs _ core
          cases reply with
          | error error => exact ⟨fresh, assembly, thread, assembled, errors, trivial⟩
          | ok tail =>
              rw [assembly]
              apply middle_metadata_append ops .lengths (.real value :: inputs) initial afterTail
                prior fresh (.inl [.integer (int 1)]) tail thread assembled
              · exact middle_metadata_no_errors _ tail errors
              · intro fields equal field present
                have same : [.integer (int 1)] = fields := Sum.inl.inj equal
                subst fields
                exact Or.inl (List.mem_singleton.mp present)
              · intro fields equal field present
                subst tail
                exact returned field present
  | shape =>
      simp only [runIndexMetadataMethod, indexShapeMethod]
      cases tailAction : (indexMetadataDispatch (observeIndexMetadataOps ops) .shape inputs).run
          (initial, prior) with
      | none => trivial
      | some pair =>
          rcases pair with ⟨reply, afterTail, records⟩
          rw [tailAction] at remaining
          obtain ⟨fresh, assembly, terminal⟩ := remaining
          rcases terminal with ⟨thread, core, errors, returned⟩
          refine ⟨fresh, assembly, thread, middle_metadata_real_core .shape value inputs _ core, errors, ?_⟩
          cases reply with
          | error error => trivial
          | ok result =>
              cases result with
              | inl fields => exact returned
              | inr other => exact ⟨(by intro _; decide), returned.2⟩
  | sizes =>
      simp only [runIndexMetadataMethod, indexSizesMethod]
      cases tailAction : (indexMetadataDispatch (observeIndexMetadataOps ops) .sizes inputs).run
          (initial, prior) with
      | none => trivial
      | some pair =>
          rcases pair with ⟨reply, afterTail, records⟩
          rw [tailAction] at remaining
          obtain ⟨fresh, assembly, terminal⟩ := remaining
          rcases terminal with ⟨thread, core, errors, returned⟩
          refine ⟨fresh, assembly, thread, middle_metadata_real_core .sizes value inputs _ core, errors, ?_⟩
          cases reply with
          | error error => trivial
          | ok result =>
              cases result with
              | inl fields => exact returned
              | inr other => exact ⟨(by intro _; decide), returned.2⟩

private theorem middle_metadata_array_outcome {E S R A C V T : Type}
    (ops : IndexMetadataOps (IndexObservationM E S) R A C V T)
    (mode : IndexMetadataMode) (reference : A) (inputs : List (Models1Group6.MetadataInput R A C))
    (tailRun : ∀ state prior,
      match (indexMetadataDispatch (observeIndexMetadataOps ops) mode inputs).run (state, prior) with
      | none => True
      | some (actual, (final, records)) =>
          ∃ fresh, records = prior ++ fresh ∧
            middle_metadata_terminal False mode inputs state final fresh actual)
    (initial : S) (prior : List (S × S × IndexMetadataEvent E R A C V T)) :
    match (runIndexMetadataMethod (observeIndexMetadataOps ops) mode (.inr reference) inputs).run
        (initial, prior) with
    | none => True
    | some (actual, (final, records)) =>
        ∃ fresh, records = prior ++ fresh ∧
          middle_metadata_terminal True mode (.array reference :: inputs) initial final fresh actual := by
  cases mode with
  | lengths =>
      exact middle_metadata_read_outcome ops .lengths reference inputs (ops.length reference)
        (fun value => .inl [value]) (.length reference)
        (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
        (by intro reply; cases reply <;> rfl)
        (by intro value fields equal field present
            have same : [value] = fields := Sum.inl.inj equal
            subst fields
            exact present)
        tailRun initial prior
  | shape =>
      exact middle_metadata_read_outcome ops .shape reference inputs (ops.axes reference)
        id (.fields .shape reference)
        (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => ⟨rfl, by decide⟩)
        (by intro reply; cases reply <;> rfl)
        (by intro value fields equal field present
            change value = .inl fields at equal
            subst value
            exact present)
        tailRun initial prior
  | sizes =>
      exact middle_metadata_read_outcome ops .sizes reference inputs (ops.size reference)
        id (.fields .sizes reference)
        (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => ⟨rfl, by decide⟩)
        (by intro reply; cases reply <;> rfl)
        (by intro value fields equal field present
            change value = .inl fields at equal
            subst value
            exact present)
        tailRun initial prior

private theorem middle_metadata_dispatch_body {E S R A C V T : Type}
    (ops : IndexMetadataOps (IndexObservationM E S) R A C V T)
    (mode : IndexMetadataMode) (head : Sum R A)
    (inputs : List (Models1Group6.MetadataInput R A C))
    (selected : ops.selected mode (indexMetadataHead head :: inputs) = none) :
    indexMetadataDispatch (observeIndexMetadataOps ops) mode (indexMetadataHead head :: inputs) =
      runIndexMetadataMethod (observeIndexMetadataOps ops) mode head inputs := by
  cases mode <;> cases head <;> simp only [indexMetadataHead] at selected ⊢ <;>
    rw [indexMetadataDispatch.eq_def] <;>
    simp only [observeIndexMetadataOps, selected, Option.map_none,
      runIndexMetadataMethod, indexLengthsMethod, indexShapeMethod, indexSizesMethod,
      pure_bind, bind_pure, bind_assoc]

private theorem middle_metadata_dispatch_outcome {E S R A C V T : Type}
    (ops : IndexMetadataOps (IndexObservationM E S) R A C V T)
    (mode : IndexMetadataMode) (inputs : List (Models1Group6.MetadataInput R A C))
    (initial : S) (prior : List (S × S × IndexMetadataEvent E R A C V T)) :
    match (indexMetadataDispatch (observeIndexMetadataOps ops) mode inputs).run (initial, prior) with
    | none => True
    | some (actual, (final, records)) =>
        ∃ fresh, records = prior ++ fresh ∧
          middle_metadata_terminal False mode inputs initial final fresh actual := by
  induction inputs generalizing initial prior with
  | nil =>
      refine ⟨[], (List.append_nil prior).symm, middle_region_thread_nil initial,
        middle_metadata_empty_core False mode [], ?_, ?_⟩
      · intro position event error present failed
        cases present
      · intro value present
        cases present
  | cons input inputs ih =>
      cases selected : ops.selected mode (input :: inputs) with
      | some action =>
          rw [indexMetadataDispatch.eq_def]
          simp only [observeIndexMetadataOps, selected, Option.map_some]
          rw [metadataIndexAction_eq, observeConstructorAction_run]
          cases called : action.run initial with
          | none => trivial
          | some pair =>
              rcases pair with ⟨reply, final⟩
              exact ⟨[(initial, final, .selected mode (input :: inputs) reply)], rfl,
                middle_metadata_selected mode (input :: inputs) (by simp) initial final reply⟩
      | none =>
          cases input with
          | unsupported value =>
              rw [indexMetadataDispatch.eq_def]
              simp only [observeIndexMetadataOps, selected, Option.map_none]
              refine ⟨[], (List.append_nil prior).symm, middle_region_thread_nil initial,
                middle_metadata_empty_core False mode (.unsupported value :: inputs), ?_, trivial⟩
              intro position event error present failed
              cases present
          | real value =>
              have body := middle_metadata_dispatch_body ops mode (.inl value) inputs selected
              simp only [indexMetadataHead] at body
              rw [body]
              have called := middle_metadata_real_outcome ops mode value inputs ih initial prior
              cases outcome : (runIndexMetadataMethod (observeIndexMetadataOps ops) mode (.inl value) inputs).run
                  (initial, prior) with
              | none => trivial
              | some pair =>
                  rcases pair with ⟨reply, final, records⟩
                  rw [outcome] at called
                  obtain ⟨fresh, assembly, terminal⟩ := called
                  exact ⟨fresh, assembly, middle_metadata_relax mode (.real value :: inputs)
                    initial final fresh reply terminal⟩
          | array reference =>
              have body := middle_metadata_dispatch_body ops mode (.inr reference) inputs selected
              simp only [indexMetadataHead] at body
              rw [body]
              have called := middle_metadata_array_outcome ops mode reference inputs ih initial prior
              cases outcome : (runIndexMetadataMethod (observeIndexMetadataOps ops) mode (.inr reference) inputs).run
                  (initial, prior) with
              | none => trivial
              | some pair =>
                  rcases pair with ⟨reply, final, records⟩
                  rw [outcome] at called
                  obtain ⟨fresh, assembly, terminal⟩ := called
                  exact ⟨fresh, assembly, middle_metadata_relax mode (.array reference :: inputs)
                    initial final fresh reply terminal⟩

theorem IndexMetadataCompleteProtocol_proven : IndexMetadataCompleteProtocol := by
  intro E S R A C V T ops mode head tail initial _
  have remaining := middle_metadata_dispatch_outcome ops mode tail
  have observed :
      match (runIndexMetadataMethod (observeIndexMetadataOps ops) mode head tail).run (initial, []) with
      | none => True
      | some (actual, (final, records)) =>
          ∃ fresh, records = [] ++ fresh ∧
            middle_metadata_terminal True mode (indexMetadataHead head :: tail) initial final fresh actual := by
    cases head with
    | inl value => exact middle_metadata_real_outcome ops mode value tail remaining initial []
    | inr reference => exact middle_metadata_array_outcome ops mode reference tail remaining initial []
  cases executed : (runIndexMetadataMethod (observeIndexMetadataOps ops) mode head tail).run (initial, []) with
  | none => trivial
  | some pair =>
      rcases pair with ⟨reply, final, records⟩
      rw [executed] at observed
      obtain ⟨fresh, assembly, terminal⟩ := observed
      simp only [List.nil_append] at assembly
      subst records
      exact middle_metadata_public mode (indexMetadataHead head :: tail) initial final fresh reply terminal

theorem IndexMetadataCompleteProtocolReasonable_proven : IndexMetadataCompleteProtocolReasonable :=
  IndexMetadataCompleteProtocolReasonable_weaken IndexMetadataCompleteProtocol_proven

end JuliaLean.Proofs.base.multidimensional.Models2Group3
