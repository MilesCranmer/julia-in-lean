import JuliaLean.Proofs.base.multidimensional.construction_contracts
import JuliaLean.Proofs.base.multidimensional.partition_dispatch_contracts

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Reasonable

private def earlyMappingTag {Native V Other : Type} (encode : V → Sum Native Other) :
    Sum (List V) Other → Sum (List (Sum Native Other)) Other
  | .inl fields => .inl (fields.map encode)
  | .inr other => .inr other

private def earlyObserveTupleMap {E S R Native V Other : Type}
    (encode : V → Sum Native Other)
    (ops : TupleMapOps (ConstructorObservationM E S) R V Other) :
    TupleMapOps
      (ConstructorObservationM E (S × List (RegionRecord E S R Native Other))) R V Other where
  element := fun range => observeConstructorAction (ops.element range)
    (fun result => .convert range (result.map encode))
  selected := fun _ ranges => (ops.selected ops.element ranges).map fun action =>
    observeConstructorAction action
      (fun result => .selectedMap ranges (result.map (earlyMappingTag encode)))
  applyIterateOther := fun head tail =>
    observeConstructorAction (ops.applyIterateOther head tail)
      (fun result => .splat (encode head) tail (result.map (fun fields => fields.map encode)))

private def earlyMappingObservation {E S R Native V Other : Type}
    (encode : V → Sum Native Other) (ranges : List R) (initial : S)
    (outcome : Option (Except (Sum Error E) (Sum (List V) Other) ×
      (S × List (RegionRecord E S R Native Other)))) : Prop :=
  match outcome with
  | none => True
  | some (result, (final, records)) =>
      let events := records.map (fun record => record.2.2)
      ConstructorStateThread initial final records ∧ RegionEventOrder ranges events ∧
      regionConstructorEvents events = [] ∧
      (∀ (k : Nat) (event : RegionEvent E R Native Other), events[k]? = some event →
        ∀ error, regionEventError event = some error →
          k + 1 = events.length ∧ result = .error error) ∧
      match result with
      | .ok value => RegionCompletedMapping ranges events (earlyMappingTag encode value)
      | .error error =>
          ∃ event, events.getLast? = some event ∧ regionEventError event = some error

private theorem earlyForallGetCons {A : Type} (head : A) (tail : List A)
    (property : Nat → A → Prop) :
    (∀ k value, (head :: tail)[k]? = some value → property k value) ↔
      property 0 head ∧ (∀ k value, tail[k]? = some value → property (k + 1) value) := by
  constructor
  · intro all
    refine ⟨all 0 head rfl, ?_⟩
    intro k value present
    exact all (k + 1) value present
  · rintro ⟨first, remaining⟩ k value present
    cases k with
    | zero =>
        have same : head = value := Option.some.inj present
        subst value
        exact first
    | succ k => exact remaining k value present

private theorem earlyFilterMapNone {A B : Type} (f : A → Option B)
    (values : List A) (empty : values.filterMap f = []) :
    ∀ value ∈ values, f value = none := by
  induction values with
  | nil => simp
  | cons head tail ih =>
      cases selected : f head with
      | some output => simp [selected] at empty
      | none =>
          have remaining : tail.filterMap f = [] := by simpa [selected] using empty
          intro value present
          rcases List.mem_cons.mp present with same | later
          · subst value; exact selected
          · exact ih remaining value later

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

private theorem earlyRegionOrderCons {E R Native V Other : Type} (encode : V → Sum Native Other) (head : R) (value : V)
    (tail : List R) (events : List (RegionEvent E R Native Other))
    (order : RegionEventOrder tail events)
    (noConstruct : regionConstructorEvents events = [])
    (mode : ((head :: tail).length < 32 ∧ 3 ≤ tail.length) ∨ regionMapEvents events = []) :
    RegionEventOrder (head :: tail) (.convert head (.ok (encode value)) :: events) := by
  unfold RegionEventOrder
  refine (earlyForallGetCons _ _ _).2 ?_
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · intro j earlier before _
    omega
  · intro k event present
    have original := order k event present
    cases event with
    | convert range reply =>
        rcases original with ⟨position, earlier⟩
        refine ⟨position, ?_⟩
        intro j previous before presentAt
        cases j with
        | zero =>
            have same : RegionEvent.convert head (.ok (encode value)) = previous := Option.some.inj presentAt
            exact ⟨head, .ok (encode value), same.symm⟩
        | succ j => exact earlier j previous (by omega) presentAt
    | selectedMap actual reply =>
        rcases original with ⟨suffix, nonempty, allowed, earlier⟩
        refine ⟨suffix, nonempty, Or.inr ?_, ?_⟩
        · rcases mode with ⟨short, longTail⟩ | noMap
          · refine ⟨short, ?_⟩
            rcases allowed with root | nested
            · subst k
              simpa [suffix] using longTail
            · exact nested.2
          · have impossible := earlyFilterMapNone
              (fun event : RegionEvent E R Native Other => match event with
                | .selectedMap ranges result => some (ranges, result) | _ => none)
              events noMap (.selectedMap actual reply) (List.mem_of_getElem? present)
            cases impossible
        · intro j previous before presentAt
          cases j with
          | zero =>
              have same : RegionEvent.convert head (.ok (encode value)) = previous := Option.some.inj presentAt
              exact ⟨head, .ok (encode value), same.symm⟩
          | succ j => exact earlier j previous (by omega) presentAt
    | splat converted other reply =>
        rcases original with ⟨prior, input, rest, location, conversion, selected⟩
        refine ⟨prior + 1, input, rest, by omega, ?_, ?_⟩
        · exact conversion
        · simpa [Nat.add_assoc] using selected
    | construct rank fields reply =>
        have impossible := earlyFilterMapNone
          (fun event : RegionEvent E R Native Other => match event with
            | .construct rank fields result => some (rank, fields, result) | _ => none)
          events noConstruct (.construct rank fields reply) (List.mem_of_getElem? present)
        cases impossible

private theorem earlyRegionCompletedCons {E R Native V Other : Type} (encode : V → Sum Native Other) (head : R) (value : V)
    (tail : List R) (events : List (RegionEvent E R Native Other)) (fields : List V)
    (completed : RegionCompletedMapping tail events ((earlyMappingTag encode) (.inl fields))) :
    RegionCompletedMapping (head :: tail)
      (.convert head (.ok (encode value)) :: events)
      ((earlyMappingTag encode) (.inl (value :: fields))) := by
  have conversions : regionConversionValues (.convert head (.ok (encode value)) :: events) =
      encode value :: regionConversionValues events := rfl
  have mappings : regionMapEvents (.convert head (.ok (encode value)) :: events) =
      regionMapEvents events := rfl
  have splats : regionSplatEvents (.convert head (.ok (encode value)) :: events) =
      regionSplatEvents events := rfl
  unfold RegionCompletedMapping at completed ⊢
  rw [conversions, mappings, splats]
  cases selected : regionMapEvents events with
  | nil =>
      simp only [selected] at completed ⊢
      rcases completed with ⟨length, noSplat, result⟩
      refine ⟨by simpa using length, noSplat, ?_⟩
      have resultFields := Sum.inl.inj result
      simpa [earlyMappingTag, resultFields]
  | cons call remaining =>
      rcases call with ⟨actual, reply⟩
      cases remaining with
      | cons next rest => simp [selected] at completed
      | nil =>
          cases reply with
          | error error => simp [selected] at completed
          | ok result =>
              cases result with
              | inl mapped =>
                  simp only [selected] at completed ⊢
                  rcases completed with ⟨suffix, noSplat, result⟩
                  refine ⟨by simpa using suffix, noSplat, ?_⟩
                  have resultFields := Sum.inl.inj result
                  simpa [earlyMappingTag, resultFields]
              | inr other =>
                  simp only [selected] at completed ⊢
                  rcases completed with ⟨suffix, atRoot | nested⟩
                  · cases atRoot.2.2
                  · rcases nested with ⟨prior, last, mapped, converted, splatted, result⟩
                    refine ⟨by simpa using suffix, Or.inr ?_⟩
                    refine ⟨encode value :: prior, last, mapped, ?_, splatted, ?_⟩
                    · simpa [converted]
                    · have resultFields := Sum.inl.inj result
                      simpa [earlyMappingTag, resultFields]

private theorem earlyRegionErrorsCons {E R Native V Other Out : Type} (encode : V → Sum Native Other)
    (head : R) (value : V) (events : List (RegionEvent E R Native Other))
    (result : Except (Sum Error E) Out)
    (errors : ∀ k event, events[k]? = some event → ∀ error,
      regionEventError event = some error → k + 1 = events.length ∧ result = .error error) :
    ∀ k event, (.convert head (.ok (encode value)) :: events)[k]? = some event → ∀ error,
      regionEventError event = some error →
        k + 1 = (.convert head (.ok (encode value)) :: events).length ∧ result = .error error := by
  refine (earlyForallGetCons _ _ _).2 ?_
  refine ⟨?_, ?_⟩
  · intro error impossible
    cases impossible
  · intro k event present error failed
    have previous := errors k event present error failed
    exact ⟨by simpa using congrArg Nat.succ previous.1, previous.2⟩

private theorem earlyEncodedPrependOk {E S R Native V Other : Type} (encode : V → Sum Native Other)
    (head : R) (value : V) (tail : List R) (fields : List V)
    (initial middle final : S) (records : List (RegionRecord E S R Native Other))
    (observation : (earlyMappingObservation encode) tail middle (some (.ok (.inl fields), (final, records))))
    (mode : ((head :: tail).length < 32 ∧ 3 ≤ tail.length) ∨
      regionMapEvents (records.map fun record => record.2.2) = []) :
    (earlyMappingObservation encode) (head :: tail) initial
      (some (.ok (.inl (value :: fields)),
        (final, (initial, middle, .convert head (.ok (encode value))) :: records))) := by
  rcases observation with ⟨thread, order, noConstruct, errors, completed⟩
  refine ⟨earlyConstructorThreadCons initial middle final _ records thread,
    earlyRegionOrderCons encode head value tail _ order noConstruct mode, noConstruct, ?_,
    earlyRegionCompletedCons encode head value tail _ fields completed⟩
  refine (earlyForallGetCons _ _ _).2 ?_
  refine ⟨?_, ?_⟩
  · intro error failed
    cases failed
  · intro k event present error failed
    have impossible := (errors k event present error failed).2
    cases impossible

private theorem earlyEncodedPrependError {E S R Native V Other : Type} (encode : V → Sum Native Other)
    (head : R) (value : V) (tail : List R) (error : Sum Error E)
    (initial middle final : S) (records : List (RegionRecord E S R Native Other))
    (observation : (earlyMappingObservation encode) tail middle (some (.error error, (final, records))))
    (mode : ((head :: tail).length < 32 ∧ 3 ≤ tail.length) ∨
      regionMapEvents (records.map fun record => record.2.2) = []) :
    (earlyMappingObservation encode) (head :: tail) initial
      (some (.error error,
        (final, (initial, middle, .convert head (.ok (encode value))) :: records))) := by
  rcases observation with ⟨thread, order, noConstruct, errors, last⟩
  refine ⟨earlyConstructorThreadCons initial middle final _ records thread,
    earlyRegionOrderCons encode head value tail _ order noConstruct mode, noConstruct,
    earlyRegionErrorsCons encode head value _ _ errors, ?_⟩
  obtain ⟨event, atLast, failure⟩ := last
  exact ⟨event, earlyGetLastCons _ _ _ atLast, failure⟩

private theorem earlyEncodedHeadError {E S R Native V Other : Type} (encode : V → Sum Native Other)
    (head : R) (tail : List R) (error : Sum Error E) (initial final : S) :
    (earlyMappingObservation encode) (head :: tail) initial
      (some (.error error, (final, [(initial, final, .convert head (.error error))]))) := by
  refine ⟨dimensionStateThread_one _ _ _, ?_, rfl, ?_, ?_⟩
  · refine (earlyForallGetCons _ _ _).2 ?_
    refine ⟨⟨rfl, ?_⟩, ?_⟩
    · intro j earlier before _
      omega
    · intro k event absent
      cases absent
  · refine (earlyForallGetCons _ _ _).2 ?_
    refine ⟨?_, ?_⟩
    · intro actual same
      have equal : error = actual := Option.some.inj same
      exact ⟨rfl, congrArg Except.error equal⟩
    · intro k event absent
      cases absent
  · exact ⟨_, rfl, rfl⟩

private theorem earlyEncodedSelected {E S R Native V Other : Type} (encode : V → Sum Native Other)
    (ranges : List R) (nonempty : ranges ≠ [])
    (reply : Except (Sum Error E) (Sum (List V) Other)) (initial final : S) :
    (earlyMappingObservation encode) ranges initial
      (some (reply, (final,
        [(initial, final, .selectedMap ranges (reply.map (earlyMappingTag encode)))]))) := by
  refine ⟨dimensionStateThread_one _ _ _, ?_, rfl, ?_, ?_⟩
  · refine (earlyForallGetCons _ _ _).2 ?_
    refine ⟨⟨rfl, nonempty, Or.inl rfl, ?_⟩, ?_⟩
    · intro j earlier before _
      omega
    · intro k event absent
      cases absent
  · refine (earlyForallGetCons _ _ _).2 ?_
    refine ⟨?_, ?_⟩
    · intro error failed
      cases reply with
      | ok value => cases failed
      | error actual =>
          have same : actual = error := Option.some.inj failed
          exact ⟨rfl, congrArg Except.error same⟩
    · intro k event absent
      cases absent
  · cases reply with
    | error error => exact ⟨_, rfl, rfl⟩
    | ok value =>
        cases value <;>
          simp [Except.map, RegionCompletedMapping, regionConversionValues, regionMapEvents,
            regionSplatEvents, earlyMappingTag]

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

private theorem earlyEncodedLinearRun {E S R Native V Other : Type} (encode : V → Sum Native Other)
    (ops : TupleMapOps (ConstructorObservationM E S) R V Other)
    (ranges : List R) (state : S) (before : List (RegionRecord E S R Native Other)) :
    match (ranges.mapM (earlyObserveTupleMap encode ops).element).run (state, before) with
    | none => True
    | some (result, (final, records)) =>
        ∃ fresh, records = before ++ fresh ∧
          (earlyMappingObservation encode) ranges state
            (some (result.map (Sum.inl : List V → Sum (List V) Other), (final, fresh))) ∧
          regionMapEvents (fresh.map fun record => record.2.2) = [] ∧
          regionSplatEvents (fresh.map fun record => record.2.2) = [] := by
  induction ranges generalizing state before with
  | nil =>
      refine ⟨[], by simp, ?_, rfl, rfl⟩
      simp [Except.map, earlyMappingObservation, ConstructorStateThread, RegionEventOrder,
        RegionCompletedMapping, regionConstructorEvents, regionConversionValues,
        regionMapEvents, regionSplatEvents, earlyMappingTag]
  | cons head tail ih =>
      rw [List.mapM_cons]
      simp only [earlyObserveTupleMap]
      rw [observeConstructorAction_bind_run]
      cases first : (ops.element head).run state with
      | none => trivial
      | some pair =>
          rcases pair with ⟨reply, middle⟩
          cases reply with
          | error error =>
              refine ⟨[(state, middle, .convert head (.error error))], rfl,
                earlyEncodedHeadError encode head tail error state middle, rfl, rfl⟩
          | ok value =>
              dsimp only [Except.map]
              rw [earlyConstructorBindRun]
              have remaining := ih middle
                (before ++ [(state, middle, .convert head (.ok (encode value)))])
              cases restRun : (tail.mapM (earlyObserveTupleMap encode ops).element).run
                  (middle, before ++ [(state, middle, .convert head (.ok (encode value)))]) with
              | none =>
                  dsimp only [earlyObserveTupleMap, Except.map] at restRun
                  rw [restRun]
                  trivial
              | some pair =>
                  rcases pair with ⟨result, final, records⟩
                  rw [restRun] at remaining
                  dsimp only [earlyObserveTupleMap, Except.map] at restRun
                  rw [restRun]
                  obtain ⟨fresh, assembly, observation, noMap, noSplat⟩ := remaining
                  cases result with
                  | error error =>
                      refine ⟨(state, middle, .convert head (.ok (encode value))) :: fresh,
                        ?_, earlyEncodedPrependError encode head value tail error
                          state middle final fresh observation (Or.inr noMap), noMap, noSplat⟩
                      simpa [List.append_assoc] using assembly
                  | ok fields =>
                      refine ⟨(state, middle, .convert head (.ok (encode value))) :: fresh,
                        ?_, earlyEncodedPrependOk encode head value tail fields
                          state middle final fresh observation (Or.inr noMap), noMap, noSplat⟩
                      simpa [List.append_assoc] using assembly

private theorem earlyMapShortEq {m : Type → Type} [Monad m] [LawfulMonad m]
    {R V Other : Type} (ops : TupleMapOps m R V Other) (ranges : List R)
    (unselected : ops.selected ops.element ranges = none) (short : ranges.length ≤ 3) :
    tupleMapDispatch ops ranges = (do return .inl (← ranges.mapM ops.element)) := by
  rw [tupleMapDispatch.eq_def]
  cases ranges with
  | nil => simp
  | cons a rest =>
      have small : ¬32 ≤ (a :: rest).length := by omega
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, unselected, small]
      cases rest with
      | nil => simp [List.mapM_cons, pure_bind]
      | cons b rest =>
          cases rest with
          | nil => simp [List.mapM_cons, pure_bind, bind_assoc]
          | cons c rest =>
              cases rest with
              | nil => simp [List.mapM_cons, pure_bind, bind_assoc]
              | cons d rest => simp only [List.length_cons] at short; omega

private theorem earlyMapStepEq {m : Type → Type} [Monad m]
    {R V Other : Type} (ops : TupleMapOps m R V Other) (head : R) (tail : List R)
    (unselected : ops.selected ops.element (head :: tail) = none)
    (short : (head :: tail).length < 32) (longTail : 3 ≤ tail.length) :
    tupleMapDispatch ops (head :: tail) = (do
      let value ← ops.element head
      match ← tupleMapDispatch ops tail with
      | .inl fields => return .inl (value :: fields)
      | .inr other => return .inl (← ops.applyIterateOther value other)) := by
  rw [tupleMapDispatch.eq_def]
  have small : ¬32 ≤ (head :: tail).length := by omega
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, unselected, small]
  cases tail with
  | nil => simp at longTail
  | cons a rest =>
      cases rest with
      | nil => simp at longTail
      | cons b rest =>
          cases rest with
          | nil => simp at longTail
          | cons c rest => rfl

private theorem earlyEncodedOpaque {E S R Native V Other : Type} (encode : V → Sum Native Other)
    (head : R) (value : V) (tail : List R) (other : Other)
    (short : (head :: tail).length < 32) (longTail : 3 ≤ tail.length)
    (reply : Except (Sum Error E) (List V)) (s0 s1 s2 s3 : S) :
    (earlyMappingObservation encode) (head :: tail) s0
      (some (reply.map (Sum.inl : List V → Sum (List V) Other), (s3,
        [(s0, s1, .convert head (.ok (encode value))),
         (s1, s2, .selectedMap tail (.ok (.inr other))),
         (s2, s3, .splat (encode value) other
           (reply.map (fun fields => fields.map encode)))]))) := by
  refine ⟨dimensionStateThread_three _ _ _ _ _ _ _, ?_, rfl, ?_, ?_⟩
  · refine (earlyForallGetCons _ _ _).2 ?_
    refine ⟨⟨rfl, ?_⟩, ?_⟩
    · intro j earlier before _
      omega
    · refine (earlyForallGetCons _ _ _).2 ?_
      refine ⟨⟨rfl, ?_, Or.inr ⟨short, longTail⟩, ?_⟩, ?_⟩
      · intro empty
        simp [empty] at longTail
      · intro j earlier before present
        cases j with
        | zero =>
            exact ⟨head, .ok (encode value), (Option.some.inj present).symm⟩
        | succ j => omega
      · refine (earlyForallGetCons _ _ _).2 ?_
        refine ⟨⟨0, head, tail, rfl, rfl, rfl⟩, ?_⟩
        intro k event absent
        cases absent
  · refine (earlyForallGetCons _ _ _).2 ?_
    refine ⟨(by intro error impossible; cases impossible), ?_⟩
    refine (earlyForallGetCons _ _ _).2 ?_
    refine ⟨(by intro error impossible; cases impossible), ?_⟩
    refine (earlyForallGetCons _ _ _).2 ?_
    refine ⟨?_, ?_⟩
    · intro error failed
      cases reply with
      | ok fields => cases failed
      | error actual =>
          have same : actual = error := Option.some.inj failed
          exact ⟨rfl, congrArg Except.error same⟩
    · intro k event absent
      cases absent
  · cases reply with
    | error error => exact ⟨_, rfl, rfl⟩
    | ok fields =>
        refine ⟨rfl, Or.inr ⟨[], encode value,
          fields.map encode, rfl, rfl, rfl⟩⟩

private theorem earlyEncodedLinearWrapper {E S R Native V Other : Type} (encode : V → Sum Native Other)
    (ops : TupleMapOps (ConstructorObservationM E S) R V Other)
    (ranges : List R) (state : S) (before : List (RegionRecord E S R Native Other)) :
    match ((do return .inl (← ranges.mapM (earlyObserveTupleMap encode ops).element)) :
        ConstructorObservationM E (S × List (RegionRecord E S R Native Other))
          (Sum (List V) Other)).run (state, before) with
    | none => True
    | some (result, (final, records)) =>
        ∃ fresh, records = before ++ fresh ∧
          (earlyMappingObservation encode) ranges state (some (result, (final, fresh))) ∧
          (∀ other, result = .ok (.inr other) →
            fresh = [(state, final, .selectedMap ranges (.ok (.inr other)))]) := by
  rw [earlyConstructorBindRun]
  have linear := earlyEncodedLinearRun encode ops ranges state before
  cases executed : (ranges.mapM (earlyObserveTupleMap encode ops).element).run (state, before) with
  | none => trivial
  | some pair =>
      rcases pair with ⟨result, final, records⟩
      rw [executed] at linear
      obtain ⟨fresh, assembly, observed, _, _⟩ := linear
      cases result with
      | error error =>
          exact ⟨fresh, assembly, observed, by intro other impossible; cases impossible⟩
      | ok fields =>
          exact ⟨fresh, assembly, observed, by intro other impossible; cases impossible⟩

private theorem earlyEncodedMapRun {E S R Native V Other : Type} (encode : V → Sum Native Other)
    (ops : TupleMapOps (ConstructorObservationM E S) R V Other)
    (ranges : List R) (state : S) (before : List (RegionRecord E S R Native Other)) :
    match (tupleMapDispatch (earlyObserveTupleMap encode ops) ranges).run (state, before) with
    | none => True
    | some (result, (final, records)) =>
        ∃ fresh, records = before ++ fresh ∧
          (earlyMappingObservation encode) ranges state (some (result, (final, fresh))) ∧
          (∀ other, result = .ok (.inr other) →
            fresh = [(state, final, .selectedMap ranges (.ok (.inr other)))]) := by
  induction ranges generalizing state before with
  | nil =>
      rw [tupleMapDispatch.eq_def]
      refine ⟨[], by simp, ?_, ?_⟩
      · simp [earlyMappingObservation, ConstructorStateThread, RegionEventOrder,
          RegionCompletedMapping, regionConstructorEvents, regionConversionValues,
          regionMapEvents, regionSplatEvents, earlyMappingTag]
      · intro other impossible
        cases impossible
  | cons head tail ih =>
      cases selected : ops.selected ops.element (head :: tail) with
      | some action =>
          rw [tupleMapDispatch.eq_def]
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            earlyObserveTupleMap, selected, Option.map_some]
          rw [observeConstructorAction_run]
          cases executed : action.run state with
          | none => trivial
          | some pair =>
              rcases pair with ⟨reply, final⟩
              refine ⟨[(state, final, .selectedMap (head :: tail) (reply.map (earlyMappingTag encode)))],
                rfl, earlyEncodedSelected encode _ (List.cons_ne_nil _ _) reply state final, ?_⟩
              intro other success
              subst reply
              rfl
      | none =>
          have unselected : (earlyObserveTupleMap encode ops).selected
              (earlyObserveTupleMap encode ops).element (head :: tail) = none := by
            simp only [earlyObserveTupleMap, selected, Option.map_none]
          by_cases large : 32 ≤ (head :: tail).length
          · rw [tupleMapDispatch.eq_def]
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, unselected, large]
            exact earlyEncodedLinearWrapper encode ops (head :: tail) state before
          · by_cases short : (head :: tail).length ≤ 3
            · rw [earlyMapShortEq _ _ unselected short]
              exact earlyEncodedLinearWrapper encode ops (head :: tail) state before
            · have below : (head :: tail).length < 32 := by omega
              have longTail : 3 ≤ tail.length := by simp only [List.length_cons] at short; omega
              rw [earlyMapStepEq _ head tail unselected below longTail]
              simp only [earlyObserveTupleMap]
              rw [observeConstructorAction_bind_run]
              cases first : (ops.element head).run state with
              | none => trivial
              | some pair =>
                  rcases pair with ⟨reply, middle⟩
                  cases reply with
                  | error error =>
                      refine ⟨[(state, middle, .convert head (.error error))], rfl,
                        earlyEncodedHeadError encode head tail error state middle, ?_⟩
                      intro other impossible
                      cases impossible
                  | ok value =>
                      dsimp only [Except.map]
                      rw [earlyConstructorBindRun]
                      have remaining := ih middle
                        (before ++ [(state, middle, .convert head (.ok (encode value)))])
                      cases restRun : (tupleMapDispatch (earlyObserveTupleMap encode ops) tail).run
                          (middle, before ++ [(state, middle, .convert head (.ok (encode value)))]) with
                      | none =>
                          dsimp only [earlyObserveTupleMap, Except.map] at restRun
                          rw [restRun]
                          trivial
                      | some pair =>
                          rcases pair with ⟨result, final, records⟩
                          rw [restRun] at remaining
                          dsimp only [earlyObserveTupleMap, Except.map] at restRun
                          rw [restRun]
                          obtain ⟨fresh, assembly, observation, otherShape⟩ := remaining
                          cases result with
                          | error error =>
                              refine ⟨(state, middle, .convert head (.ok (encode value))) :: fresh,
                                ?_, earlyEncodedPrependError encode head value tail error
                                  state middle final fresh observation (Or.inl ⟨below, longTail⟩), ?_⟩
                              · simpa [List.append_assoc] using assembly
                              · intro other impossible
                                cases impossible
                          | ok output =>
                              cases output with
                              | inl fields =>
                                  refine ⟨(state, middle, .convert head (.ok (encode value))) :: fresh,
                                    ?_, earlyEncodedPrependOk encode head value tail fields
                                      state middle final fresh observation (Or.inl ⟨below, longTail⟩), ?_⟩
                                  · simpa [List.append_assoc] using assembly
                                  · intro other impossible
                                    cases impossible
                              | inr other =>
                                  have shape := otherShape other rfl
                                  subst fresh
                                  subst records
                                  dsimp only
                                  rw [observeConstructorAction_bind_run]
                                  cases splatted : (ops.applyIterateOther value other).run final with
                                  | none => trivial
                                  | some pair =>
                                      rcases pair with ⟨reply, last⟩
                                      cases reply with
                                      | error error =>
                                          refine ⟨[(state, middle, .convert head (.ok (encode value))),
                                            (middle, final, .selectedMap tail (.ok (.inr other))),
                                            (final, last, .splat (encode value) other (.error error))],
                                            ?_, earlyEncodedOpaque encode head value tail other
                                              below longTail (.error error) state middle final last, ?_⟩
                                          · simp [List.append_assoc]
                                          · intro returned impossible
                                            cases impossible
                                      | ok fields =>
                                          refine ⟨[(state, middle, .convert head (.ok (encode value))),
                                            (middle, final, .selectedMap tail (.ok (.inr other))),
                                            (final, last, .splat (encode value) other
                                              (.ok (fields.map encode)))],
                                            ?_, earlyEncodedOpaque encode head value tail other
                                              below longTail (.ok fields) state middle final last, ?_⟩
                                          · simp [List.append_assoc]
                                          · intro returned impossible
                                            cases impossible

private theorem earlySizeMapRun {E S R V Other : Type}
    (ops : TupleMapOps (ConstructorObservationM E S) R V Other)
    (ranges : List R) (state : S) (before : List (RegionRecord E S R V Other)) :
    match (tupleMapDispatch (observeRegionSizeOps ops) ranges).run (state, before) with
    | none => True
    | some (result, (final, records)) =>
        ∃ fresh, records = before ++ fresh ∧
          RegionSizeObservation ranges state (some (result, (final, fresh))) ∧
          (∀ other, result = .ok (.inr other) →
            fresh = [(state, final, .selectedMap ranges (.ok (.inr other)))]) := by
  have tag : earlyMappingTag (Sum.inl : V → Sum V Other) = sizeMappingTag := by
    funext value
    cases value <;> rfl
  have observed : earlyObserveTupleMap Sum.inl ops = observeRegionSizeOps ops := by
    unfold earlyObserveTupleMap observeRegionSizeOps
    rw [tag]
  have specification (outcome) :
      earlyMappingObservation (E := E) (Sum.inl : V → Sum V Other) ranges state outcome =
        RegionSizeObservation (Extra := E) ranges state outcome := by
    cases outcome with
    | none => rfl
    | some pair =>
        rcases pair with ⟨result, final, records⟩
        cases result <;> simp only [earlyMappingObservation, RegionSizeObservation, tag]
  have invariant := earlyEncodedMapRun (Sum.inl : V → Sum V Other) ops ranges state before
  rw [observed] at invariant
  cases executed : (tupleMapDispatch (observeRegionSizeOps ops) ranges).run (state, before) with
  | none => trivial
  | some pair =>
      rcases pair with ⟨result, final, records⟩
      rw [executed] at invariant
      obtain ⟨fresh, assembly, observation, selected⟩ := invariant
      exact ⟨fresh, assembly, (specification _).mp observation, selected⟩

private theorem earlyRegionSizeFull : RegionSizeObservations := by
  intro E S R V Other ops ranges state _
  unfold regionSizeOpen
  have invariant := earlySizeMapRun ops ranges state []
  cases executed : (tupleMapDispatch (observeRegionSizeOps ops) ranges).run (state, []) with
  | none => trivial
  | some pair =>
      rcases pair with ⟨result, final, records⟩
      rw [executed] at invariant
      obtain ⟨fresh, assembly, observation, _⟩ := invariant
      simp only [List.nil_append] at assembly
      subst records
      exact observation

private def earlyRecordMap {S A B : Type} (label : A → B)
    (record : S × S × A) : S × S × B :=
  (record.1, record.2.1, label record.2.2)

private def earlyLogRelabel {E S A B V : Type} (label : A → B)
    (left : ConstructorObservationM E (S × List (S × S × A)) V)
    (right : ConstructorObservationM E (S × List (S × S × B)) V) : Prop :=
  ∀ state records,
    right.run (state, records.map (earlyRecordMap label)) =
      (left.run (state, records)).map fun (result, (final, completed)) =>
        (result, (final, completed.map (earlyRecordMap label)))

private theorem earlyRelabelPure {E S A B V : Type} (label : A → B) (value : V) :
    earlyLogRelabel (E := E) (S := S) label (pure value) (pure value) := by
  intro state records
  rfl

private theorem earlyRelabelBind {E S A B V W : Type} (label : A → B)
    (left : ConstructorObservationM E (S × List (S × S × A)) V)
    (right : ConstructorObservationM E (S × List (S × S × B)) V)
    (leftNext : V → ConstructorObservationM E (S × List (S × S × A)) W)
    (rightNext : V → ConstructorObservationM E (S × List (S × S × B)) W)
    (first : earlyLogRelabel label left right)
    (remaining : ∀ value, earlyLogRelabel label (leftNext value) (rightNext value)) :
    earlyLogRelabel label (left >>= leftNext) (right >>= rightNext) := by
  intro state records
  rw [earlyConstructorBindRun, first, earlyConstructorBindRun]
  cases executed : left.run (state, records) with
  | none => rfl
  | some pair =>
      rcases pair with ⟨result, final, completed⟩
      cases result with
      | error error => rfl
      | ok value => exact remaining value final completed

private theorem earlyRelabelObserve {E S A B V : Type} (label : A → B)
    (action : ConstructorObservationM E S V)
    (event : Except (Sum Error E) V → A) :
    earlyLogRelabel label
      (observeConstructorAction action event)
      (observeConstructorAction action (fun result => label (event result))) := by
  intro state records
  rw [observeConstructorAction_run, observeConstructorAction_run]
  cases action.run state with
  | none => rfl
  | some pair =>
      rcases pair with ⟨result, final⟩
      simp [earlyRecordMap, List.map_append]

private theorem earlyRelabelMapM {E S A B R V : Type} (label : A → B)
    (left : R → ConstructorObservationM E (S × List (S × S × A)) V)
    (right : R → ConstructorObservationM E (S × List (S × S × B)) V)
    (related : ∀ value, earlyLogRelabel label (left value) (right value)) (ranges : List R) :
    earlyLogRelabel label (ranges.mapM left) (ranges.mapM right) := by
  induction ranges with
  | nil => exact earlyRelabelPure label []
  | cons head tail ih =>
      rw [List.mapM_cons, List.mapM_cons]
      apply earlyRelabelBind label _ _ _ _ (related head)
      intro value
      apply earlyRelabelBind label _ _ _ _ ih
      intro fields
      exact earlyRelabelPure label (value :: fields)

private theorem earlyMapSelectedEq {m : Type → Type} [Monad m]
    {R V Other : Type} (ops : TupleMapOps m R V Other) (head : R) (tail : List R)
    (action : m (Sum (List V) Other))
    (selected : ops.selected ops.element (head :: tail) = some action) :
    tupleMapDispatch ops (head :: tail) = action := by
  rw [tupleMapDispatch.eq_def]
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, selected]

private theorem earlyMapLargeEq {m : Type → Type} [Monad m]
    {R V Other : Type} (ops : TupleMapOps m R V Other) (head : R) (tail : List R)
    (unselected : ops.selected ops.element (head :: tail) = none)
    (large : 32 ≤ (head :: tail).length) :
    tupleMapDispatch ops (head :: tail) = (do return .inl (← (head :: tail).mapM ops.element)) := by
  rw [tupleMapDispatch.eq_def]
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, unselected, large]

private theorem earlyRelabelTupleMap {E S A B R V Other : Type} (label : A → B)
    (left : TupleMapOps (ConstructorObservationM E (S × List (S × S × A))) R V Other)
    (right : TupleMapOps (ConstructorObservationM E (S × List (S × S × B))) R V Other)
    (element : ∀ value, earlyLogRelabel label (left.element value) (right.element value))
    (selection : ∀ ranges,
      match left.selected left.element ranges, right.selected right.element ranges with
      | none, none => True
      | some first, some second => earlyLogRelabel label first second
      | _, _ => False)
    (splat : ∀ head other, earlyLogRelabel label
      (left.applyIterateOther head other) (right.applyIterateOther head other))
    (ranges : List R) :
    earlyLogRelabel label (tupleMapDispatch left ranges) (tupleMapDispatch right ranges) := by
  induction ranges with
  | nil =>
      have leftEmpty : tupleMapDispatch left [] = pure (.inl []) := by
        rw [tupleMapDispatch.eq_def]; rfl
      have rightEmpty : tupleMapDispatch right [] = pure (.inl []) := by
        rw [tupleMapDispatch.eq_def]; rfl
      rw [leftEmpty, rightEmpty]
      exact earlyRelabelPure label (Sum.inl [] : Sum (List V) Other)
  | cons head tail ih =>
      have chosen := selection (head :: tail)
      cases first : left.selected left.element (head :: tail) with
      | some firstAction =>
          cases second : right.selected right.element (head :: tail) with
          | none => simp [first, second] at chosen
          | some secondAction =>
              rw [earlyMapSelectedEq left head tail firstAction first,
                earlyMapSelectedEq right head tail secondAction second]
              simpa [first, second] using chosen
      | none =>
          cases second : right.selected right.element (head :: tail) with
          | some action => simp [first, second] at chosen
          | none =>
              have linear : earlyLogRelabel label
                  (do return (Sum.inl (← (head :: tail).mapM left.element) : Sum (List V) Other))
                  (do return (Sum.inl (← (head :: tail).mapM right.element) : Sum (List V) Other)) := by
                apply earlyRelabelBind label _ _ _ _ (earlyRelabelMapM label _ _ element _)
                intro fields
                exact earlyRelabelPure label (Sum.inl fields : Sum (List V) Other)
              by_cases large : 32 ≤ (head :: tail).length
              · rw [earlyMapLargeEq left head tail first large,
                  earlyMapLargeEq right head tail second large]
                exact linear
              · by_cases short : (head :: tail).length ≤ 3
                · rw [earlyMapShortEq left _ first short, earlyMapShortEq right _ second short]
                  exact linear
                · have below : (head :: tail).length < 32 := by omega
                  have longTail : 3 ≤ tail.length := by simp only [List.length_cons] at short; omega
                  rw [earlyMapStepEq left head tail first below longTail,
                    earlyMapStepEq right head tail second below longTail]
                  apply earlyRelabelBind label _ _ _ _ (element head)
                  intro value
                  apply earlyRelabelBind label _ _ _ _ ih
                  intro output
                  cases output with
                  | inl fields => exact earlyRelabelPure label (Sum.inl (value :: fields) : Sum (List V) Other)
                  | inr other =>
                      apply earlyRelabelBind label _ _ _ _ (splat value other)
                      intro fields
                      exact earlyRelabelPure label (Sum.inl fields : Sum (List V) Other)

private theorem earlyForallGetMap {A B : Type} (f : A → B) (values : List A)
    (property : Nat → B → Prop) :
    (∀ k value, (values.map f)[k]? = some value → property k value) ↔
      (∀ k value, values[k]? = some value → property k (f value)) := by
  induction values generalizing property with
  | nil => simp
  | cons head tail ih =>
      simp only [List.map_cons, earlyForallGetCons, ih]

private theorem earlyForallGetAppendOne {A : Type} (values : List A) (last : A)
    (property : Nat → A → Prop) :
    (∀ k value, (values ++ [last])[k]? = some value → property k value) ↔
      (∀ k value, values[k]? = some value → property k value) ∧ property values.length last := by
  induction values generalizing property with
  | nil => simp [earlyForallGetCons]
  | cons head tail ih =>
      simp only [List.cons_append, earlyForallGetCons, ih, List.length_cons]
      constructor
      · rintro ⟨first, remaining, last⟩
        exact ⟨⟨first, remaining⟩, last⟩
      · rintro ⟨⟨first, remaining⟩, last⟩
        exact ⟨first, remaining, last⟩

private theorem earlyMapGetLast {A B : Type} (function : A → B) (values : List A) :
    (values.map function).getLast? = values.getLast?.map function := by
  induction values with
  | nil => rfl
  | cons first rest ih =>
      cases rest with
      | nil => rfl
      | cons next tail => exact ih

private theorem earlyThreadRelabel {S A B : Type} (label : A → B)
    (initial final : S) (records : List (S × S × A))
    (thread : ConstructorStateThread initial final records) :
    ConstructorStateThread initial final (records.map (earlyRecordMap label)) := by
  refine ⟨?_, ?_, ?_⟩
  · cases records with
    | nil => exact thread.1
    | cons first rest => exact thread.1
  · intro record last
    rw [earlyMapGetLast] at last
    cases originalLast : records.getLast? with
    | none => simp [originalLast] at last
    | some original =>
        have same : earlyRecordMap label original = record := by simpa [originalLast] using last
        subst record
        exact thread.2.1 original originalLast
  · intro k left right leftAt rightAt
    simp only [List.getElem?_map] at leftAt rightAt
    cases originalLeft : records[k]? with
    | none => simp [originalLeft] at leftAt
    | some first =>
        cases originalRight : records[k + 1]? with
        | none => simp [originalRight] at rightAt
        | some second =>
            have leftSame : earlyRecordMap label first = left := by simpa [originalLeft] using leftAt
            have rightSame : earlyRecordMap label second = right := by simpa [originalRight] using rightAt
            subst left right
            exact thread.2.2 k first second originalLeft originalRight

private theorem earlyThreadTail {S Event : Type} (initial final : S)
    (record : S × S × Event) (records : List (S × S × Event))
    (thread : ConstructorStateThread initial final (record :: records)) :
    ConstructorStateThread record.2.1 final records := by
  refine ⟨?_, ?_, ?_⟩
  · cases records with
    | nil => exact thread.2.1 record rfl
    | cons next rest => exact (thread.2.2 0 record next rfl rfl).symm
  · intro last present
    exact thread.2.1 last (earlyGetLastCons record records last present)
  · intro k left right leftAt rightAt
    exact thread.2.2 (k + 1) left right leftAt (by simpa [Nat.add_assoc] using rightAt)

private theorem earlyThreadAppendOne {S Event : Type} (initial middle final : S)
    (records : List (S × S × Event)) (event : Event)
    (thread : ConstructorStateThread initial middle records) :
    ConstructorStateThread initial final (records ++ [(middle, final, event)]) := by
  induction records generalizing initial with
  | nil =>
      have same := thread.1
      subst middle
      exact dimensionStateThread_one _ _ _
  | cons record records ih =>
      rcases record with ⟨before, after, observed⟩
      have first : before = initial := thread.1
      subst before
      exact earlyConstructorThreadCons initial after final observed _
        (ih after (earlyThreadTail _ _ _ _ thread))

private theorem earlyLastMember {A : Type} (values : List A) (last : A)
    (present : values.getLast? = some last) : last ∈ values := by
  induction values with
  | nil => cases present
  | cons head tail ih =>
      cases tail with
      | nil =>
          have same : head = last := Option.some.inj present
          subst last
          exact List.mem_cons_self
      | cons next rest => exact List.mem_cons_of_mem head (ih present)

private theorem earlyMappingRecordEvents {E S R V Other Out : Type}
    (records : List (RegionRecord E S R V Other)) :
    (records.map (earlyRecordMap (MapConstructionEvent.mapping (Out := Out)))).map
      (fun record => record.2.2) =
      (records.map fun record => record.2.2).map MapConstructionEvent.mapping := by
  simp only [List.map_map]
  rfl

private theorem earlyMappedError {E S R V Other Out : Type}
    (ranges : List R) (empty : Out) (initial final : S)
    (records : List (RegionRecord E S R V Other)) (error : Sum Error E)
    (observation : RegionSizeObservation ranges initial (some (.error error, (final, records)))) :
    MapConstructionObservation ranges empty initial
      (some (.error error,
        (final, records.map (earlyRecordMap (MapConstructionEvent.mapping (Out := Out)))))) := by
  rcases observation with ⟨thread, order, noConstruct, errors, last⟩
  simp only [MapConstructionObservation, earlyMappingRecordEvents]
  simp only [List.filterMap_map, Function.comp_def, List.filterMap_eq_map',
    show ∀ events : List (RegionEvent E R V Other),
      events.filterMap (fun _ => (none : Option (MapConstructionEvent E R V Other Out))) = [] from
        fun _ => List.filterMap_eq_nil_iff.mpr (fun _ _ => rfl), List.append_nil]
  refine ⟨earlyThreadRelabel _ _ _ _ thread, order, noConstruct, trivial, ?_, ?_⟩
  · refine (earlyForallGetMap _ _ _).2 ?_
    simp only [List.length_map, mapConstructionError]
    intro k event present failure failed
    obtain ⟨length, equal⟩ := errors k event present failure failed
    exact ⟨by simpa only [List.length_map] using length, congrArg Except.error (Except.error.inj equal)⟩
  · intro noErrors
    obtain ⟨event, present, failed⟩ := last
    have absent := noErrors event (earlyLastMember _ _ present)
    rw [failed] at absent
    cases absent

private theorem earlyMappedEmpty {E S R V Other Out : Type}
    (ranges : List R) (empty : Out) (initial final : S)
    (records : List (RegionRecord E S R V Other))
    (observation : RegionSizeObservation ranges initial (some (.ok (.inl []), (final, records)))) :
    MapConstructionObservation ranges empty initial
      (some (.ok empty,
        (final, records.map (earlyRecordMap (MapConstructionEvent.mapping (Out := Out)))))) := by
  rcases observation with ⟨thread, order, noConstruct, errors, completed⟩
  simp only [MapConstructionObservation, earlyMappingRecordEvents]
  simp only [List.filterMap_map, Function.comp_def, List.filterMap_eq_map',
    show ∀ events : List (RegionEvent E R V Other),
      events.filterMap (fun _ => (none : Option (MapConstructionEvent E R V Other Out))) = [] from
        fun _ => List.filterMap_eq_nil_iff.mpr (fun _ _ => rfl), List.append_nil]
  refine ⟨earlyThreadRelabel _ _ _ _ thread, order, noConstruct, trivial, ?_, ?_⟩
  · refine (earlyForallGetMap _ _ _).2 ?_
    intro k event present error failed
    have impossible := (errors k event present error failed).2
    cases impossible
  · intro _
    exact ⟨.inl [], completed, True.intro, True.intro⟩

private def earlyConstructorEnd {E R V Other Out : Type}
    (mapped : Sum (List V) Other) (reply : Except (Sum Error E) Out) :
    MapConstructionEvent E R V Other Out :=
  match mapped with
  | .inl fields => .tupleConstructor fields reply
  | .inr other => .otherConstructor other reply

private theorem earlyMappedFinish {E S R V Other Out : Type}
    (ranges : List R) (empty : Out) (initial middle final : S)
    (records : List (RegionRecord E S R V Other))
    (mapped : Sum (List V) Other) (nonempty : mapped ≠ .inl [])
    (reply : Except (Sum Error E) Out)
    (observation : RegionSizeObservation ranges initial (some (.ok mapped, (middle, records)))) :
    MapConstructionObservation ranges empty initial
      (some (reply, (final,
        records.map (earlyRecordMap (MapConstructionEvent.mapping (Out := Out))) ++
          [(middle, final, earlyConstructorEnd mapped reply)]))) := by
  rcases observation with ⟨thread, order, noConstruct, errors, completed⟩
  have endMap :
      ([earlyConstructorEnd (R := R) mapped reply].filterMap
        (fun event => match event with | .mapping mapped => some mapped | _ => none)) = [] := by
    cases mapped <;> rfl
  have endConstruct :
      ([earlyConstructorEnd (R := R) mapped reply].filterMap
        (fun event => match event with | .mapping _ => none | other => some other)) =
        [earlyConstructorEnd mapped reply] := by
    cases mapped <;> rfl
  simp only [MapConstructionObservation, List.map_append, List.map_cons, List.map_nil,
    earlyMappingRecordEvents, List.filterMap_append]
  erw [endMap, endConstruct]
  simp only [List.filterMap_map, Function.comp_def, List.filterMap_eq_map',
    List.map_nil, show ∀ events : List (RegionEvent E R V Other),
      events.filterMap (fun _ => (none : Option (MapConstructionEvent E R V Other Out))) = [] from
        fun _ => List.filterMap_eq_nil_iff.mpr (fun _ _ => rfl), List.append_nil, List.nil_append]
  refine ⟨earlyThreadAppendOne initial middle final _ _
    (earlyThreadRelabel _ _ _ _ thread), order, noConstruct, True.intro, ?_, ?_⟩
  · refine (earlyForallGetAppendOne _ _ _).2 ?_
    refine ⟨?_, ?_⟩
    · refine (earlyForallGetMap _ _ _).2 ?_
      intro k event present error failed
      have impossible := (errors k event present error failed).2
      cases impossible
    · intro error failed
      cases mapped <;> cases reply with
      | ok value => cases failed
      | error actual =>
          have same : actual = error := Option.some.inj failed
          exact ⟨by simp, congrArg Except.error same⟩
  · intro _
    refine ⟨mapped, completed, ?_⟩
    cases mapped with
    | inr other => rfl
    | inl fields =>
        cases fields with
        | nil => exact False.elim (nonempty rfl)
        | cons first rest => rfl

private theorem earlyMappedMappingRelabel {E S R V Other Out : Type}
    (ops : MappedConstructorOps (ConstructorObservationM E S) R V Other Out)
    (ranges : List R) :
    earlyLogRelabel (MapConstructionEvent.mapping (Out := Out))
      (tupleMapDispatch (observeRegionSizeOps ops.mapping) ranges)
      (tupleMapDispatch (observeMappedConstructorOps ops).mapping ranges) := by
  apply earlyRelabelTupleMap
  · intro value
    exact earlyRelabelObserve _ _ _
  · intro fields
    cases selected : ops.mapping.selected ops.mapping.element fields with
    | none => simp [observeRegionSizeOps, observeMappedConstructorOps, selected]
    | some action =>
        simp only [observeRegionSizeOps, observeMappedConstructorOps, selected, Option.map_some]
        exact earlyRelabelObserve _ _ _
  · intro head other
    exact earlyRelabelObserve _ _ _

private theorem earlyMappedConstructorBody {E S R V Other Out : Type}
    (ops : MappedConstructorOps (ConstructorObservationM E S) R V Other Out)
    (ranges : List R) (empty : Out) (state : S) :
    MapConstructionObservation ranges empty state
      ((mapThenConstruct (observeMappedConstructorOps ops) (pure empty) ranges).run (state, [])) := by
  unfold mapThenConstruct
  rw [earlyConstructorBindRun]
  have relabel := earlyMappedMappingRelabel ops ranges state []
  simp only [List.map_nil] at relabel
  rw [relabel]
  have invariant := earlySizeMapRun ops.mapping ranges state []
  cases mappedRun : (tupleMapDispatch (observeRegionSizeOps ops.mapping) ranges).run (state, []) with
  | none => trivial
  | some pair =>
      rcases pair with ⟨result, middle, records⟩
      rw [mappedRun] at invariant
      obtain ⟨fresh, assembly, observation, _⟩ := invariant
      simp only [List.nil_append] at assembly
      subst records
      cases result with
      | error error => exact earlyMappedError ranges empty state middle fresh error observation
      | ok mapped =>
          cases mapped with
          | inl fields =>
              cases fields with
              | nil => exact earlyMappedEmpty ranges empty state middle fresh observation
              | cons first rest =>
                  simp only [observeMappedConstructorOps]
                  dsimp only [Option.map]
                  rw [observeConstructorAction_run]
                  cases constructed : (ops.tupleConstructor (first :: rest)).run middle with
                  | none => trivial
                  | some pair =>
                      rcases pair with ⟨reply, final⟩
                      exact earlyMappedFinish ranges empty state middle final fresh
                        (.inl (first :: rest)) (by intro impossible; cases impossible) reply observation
          | inr other =>
              simp only [observeMappedConstructorOps]
              dsimp only [Option.map]
              rw [observeConstructorAction_run]
              cases constructed : (ops.otherConstructor other).run middle with
              | none => trivial
              | some pair =>
                  rcases pair with ⟨reply, final⟩
                  exact earlyMappedFinish ranges empty state middle final fresh
                    (.inr other) (by intro impossible; cases impossible) reply observation

private theorem earlyMappedConstructorFull : MappedConstructorObservations := by
  refine ⟨?_, ?_⟩
  · intro E S R V Other Value ops ranges state _
    exact earlyMappedConstructorBody ops ranges (.inl cartesianIndicesEmpty) state
  · intro E S R V Other Value ops ranges state _
    have result := earlyMappedConstructorBody ops ranges (.inl []) state
    exact ⟨result, result, result⟩

theorem MappedConstructorObservationsReasonable_proven :
    MappedConstructorObservationsReasonable := by
  refine ⟨?_, ?_⟩
  · intro E S R V Other Value ops ranges state _ arity
    exact earlyMappedConstructorFull.1 E S R V Other Value ops ranges state arity
  · intro E S R V Other Value ops ranges state _ arity
    exact earlyMappedConstructorFull.2 E S R V Other Value ops ranges state arity

theorem MappedConstructorObservations_proven : MappedConstructorObservations :=
  earlyMappedConstructorFull

private theorem earlyMappingTagIdentity {Native Other : Type}
    (mapped : Sum (List (Sum Native Other)) Other) : earlyMappingTag id mapped = mapped := by
  cases mapped <;> simp [earlyMappingTag]

private def earlyOrdinalMapOps {E S R Native Other : Type}
    (ops : OrdinalRegionOps (ConstructorObservationM E S) R Native Other) :
    TupleMapOps (ConstructorObservationM E S) R (Sum Native Other) Other where
  element := ops.convertRange
  selected := ops.selectedMap
  applyIterateOther := ops.applyIterateOther

private theorem earlyOrdinalObserverEq {E S R Native Other : Type}
    (ops : OrdinalRegionOps (ConstructorObservationM E S) R Native Other) :
    earlyObserveTupleMap id (earlyOrdinalMapOps ops) =
      { element := (observeOrdinalRegionOps ops).convertRange,
        selected := (observeOrdinalRegionOps ops).selectedMap,
        applyIterateOther := (observeOrdinalRegionOps ops).applyIterateOther } := by
  unfold earlyObserveTupleMap earlyOrdinalMapOps observeOrdinalRegionOps
  congr 1
  · funext range
    apply congrArg (fun event => observeConstructorAction (ops.convertRange range) event)
    funext reply
    cases reply <;> rfl
  · funext function ranges
    apply congrArg (fun function => (ops.selectedMap ops.convertRange ranges).map function)
    funext action
    apply congrArg (fun event => observeConstructorAction action event)
    funext reply
    cases reply with
    | error error => rfl
    | ok mapped => simp only [Except.map, earlyMappingTagIdentity]
  · funext head tail
    apply congrArg (fun event => observeConstructorAction (ops.applyIterateOther head tail) event)
    funext reply
    cases reply <;> simp [Except.map]

private theorem earlyRegionMapErrors {E R Native Other : Type}
    (events : List (RegionEvent E R Native Other))
    (noConstruct : regionConstructorEvents events = []) :
    ∀ event ∈ events, regionMapError event = regionEventError event := by
  intro event present
  cases event with
  | convert _ _ | selectedMap _ _ | splat _ _ _ => rfl
  | construct rank fields reply =>
      have impossible := earlyFilterMapNone
        (fun event : RegionEvent E R Native Other => match event with
          | .construct rank fields result => some (rank, fields, result) | _ => none)
        events noConstruct (.construct rank fields reply) present
      cases impossible

private theorem earlyOrdinalMapError {E S R Native Other : Type}
    (ranges : List R) (initial final : S) (records : List (RegionRecord E S R Native Other))
    (error : Sum Error E)
    (observation : earlyMappingObservation id ranges initial
      (some (.error error, (final, records)))) :
    RegionObservation ranges initial (some (.error error, (final, records))) := by
  rcases observation with ⟨thread, order, noConstruct, errors, last⟩
  refine ⟨thread, order, ?_, ?_⟩
  · intro k event present failure failed
    obtain ⟨length, equal⟩ := errors k event present failure failed
    exact ⟨length, congrArg Except.error (Except.error.inj equal)⟩
  · intro noErrors
    obtain ⟨event, present, failed⟩ := last
    have member := earlyLastMember _ _ present
    have absent := noErrors event member
    rw [earlyRegionMapErrors _ noConstruct event member, failed] at absent
    cases absent

private theorem earlyOrdinalPureEnd {E S R Native Other : Type}
    (ranges : List R) (initial final : S) (records : List (RegionRecord E S R Native Other))
    (mapped : Sum (List (Sum Native Other)) Other)
    (reply : Except (Sum Error E) (Sum (List Native) Other))
    (observation : earlyMappingObservation id ranges initial
      (some (.ok mapped, (final, records))))
    (bound : RegionFinalBound ranges (records.map fun record => record.2.2) mapped reply) :
    RegionObservation ranges initial (some (reply, (final, records))) := by
  rcases observation with ⟨thread, order, noConstruct, errors, completed⟩
  refine ⟨thread, order, ?_, ?_⟩
  · intro k event present error failed
    have impossible := (errors k event present error failed).2
    cases impossible
  · intro _
    exact ⟨mapped, by simpa only [earlyMappingTagIdentity] using completed, bound⟩

private theorem earlyRegionOrderAppendConstructor {E R Native Other : Type}
    (ranges : List R) (events : List (RegionEvent E R Native Other))
    (rank : I64) (fields : List Native)
    (reply : Except (Sum Error E) (Sum (List Native) Other))
    (order : RegionEventOrder ranges events) (noConstruct : regionConstructorEvents events = [])
    (nonempty : ranges ≠ []) (rankValue : rank.val = (ranges.length : Int)) :
    RegionEventOrder ranges (events ++ [.construct rank fields reply]) := by
  refine (earlyForallGetAppendOne _ _ _).2 ?_
  refine ⟨?_, ⟨nonempty, rankValue, by simp⟩⟩
  intro k event present
  have bound : k < events.length := (List.getElem?_eq_some_iff.mp present).1
  have original := order k event present
  cases event with
  | convert range result =>
      refine ⟨original.1, ?_⟩
      intro j earlier before presentAt
      rw [List.getElem?_append_left (by omega)] at presentAt
      exact original.2 j earlier before presentAt
  | selectedMap actual result =>
      refine ⟨original.1, original.2.1, original.2.2.1, ?_⟩
      intro j earlier before presentAt
      rw [List.getElem?_append_left (by omega)] at presentAt
      exact original.2.2.2 j earlier before presentAt
  | splat head other result =>
      rcases original with ⟨prior, input, rest, location, conversion, selected⟩
      refine ⟨prior, input, rest, location, ?_, ?_⟩
      · rw [List.getElem?_append_left (by omega)]
        exact conversion
      · rw [List.getElem?_append_left (by omega)]
        exact selected
  | construct actual native result =>
      have impossible := earlyFilterMapNone
        (fun event : RegionEvent E R Native Other => match event with
          | .construct rank fields result => some (rank, fields, result) | _ => none)
        events noConstruct (.construct actual native result) (List.mem_of_getElem? present)
      cases impossible

private theorem earlyRegionCompletedAppendConstructor {E R Native Other : Type}
    (ranges : List R) (events : List (RegionEvent E R Native Other))
    (mapped : Sum (List (Sum Native Other)) Other)
    (rank : I64) (fields : List Native)
    (reply : Except (Sum Error E) (Sum (List Native) Other))
    (completed : RegionCompletedMapping ranges events mapped) :
    RegionCompletedMapping ranges (events ++ [.construct rank fields reply]) mapped := by
  simpa [RegionCompletedMapping, regionConversionValues, regionMapEvents,
    regionSplatEvents, List.filterMap_append] using completed

private theorem earlyOrdinalConstructorEnd {E S R Native Other : Type}
    (ranges : List R) (initial middle final : S) (records : List (RegionRecord E S R Native Other))
    (fields : List (Sum Native Other)) (native : List Native)
    (rank : I64) (rankValue : rank.val = (ranges.length : Int)) (nonempty : ranges ≠ [])
    (length : fields.length = ranges.length) (nativeFields : RegionNativeTuple fields native)
    (reply : Except (Sum Error E) (Sum (List Native) Other))
    (observation : earlyMappingObservation id ranges initial
      (some (.ok (.inl fields), (middle, records)))) :
    RegionObservation ranges initial
      (some (reply, (final, records ++ [(middle, final, .construct rank native reply)]))) := by
  rcases observation with ⟨thread, order, noConstruct, errors, completed⟩
  simp only [RegionObservation, List.map_append, List.map_cons, List.map_nil]
  refine ⟨earlyThreadAppendOne initial middle final records _ thread,
    earlyRegionOrderAppendConstructor ranges _ rank native reply order noConstruct nonempty rankValue,
    ?_, ?_⟩
  · refine (earlyForallGetAppendOne _ _ _).2 ?_
    refine ⟨?_, ?_⟩
    · intro k event present error failed
      have impossible := (errors k event present error failed).2
      cases impossible
    · intro error failed
      cases reply with
      | ok value => cases failed
      | error actual =>
          have same : actual = error := Option.some.inj failed
          exact ⟨by simp, congrArg Except.error same⟩
  · intro _
    refine ⟨.inl fields, ?_, ?_⟩
    · apply earlyRegionCompletedAppendConstructor
      simpa only [earlyMappingTagIdentity] using completed
    · apply Or.inl
      refine ⟨native, length, nativeFields, Or.inr ⟨rank, rankValue, ?_⟩⟩
      simpa [regionConstructorEvents, List.filterMap_append] using
        congrArg (fun events => events ++ [(rank, native, reply)]) noConstruct

private theorem earlyRegionNativeFieldsSome {Native Other : Type}
    (fields : List (Sum Native Other)) (native : List Native)
    (projected : regionNativeFields fields = some native) : RegionNativeTuple fields native := by
  induction fields generalizing native with
  | nil =>
      have empty : [] = native := Option.some.inj projected
      subst native
      exact ⟨rfl, by intro k value absent; cases absent⟩
  | cons field rest ih =>
      cases field with
      | inr other => cases projected
      | inl value =>
          cases remaining : regionNativeFields rest with
          | none => simp [regionNativeFields, remaining] at projected
          | some tail =>
              have shape : value :: tail = native := by
                simpa [regionNativeFields, remaining] using projected
              subst native
              have previous := ih tail remaining
              refine ⟨by simpa using previous.1, ?_⟩
              intro k field present
              cases k with
              | zero =>
                  have same : Sum.inl value = field := Option.some.inj present
                  exact ⟨value, rfl, same.symm⟩
              | succ k =>
                  obtain ⟨stored, position, same⟩ := previous.2 k field present
                  exact ⟨stored, position, same⟩

private theorem earlyRegionNativeFieldsNone {Native Other : Type}
    (fields : List (Sum Native Other)) (projected : regionNativeFields fields = none) :
    ∃ (k : Nat) (other : Other), fields[k]? = some (Sum.inr other) := by
  induction fields with
  | nil => cases projected
  | cons field rest ih =>
      cases field with
      | inr other => exact ⟨0, other, rfl⟩
      | inl value =>
          cases remaining : regionNativeFields rest with
          | some tail => simp [regionNativeFields, remaining] at projected
          | none =>
              obtain ⟨k, other, present⟩ := ih remaining
              exact ⟨k + 1, other, present⟩

private theorem earlyTupleLengthValue {R : Type} (ranges : List R) (arity : TupleArity ranges) :
    (int (ranges.length : Int)).val = (ranges.length : Int) := by
  change wrapInt .i64 (ranges.length : Int) = (ranges.length : Int)
  apply wrapInt_of_inRange
  exact ⟨Int.le_trans (by decide) (Int.natCast_nonneg _), arity⟩

private theorem earlyOrdinalRegionFull : OrdinalRegionObservations := by
  intro E S R Native Other ops ranges state arity
  unfold regionFromOrdinalRanges
  rw [← earlyOrdinalObserverEq ops]
  rw [earlyConstructorBindRun]
  have invariant := earlyEncodedMapRun id (earlyOrdinalMapOps ops) ranges state []
  cases mappedRun : (tupleMapDispatch (earlyObserveTupleMap id (earlyOrdinalMapOps ops)) ranges).run
      (state, []) with
  | none => trivial
  | some pair =>
      rcases pair with ⟨result, middle, records⟩
      rw [mappedRun] at invariant
      obtain ⟨fresh, assembly, observation, _⟩ := invariant
      simp only [List.nil_append] at assembly
      subst records
      cases result with
      | error error => exact earlyOrdinalMapError ranges state middle fresh error observation
      | ok mapped =>
          have noConstruct := observation.2.2.1
          cases mapped with
          | inr other =>
              exact earlyOrdinalPureEnd ranges state middle fresh (.inr other)
                (.error (.inl .typeError)) observation ⟨rfl, noConstruct⟩
          | inl fields =>
              by_cases length : fields.length = ranges.length
              · have matching : ¬ fields.length ≠ ranges.length := fun unequal => unequal length
                simp only [bne_iff_ne, if_neg matching]
                cases projected : regionNativeFields fields with
                | none =>
                    exact earlyOrdinalPureEnd ranges state middle fresh (.inl fields)
                      (.error (.inl .typeError)) observation
                      (Or.inr ⟨rfl, noConstruct, Or.inr (earlyRegionNativeFieldsNone fields projected)⟩)
                | some native =>
                    have valid := earlyRegionNativeFieldsSome fields native projected
                    cases native with
                    | nil =>
                        exact earlyOrdinalPureEnd ranges state middle fresh (.inl fields)
                          (.ok (.inl [])) observation
                          (Or.inl ⟨[], length, valid, Or.inl ⟨noConstruct, rfl⟩⟩)
                    | cons first rest =>
                        have nonempty : ranges ≠ [] := by
                          intro empty
                          have nativeLength := valid.1
                          simp only [empty, List.length_nil, List.length_cons] at length nativeLength
                          omega
                        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
                        cases selected : ops.selectedConstructor (int (ranges.length : Int)) (first :: rest) with
                        | none =>
                            simp only [observeOrdinalRegionOps, selected, Option.map_none]
                            exact earlyOrdinalPureEnd ranges state middle fresh (.inl fields)
                              (.ok (.inl (first :: rest))) observation
                              (Or.inl ⟨first :: rest, length, valid, Or.inl ⟨noConstruct, rfl⟩⟩)
                        | some action =>
                            simp only [observeOrdinalRegionOps, selected, Option.map_some]
                            rw [observeConstructorAction_run]
                            cases constructed : action.run middle with
                            | none => trivial
                            | some pair =>
                                rcases pair with ⟨reply, final⟩
                                exact earlyOrdinalConstructorEnd ranges state middle final fresh
                                  fields (first :: rest) (int (ranges.length : Int))
                                  (earlyTupleLengthValue ranges arity) nonempty length valid reply observation
              · simp only [bne_iff_ne, if_pos length]
                exact earlyOrdinalPureEnd ranges state middle fresh (.inl fields)
                  (.error (.inl .typeError)) observation
                  (Or.inr ⟨rfl, noConstruct, Or.inl length⟩)

theorem OrdinalRegionObservationsReasonable_proven : OrdinalRegionObservationsReasonable := by
  intro E S R Native Other ops ranges state _ arity
  exact earlyOrdinalRegionFull E S R Native Other ops ranges state arity

theorem OrdinalRegionObservations_proven : OrdinalRegionObservations :=
  earlyOrdinalRegionFull

private def novemberLogAppend {E S Event A : Type}
    (action : ConstructorObservationM E (S × List (S × S × Event)) A) : Prop :=
  ∀ state prior, action.run (state, prior) =
    match action.run (state, []) with
    | none => none
    | some (result, (final, fresh)) => some (result, (final, prior ++ fresh))

private theorem novemberAppendPure {E S Event A : Type} (value : A) :
    novemberLogAppend (E := E) (S := S) (Event := Event) (pure value) := by
  intro state prior
  change some ((Except.ok value : Except (Sum Error E) A), (state, prior)) =
    some (Except.ok value, (state, prior ++ []))
  rw [List.append_nil]

private theorem novemberAppendBind {E S Event A B : Type}
    (action : ConstructorObservationM E (S × List (S × S × Event)) A)
    (next : A → ConstructorObservationM E (S × List (S × S × Event)) B)
    (first : novemberLogAppend action) (remaining : ∀ value, novemberLogAppend (next value)) :
    novemberLogAppend (action >>= next) := by
  intro state prior
  rw [earlyConstructorBindRun, first, earlyConstructorBindRun]
  cases actual : action.run (state, []) with
  | none => rfl
  | some pair =>
      rcases pair with ⟨reply, middle, fresh⟩
      cases reply with
      | error error => rfl
      | ok value =>
          dsimp only
          rw [remaining value middle (prior ++ fresh), remaining value middle fresh]
          cases (next value).run (middle, []) with
          | none => rfl
          | some pair =>
              rcases pair with ⟨reply, final, suffix⟩
              simp only [List.append_assoc]

private theorem novemberAppendObserve {E S Event A : Type}
    (action : ConstructorObservationM E S A) (event : Except (Sum Error E) A → Event) :
    novemberLogAppend (observeConstructorAction action event) := by
  intro state prior
  rw [observeConstructorAction_run, observeConstructorAction_run]
  cases action.run state with
  | none => rfl
  | some pair => cases pair; rfl

private theorem novemberAppendMapM {E S Event R V : Type}
    (element : R → ConstructorObservationM E (S × List (S × S × Event)) V)
    (elements : ∀ value, novemberLogAppend (element value)) (ranges : List R) :
    novemberLogAppend (ranges.mapM element) := by
  induction ranges with
  | nil => exact novemberAppendPure []
  | cons head tail ih =>
      rw [List.mapM_cons]
      apply novemberAppendBind _ _ (elements head)
      intro value
      apply novemberAppendBind _ _ ih
      intro fields
      exact novemberAppendPure (value :: fields)

private theorem novemberAppendTupleMap {E S Event R V Other : Type}
    (ops : TupleMapOps (ConstructorObservationM E (S × List (S × S × Event))) R V Other)
    (element : ∀ value, novemberLogAppend (ops.element value))
    (selected : ∀ ranges action, ops.selected ops.element ranges = some action → novemberLogAppend action)
    (splat : ∀ head other, novemberLogAppend (ops.applyIterateOther head other))
    (ranges : List R) : novemberLogAppend (tupleMapDispatch ops ranges) := by
  induction ranges with
  | nil =>
      have empty : tupleMapDispatch ops [] = pure (.inl []) := by
        rw [tupleMapDispatch.eq_def]
        rfl
      rw [empty]
      exact novemberAppendPure (Sum.inl [] : Sum (List V) Other)
  | cons head tail ih =>
      cases chosen : ops.selected ops.element (head :: tail) with
      | some action =>
          rw [earlyMapSelectedEq ops head tail action chosen]
          exact selected _ _ chosen
      | none =>
          have linear : novemberLogAppend
              (do return (Sum.inl (← (head :: tail).mapM ops.element) : Sum (List V) Other)) := by
            apply novemberAppendBind _ _ (novemberAppendMapM _ element _)
            intro fields
            exact novemberAppendPure (Sum.inl fields : Sum (List V) Other)
          by_cases large : 32 ≤ (head :: tail).length
          · rw [earlyMapLargeEq ops head tail chosen large]
            exact linear
          · by_cases short : (head :: tail).length ≤ 3
            · rw [earlyMapShortEq ops _ chosen short]
              exact linear
            · have below : (head :: tail).length < 32 := by omega
              have longTail : 3 ≤ tail.length := by
                simp only [List.length_cons] at short
                omega
              rw [earlyMapStepEq ops head tail chosen below longTail]
              apply novemberAppendBind _ _ (element head)
              intro value
              apply novemberAppendBind _ _ ih
              intro mapped
              cases mapped with
              | inl fields => exact novemberAppendPure (Sum.inl (value :: fields) : Sum (List V) Other)
              | inr other =>
                  apply novemberAppendBind _ _ (splat value other)
                  intro fields
                  exact novemberAppendPure (Sum.inl fields : Sum (List V) Other)

private theorem novemberLiftFirstObserve {E S R Field Other Value A : Type}
    (action : ConstructorObservationM E S A)
    (event : Except (Sum Error E) A → MapConstructionEvent E R Field Other (Sum CI Value)) :
    liftPrecheckedCartesianFirst (observeConstructorAction action event) =
      observeConstructorAction action (fun result => .defaultFirst (event result)) := by
  funext extended
  rcases extended with ⟨state, prior⟩
  unfold liftPrecheckedCartesianFirst observeConstructorAction
  simp only [ExceptT.mk, ExceptT.run, List.nil_append]
  cases action state with
  | none => rfl
  | some pair => cases pair; rfl

private theorem novemberPrecheckedMappingRelabel {E S R Field Other Value : Type}
    (ops : PrecheckedCartesianFirstOps (ConstructorObservationM E S) R Field Other Value)
    (ranges : List R) :
    earlyLogRelabel PrecheckedCartesianFirstEvent.defaultFirst
      (tupleMapDispatch (observeMappedConstructorOps ops.defaultFirst).mapping ranges)
      (tupleMapDispatch (observePrecheckedCartesianFirstOps ops).defaultFirst.mapping ranges) := by
  apply earlyRelabelTupleMap
  · intro value
    simp only [observePrecheckedCartesianFirstOps, observeMappedConstructorOps, novemberLiftFirstObserve]
    exact earlyRelabelObserve _ _ _
  · intro fields
    cases selected : ops.defaultFirst.mapping.selected ops.defaultFirst.mapping.element fields with
    | none => simp [observeMappedConstructorOps, observePrecheckedCartesianFirstOps, selected]
    | some action =>
        simp only [observeMappedConstructorOps, observePrecheckedCartesianFirstOps,
          selected, Option.map_some, novemberLiftFirstObserve]
        exact earlyRelabelObserve _ _ _
  · intro head other
    simp only [observePrecheckedCartesianFirstOps, observeMappedConstructorOps, novemberLiftFirstObserve]
    exact earlyRelabelObserve _ _ _

private theorem novemberPrecheckedDefaultRelabel {E S R Field Other Value : Type}
    (ops : PrecheckedCartesianFirstOps (ConstructorObservationM E S) R Field Other Value)
    (ranges : List R) :
    earlyLogRelabel PrecheckedCartesianFirstEvent.defaultFirst
      (regionFirstGeneric (observeMappedConstructorOps ops.defaultFirst) ranges)
      (regionFirstGeneric (observePrecheckedCartesianFirstOps ops).defaultFirst ranges) := by
  change earlyLogRelabel PrecheckedCartesianFirstEvent.defaultFirst
    (mapThenConstruct (observeMappedConstructorOps ops.defaultFirst) (pure (.inl [])) ranges)
    (mapThenConstruct (observePrecheckedCartesianFirstOps ops).defaultFirst (pure (.inl [])) ranges)
  unfold mapThenConstruct
  apply earlyRelabelBind _ _ _ _ _ (novemberPrecheckedMappingRelabel ops ranges)
  intro mapped
  cases mapped with
  | inl fields =>
      cases fields with
      | nil => exact earlyRelabelPure _ (Sum.inl [] : Sum CI Value)
      | cons head tail =>
          simp only [observePrecheckedCartesianFirstOps, observeMappedConstructorOps, novemberLiftFirstObserve]
          exact earlyRelabelObserve _ _ _
  | inr other =>
      simp only [observePrecheckedCartesianFirstOps, observeMappedConstructorOps, novemberLiftFirstObserve]
      exact earlyRelabelObserve _ _ _

private theorem novemberPrecheckedMappingAppend {E S R Field Other Value : Type}
    (ops : PrecheckedCartesianFirstOps (ConstructorObservationM E S) R Field Other Value)
    (ranges : List R) :
    novemberLogAppend
      (tupleMapDispatch (observePrecheckedCartesianFirstOps ops).defaultFirst.mapping ranges) := by
  apply novemberAppendTupleMap
  · intro value
    simp only [observePrecheckedCartesianFirstOps, observeMappedConstructorOps, novemberLiftFirstObserve]
    exact novemberAppendObserve _ _
  · intro fields action selected
    cases chosen : ops.defaultFirst.mapping.selected ops.defaultFirst.mapping.element fields with
    | none => simp [observePrecheckedCartesianFirstOps, observeMappedConstructorOps, chosen] at selected
    | some raw =>
        simp only [observePrecheckedCartesianFirstOps, observeMappedConstructorOps,
          chosen, Option.map_some, Option.some.injEq] at selected
        subst action
        rw [novemberLiftFirstObserve]
        exact novemberAppendObserve _ _
  · intro head other
    simp only [observePrecheckedCartesianFirstOps, observeMappedConstructorOps, novemberLiftFirstObserve]
    exact novemberAppendObserve _ _

private theorem novemberPrecheckedDefaultAppend {E S R Field Other Value : Type}
    (ops : PrecheckedCartesianFirstOps (ConstructorObservationM E S) R Field Other Value)
    (ranges : List R) :
    novemberLogAppend
      (regionFirstGeneric (observePrecheckedCartesianFirstOps ops).defaultFirst ranges) := by
  change novemberLogAppend
    (mapThenConstruct (observePrecheckedCartesianFirstOps ops).defaultFirst (pure (.inl [])) ranges)
  unfold mapThenConstruct
  apply novemberAppendBind _ _ (novemberPrecheckedMappingAppend ops ranges)
  intro mapped
  cases mapped with
  | inl fields =>
      cases fields with
      | nil => exact novemberAppendPure (Sum.inl [] : Sum CI Value)
      | cons head tail =>
          simp only [observePrecheckedCartesianFirstOps, observeMappedConstructorOps, novemberLiftFirstObserve]
          exact novemberAppendObserve _ _
  | inr other =>
      simp only [observePrecheckedCartesianFirstOps, observeMappedConstructorOps, novemberLiftFirstObserve]
      exact novemberAppendObserve _ _

private theorem novemberPrecheckedValueAppend {E S R Field Other Value : Type}
    (ops : PrecheckedCartesianFirstOps (ConstructorObservationM E S) R Field Other Value)
    (ranges : List R) :
    novemberLogAppend
      (precheckedCartesianFirstValue (observePrecheckedCartesianFirstOps ops) ranges) := by
  cases ranges with
  | nil => exact novemberPrecheckedDefaultAppend ops []
  | cons head tail =>
      cases selected : ops.selected (head :: tail) with
      | none =>
          simpa only [precheckedCartesianFirstValue, observePrecheckedCartesianFirstOps,
            List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, selected, Option.map_none]
            using novemberPrecheckedDefaultAppend ops (head :: tail)
      | some action =>
          simpa only [precheckedCartesianFirstValue, observePrecheckedCartesianFirstOps,
            List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, selected, Option.map_some]
            using novemberAppendObserve action (PrecheckedCartesianFirstEvent.selected (head :: tail))

private theorem novemberPrecheckedDefaultObservation {E S R Field Other Value : Type}
    (ops : PrecheckedCartesianFirstOps (ConstructorObservationM E S) R Field Other Value)
    (ranges : List R) (arity : TupleArity ranges) (state final : S)
    (result : Except (Sum Error E) (Sum CI Value))
    (records : List (PrecheckedCartesianFirstRecord E S R Field Other Value))
    (observed : (regionFirstGeneric (observePrecheckedCartesianFirstOps ops).defaultFirst ranges).run
      (state, []) = some (result, (final, records))) :
    ∃ nested : List (S × S × MapConstructionEvent E R Field Other (Sum CI Value)),
      records = nested.map (fun record =>
        (record.1, record.2.1, PrecheckedCartesianFirstEvent.defaultFirst record.2.2)) ∧
      MapConstructionObservation ranges (.inl []) state (some (result, (final, nested))) := by
  have related := novemberPrecheckedDefaultRelabel ops ranges state []
  simp only [List.map_nil] at related
  rw [related] at observed
  have invariant := (earlyMappedConstructorFull.2 E S R Field Other Value
    ops.defaultFirst ranges state arity).2.1
  cases actual : (regionFirstGeneric (observeMappedConstructorOps ops.defaultFirst) ranges).run (state, []) with
  | none => simp [actual] at observed
  | some pair =>
      rcases pair with ⟨reply, lastState, nested⟩
      rw [actual] at observed invariant
      have same := Option.some.inj observed
      cases same
      exact ⟨nested, rfl, invariant⟩

private theorem novemberPrecheckedValueObservation {E S R Field Other Value : Type}
    (ops : PrecheckedCartesianFirstOps (ConstructorObservationM E S) R Field Other Value)
    (ranges : List R) (arity : TupleArity ranges) (state final : S)
    (result : Except (Sum Error E) (Sum CI Value))
    (records : List (PrecheckedCartesianFirstRecord E S R Field Other Value))
    (observed : (precheckedCartesianFirstValue (observePrecheckedCartesianFirstOps ops) ranges).run
      (state, []) = some (result, (final, records))) :
    PrecheckedCartesianFirstObservation ops ranges state result final records := by
  cases ranges with
  | nil =>
      have nested := novemberPrecheckedDefaultObservation ops [] arity state final result records observed
      simpa [PrecheckedCartesianFirstObservation] using nested
  | cons head tail =>
      cases selected : ops.selected (head :: tail) with
      | none =>
          simp only [precheckedCartesianFirstValue, List.isEmpty_cons, Bool.false_eq_true,
            ↓reduceIte, observePrecheckedCartesianFirstOps, selected, Option.map_none] at observed
          have nested := novemberPrecheckedDefaultObservation ops (head :: tail) arity state final result records observed
          simpa [PrecheckedCartesianFirstObservation, selected] using nested
      | some action =>
          simp only [precheckedCartesianFirstValue, List.isEmpty_cons, Bool.false_eq_true,
            ↓reduceIte, observePrecheckedCartesianFirstOps, selected, Option.map_some] at observed
          rw [observeConstructorAction_run] at observed
          cases actual : action.run state with
          | none => simp [actual] at observed
          | some pair =>
              rcases pair with ⟨reply, lastState⟩
              rw [actual] at observed
              have same := Option.some.inj observed
              cases same
              simp [PrecheckedCartesianFirstObservation, selected]

private theorem novemberPrecheckedFirst : PrecheckedCartesianFirstObservations := by
  intro E S R Field Other Value ops ranges state arity
  apply precheckedTwoReads_step
    (PrecheckedCartesianFirstObservation ops ranges)
    (precheckedCartesianFirstValue (observePrecheckedCartesianFirstOps ops) ranges)
  · intro initial prior
    have append := novemberPrecheckedValueAppend ops ranges initial prior
    cases executed : (precheckedCartesianFirstValue (observePrecheckedCartesianFirstOps ops) ranges).run
        (initial, []) with
    | none =>
        rw [executed] at append
        exact append
    | some pair =>
        rcases pair with ⟨reply, final, records⟩
        rw [executed] at append
        exact append
  · intro initial result final records actual
    exact novemberPrecheckedValueObservation ops ranges arity initial final result records actual

theorem PrecheckedCartesianFirstObservationsReasonable_proven :
    PrecheckedCartesianFirstObservationsReasonable := by
  intro E S R Field Other Value ops ranges state _ arity
  exact novemberPrecheckedFirst E S R Field Other Value ops ranges state arity

theorem PrecheckedCartesianFirstObservations_proven : PrecheckedCartesianFirstObservations :=
  novemberPrecheckedFirst

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Reasonable

theorem RegionSizeObservationsReasonable_proven : RegionSizeObservationsReasonable := by
  intro E S R V Other ops ranges state _ arity
  exact earlyRegionSizeFull E S R V Other ops ranges state arity

theorem RegionSizeObservations_proven : RegionSizeObservations :=
  earlyRegionSizeFull

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
attribute [local instance] constructorObservationError

private theorem novemberRelabelThrow {E S A B V : Type} (label : A → B) (error : Error) :
    earlyLogRelabel (E := E) (S := S) (V := V) label (throw error) (throw error) := by
  intro state records
  rfl

private theorem novemberLiftOuterObserve {E S R Native Other A : Type}
    (action : ConstructorObservationM E S A)
    (event : Except (Sum Error E) A → RegionEvent E R Native Other) :
    liftOrdinalOuterObservation (observeConstructorAction action event) =
      observeConstructorAction action (fun result => .ordinal (event result)) := by
  funext extended
  rcases extended with ⟨state, prior⟩
  unfold liftOrdinalOuterObservation observeConstructorAction
  simp only [ExceptT.run, ExceptT.mk, List.nil_append]
  cases action state with
  | none => rfl
  | some pair => cases pair; rfl

private theorem novemberOuterMappingRelabel {E S R Native Other : Type}
    (ops : RegionOuterOps (ConstructorObservationM E S) R Native Other) (ranges : List R) :
    earlyLogRelabel OuterRegionEvent.ordinal
      (tupleMapDispatch {
        element := (observeOrdinalRegionOps ops.ordinal).convertRange,
        selected := (observeOrdinalRegionOps ops.ordinal).selectedMap,
        applyIterateOther := (observeOrdinalRegionOps ops.ordinal).applyIterateOther } ranges)
      (tupleMapDispatch {
        element := (observeRegionOuterOps ops).ordinal.convertRange,
        selected := (observeRegionOuterOps ops).ordinal.selectedMap,
        applyIterateOther := (observeRegionOuterOps ops).ordinal.applyIterateOther } ranges) := by
  apply earlyRelabelTupleMap
  · intro value
    simp only [observeRegionOuterOps, observeOrdinalRegionOps, novemberLiftOuterObserve]
    exact earlyRelabelObserve _ _ _
  · intro fields
    cases selected : ops.ordinal.selectedMap ops.ordinal.convertRange fields with
    | none => simp [observeRegionOuterOps, observeOrdinalRegionOps, selected]
    | some action =>
        simp only [observeRegionOuterOps, observeOrdinalRegionOps, selected, Option.map_some,
          novemberLiftOuterObserve]
        exact earlyRelabelObserve _ _ _
  · intro head other
    simp only [observeRegionOuterOps, observeOrdinalRegionOps, novemberLiftOuterObserve]
    exact earlyRelabelObserve _ _ _

private theorem novemberOuterDefaultRelabel {E S R Native Other : Type}
    (ops : RegionOuterOps (ConstructorObservationM E S) R Native Other) (ranges : List R) :
    earlyLogRelabel OuterRegionEvent.ordinal
      (regionFromOrdinalRanges (observeOrdinalRegionOps ops.ordinal) ranges)
      (regionFromOrdinalRanges (observeRegionOuterOps ops).ordinal ranges) := by
  unfold regionFromOrdinalRanges
  apply earlyRelabelBind _ _ _ _ _ (novemberOuterMappingRelabel ops ranges)
  intro mapped
  cases mapped with
  | inr other => exact novemberRelabelThrow _ .typeError
  | inl fields =>
      by_cases length : fields.length = ranges.length
      · simp only [bne_iff_ne, if_neg (show ¬ fields.length ≠ ranges.length from fun unequal => unequal length)]
        cases projected : regionNativeFields fields with
        | none => exact novemberRelabelThrow _ .typeError
        | some native =>
            cases native with
            | nil => exact earlyRelabelPure _ (Sum.inl [] : Sum (List Native) Other)
            | cons head tail =>
                simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
                cases selected : ops.ordinal.selectedConstructor (int (ranges.length : Int)) (head :: tail) with
                | none =>
                    simp only [observeRegionOuterOps, observeOrdinalRegionOps, selected, Option.map_none]
                    exact earlyRelabelPure _ (Sum.inl (head :: tail) : Sum (List Native) Other)
                | some action =>
                    simp only [observeRegionOuterOps, observeOrdinalRegionOps, selected,
                      Option.map_some, novemberLiftOuterObserve]
                    exact earlyRelabelObserve _ _ _
      · simp only [bne_iff_ne, if_pos length]
        exact novemberRelabelThrow _ .typeError

private theorem novemberSimdOuter : SimdOuterObservations := by
  intro E S R Native Other ops head tail state arity
  have suffixArity : TupleArity tail := by
    unfold TupleArity at arity ⊢
    simp only [List.length_cons, Int.natCast_add, Int.natCast_one] at arity
    omega
  change match (constructOrdinalRegion (observeRegionOuterOps ops) tail).run (state, []) with
    | none => True
    | some (result, (final, records)) =>
        (∃ ordinalRecords : List (RegionRecord E S R Native Other),
          records = ordinalRecords.map (fun record =>
            (record.1, record.2.1, OuterRegionEvent.ordinal record.2.2)) ∧
          RegionObservation tail state (some (result, (final, ordinalRecords)))) ∨
        (tail ≠ [] ∧ records = [(state, final, .selected tail result)])
  cases tail with
  | nil =>
      refine Or.inl ⟨[], rfl, ?_⟩
      have emptyRun :
          (regionFromOrdinalRanges (observeOrdinalRegionOps ops.ordinal) []).run (state, []) =
            some (.ok (.inl []), (state, [])) := by
        unfold regionFromOrdinalRanges
        rw [earlyConstructorBindRun, tupleMapDispatch.eq_def]
        rfl
      rw [← emptyRun]
      exact
        earlyOrdinalRegionFull E S R Native Other ops.ordinal [] state suffixArity
  | cons next rest =>
      cases selected : ops.selectedConstructor (next :: rest) with
      | some action =>
          simp only [constructOrdinalRegion, observeRegionOuterOps, selected, Option.map_some]
          rw [observeConstructorAction_run]
          cases action.run state with
          | none => trivial
          | some pair =>
              rcases pair with ⟨result, final⟩
              exact Or.inr ⟨List.cons_ne_nil _ _, rfl⟩
      | none =>
          simp only [constructOrdinalRegion, observeRegionOuterOps, selected, Option.map_none]
          have related := novemberOuterDefaultRelabel ops (next :: rest) state []
          simp only [List.map_nil, observeRegionOuterOps] at related
          rw [related]
          have invariant := earlyOrdinalRegionFull E S R Native Other ops.ordinal (next :: rest) state suffixArity
          cases actual : (regionFromOrdinalRanges (observeOrdinalRegionOps ops.ordinal) (next :: rest)).run (state, []) with
          | none => trivial
          | some pair =>
              rcases pair with ⟨result, final, records⟩
              rw [actual] at invariant
              exact Or.inl ⟨records, rfl, invariant⟩

theorem SimdOuterObservationsReasonable_proven : SimdOuterObservationsReasonable := by
  intro E S R Native Other ops head tail state _ arity
  exact novemberSimdOuter E S R Native Other ops head tail state arity

theorem SimdOuterObservations_proven : SimdOuterObservations :=
  novemberSimdOuter

end JuliaLean.Proofs.base.multidimensional.Models2Group3
