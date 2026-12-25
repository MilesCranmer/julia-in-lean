import JuliaLean.Proofs.base.multidimensional.predicate_contracts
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

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models2Group3

local instance regionAxesObservationError {E S : Type} :
    MonadExceptOf Error (ConstructorObservationM E S) := constructorObservationError

private theorem novemberForallGet_cons {A : Type} (head : A) (tail : List A)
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

private theorem novemberForallGetPair_cons {A B : Type} (head : A) (tail : List A)
    (property : Nat → A → B → Prop) :
    (∀ k value other, (head :: tail)[k]? = some value → property k value other) ↔
      (∀ other, property 0 head other) ∧
      (∀ k value other, tail[k]? = some value → property (k + 1) value other) := by
  constructor
  · intro all
    refine ⟨?_, ?_⟩
    · intro other
      exact all 0 head other rfl
    · intro k value other present
      exact all (k + 1) value other present
  · rintro ⟨first, remaining⟩ k value other present
    cases k with
    | zero =>
        have same : head = value := Option.some.inj present
        subst value
        exact first other
    | succ k => exact remaining k value other present

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

private theorem novemberAccessBindRun {E S Event A B : Type}
    (action : AccessEffects S E A) (event : AccessResult E A → Event)
    (next : A → AccessEffects (S × List (S × S × Event)) E B)
    (state : S) (records : List (S × S × Event)) :
    accessRun (Bind.bind (observeAccessAction action event) next) (state, records) =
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
      rcases pair with ⟨reply, final⟩
      cases reply with
      | error error => rfl
      | ok reply => cases reply <;> rfl

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group6

private theorem novemberAccessPlainBindRun {S E A B : Type}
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
      rcases pair with ⟨reply, final⟩
      cases reply with
      | error error => rfl
      | ok reply => cases reply <;> rfl

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

private theorem novemberRangeHead (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map Nat.succ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      calc
        List.range (n + 1 + 1) = List.range (n + 1) ++ [n + 1] := by rw [List.range_succ]
        _ = (0 :: (List.range n).map Nat.succ) ++ [n + 1] := by rw [ih]
        _ = 0 :: (List.range (n + 1)).map Nat.succ := by
          rw [List.range_succ, List.map_append]
          rfl

private theorem novemberFindCons {A : Type} (test : A → Bool) (head : A) (tail : List A) :
    (head :: tail).find? test = if test head then some head else tail.find? test := by
  rw [List.find?_cons]
  cases test head <;> rfl

private theorem novemberFindMapSucc (values : List Nat) (test : Nat → Bool) :
    (values.map Nat.succ).find? test =
      (values.find? (fun n => test (n + 1))).map Nat.succ := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
      simp only [List.map_cons, novemberFindCons]
      cases test (head + 1) <;> simp [ih]

private theorem novemberMapDepthSelected {S E R A N : Type}
    (ops : TupleMapOps (AccessEffects S E) R A N) (head : R) (tail : List R)
    (action : AccessEffects S E (Sum (List A) N))
    (selected : ops.selected ops.element (head :: tail) = some action) :
    mapQuerySelectedDepth ops (head :: tail) = some 0 := by
  unfold mapQuerySelectedDepth
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  rw [novemberRangeHead, novemberFindCons]
  simp [selected]

private theorem novemberMapDepthLinear {S E R A N : Type}
    (ops : TupleMapOps (AccessEffects S E) R A N) (head : R) (tail : List R)
    (selected : ops.selected ops.element (head :: tail) = none)
    (linear : (head :: tail).length ≤ 3 ∨ 32 ≤ (head :: tail).length) :
    mapQuerySelectedDepth ops (head :: tail) = none := by
  have endAtZero : (if (head :: tail).length < 32 then
      (head :: tail).length - 3 else 0) = 0 := by
    rcases linear with short | large
    · have below : (head :: tail).length < 32 := by omega
      simp only [below, ↓reduceIte]
      omega
    · have notBelow : ¬ (head :: tail).length < 32 := by omega
      simp only [notBelow, ite_false]
  unfold mapQuerySelectedDepth
  simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, endAtZero]
  change ([0] : List Nat).find? _ = none
  simp [novemberFindCons, selected]

private theorem novemberMapDepthStep {S E R A N : Type}
    (ops : TupleMapOps (AccessEffects S E) R A N) (head : R) (tail : List R)
    (selected : ops.selected ops.element (head :: tail) = none)
    (small : (head :: tail).length < 32) (largeTail : 3 ≤ tail.length) :
    mapQuerySelectedDepth ops (head :: tail) =
      (mapQuerySelectedDepth ops tail).map Nat.succ := by
  have tailNonempty : tail.isEmpty = false := by
    cases tail with
    | nil => simp at largeTail
    | cons _ _ => rfl
  have tailSmall : tail.length < 32 := by simp only [List.length_cons] at small; omega
  have count : (head :: tail).length - 3 = tail.length - 3 + 1 := by
    simp only [List.length_cons]
    omega
  unfold mapQuerySelectedDepth
  simp only [List.isEmpty_cons, tailNonempty, Bool.false_eq_true, ↓reduceIte,
    small, tailSmall, count]
  rw [novemberRangeHead, novemberFindCons]
  simp only [List.drop_zero, selected, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [novemberFindMapSucc]
  rfl

private def novemberMapTerminal {S E R A N : Type}
    (depth : Option Nat) (ranges : List R)
    (initial final : S) (reply : AccessResult E (Sum (List A) N))
    (records : List (S × S × MapQueryEvent E R A N)) : Prop :=
  let events := records.map (fun record => record.2.2)
  let elements := mapQueryElements events
  let maps := mapQueryMaps events
  let splats := mapQuerySplats events
  let initialPart := match depth with | none => ranges | some n => ranges.take n
  AccessStateThread initial final records ∧
  (elements.map Prod.fst).IsPrefix initialPart ∧ maps.length ≤ 1 ∧ splats.length ≤ 1 ∧
  events = (elements.map fun call => .element call.1 call.2) ++
    (maps.map fun call => .selected call.1 call.2) ++
    (splats.map fun call => .splat call.1 call.2.1 call.2.2) ∧
  (∀ input result, maps = [(input, result)] →
    ∃ n, depth = some n ∧ input = ranges.drop n ∧ elements.map Prod.fst = initialPart) ∧
  (∀ head tail result, splats = [(head, tail, result)] →
    ∃ n input values,
      depth = some n ∧ 0 < n ∧ maps = [(input, .ok (.inr tail))] ∧
      mapQueryReturned elements = some values ∧ values.getLast? = some head) ∧
  (∀ event ∈ events, ∀ error, mapQueryError event = some error →
    events.getLast? = some event ∧ reply = .error error) ∧
  (match reply with
   | .error error => ∃ event, events.getLast? = some event ∧ mapQueryError event = some error
   | .ok returned =>
       elements.map Prod.fst = initialPart ∧
       (∀ event ∈ events, mapQueryError event = none) ∧
       ∃ values, mapQueryReturned elements = some values ∧
         match depth with
         | none => maps = [] ∧ splats = [] ∧ returned = .inl values
         | some n =>
             ∃ input mapped, maps = [(input, .ok mapped)] ∧
               if n = 0 then splats = [] ∧ returned = mapped else
                 match mapped with
                 | .inl fields => splats = [] ∧ returned = .inl (values ++ fields)
                 | .inr tail =>
                     ∃ head fields, values.getLast? = some head ∧
                       splats = [(head, tail, .ok fields)] ∧
                       returned = .inl (values.take (n - 1) ++ fields))

private theorem novemberMapReturnedCons {E R A : Type} (head : R) (value : A)
    (calls : List (R × AccessResult E A)) :
    mapQueryReturned ((head, .ok value) :: calls) = (mapQueryReturned calls).map (value :: ·) := by
  unfold mapQueryReturned
  simp only [List.mapM_cons]
  change (some value >>= fun head => mapQueryReturned calls >>= fun xs => some (head :: xs)) =
    (mapQueryReturned calls).map (value :: ·)
  cases mapQueryReturned calls <;> rfl

private theorem novemberMapEmpty {S E R A N : Type} (state : S) :
    novemberMapTerminal (E := E) (R := R) (A := A) (N := N) none [] state state
      (.ok (.inl [])) [] := by
  simp [novemberMapTerminal, AccessStateThread, mapQueryElements, mapQueryMaps,
    mapQuerySplats, mapQueryReturned, List.IsPrefix]

private theorem novemberMapSelected {S E R A N : Type} (ranges : List R)
    (initial final : S) (reply : AccessResult E (Sum (List A) N)) :
    novemberMapTerminal (some 0) ranges initial final reply
      [(initial, final, .selected ranges reply)] := by
  cases reply with
  | error error =>
      simp [novemberMapTerminal, AccessStateThread, mapQueryElements, mapQueryMaps,
        mapQuerySplats, mapQueryReturned, mapQueryError, List.IsPrefix,
        novemberForallGet_cons, novemberForallGetPair_cons]
  | ok value =>
      simp [novemberMapTerminal, AccessStateThread, mapQueryElements, mapQueryMaps,
        mapQuerySplats, mapQueryReturned, mapQueryError, List.IsPrefix,
        novemberForallGet_cons, novemberForallGetPair_cons]

private theorem novemberMapHeadFailure {S E R A N : Type} (depth : Option Nat)
    (head : R) (tail : List R) (initial final : S) (error : Sum Error E) :
    novemberMapTerminal (A := A) (N := N) (depth.map Nat.succ) (head :: tail) initial final
      (.error error) [(initial, final, .element head (.error error))] := by
  cases depth <;>
    simp [novemberMapTerminal, AccessStateThread, mapQueryElements, mapQueryMaps,
      mapQuerySplats, mapQueryReturned, mapQueryError, List.IsPrefix,
      novemberForallGet_cons, novemberForallGetPair_cons]
private theorem novemberMapPrepend {S E R A N : Type} (depth : Option Nat)
    (head : R) (value : A) (tail : List R) (initial middle final : S)
    (reply : AccessResult E (List A)) (records : List (S × S × MapQueryEvent E R A N))
    (observed : novemberMapTerminal depth tail middle final
      (reply.map (Sum.inl : List A → Sum (List A) N)) records) :
    novemberMapTerminal (depth.map Nat.succ) (head :: tail) initial final
      (reply.map (fun fields => (Sum.inl (value :: fields) : Sum (List A) N)))
      ((initial, middle, .element head (.ok value)) :: records) := by
  rcases observed with ⟨thread, prior, mapsLength, splatsLength, layout,
    mapArguments, splatArguments, errors, terminal⟩
  refine ⟨earlyConstructorThreadCons initial middle final _ records thread,
    ?_, mapsLength, splatsLength, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨rest, assembled⟩ := prior
    refine ⟨rest, ?_⟩
    cases depth <;> exact congrArg (List.cons head) assembled
  · exact congrArg (List.cons (.element head (.ok value))) layout
  · intro input result mapped
    obtain ⟨n, selected, arguments, complete⟩ := mapArguments input result mapped
    refine ⟨n + 1, ?_, arguments, ?_⟩
    · simp [selected]
    · simpa only [selected, Option.map_some, List.take_succ_cons, List.map_cons,
        mapQueryElements, List.filterMap_cons] using congrArg (List.cons head) complete
  · intro last other result splatted
    obtain ⟨n, input, values, selected, positive, mapped, returned, atEnd⟩ :=
      splatArguments last other result splatted
    refine ⟨n + 1, input, value :: values, ?_, by omega, mapped, ?_, ?_⟩
    · simp [selected]
    · change mapQueryReturned ((head, .ok value) :: mapQueryElements
        (records.map (fun record => record.2.2))) = some (value :: values)
      rw [novemberMapReturnedCons, returned]
      rfl
    · exact earlyGetLastCons value values last atEnd
  · intro event present error failed
    rcases List.mem_cons.mp present with first | later
    · subst event
      cases failed
    · have old := errors event later error failed
      refine ⟨?_, ?_⟩
      · simpa only [List.map_cons] using
          earlyGetLastCons (.element head (.ok value)) _ event old.1
      · cases reply with
        | error original => exact old.2
        | ok values => cases old.2
  · cases reply with
    | error error =>
        obtain ⟨event, last, failed⟩ := terminal
        refine ⟨event, ?_, failed⟩
        simpa only [List.map_cons] using
          earlyGetLastCons (.element head (.ok value)) _ event last
    | ok fields =>
        rcases terminal with ⟨complete, successful, values, returned, result⟩
        refine ⟨?_, ?_, value :: values, ?_, ?_⟩
        · cases depth <;> exact congrArg (List.cons head) complete
        · intro event present
          rcases List.mem_cons.mp present with same | later
          · subst event; rfl
          · exact successful event later
        · change mapQueryReturned ((head, .ok value) :: mapQueryElements
            (records.map (fun record => record.2.2))) = some (value :: values)
          rw [novemberMapReturnedCons, returned]
          rfl
        · cases depth with
          | none =>
              rcases result with ⟨noMap, noSplat, output⟩
              exact ⟨noMap, noSplat, congrArg
                (fun xs : List A => (Sum.inl (value :: xs) : Sum (List A) N))
                (Sum.inl.inj output)⟩
          | some n =>
              obtain ⟨input, mapped, actualMap, flow⟩ := result
              refine ⟨input, mapped, actualMap, ?_⟩
              simp only [Option.map_some, Nat.succ_ne_zero, ↓reduceIte]
              by_cases zero : n = 0
              · subst n
                simp only [↓reduceIte] at flow
                rcases flow with ⟨noSplat, output⟩
                have noElements : mapQueryElements (records.map (fun record => record.2.2)) = [] := by
                  have emptyMap : (mapQueryElements (records.map (fun record => record.2.2))).map Prod.fst = [] := complete
                  exact List.map_eq_nil_iff.mp emptyMap
                have noValues : values = [] := by
                  rw [noElements] at returned
                  exact (Option.some.inj returned).symm
                subst values
                cases mapped with
                | inr other => cases output
                | inl mappedFields =>
                    have same : fields = mappedFields := Sum.inl.inj output
                    subst mappedFields
                    exact ⟨noSplat, rfl⟩
              · simp only [zero, ↓reduceIte] at flow
                cases mapped with
                | inl mappedFields =>
                    rcases flow with ⟨noSplat, output⟩
                    refine ⟨noSplat, ?_⟩
                    have same : fields = values ++ mappedFields := Sum.inl.inj output
                    simp only [same, List.cons_append]
                | inr other =>
                    obtain ⟨last, mappedFields, atEnd, splatted, output⟩ := flow
                    refine ⟨last, mappedFields, earlyGetLastCons value values last atEnd, splatted, ?_⟩
                    have same : fields = values.take (n - 1) ++ mappedFields := Sum.inl.inj output
                    cases n with
                    | zero => exact False.elim (zero rfl)
                    | succ previous =>
                        simpa only [Nat.succ_sub_one, List.take_succ_cons, List.cons_append] using
                          congrArg (fun xs : List A => (Sum.inl (value :: xs) : Sum (List A) N)) same
private theorem novemberMapOpaque {S E R A N : Type} (depth : Option Nat)
    (ranges : List R) (initial final : S) (other : N)
    (records : List (S × S × MapQueryEvent E R A N))
    (observed : novemberMapTerminal depth ranges initial final (.ok (.inr other)) records) :
    depth = some 0 ∧ records = [(initial, final, .selected ranges (.ok (.inr other)))] := by
  rcases observed with ⟨thread, prior, mapsLength, splatsLength, layout,
    mapArguments, splatArguments, errors, complete, successful, values, returned, result⟩
  cases depth with
  | none => cases result.2.2
  | some n =>
      obtain ⟨arguments, mapped, actualMap, flow⟩ := result
      by_cases zero : n = 0
      · subst n
        simp only [↓reduceIte] at flow
        rcases flow with ⟨noSplat, output⟩
        have mappedSame : mapped = .inr other := output.symm
        subst mapped
        have noElements : mapQueryElements (records.map (fun record => record.2.2)) = [] := by
          exact List.map_eq_nil_iff.mp complete
        have argsSame : arguments = ranges := by
          obtain ⟨position, atDepth, args, _⟩ := mapArguments arguments (.ok (.inr other)) actualMap
          have same : position = 0 := (Option.some.inj atDepth).symm
          subst position
          exact args
        subst arguments
        rw [noElements, actualMap, noSplat] at layout
        simp only [List.map_nil, List.nil_append, List.map_cons, List.append_nil] at layout
        refine ⟨rfl, ?_⟩
        cases records with
        | nil => cases layout
        | cons first rest =>
            cases rest with
            | cons second remaining => simp only [List.map_cons, List.cons.injEq, List.cons_ne_nil,
                and_false] at layout
            | nil =>
                rcases first with ⟨before, after, event⟩
                have eventSame : event = .selected ranges (.ok (.inr other)) := (List.cons.inj layout).1
                have firstSame : before = initial := thread.1
                have lastSame : final = after := thread.2.1 (before, after, event) rfl
                subst before after event
                rfl
      · simp only [zero, ↓reduceIte] at flow
        cases mapped with
        | inl fields => cases flow.2
        | inr tail => obtain ⟨head, fields, _, _, impossible⟩ := flow; cases impossible

private theorem novemberMapSplat {S E R A N : Type} (head : R) (value : A)
    (tail : List R) (other : N) (initial afterHead beforeSplat final : S)
    (reply : AccessResult E (List A)) :
    novemberMapTerminal (some 1) (head :: tail) initial final
      (reply.map (Sum.inl : List A → Sum (List A) N))
      [(initial, afterHead, .element head (.ok value)),
       (afterHead, beforeSplat, .selected tail (.ok (.inr other))),
       (beforeSplat, final, .splat value other reply)] := by
  have thread (result : AccessResult E (List A)) :
      AccessStateThread initial final
        [(initial, afterHead, MapQueryEvent.element (N := N) head (.ok value)),
          (afterHead, beforeSplat, .selected tail (.ok (.inr other))),
          (beforeSplat, final, .splat value other result)] :=
    dimensionStateThread_three _ _ _ _ _ _ _
  cases reply <;>
    simp [novemberMapTerminal, thread, mapQueryElements, mapQueryMaps,
      mapQuerySplats, mapQueryReturned, mapQueryError, List.IsPrefix, Except.map]
  exact ⟨tail, .inr other, ⟨rfl, rfl⟩, rfl⟩

private theorem novemberAccessObserveRun {S E Event A : Type} (action : AccessEffects S E A)
    (event : AccessResult E A → Event) (state : S) (records : List (S × S × Event)) :
    accessRun (observeAccessAction action event) (state, records) =
      (accessRun action state).map fun (reply, final) =>
        (reply, (final, records ++ [(state, final, event reply)])) := by
  unfold accessRun observeAccessAction
  simp only [ExceptT.run, ExceptT.mk]
  cases action state with
  | none => rfl
  | some pair => rcases pair with ⟨reply, final⟩; rfl

private theorem novemberAccessObservedMapRun {S E Event A B : Type}
    (action : AccessEffects S E A) (event : AccessResult E A → Event) (f : A → B)
    (state : S) (records : List (S × S × Event)) :
    accessRun (do return f (← observeAccessAction action event)) (state, records) =
      (accessRun action state).map fun (reply, final) =>
        (reply.map f, (final, records ++ [(state, final, event reply)])) := by
  rw [novemberAccessBindRun]
  cases accessRun action state with
  | none => rfl
  | some pair => rcases pair with ⟨reply, final⟩; cases reply <;> rfl

private theorem novemberMapLinear {S E R A N : Type}
    (ops : TupleMapOps (AccessEffects S E) R A N)
    (ranges : List R) (state : S) (prior : List (S × S × MapQueryEvent E R A N)) :
    match accessRun (ranges.mapM (observeMapQueryOps ops).element) (state, prior) with
    | none => True
    | some (reply, (final, records)) =>
        ∃ fresh, records = prior ++ fresh ∧
          novemberMapTerminal none ranges state final
            (reply.map (Sum.inl : List A → Sum (List A) N)) fresh := by
  induction ranges generalizing state prior with
  | nil => exact ⟨[], by simp, novemberMapEmpty state⟩
  | cons head tail ih =>
      rw [List.mapM_cons]
      simp only [observeMapQueryOps]
      rw [novemberAccessBindRun]
      cases accessRun (ops.element head) state with
      | none => trivial
      | some pair =>
          rcases pair with ⟨reply, middle⟩
          cases reply with
          | error error =>
              exact ⟨[(state, middle, .element head (.error error))], rfl,
                novemberMapHeadFailure none head tail state middle error⟩
          | ok value =>
              dsimp only
              rw [novemberAccessPlainBindRun]
              have remaining := ih middle (prior ++ [(state, middle, .element head (.ok value))])
              cases restRun : accessRun (tail.mapM (observeMapQueryOps ops).element)
                  (middle, prior ++ [(state, middle, .element head (.ok value))]) with
              | none =>
                  dsimp only [observeMapQueryOps] at restRun
                  rw [restRun]
                  trivial
              | some pair =>
                  rcases pair with ⟨reply, final, records⟩
                  rw [restRun] at remaining
                  dsimp only [observeMapQueryOps] at restRun
                  rw [restRun]
                  obtain ⟨fresh, assembly, observed⟩ := remaining
                  cases reply with
                  | error error =>
                      exact ⟨_, by simpa only [List.append_assoc, List.singleton_append] using assembly,
                        novemberMapPrepend none head value tail state middle final (.error error) fresh observed⟩
                  | ok fields =>
                      exact ⟨_, by simpa only [List.append_assoc, List.singleton_append] using assembly,
                        novemberMapPrepend none head value tail state middle final (.ok fields) fresh observed⟩
private theorem novemberMapLinearWrapper {S E R A N : Type}
    (ops : TupleMapOps (AccessEffects S E) R A N)
    (ranges : List R) (state : S) (prior : List (S × S × MapQueryEvent E R A N)) :
    match accessRun (do return (Sum.inl (← ranges.mapM (observeMapQueryOps ops).element) : Sum (List A) N))
      (state, prior) with
    | none => True
    | some (reply, (final, records)) =>
        ∃ fresh, records = prior ++ fresh ∧ novemberMapTerminal none ranges state final reply fresh := by
  rw [novemberAccessPlainBindRun]
  have invariant := novemberMapLinear ops ranges state prior
  cases executed : accessRun (ranges.mapM (observeMapQueryOps ops).element) (state, prior) with
  | none => trivial
  | some pair =>
      rcases pair with ⟨reply, final, records⟩
      rw [executed] at invariant
      cases reply <;> exact invariant

private theorem novemberMapRun {S E R A N : Type}
    (ops : TupleMapOps (AccessEffects S E) R A N)
    (ranges : List R) (state : S) (prior : List (S × S × MapQueryEvent E R A N)) :
    match accessRun (tupleMapDispatch (observeMapQueryOps ops) ranges) (state, prior) with
    | none => True
    | some (reply, (final, records)) =>
        ∃ fresh, records = prior ++ fresh ∧
          novemberMapTerminal (mapQuerySelectedDepth ops ranges) ranges state final reply fresh := by
  induction ranges generalizing state prior with
  | nil =>
      have empty : tupleMapDispatch (observeMapQueryOps ops) [] = pure (.inl []) := by
        rw [tupleMapDispatch.eq_def]
        rfl
      rw [empty]
      exact ⟨[], by simp, novemberMapEmpty state⟩
  | cons head tail ih =>
      cases selected : ops.selected ops.element (head :: tail) with
      | some action =>
          have observed : (observeMapQueryOps ops).selected (observeMapQueryOps ops).element
              (head :: tail) = some (observeAccessAction action (.selected (head :: tail))) := by
            simp [observeMapQueryOps, selected]
          rw [earlyMapSelectedEq _ head tail _ observed, novemberAccessObserveRun]
          cases accessRun action state with
          | none => trivial
          | some pair =>
              rcases pair with ⟨reply, final⟩
              refine ⟨[(state, final, .selected (head :: tail) reply)], rfl, ?_⟩
              rw [novemberMapDepthSelected ops head tail action selected]
              exact novemberMapSelected (head :: tail) state final reply
      | none =>
          have observed : (observeMapQueryOps ops).selected (observeMapQueryOps ops).element
              (head :: tail) = none := by simp [observeMapQueryOps, selected]
          by_cases large : 32 ≤ (head :: tail).length
          · rw [earlyMapLargeEq _ head tail observed large]
            rw [novemberMapDepthLinear ops head tail selected (Or.inr large)]
            exact novemberMapLinearWrapper ops (head :: tail) state prior
          · by_cases short : (head :: tail).length ≤ 3
            · rw [earlyMapShortEq _ (head :: tail) observed short]
              rw [novemberMapDepthLinear ops head tail selected (Or.inl short)]
              exact novemberMapLinearWrapper ops (head :: tail) state prior
            · have small : (head :: tail).length < 32 := by omega
              have tailLong : 3 ≤ tail.length := by simp only [List.length_cons] at short; omega
              rw [earlyMapStepEq _ head tail observed small tailLong]
              rw [novemberMapDepthStep ops head tail selected small tailLong]
              simp only [observeMapQueryOps]
              rw [novemberAccessBindRun]
              cases accessRun (ops.element head) state with
              | none => trivial
              | some pair =>
                  rcases pair with ⟨reply, middle⟩
                  cases reply with
                  | error error =>
                      exact ⟨[(state, middle, .element head (.error error))], rfl,
                        novemberMapHeadFailure (mapQuerySelectedDepth ops tail) head tail state middle error⟩
                  | ok value =>
                      dsimp only
                      rw [novemberAccessPlainBindRun]
                      have remaining := ih middle (prior ++ [(state, middle, .element head (.ok value))])
                      cases tailRun : accessRun (tupleMapDispatch (observeMapQueryOps ops) tail)
                          (middle, prior ++ [(state, middle, .element head (.ok value))]) with
                      | none =>
                          dsimp only [observeMapQueryOps] at tailRun
                          rw [tailRun]
                          trivial
                      | some pair =>
                          rcases pair with ⟨reply, final, records⟩
                          rw [tailRun] at remaining
                          dsimp only [observeMapQueryOps] at tailRun
                          rw [tailRun]
                          obtain ⟨fresh, assembly, invariant⟩ := remaining
                          cases reply with
                          | error error =>
                              refine ⟨(state, middle, .element head (.ok value)) :: fresh, ?_, ?_⟩
                              · simpa only [List.append_assoc, List.singleton_append] using assembly
                              · exact novemberMapPrepend (mapQuerySelectedDepth ops tail) head value tail
                                  state middle final (.error error) fresh invariant
                          | ok mapped =>
                              cases mapped with
                              | inl fields =>
                                  refine ⟨(state, middle, .element head (.ok value)) :: fresh, ?_, ?_⟩
                                  · simpa only [List.append_assoc, List.singleton_append] using assembly
                                  · exact novemberMapPrepend (mapQuerySelectedDepth ops tail) head value tail
                                      state middle final (.ok fields) fresh invariant
                              | inr other =>
                                  obtain ⟨atRoot, singleton⟩ := novemberMapOpaque
                                    (mapQuerySelectedDepth ops tail) tail middle final other fresh invariant
                                  rw [assembly, singleton]
                                  dsimp only
                                  rw [novemberAccessObservedMapRun]
                                  cases accessRun (ops.applyIterateOther value other) final with
                                  | none => trivial
                                  | some pair =>
                                      rcases pair with ⟨reply, completed⟩
                                      refine ⟨[(state, middle, .element head (.ok value)),
                                        (middle, final, .selected tail (.ok (.inr other))),
                                        (final, completed, .splat value other reply)], ?_, ?_⟩
                                      · simp [List.append_assoc]
                                      · rw [atRoot]
                                        exact novemberMapSplat head value tail other state middle final completed reply

private theorem novemberRegionAxes : RegionAxesObservations := by
  intro S E R A N ops ranges initial _
  have complete := novemberMapRun ops ranges initial []
  unfold regionAxesGeneric
  cases executed : accessRun (tupleMapDispatch (observeMapQueryOps ops) ranges) (initial, []) with
  | none => trivial
  | some pair =>
      rcases pair with ⟨reply, final, records⟩
      rw [executed] at complete
      obtain ⟨fresh, assembly, observed⟩ := complete
      simp only [List.nil_append] at assembly
      subst records
      change MapQueryTerminal ops ranges initial final reply fresh
      cases depth : mapQuerySelectedDepth ops ranges <;> cases reply <;>
        simp only [MapQueryTerminal, novemberMapTerminal, depth] at observed ⊢
      all_goals exact observed

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

theorem RegionAxesObservationsReasonable_proven : RegionAxesObservationsReasonable := by
  intro S E R A N ops ranges initial _ arity
  exact novemberRegionAxes S E R A N ops ranges initial arity

theorem RegionAxesObservations_proven : RegionAxesObservations :=
  novemberRegionAxes

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

private def earlyRecordMap {S A B : Type} (label : A → B)
    (record : S × S × A) : S × S × B :=
  (record.1, record.2.1, label record.2.2)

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

private def middleAccessRelabel {E S A B V : Type} (label : A → B)
    (left : AccessEffects (S × List (S × S × A)) E V)
    (right : AccessEffects (S × List (S × S × B)) E V) : Prop :=
  ∀ state records,
    accessRun right (state, records.map (earlyRecordMap label)) =
      (accessRun left (state, records)).map fun (reply, (final, completed)) =>
        (reply, (final, completed.map (earlyRecordMap label)))

private theorem middleAccessRelabelPure {E S A B V : Type} (label : A → B) (value : V) :
    middleAccessRelabel (E := E) (S := S) label (pure value) (pure value) := by
  intro state records
  rfl

private theorem middleAccessRelabelBind {E S A B V U : Type} (label : A → B)
    (left : AccessEffects (S × List (S × S × A)) E V)
    (right : AccessEffects (S × List (S × S × B)) E V)
    (leftNext : V → AccessEffects (S × List (S × S × A)) E U)
    (rightNext : V → AccessEffects (S × List (S × S × B)) E U)
    (first : middleAccessRelabel label left right)
    (remaining : ∀ value, middleAccessRelabel label (leftNext value) (rightNext value)) :
    middleAccessRelabel label (left >>= leftNext) (right >>= rightNext) := by
  intro state records
  rw [novemberAccessPlainBindRun, first, novemberAccessPlainBindRun]
  cases executed : accessRun left (state, records) with
  | none => rfl
  | some pair =>
      rcases pair with ⟨reply, final, completed⟩
      cases reply with
      | error error => rfl
      | ok value => exact remaining value final completed

private theorem middleAccessRelabelObserve {E S A B V : Type} (label : A → B)
    (action : AccessEffects S E V) (event : AccessResult E V → A) :
    middleAccessRelabel label
      (observeAccessAction action event)
      (observeAccessAction action (fun reply => label (event reply))) := by
  intro state records
  rw [novemberAccessObserveRun, novemberAccessObserveRun]
  cases accessRun action state with
  | none => rfl
  | some pair =>
      rcases pair with ⟨reply, final⟩
      simp [earlyRecordMap, List.map_append]

private theorem middleAccessRelabelMapM {E S A B R V : Type} (label : A → B)
    (left : R → AccessEffects (S × List (S × S × A)) E V)
    (right : R → AccessEffects (S × List (S × S × B)) E V)
    (related : ∀ value, middleAccessRelabel label (left value) (right value)) (ranges : List R) :
    middleAccessRelabel label (ranges.mapM left) (ranges.mapM right) := by
  induction ranges with
  | nil => exact middleAccessRelabelPure label []
  | cons head tail ih =>
      rw [List.mapM_cons, List.mapM_cons]
      apply middleAccessRelabelBind label _ _ _ _ (related head)
      intro value
      apply middleAccessRelabelBind label _ _ _ _ ih
      intro fields
      exact middleAccessRelabelPure label (value :: fields)

private theorem middleAccessRelabelTupleMap {E S A B R V Other : Type} (label : A → B)
    (left : TupleMapOps (AccessEffects (S × List (S × S × A)) E) R V Other)
    (right : TupleMapOps (AccessEffects (S × List (S × S × B)) E) R V Other)
    (element : ∀ value, middleAccessRelabel label (left.element value) (right.element value))
    (selection : ∀ ranges,
      match left.selected left.element ranges, right.selected right.element ranges with
      | none, none => True
      | some first, some second => middleAccessRelabel label first second
      | _, _ => False)
    (splat : ∀ head other, middleAccessRelabel label
      (left.applyIterateOther head other) (right.applyIterateOther head other))
    (ranges : List R) :
    middleAccessRelabel label (tupleMapDispatch left ranges) (tupleMapDispatch right ranges) := by
  induction ranges with
  | nil =>
      have leftEmpty : tupleMapDispatch left [] = pure (.inl []) := by
        rw [tupleMapDispatch.eq_def]; rfl
      have rightEmpty : tupleMapDispatch right [] = pure (.inl []) := by
        rw [tupleMapDispatch.eq_def]; rfl
      rw [leftEmpty, rightEmpty]
      exact middleAccessRelabelPure label (Sum.inl [] : Sum (List V) Other)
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
              have linear : middleAccessRelabel label
                  (do return (Sum.inl (← (head :: tail).mapM left.element) : Sum (List V) Other))
                  (do return (Sum.inl (← (head :: tail).mapM right.element) : Sum (List V) Other)) := by
                apply middleAccessRelabelBind label _ _ _ _ (middleAccessRelabelMapM label _ _ element _)
                intro fields
                exact middleAccessRelabelPure label (Sum.inl fields : Sum (List V) Other)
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
                  apply middleAccessRelabelBind label _ _ _ _ (element head)
                  intro value
                  apply middleAccessRelabelBind label _ _ _ _ ih
                  intro output
                  cases output with
                  | inl fields => exact middleAccessRelabelPure label (Sum.inl (value :: fields) : Sum (List V) Other)
                  | inr other =>
                      apply middleAccessRelabelBind label _ _ _ _ (splat value other)
                      intro fields
                      exact middleAccessRelabelPure label (Sum.inl fields : Sum (List V) Other)

private def middleScaleLabel {A P N Out E : Type} (scalar : A) :
    MapQueryEvent E I64 P N → EarlyScaleEvent A P N Out E
  | .element coordinate reply => .multiply scalar coordinate reply
  | .selected coordinates reply => .map scalar coordinates reply
  | .splat head tail reply => .splat head tail reply

private def middleScaleRawMap {W E A P N Out : Type}
    (ops : CartesianScaleOps (AccessEffects W E) A P N Out) (scalar : A) (index : CI) :
    AccessEffects (W × List (W × W × MapQueryEvent E I64 P N)) E (Sum (List P) N) :=
  if index.isEmpty then
    match ops.selectedMap scalar (ops.multiply scalar) index with
    | none => pure (.inl [])
    | some action => observeAccessAction action (.selected index)
  else tupleMapDispatch (observeMapQueryOps {
    element := ops.multiply scalar
    selected := ops.selectedMap scalar
    applyIterateOther := ops.applyIterateOther }) index

private def middleScaleTaggedMap {W E A P N Out : Type}
    (ops : CartesianScaleOps (AccessEffects W E) A P N Out) (scalar : A) (index : CI) :
    AccessEffects (W × List (W × W × EarlyScaleEvent A P N Out E)) E (Sum (List P) N) :=
  if index.isEmpty then
    match (observeEarlyScaleOps ops).selectedMap scalar
        ((observeEarlyScaleOps ops).multiply scalar) index with
    | none => pure (.inl [])
    | some action => action
  else tupleMapDispatch {
    element := (observeEarlyScaleOps ops).multiply scalar
    selected := (observeEarlyScaleOps ops).selectedMap scalar
    applyIterateOther := (observeEarlyScaleOps ops).applyIterateOther } index

private theorem middleScaleMapRelabel {W E A P N Out : Type}
    (ops : CartesianScaleOps (AccessEffects W E) A P N Out) (scalar : A) (index : CI) :
    middleAccessRelabel (middleScaleLabel (Out := Out) scalar)
      (middleScaleRawMap ops scalar index) (middleScaleTaggedMap ops scalar index) := by
  cases index with
  | nil =>
      simp only [middleScaleRawMap, middleScaleTaggedMap, List.isEmpty_nil,
        ↓reduceIte, observeEarlyScaleOps]
      cases selected : ops.selectedMap scalar (ops.multiply scalar) [] with
      | none => exact middleAccessRelabelPure _ (Sum.inl [] : Sum (List P) N)
      | some action => exact middleAccessRelabelObserve _ action (MapQueryEvent.selected ([] : List I64))
  | cons head tail =>
      simp only [middleScaleRawMap, middleScaleTaggedMap, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte]
      apply middleAccessRelabelTupleMap
      · intro coordinate
        exact middleAccessRelabelObserve _ (ops.multiply scalar coordinate) (MapQueryEvent.element coordinate)
      · intro ranges
        simp only [observeMapQueryOps, observeEarlyScaleOps]
        cases selected : ops.selectedMap scalar (ops.multiply scalar) ranges with
        | none => trivial
        | some action => exact middleAccessRelabelObserve _ action (MapQueryEvent.selected ranges)
      · intro first other
        exact middleAccessRelabelObserve _ (ops.applyIterateOther first other) (MapQueryEvent.splat first other)

private theorem middleScaleRawTerminal {W E A P N Out : Type}
    (ops : CartesianScaleOps (AccessEffects W E) A P N Out) (scalar : A) (index : CI)
    (initial : W) :
    match accessRun (middleScaleRawMap ops scalar index) (initial, []) with
    | none => True
    | some (reply, (final, records)) =>
        EarlyScaleMapObservation ops scalar index initial final reply records := by
  cases index with
  | nil =>
      simp only [middleScaleRawMap, EarlyScaleMapObservation, List.isEmpty_nil, ↓reduceIte]
      cases selected : ops.selectedMap scalar (ops.multiply scalar) [] with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some action =>
          rw [novemberAccessObserveRun]
          cases accessRun action initial with
          | none => trivial
          | some pair => rcases pair with ⟨reply, final⟩; rfl
  | cons head tail =>
      simp only [middleScaleRawMap, EarlyScaleMapObservation, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte]
      have invariant := novemberMapRun
        ({ element := ops.multiply scalar
           selected := ops.selectedMap scalar
           applyIterateOther := ops.applyIterateOther } :
          TupleMapOps (AccessEffects W E) I64 P N) (head :: tail) initial []
      cases executed : accessRun (tupleMapDispatch (observeMapQueryOps
          ({ element := ops.multiply scalar
             selected := ops.selectedMap scalar
             applyIterateOther := ops.applyIterateOther } :
            TupleMapOps (AccessEffects W E) I64 P N)) (head :: tail)) (initial, []) with
      | none => trivial
      | some pair =>
          rcases pair with ⟨reply, final, records⟩
          rw [executed] at invariant
          obtain ⟨fresh, assembly, observed⟩ := invariant
          simp only [List.nil_append] at assembly
          subst records
          dsimp only
          cases depth : mapQuerySelectedDepth
              { element := ops.multiply scalar, selected := ops.selectedMap scalar,
                applyIterateOther := ops.applyIterateOther } (head :: tail) <;> cases reply <;>
            simp only [MapQueryTerminal, novemberMapTerminal, depth] at observed ⊢ <;> exact observed

private theorem middleScaleMapThread {W E A P N Out : Type}
    (ops : CartesianScaleOps (AccessEffects W E) A P N Out) (scalar : A) (index : CI)
    (initial final : W) (reply : AccessResult E (Sum (List P) N))
    (records : List (W × W × MapQueryEvent E I64 P N))
    (observed : EarlyScaleMapObservation ops scalar index initial final reply records) :
    AccessStateThread initial final records := by
  cases index with
  | nil =>
      simp only [EarlyScaleMapObservation, List.isEmpty_nil, ↓reduceIte] at observed
      cases selected : ops.selectedMap scalar (ops.multiply scalar) [] with
      | none =>
          rw [selected] at observed
          rcases observed with ⟨empty, same, result⟩
          subst records final
          simp [AccessStateThread]
      | some action =>
          rw [selected] at observed
          subst records
          exact dimensionStateThread_one _ _ _
  | cons head tail => exact observed.1

private theorem middleScaleProject {W E A P N Out : Type} (scalar : A)
    (records : List (W × W × MapQueryEvent E I64 P N)) :
    (records.map (earlyRecordMap (middleScaleLabel (Out := Out) scalar))).filterMap
      (fun record => (earlyScaleMapEvent record.2.2).map fun event =>
        (record.1, record.2.1, event)) = records := by
  induction records with
  | nil => rfl
  | cons record records ih =>
      rcases record with ⟨before, after, event⟩
      simp only [List.map_cons]
      cases event <;> change _ :: _ = _ :: _ <;> rw [ih] <;> rfl

private theorem middleScaleNoConstructor {W E A P N Out : Type} (scalar : A)
    (records : List (W × W × MapQueryEvent E I64 P N)) :
    (records.map (earlyRecordMap (middleScaleLabel (Out := Out) scalar))).filterMap
      (fun record => (earlyScaleConstructEvent record.2.2).map fun call =>
        (record.1, record.2.1, call)) = [] := by
  induction records with
  | nil => rfl
  | cons record records ih =>
      rcases record with ⟨before, after, event⟩
      cases event <;> exact ih

private theorem middleScalePhases {W E A P N Out : Type} (scalar : A)
    (records : List (W × W × MapQueryEvent E I64 P N))
    (phase : EarlyScaleEvent A P N Out E → Nat)
    (zero : ∀ event, phase (middleScaleLabel scalar event) = 0) :
    ((records.map (earlyRecordMap (middleScaleLabel (Out := Out) scalar))).map
      (fun record => record.2.2)).map phase = List.replicate records.length 0 := by
  induction records with
  | nil => rfl
  | cons record records ih =>
      rcases record with ⟨before, after, event⟩
      simp only [List.map_cons, List.length_cons, List.replicate_succ]
      change phase (middleScaleLabel scalar event) :: _ = 0 :: _
      rw [zero, ih]

private theorem middleScaleCaptured {W E A P N Out : Type} (scalar : A)
    (records : List (W × W × MapQueryEvent E I64 P N)) :
    ∀ event ∈ (records.map (earlyRecordMap (middleScaleLabel (Out := Out) scalar))).map
      (fun record => record.2.2), match event with
      | .multiply actual _ _ | .map actual _ _ => actual = scalar
      | .left _ _ _ => False
      | _ => True := by
  intro event present
  obtain ⟨tagged, inRecords, same⟩ := List.mem_map.mp present
  obtain ⟨original, _, taggedSame⟩ := List.mem_map.mp inRecords
  subst tagged event
  rcases original with ⟨before, after, action⟩
  cases action <;> trivial

private theorem middleScaleFailure {W E A P N Out : Type}
    (ops : CartesianScaleOps (AccessEffects W E) A P N Out) (scalar : A) (index : CI)
    (initial final : W) (error : Sum Error E)
    (records : List (W × W × MapQueryEvent E I64 P N))
    (observed : EarlyScaleMapObservation ops scalar index initial final (.error error) records) :
    EarlyScaleTerminal ops scalar index initial final (.error error)
      (records.map (earlyRecordMap (middleScaleLabel (Out := Out) scalar))) := by
  unfold EarlyScaleTerminal
  dsimp only
  refine ⟨earlyThreadRelabel _ _ _ _
      (middleScaleMapThread ops scalar index initial final (.error error) records observed),
    middleScaleCaptured scalar records, ?_, ?_⟩
  · rw [middleScaleProject scalar records, middleScaleNoConstructor scalar records,
      middleScalePhases (Out := Out) scalar records _ ?_]
    · simp
    · intro event; cases event <;> rfl
  · rw [middleScaleNoConstructor scalar records]
    exact ⟨error, rfl, by simpa only [middleScaleProject] using observed⟩

private theorem middleScaleConstructed {W E A P N Out : Type}
    (ops : CartesianScaleOps (AccessEffects W E) A P N Out) (scalar : A) (index : CI)
    (initial middle final : W) (mapped : Sum (List P) N) (reply : AccessResult E Out)
    (records : List (W × W × MapQueryEvent E I64 P N))
    (observed : EarlyScaleMapObservation ops scalar index initial middle (.ok mapped) records)
    (arity : TupleArity index) :
    EarlyScaleTerminal ops scalar index initial final reply
      (records.map (earlyRecordMap (middleScaleLabel (Out := Out) scalar)) ++
        [(middle, final, .construct (int (index.length : Int)) mapped reply)]) := by
  have rank : (int (index.length : Int)).val = (index.length : Int) :=
    wrapInt_of_inRange .i64 (index.length : Int)
      ⟨by simp [IntTy.min, IntTy.signed, IntTy.bits], arity⟩
  have thread := earlyThreadAppendOne initial middle final
    (records.map (earlyRecordMap (middleScaleLabel (Out := Out) scalar)))
    (.construct (int (index.length : Int)) mapped reply)
    (earlyThreadRelabel _ _ _ _
      (middleScaleMapThread ops scalar index initial middle (.ok mapped) records observed))
  unfold EarlyScaleTerminal
  dsimp only
  refine ⟨thread, ?_, ?_, ?_⟩
  · intro event present
    simp only [List.map_append, List.map_cons, List.map_nil] at present
    rcases List.mem_append.mp present with earlier | same
    · exact middleScaleCaptured scalar records event earlier
    · have identical : event = .construct (int (index.length : Int)) mapped reply := by
        simpa using same
      subst event
      trivial
  · simp only [List.map_append, List.map_cons, List.map_nil, List.filterMap_append]
    rw [middleScaleProject scalar records, middleScaleNoConstructor scalar records,
      middleScalePhases (Out := Out) scalar records _ ?_]
    · simp only [List.filterMap_cons, List.filterMap_nil, earlyScaleMapEvent,
        earlyScaleConstructEvent, Option.map_none, Option.map_some, List.append_nil, List.nil_append]
      rfl
    · intro event; cases event <;> rfl
  · simp only [List.filterMap_append, middleScaleProject scalar records,
      middleScaleNoConstructor scalar records, List.nil_append]
    simp only [List.filterMap_cons, List.filterMap_nil, earlyScaleMapEvent,
      earlyScaleConstructEvent, Option.map_none, Option.map_some, List.append_nil]
    exact ⟨rank, trivial, trivial, observed⟩

private theorem middle_scale_left_observations : CartesianScaleLeftObservations := by
  intro W E A P N Out ops scalar index initial arity
  have model : scaleCartesianLeftOpen (observeEarlyScaleOps ops) scalar index =
      (middleScaleTaggedMap ops scalar index >>= fun mapped =>
        observeAccessAction (ops.construct (int (index.length : Int)) mapped)
          (.construct (int (index.length : Int)) mapped)) := by
    unfold scaleCartesianLeftOpen middleScaleTaggedMap
    cases index with
    | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte]
        cases (observeEarlyScaleOps ops).selectedMap scalar ((observeEarlyScaleOps ops).multiply scalar) [] <;> rfl
    | cons head tail => rfl
  rw [model]
  rw [novemberAccessPlainBindRun]
  have related := middleScaleMapRelabel ops scalar index initial []
  have observed := middleScaleRawTerminal ops scalar index initial
  simp only [List.map_nil] at related
  rw [related]
  cases executed : accessRun (middleScaleRawMap ops scalar index) (initial, []) with
  | none => trivial
  | some pair =>
      rcases pair with ⟨mappedReply, middle, records⟩
      rw [executed] at observed
      cases mappedReply with
      | error error =>
          exact middleScaleFailure ops scalar index initial middle error records observed
      | ok mapped =>
          simp only [Option.map_some]
          rw [novemberAccessObserveRun]
          cases accessRun (ops.construct (int (index.length : Int)) mapped) middle with
          | none => trivial
          | some pair =>
              rcases pair with ⟨reply, final⟩
              exact middleScaleConstructed ops scalar index initial middle final mapped reply
                records observed arity

private theorem middle_scale_right_observations : CartesianScaleRightObservations := by
  intro W E A P N Out ops scalar index initial arity
  unfold scaleCartesianRightOpen
  simp only [observeEarlyScaleOps]
  cases selected : ops.selectedLeft scalar index with
  | none => exact middle_scale_left_observations W E A P N Out ops scalar index initial arity
  | some action =>
      simp only [Option.map_some]
      rw [novemberAccessObserveRun]
      cases accessRun action initial with
      | none => trivial
      | some pair => rcases pair with ⟨reply, final⟩; rfl

theorem CartesianScaleLeftObservationsReasonable_proven : CartesianScaleLeftObservationsReasonable :=
  CartesianScaleLeftObservationsReasonable_weaken middle_scale_left_observations

theorem CartesianScaleRightObservationsReasonable_proven : CartesianScaleRightObservationsReasonable :=
  CartesianScaleRightObservationsReasonable_weaken middle_scale_right_observations

theorem CartesianScaleLeftObservations_proven : CartesianScaleLeftObservations :=
  middle_scale_left_observations

theorem CartesianScaleRightObservations_proven : CartesianScaleRightObservations :=
  middle_scale_right_observations

end JuliaLean.Proofs.base.multidimensional.Models2Group3
