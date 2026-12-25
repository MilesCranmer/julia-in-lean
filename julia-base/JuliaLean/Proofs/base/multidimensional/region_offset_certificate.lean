import JuliaLean.Proofs.base.multidimensional.predicate_contracts

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

private theorem middle_observed_access_run {S E Event A : Type}
    (action : AccessEffects S E A) (event : AccessResult E A → Event)
    (initial : S) (records : List (S × S × Event)) :
    accessRun (observeAccessAction action event) (initial, records) =
      match accessRun action initial with
      | none => none
      | some (reply, final) =>
          some (reply, (final, records ++ [(initial, final, event reply)])) := by
  unfold accessRun observeAccessAction
  simp only [ExceptT.run, ExceptT.mk]
  cases action initial with
  | none => rfl
  | some pair =>
      rcases pair with ⟨reply, final⟩
      rfl

private theorem middle_observed_access_bind {S E Event A B : Type}
    (action : AccessEffects S E A) (event : AccessResult E A → Event)
    (next : A → AccessEffects (S × List (S × S × Event)) E B)
    (initial : S) (records : List (S × S × Event)) :
    accessRun (do let value ← observeAccessAction action event; next value)
        (initial, records) =
      match accessRun action initial with
      | none => none
      | some (.error error, final) =>
          some (.error error, (final, records ++ [(initial, final, event (.error error))]))
      | some (.ok value, final) =>
          accessRun (next value) (final, records ++ [(initial, final, event (.ok value))]) := by
  unfold accessRun observeAccessAction
  simp only [ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
    StateT.bind, Option.bind]
  cases action initial with
  | none => rfl
  | some pair =>
      rcases pair with ⟨reply, final⟩
      cases reply with
      | error error => rfl
      | ok reply => cases reply <;> rfl

@[simp] private theorem middle_access_thread_one {S Event : Type}
    (s0 s1 : S) (e1 : Event) : AccessStateThread s0 s1 [(s0, s1, e1)] :=
  dimensionStateThread_one s0 s1 e1

@[simp] private theorem middle_access_thread_two {S Event : Type}
    (s0 s1 s2 : S) (e1 e2 : Event) :
    AccessStateThread s0 s2 [(s0, s1, e1), (s1, s2, e2)] :=
  dimensionStateThread_two s0 s1 s2 e1 e2

@[simp] private theorem middle_access_thread_three {S Event : Type}
    (s0 s1 s2 s3 : S) (e1 e2 e3 : Event) :
    AccessStateThread s0 s3 [(s0, s1, e1), (s1, s2, e2), (s2, s3, e3)] :=
  dimensionStateThread_three s0 s1 s2 s3 e1 e2 e3

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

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

private theorem middle_last_cons {A : Type} (head : A) (tail : List A) (nonempty : tail ≠ []) :
    (head :: tail).getLast? = tail.getLast? := by
  cases tail with
  | nil => exact False.elim (nonempty rfl)
  | cons first rest => rfl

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

private theorem middle_offset_log {S E R Other : Type}
    (ops : RegionOffsetOps (AccessEffects S E) R Other) (ranges : List R)
    (initial : S) (prior : List (S × S × OffsetQueryEvent E R Other)) :
    accessRun (regionOffsetDispatch (observeOffsetQueryOps ops) ranges) (initial, prior) =
      (accessRun (regionOffsetDispatch (observeOffsetQueryOps ops) ranges) (initial, [])).map
        (fun (reply, (final, records)) => (reply, (final, prior ++ records))) := by
  induction ranges generalizing initial prior with
  | nil =>
      change some (Except.ok (Sum.inl false), (initial, prior)) =
        some (Except.ok (Sum.inl false), (initial, prior ++ []))
      simp only [List.append_nil]
  | cons head tail ih =>
      cases tail with
      | nil =>
          simp only [regionOffsetDispatch, observeOffsetQueryOps]
          rw [middle_observed_access_run, middle_observed_access_run]
          cases result : accessRun (ops.single head) initial with
          | none => rfl
          | some pair => rcases pair with ⟨reply, final⟩; rfl
      | cons next rest =>
          simp only [regionOffsetDispatch, observeOffsetQueryOps]
          cases selected : ops.selectedMultiple (head :: next :: rest) with
          | some action =>
              simp only [selected, Option.map_some]
              rw [middle_observed_access_run, middle_observed_access_run]
              cases result : accessRun action initial with
              | none => rfl
              | some pair => rcases pair with ⟨reply, final⟩; rfl
          | none =>
              simp only [selected, Option.map_none, bind_assoc]
              rw [middle_observed_access_bind, middle_observed_access_bind]
              cases result : accessRun (ops.single head) initial with
              | none => rfl
              | some pair =>
                  rcases pair with ⟨reply, final⟩
                  cases reply with
                  | error error => rfl
                  | ok reply =>
                      cases reply with
                      | inr other => rfl
                      | inl truth =>
                          cases truth with
                          | true => rfl
                          | false =>
                              simp only [regionQueryBool, pure_bind, Bool.false_eq_true, ↓reduceIte]
                              have step := ih final (prior ++ [(initial, final, .single head (.ok (.inl false)))])
                              have start := ih final [(initial, final, .single head (.ok (.inl false)))]
                              simp only [observeOffsetQueryOps] at step start
                              simp only [List.nil_append]
                              rw [step, start]
                              simp [Option.map_map, Function.comp_def, List.append_assoc]

private theorem middle_offset_single {S E R Other : Type}
    (head : R) (initial final : S) (reply : AccessResult E (Sum Bool Other)) :
    OffsetQueryTerminal [head] initial final reply [(initial, final, .single head reply)] := by
  cases reply with
  | error error =>
      simp [OffsetQueryTerminal, middle_forall_get_cons]
  | ok value =>
      cases value with
      | inr other => simp [OffsetQueryTerminal, middle_forall_get_cons]
      | inl truth => cases truth <;> simp [OffsetQueryTerminal, middle_forall_get_cons]

private theorem middle_offset_multiple {S E R Other : Type}
    (head next : R) (rest : List R) (initial final : S)
    (reply : AccessResult E (Sum Bool Other)) :
    OffsetQueryTerminal (head :: next :: rest) initial final reply
      [(initial, final, .multiple (head :: next :: rest) reply)] := by
  simp [OffsetQueryTerminal, middle_forall_get_cons]

private theorem middle_offset_error {S E R Other : Type}
    (head next : R) (rest : List R) (initial final : S) (error : Sum Error E) :
    OffsetQueryTerminal (Other := Other) (head :: next :: rest) initial final (.error error)
      [(initial, final, .single head (.error error))] := by
  simp [OffsetQueryTerminal, middle_forall_get_cons]

private theorem middle_offset_true {S E R Other : Type}
    (head next : R) (rest : List R) (initial final : S) :
    OffsetQueryTerminal (Other := Other) (E := E) (head :: next :: rest)
      initial final (.ok (.inl true))
      [(initial, final, .single head (.ok (.inl true)))] := by
  simp [OffsetQueryTerminal, middle_forall_get_cons]

private theorem middle_offset_type_error {S E R Other : Type}
    (head next : R) (rest : List R) (initial final : S) (other : Other) :
    OffsetQueryTerminal (E := E) (head :: next :: rest)
      initial final (.error (.inl .typeError))
      [(initial, final, .single head (.ok (.inr other)))] := by
  simp [OffsetQueryTerminal, middle_forall_get_cons]

private theorem middle_offset_cons {S E R Other : Type}
    (head : R) (tail : List R) (nonempty : tail ≠ []) (initial middle final : S)
    (reply : AccessResult E (Sum Bool Other))
    (records : List (S × S × OffsetQueryEvent E R Other))
    (terminal : OffsetQueryTerminal tail middle final reply records) :
    OffsetQueryTerminal (head :: tail) initial final reply
      ((initial, middle, .single head (.ok (.inl false))) :: records) := by
  rcases terminal with ⟨thread, count, empty, present, arguments, last⟩
  have eventsNonempty : records.map (fun record => record.2.2) ≠ [] := present nonempty
  have lastSame := middle_last_cons (.single head (.ok (.inl false)))
    (records.map (fun record => record.2.2)) eventsNonempty
  refine ⟨middle_access_thread_cons initial middle final _ records thread, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [List.map_cons, List.length_cons] using Nat.succ_le_succ count
  · intro impossible
    cases impossible
  · intro _
    exact List.cons_ne_nil _ _
  · intro position event occurrence
    cases position with
    | zero =>
        have same : OffsetQueryEvent.single head (.ok (.inl false)) = event :=
          Option.some.inj occurrence
        subst event
        exact ⟨rfl, fun _ => ⟨head, rfl⟩⟩
    | succ position =>
        have previous := arguments position event occurrence
        refine ⟨?_, ?_⟩
        · cases event with
          | single range result => exact previous.1
          | multiple suffix result =>
              exact ⟨previous.1.1, previous.1.2.1, lastSame.trans previous.1.2.2⟩
        · intro earlier
          apply previous.2
          simp only [List.map_cons, List.length_cons] at earlier
          omega
  · intro event occurrence
    simp only [List.map_cons, lastSame] at occurrence
    have previous := last event occurrence
    cases event with
    | multiple suffix result => exact previous
    | single range result =>
        cases result with
        | error error => exact previous
        | ok value =>
            cases value with
            | inl truth =>
                cases truth with
                | true => exact previous
                | false =>
                    exact ⟨by simpa only [List.map_cons, List.length_cons] using congrArg Nat.succ previous.1,
                      previous.2⟩
            | inr value =>
                simpa only [List.map_cons, List.length_cons, Nat.succ.injEq] using previous

private theorem middle_offset_outcome {S E R Other : Type}
    (ops : RegionOffsetOps (AccessEffects S E) R Other) (ranges : List R) (initial : S) :
    match accessRun (regionOffsetDispatch (observeOffsetQueryOps ops) ranges) (initial, []) with
    | none => True
    | some (reply, (final, records)) => OffsetQueryTerminal ranges initial final reply records := by
  induction ranges generalizing initial with
  | nil =>
      simp [regionOffsetDispatch, accessRun, OffsetQueryTerminal, AccessStateThread,
        Pure.pure, ExceptT.pure, StateT.pure, accessResult, JuliaLean.base.abstractarray.hasOffsetNone]
  | cons head tail ih =>
      cases tail with
      | nil =>
          simp only [regionOffsetDispatch, observeOffsetQueryOps]
          rw [middle_observed_access_run]
          cases result : accessRun (ops.single head) initial with
          | none => trivial
          | some pair =>
              rcases pair with ⟨reply, final⟩
              exact middle_offset_single head initial final reply
      | cons next rest =>
          simp only [regionOffsetDispatch, observeOffsetQueryOps]
          cases selected : ops.selectedMultiple (head :: next :: rest) with
          | some action =>
              simp only [selected, Option.map_some]
              rw [middle_observed_access_run]
              cases result : accessRun action initial with
              | none => trivial
              | some pair =>
                  rcases pair with ⟨reply, final⟩
                  exact middle_offset_multiple head next rest initial final reply
          | none =>
              simp only [selected, Option.map_none, bind_assoc]
              rw [middle_observed_access_bind]
              cases result : accessRun (ops.single head) initial with
              | none => trivial
              | some pair =>
                  rcases pair with ⟨reply, middle⟩
                  cases reply with
                  | error error => exact middle_offset_error head next rest initial middle error
                  | ok value =>
                      cases value with
                      | inr other => exact middle_offset_type_error head next rest initial middle other
                      | inl truth =>
                          cases truth with
                          | true => exact middle_offset_true head next rest initial middle
                          | false =>
                              simp only [regionQueryBool, pure_bind, Bool.false_eq_true, ↓reduceIte]
                              change (match accessRun (regionOffsetDispatch (observeOffsetQueryOps ops) (next :: rest))
                                  (middle, [(initial, middle, .single head (.ok (.inl false)))]) with
                                | none => True
                                | some (reply, (final, records)) =>
                                    OffsetQueryTerminal (head :: next :: rest) initial final reply records)
                              rw [middle_offset_log]
                              have remaining := ih middle
                              cases result : accessRun
                                  (regionOffsetDispatch (observeOffsetQueryOps ops) (next :: rest))
                                  (middle, []) with
                              | none => trivial
                              | some pair =>
                                  rcases pair with ⟨reply, final, records⟩
                                  rw [result] at remaining
                                  exact middle_offset_cons head (next :: rest) (by simp)
                                    initial middle final reply records remaining

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

theorem RegionOffsetObservationsReasonable_proven : RegionOffsetObservationsReasonable := by
  intro S E R Other ops ranges initial _ _
  exact middle_offset_outcome ops ranges initial

theorem RegionOffsetObservations_proven : RegionOffsetObservations := by
  intro S E R Other ops ranges initial _
  exact middle_offset_outcome ops ranges initial

end JuliaLean.Proofs.base.multidimensional.Models2Group3
