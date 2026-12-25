import JuliaLean.Proofs.base.multidimensional.predicate_contracts

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.Reasonable

private def middleReasonableCI (xs : CI) : Prop :=
  ReasonableInt (xs.length : Int) ∧ ∀ x ∈ xs, ReasonableJInt x

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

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

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

private def middle_for_all {m : Type → Type} [Monad m] {A : Type}
    (test : A → m Bool) (values : List A) : m Bool := do
  for value in values do
    if !(← test value) then return false
  return true

private theorem middle_for_all_nil {m : Type → Type} [Monad m] [LawfulMonad m] {A : Type}
    (test : A → m Bool) : middle_for_all test [] = pure true := by
  simp [middle_for_all]

private theorem middle_for_all_cons {m : Type → Type} [Monad m] [LawfulMonad m] {A : Type}
    (test : A → m Bool) (head : A) (tail : List A) :
    middle_for_all test (head :: tail) = (do
      if !(← test head) then return false
      middle_for_all test tail) := by
  unfold middle_for_all
  simp only [List.forIn_cons, bind_assoc]
  apply congrArg (fun continuation : Bool → m Bool => test head >>= continuation)
  funext answer
  cases answer <;> simp

private def middle_assigned_pairs {S E R Other : Type}
    (ops : RegionAssignedOps (AccessEffects S E) R Other) (pairs : List (R × I64)) :
    AccessEffects S E Bool :=
  middle_for_all (fun (range, index) => do
    let value ← ops.isassigned range index
    regionQueryBool value) pairs

private def middle_assigned_terminal {S E R Other : Type} (pairs : List (R × I64))
    (initial final : S) (reply : AccessResult E Bool)
    (records : List (S × S × AssignedQueryEvent E R Other)) : Prop :=
  let events := records.map (fun record => record.2.2)
  AccessStateThread initial final records ∧
  (events.map (fun event => (event.range, event.index))).IsPrefix pairs ∧
  (∀ position event, events[position]? = some event →
    position + 1 < events.length → event.reply = .ok (.inl true)) ∧
  (match reply with
   | .ok true => events.length = pairs.length ∧
       ∀ event ∈ events, event.reply = .ok (.inl true)
   | .ok false => ∃ event, events.getLast? = some event ∧ event.reply = .ok (.inl false)
   | .error error =>
       ∃ event, events.getLast? = some event ∧
         (event.reply = .error error ∨
           (error = .inl .typeError ∧ ∃ value, event.reply = .ok (.inr value))))

private theorem middle_assigned_log {S E R Other : Type}
    (ops : RegionAssignedOps (AccessEffects S E) R Other) (pairs : List (R × I64))
    (initial : S) (prior : List (S × S × AssignedQueryEvent E R Other)) :
    accessRun (middle_assigned_pairs (observeAssignedQueryOps ops) pairs) (initial, prior) =
      (accessRun (middle_assigned_pairs (observeAssignedQueryOps ops) pairs) (initial, [])).map
        (fun (reply, (final, records)) => (reply, (final, prior ++ records))) := by
  induction pairs generalizing initial prior with
  | nil =>
      change some (Except.ok true, (initial, prior)) =
        some (Except.ok true, (initial, prior ++ []))
      simp only [List.append_nil]
  | cons head tail ih =>
      simp only [middle_assigned_pairs, middle_for_all_cons, observeAssignedQueryOps, bind_assoc]
      rw [middle_observed_access_bind, middle_observed_access_bind]
      cases observed : accessRun (ops.isassigned head.1 head.2) initial with
      | none => rfl
      | some pair =>
          rcases pair with ⟨reply, final⟩
          cases reply with
          | error error => rfl
          | ok value =>
              cases value with
              | inr other => rfl
              | inl truth =>
                  cases truth with
                  | false => rfl
                  | true =>
                      simp only [regionQueryBool, pure_bind, Bool.not_true,
                        Bool.false_eq_true, ↓reduceIte]
                      have step := ih final (prior ++ [(initial, final, ⟨head.1, head.2, .ok (.inl true)⟩)])
                      have start := ih final [(initial, final, ⟨head.1, head.2, .ok (.inl true)⟩)]
                      simp only [middle_assigned_pairs, observeAssignedQueryOps, regionQueryBool] at step start
                      simp only [List.nil_append]
                      rw [step, start]
                      simp [Option.map_map, Function.comp_def, List.append_assoc]

private theorem middle_assigned_stop {S E R Other : Type}
    (head : R × I64) (tail : List (R × I64)) (initial final : S)
    (reply : AccessResult E (Sum Bool Other))
    (stop : reply ≠ .ok (.inl true)) :
    middle_assigned_terminal (head :: tail) initial final
      (match reply with
       | .error error => .error error
       | .ok (.inl truth) => .ok truth
       | .ok (.inr _) => .error (.inl .typeError))
      [(initial, final, ⟨head.1, head.2, reply⟩)] := by
  cases reply with
  | error error => simp [middle_assigned_terminal, List.IsPrefix, middle_forall_get_cons]
  | ok value =>
      cases value with
      | inr other => simp [middle_assigned_terminal, List.IsPrefix, middle_forall_get_cons]
      | inl truth =>
          cases truth with
          | true => exact False.elim (stop rfl)
          | false => simp [middle_assigned_terminal, List.IsPrefix, middle_forall_get_cons]

private theorem middle_assigned_cons {S E R Other : Type}
    (head : R × I64) (tail : List (R × I64)) (initial middle final : S)
    (reply : AccessResult E Bool)
    (records : List (S × S × AssignedQueryEvent E R Other))
    (terminal : middle_assigned_terminal tail middle final reply records) :
    middle_assigned_terminal (head :: tail) initial final reply
      ((initial, middle, ⟨head.1, head.2, .ok (.inl true)⟩) :: records) := by
  rcases terminal with ⟨thread, prior, earlier, last⟩
  refine ⟨middle_access_thread_cons initial middle final _ records thread, ?_, ?_, ?_⟩
  · rcases prior with ⟨suffix, append⟩
    exact ⟨suffix, congrArg (head :: ·) append⟩
  · intro position event present beforeLast
    cases position with
    | zero =>
        have equal : (⟨head.1, head.2, .ok (.inl true)⟩ : AssignedQueryEvent E R Other) = event :=
          Option.some.inj present
        subst event
        rfl
    | succ position =>
        apply earlier position event present
        simp only [List.map_cons, List.length_cons] at beforeLast
        omega
  · cases reply with
    | ok truth =>
        cases truth with
        | true =>
            refine ⟨by simpa only [List.map_cons, List.length_cons] using congrArg Nat.succ last.1, ?_⟩
            intro event present
            simp only [List.map_cons, List.mem_cons] at present
            rcases present with rfl | present
            · rfl
            · exact last.2 event present
        | false =>
            obtain ⟨event, finalEvent, value⟩ := last
            refine ⟨event, ?_, value⟩
            cases records with
            | nil => cases finalEvent
            | cons record records => exact finalEvent
    | error error =>
        obtain ⟨event, finalEvent, value⟩ := last
        refine ⟨event, ?_, value⟩
        cases records with
        | nil => cases finalEvent
        | cons record records => exact finalEvent

private theorem middle_assigned_outcome {S E R Other : Type}
    (ops : RegionAssignedOps (AccessEffects S E) R Other) (pairs : List (R × I64))
    (initial : S) :
    match accessRun (middle_assigned_pairs (observeAssignedQueryOps ops) pairs) (initial, []) with
    | none => True
    | some (reply, (final, records)) => middle_assigned_terminal pairs initial final reply records := by
  induction pairs generalizing initial with
  | nil =>
      simp [middle_assigned_pairs, middle_for_all_nil, accessRun,
        middle_assigned_terminal, AccessStateThread, List.IsPrefix]
      all_goals simp [ExceptT.run, ExceptT.mk, Pure.pure, ExceptT.pure, StateT.pure, accessResult]
  | cons head tail ih =>
      simp only [middle_assigned_pairs, middle_for_all_cons, observeAssignedQueryOps, bind_assoc]
      rw [middle_observed_access_bind]
      cases observed : accessRun (ops.isassigned head.1 head.2) initial with
      | none => trivial
      | some pair =>
          rcases pair with ⟨reply, middle⟩
          cases reply with
          | error error => exact middle_assigned_stop head tail initial middle (.error error) (by simp)
          | ok value =>
              cases value with
              | inr other => exact middle_assigned_stop head tail initial middle (.ok (.inr other)) (by simp)
              | inl truth =>
                  cases truth with
                  | false => exact middle_assigned_stop head tail initial middle (.ok (.inl false)) (by simp)
                  | true =>
                      simp only [regionQueryBool, pure_bind, Bool.not_true,
                        Bool.false_eq_true, ↓reduceIte]
                      change (match accessRun (middle_assigned_pairs (observeAssignedQueryOps ops) tail)
                          (middle, [(initial, middle, ⟨head.1, head.2, .ok (.inl true)⟩)]) with
                        | none => True
                        | some (reply, (final, records)) =>
                            middle_assigned_terminal (head :: tail) initial final reply records)
                      rw [middle_assigned_log]
                      have remainder := ih middle
                      cases result : accessRun
                          (middle_assigned_pairs (observeAssignedQueryOps ops) tail) (middle, []) with
                      | none => trivial
                      | some pair =>
                          rcases pair with ⟨reply, final, records⟩
                          rw [result] at remainder
                          exact middle_assigned_cons head tail initial middle final reply records remainder

private theorem middle_assigned_observations : RegionAssignedObservations := by
  intro S E R Other ops arguments initial
  have outcome := middle_assigned_outcome ops (arguments.ranges.zip arguments.indices) initial
  have count : (arguments.ranges.zip arguments.indices).length = arguments.ranges.length := by
    simp only [List.length_zip, arguments.sameRank, Nat.min_self]
  have execution : middle_assigned_pairs (observeAssignedQueryOps ops)
      (arguments.ranges.zip arguments.indices) =
      regionAssignedGeneric (observeAssignedQueryOps ops) arguments := by
    simp only [middle_assigned_pairs, middle_for_all, regionAssignedGeneric, bind_assoc]
  rw [execution] at outcome
  cases actual : accessRun (regionAssignedGeneric (observeAssignedQueryOps ops) arguments)
      (initial, []) with
  | none => trivial
  | some run =>
      rcases run with ⟨reply, final, records⟩
      rw [actual] at outcome
      cases reply with
      | error error => exact outcome
      | ok value =>
          cases value <;>
            simpa only [middle_assigned_terminal, AssignedQueryTerminal, count] using outcome

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

theorem RegionAssignedObservationsReasonable_proven : RegionAssignedObservationsReasonable :=
  RegionAssignedObservationsReasonable_weaken middle_assigned_observations

theorem RegionAssignedObservations_proven : RegionAssignedObservations :=
  middle_assigned_observations

end JuliaLean.Proofs.base.multidimensional.Models2Group3
