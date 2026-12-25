import JuliaLean.Proofs.base.multidimensional.index_iteration_contracts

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

private theorem middle_logical_array_observations : LogicalArrayObservations := by
  intro S E Rank M R B P O ops rank mask initial
  unfold logicalArrayConstructor observeLogicalArrayOps
  rw [middle_observed_access_bind]
  cases h0 : accessRun (ops.applyType .cartesianIndex [rank]) initial with
  | none => trivial
  | some pair =>
      rcases pair with ⟨reply, afterType⟩
      cases reply with
      | error error =>
          exact ⟨middle_access_thread_one _ _ _, rfl, rfl, rfl, rfl, rfl⟩
      | ok element =>
          dsimp only
          unfold logicalConstructorDispatch
          dsimp only
          cases selected : ops.constructor.selected element mask with
          | some action =>
              simp only [selected, Option.map_some]
              rw [middle_observed_access_run]
              cases h1 : accessRun action afterType with
              | none => trivial
              | some pair =>
                  rcases pair with ⟨reply, final⟩
                  refine ⟨middle_access_thread_two _ _ _ _ _, rfl, trivial, rfl, ?_⟩
                  refine ⟨[(afterType, final, .selected element mask reply)], rfl, ?_⟩
                  simp only [LogicalConstructorTerminal, selected]
          | none =>
              simp only [selected, Option.map_none]
              unfold logicalConstructInner
              simp only [bind_assoc]
              rw [middle_observed_access_bind]
              cases h1 : accessRun (ops.constructor.inner.count mask) afterType with
              | none => trivial
              | some pair =>
                  rcases pair with ⟨reply, afterCount⟩
                  cases reply with
                  | error error =>
                      refine ⟨middle_access_thread_two _ _ _ _ _, rfl, trivial, rfl, ?_⟩
                      refine ⟨[(afterType, afterCount, .count mask (.error error))], rfl, ?_⟩
                      simp [LogicalConstructorTerminal, selected, LogicalInnerTerminal]
                  | ok counted =>
                      dsimp only
                      rw [middle_observed_access_bind]
                      cases h2 : accessRun (ops.constructor.inner.toInt counted) afterCount with
                      | none => trivial
                      | some pair =>
                          rcases pair with ⟨reply, final⟩
                          cases reply with
                          | error error =>
                              refine ⟨middle_access_thread_three _ _ _ _ _ _ _, rfl, trivial, rfl, ?_⟩
                              refine ⟨[(afterType, afterCount, .count mask (.ok counted)),
                                (afterCount, final, .conversion counted (.error error))], rfl, ?_⟩
                              simp [LogicalConstructorTerminal, selected, LogicalInnerTerminal]
                          | ok converted =>
                              cases converted with
                              | inl count =>
                                  refine ⟨middle_access_thread_three _ _ _ _ _ _ _, rfl, trivial, rfl, ?_⟩
                                  refine ⟨[(afterType, afterCount, .count mask (.ok counted)),
                                    (afterCount, final, .conversion counted (.ok (.inl count)))], rfl, ?_⟩
                                  simp [LogicalConstructorTerminal, selected, LogicalInnerTerminal, accessResult]
                              | inr other =>
                                  refine ⟨middle_access_thread_three _ _ _ _ _ _ _, rfl, trivial, rfl, ?_⟩
                                  refine ⟨[(afterType, afterCount, .count mask (.ok counted)),
                                    (afterCount, final, .conversion counted (.ok (.inr other)))], rfl, ?_⟩
                                  simp [LogicalConstructorTerminal, selected, LogicalInnerTerminal, accessResult]

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

theorem LogicalArrayObservationsReasonable_proven : LogicalArrayObservationsReasonable :=
  LogicalArrayObservationsReasonable_weaken middle_logical_array_observations

theorem LogicalArrayObservations_proven : LogicalArrayObservations :=
  middle_logical_array_observations

end JuliaLean.Proofs.base.multidimensional.Models2Group3
