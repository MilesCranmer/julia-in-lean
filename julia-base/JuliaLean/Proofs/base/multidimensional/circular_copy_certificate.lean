import JuliaLean.Proofs.base.multidimensional.index_iteration_contracts

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

@[simp] private theorem middle_constructor_thread_nil {S Event : Type} (state : S) :
    ConstructorStateThread (Event := Event) state state [] := by
  simp [ConstructorStateThread]

@[simp] private theorem middle_constructor_thread_cons {S Event : Type}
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

private theorem circularThrow {W E A : Type} (error : Sum Error E) (state : W) :
    (throw error : ConstructorObservationM E W A) state = some (.error error, state) := rfl

local macro "circular_finish " hyp:term : tactic => `(tactic|
  (simp [circularCopyBool, CircularCopyTerminal, ($hyp), CircularCopyArguments,
      CircularCopyFinalError, circularCopyEventError, circularCopyPhase, List.IsPrefix,
      ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
      StateT.bind, Option.bind, Pure.pure, ExceptT.pure, StateT.pure, circularThrow]
   all_goals
     repeat' first
     | exact middle_constructor_thread_nil _
     | apply middle_constructor_thread_cons))
private theorem middle_circular_observations : CircularCopyObservations := by
  intro W D S AS AD R L Z F H HS B M E O ops destination source initial
  by_cases same : ops.same destination source = true
  · simp [circularCopyGeneric, observeCircularCopyOps, same, CircularCopyTerminal,
      ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
      StateT.bind, Option.bind, Pure.pure, ExceptT.pure, StateT.pure,
      MonadExceptOf.throw] <;> exact ⟨rfl, rfl, rfl⟩
  · unfold circularCopyGeneric observeCircularCopyOps
    simp only [same, ↓reduceIte, bind_assoc, Bool.false_eq_true, if_false]
    rw [observeConstructorAction_bind_run]
    cases (ops.axesSrc source).run initial with
    | none => trivial
    | some pair =>
      rcases pair with ⟨reply, afterSource⟩
      cases reply with
      | error error =>
          simp [CircularCopyTerminal, same, CircularCopyArguments,
            CircularCopyFinalError, circularCopyEventError, circularCopyPhase, List.IsPrefix]
      | ok sourceAxes =>
        dsimp only
        rw [observeConstructorAction_bind_run]
        cases (ops.axesDest destination).run afterSource with
        | none => trivial
        | some pair =>
          rcases pair with ⟨reply, afterDestination⟩
          cases reply with
          | error error =>
              simp [CircularCopyTerminal, same, CircularCopyArguments,
                CircularCopyFinalError, circularCopyEventError, circularCopyPhase, List.IsPrefix]
          | ok destinationAxes =>
            dsimp only
            rw [observeConstructorAction_bind_run]
            cases (ops.mapLengthSrc ops.length sourceAxes).run afterDestination with
            | none => trivial
            | some pair =>
              rcases pair with ⟨reply, afterSourceSize⟩
              cases reply with
              | error error =>
                  circular_finish same
              | ok sourceSize =>
                dsimp only
                rw [observeConstructorAction_bind_run]
                cases (ops.mapLengthDest ops.length destinationAxes).run afterSourceSize with
                | none => trivial
                | some pair =>
                  rcases pair with ⟨reply, afterDestinationSize⟩
                  cases reply with
                  | error error =>
                      circular_finish same
                  | ok destinationSize =>
                    dsimp only
                    rw [observeConstructorAction_bind_run]
                    cases (ops.different sourceSize destinationSize).run afterDestinationSize with
                    | none => trivial
                    | some pair =>
                      rcases pair with ⟨reply, afterComparison⟩
                      cases reply with
                      | error error =>
                          circular_finish same
                      | ok different =>
                        cases different with
                        | inr other =>
                            circular_finish same
                        | inl different =>
                          cases different with
                          | true =>
                            simp only [circularCopyBool, pure_bind, bind_pure, ↓reduceIte]
                            rw [observeConstructorAction_bind_run]
                            cases (ops.formatMismatch "src and dest must have the same sizes (got "
                                sourceSize " and " destinationSize ")").run afterComparison with
                            | none => trivial
                            | some pair =>
                              rcases pair with ⟨reply, afterFormat⟩
                              cases reply with
                              | error error =>
                                  circular_finish same
                              | ok message =>
                                dsimp only
                                rw [observeConstructorAction_bind_run]
                                cases (ops.dimensionMismatch message).run afterFormat with
                                | none => trivial
                                | some pair =>
                                  rcases pair with ⟨reply, final⟩
                                  cases reply <;>
                                    circular_finish same
                          | false =>
                            simp only [circularCopyBool, pure_bind, bind_pure, Bool.false_eq_true, ↓reduceIte]
                            rw [observeConstructorAction_bind_run]
                            cases (ops.mapShift (circularCopyShift ops) sourceAxes destinationAxes).run
                                afterComparison with
                            | none => trivial
                            | some pair =>
                              rcases pair with ⟨reply, afterShifts⟩
                              cases reply with
                              | error error =>
                                  circular_finish same
                              | ok shifts =>
                                dsimp only
                                rw [observeConstructorAction_bind_run]
                                cases (ops.all (circularCopyZero ops) shifts).run afterShifts with
                                | none => trivial
                                | some pair =>
                                  rcases pair with ⟨reply, afterAll⟩
                                  cases reply with
                                  | error error =>
                                      circular_finish same
                                  | ok zero =>
                                    cases zero with
                                    | inr other =>
                                        circular_finish same
                                    | inl zero =>
                                      cases zero with
                                      | true =>
                                        simp only [circularCopyBool, pure_bind, bind_pure, ↓reduceIte]
                                        rw [observeConstructorAction_run]
                                        cases (ops.copy destination source).run afterAll with
                                        | none => trivial
                                        | some pair =>
                                          rcases pair with ⟨reply, final⟩
                                          cases reply <;>
                                            circular_finish same
                                      | false =>
                                        simp only [circularCopyBool, pure_bind, bind_pure, Bool.false_eq_true, ↓reduceIte]
                                        rw [observeConstructorAction_run]
                                        cases (ops.recursive destination () destinationAxes source () sourceAxes).run afterAll with
                                        | none => trivial
                                        | some pair =>
                                          rcases pair with ⟨reply, final⟩
                                          cases reply <;>
                                            circular_finish same

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

theorem CircularCopyObservationsReasonable_proven : CircularCopyObservationsReasonable :=
  CircularCopyObservationsReasonable_weaken middle_circular_observations

theorem CircularCopyObservations_proven : CircularCopyObservations :=
  middle_circular_observations

end JuliaLean.Proofs.base.multidimensional.Models2Group3
