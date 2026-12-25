import JuliaLean.Proofs.base.multidimensional.partition_dispatch_contracts

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models2Group3

local instance parentMatchCertificateError {E S : Type} :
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

private theorem parentThreadCons {S Event : Type}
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

local macro "parent_finish" : tactic => `(tactic|
  (simp [ParentMatchDataflow, ParentMatchResult, novemberForallGet_cons,
      novemberForallGetPair_cons, parentEventPhase, parentEventError, parentEarlyReply,
      maskRequireBool, constructorObservationError, ExceptT.run, ExceptT.mk,
      Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind,
      Pure.pure, ExceptT.pure, StateT.pure, MonadExceptOf.throw]
   all_goals
     repeat' first
     | apply parentThreadCons
     | simp [ConstructorStateThread]))
private theorem novemberParentDense : ParentMatchProtocol false := by
  intro E S A Element Pointer Shape Strides Other ops left right initial
  dsimp only
  unfold parentsMatchDenseRaw observeParentMatchOps
  simp only [Bool.false_eq_true, if_false]
  rw [observeConstructorAction_bind_run]
  cases (ops.elementSize left).run initial with
  | none => trivial
  | some pair =>
      rcases pair with ⟨reply, s1⟩
      cases reply with
      | error error =>
          parent_finish
      | ok leftElement =>
          dsimp only
          rw [observeConstructorAction_bind_run]
          cases (ops.elementSize right).run s1 with
          | none => trivial
          | some pair =>
              rcases pair with ⟨reply, s2⟩
              cases reply with
              | error error =>
                  parent_finish
              | ok rightElement =>
                  dsimp only
                  rw [observeConstructorAction_bind_run]
                  cases (ops.equalElementSize leftElement rightElement).run s2 with
                  | none => trivial
                  | some pair =>
                      rcases pair with ⟨reply, s3⟩
                      cases reply with
                      | error error =>
                          parent_finish
                      | ok elementEqual =>
                          dsimp only
                          cases elementEqual with
                          | missing =>
                              parent_finish
                          | other other =>
                              parent_finish
                          | bool truth =>
                              cases truth with
                              | false =>
                                  parent_finish

                              | true =>
                                  simp only [maskRequireBool, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                  rw [observeConstructorAction_bind_run]
                                  cases (ops.pointer left).run s3 with
                                  | none => trivial
                                  | some pair =>
                                      rcases pair with ⟨reply, s4⟩
                                      cases reply with
                                      | error error =>
                                          parent_finish
                                      | ok leftPointer =>
                                          dsimp only
                                          rw [observeConstructorAction_bind_run]
                                          cases (ops.pointer right).run s4 with
                                          | none => trivial
                                          | some pair =>
                                              rcases pair with ⟨reply, s5⟩
                                              cases reply with
                                              | error error =>
                                                  parent_finish
                                              | ok rightPointer =>
                                                  dsimp only
                                                  rw [observeConstructorAction_bind_run]
                                                  cases (ops.equalPointer leftPointer rightPointer).run s5 with
                                                  | none => trivial
                                                  | some pair =>
                                                      rcases pair with ⟨reply, s6⟩
                                                      cases reply with
                                                      | error error =>
                                                          parent_finish
                                                      | ok pointerEqual =>
                                                          dsimp only
                                                          cases pointerEqual with
                                                          | missing =>
                                                              parent_finish
                                                          | other other =>
                                                              parent_finish
                                                          | bool truth =>
                                                              cases truth with
                                                              | false =>
                                                                  parent_finish
                                                              | true =>
                                                                  simp only [maskRequireBool, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                                                  rw [observeConstructorAction_bind_run]
                                                                  cases (ops.size left).run s6 with
                                                                  | none => trivial
                                                                  | some pair =>
                                                                      rcases pair with ⟨reply, s7⟩
                                                                      cases reply with
                                                                      | error error =>
                                                                          parent_finish
                                                                      | ok leftFinal =>
                                                                          dsimp only
                                                                          rw [observeConstructorAction_bind_run]
                                                                          cases (ops.size right).run s7 with
                                                                          | none => trivial
                                                                          | some pair =>
                                                                              rcases pair with ⟨reply, s8⟩
                                                                              cases reply with
                                                                              | error error =>
                                                                                  parent_finish
                                                                              | ok rightFinal =>
                                                                                  dsimp only
                                                                                  rw [observeConstructorAction_run]
                                                                                  cases (ops.equalSize leftFinal rightFinal).run s8 with
                                                                                  | none => trivial
                                                                                  | some pair =>
                                                                                      rcases pair with ⟨reply, s9⟩
                                                                                      cases reply <;>
                                                                                        parent_finish
private theorem novemberParentStrided : ParentMatchProtocol true := by
  intro E S A Element Pointer Shape Strides Other ops left right initial
  dsimp only
  unfold parentsMatchStridedRaw observeParentMatchOps
  simp only [if_true]
  rw [observeConstructorAction_bind_run]
  cases (ops.elementSize left).run initial with
  | none => trivial
  | some pair =>
      rcases pair with ⟨reply, s1⟩
      cases reply with
      | error error =>
          parent_finish
      | ok leftElement =>
          dsimp only
          rw [observeConstructorAction_bind_run]
          cases (ops.elementSize right).run s1 with
          | none => trivial
          | some pair =>
              rcases pair with ⟨reply, s2⟩
              cases reply with
              | error error =>
                  parent_finish
              | ok rightElement =>
                  dsimp only
                  rw [observeConstructorAction_bind_run]
                  cases (ops.equalElementSize leftElement rightElement).run s2 with
                  | none => trivial
                  | some pair =>
                      rcases pair with ⟨reply, s3⟩
                      cases reply with
                      | error error =>
                          parent_finish
                      | ok elementEqual =>
                          dsimp only
                          cases elementEqual with
                          | missing =>
                              parent_finish
                          | other other =>
                              parent_finish
                          | bool truth =>
                              cases truth with
                              | false =>
                                  parent_finish
                              | true =>
                                  simp only [maskRequireBool, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                  rw [observeConstructorAction_bind_run]
                                  cases (ops.pointer left).run s3 with
                                  | none => trivial
                                  | some pair =>
                                      rcases pair with ⟨reply, s4⟩
                                      cases reply with
                                      | error error =>
                                          parent_finish
                                      | ok leftPointer =>
                                          dsimp only
                                          rw [observeConstructorAction_bind_run]
                                          cases (ops.pointer right).run s4 with
                                          | none => trivial
                                          | some pair =>
                                              rcases pair with ⟨reply, s5⟩
                                              cases reply with
                                              | error error =>
                                                  parent_finish
                                              | ok rightPointer =>
                                                  dsimp only
                                                  rw [observeConstructorAction_bind_run]
                                                  cases (ops.equalPointer leftPointer rightPointer).run s5 with
                                                  | none => trivial
                                                  | some pair =>
                                                      rcases pair with ⟨reply, s6⟩
                                                      cases reply with
                                                      | error error =>
                                                          parent_finish
                                                      | ok pointerEqual =>
                                                          dsimp only
                                                          cases pointerEqual with
                                                          | missing =>
                                                              parent_finish
                                                          | other other =>
                                                              parent_finish
                                                          | bool truth =>
                                                              cases truth with
                                                              | false =>
                                                                  parent_finish
                                                              | true =>
                                                                  simp only [maskRequireBool, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                                                  rw [observeConstructorAction_bind_run]
                                                                  cases (ops.strides left).run s6 with
                                                                  | none => trivial
                                                                  | some pair =>
                                                                      rcases pair with ⟨reply, s7⟩
                                                                      cases reply with
                                                                      | error error =>
                                                                          parent_finish
                                                                      | ok leftFinal =>
                                                                          dsimp only
                                                                          rw [observeConstructorAction_bind_run]
                                                                          cases (ops.strides right).run s7 with
                                                                          | none => trivial
                                                                          | some pair =>
                                                                              rcases pair with ⟨reply, s8⟩
                                                                              cases reply with
                                                                              | error error =>
                                                                                  parent_finish
                                                                              | ok rightFinal =>
                                                                                  dsimp only
                                                                                  rw [observeConstructorAction_run]
                                                                                  cases (ops.equalStrides leftFinal rightFinal).run s8 with
                                                                                  | none => trivial
                                                                                  | some pair =>
                                                                                      rcases pair with ⟨reply, s9⟩
                                                                                      cases reply <;>
                                                                                        parent_finish

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models2Group3
attribute [local instance] parentMatchCertificateError

theorem ParentMatchDenseObservationsReasonable_proven :
    ParentMatchDenseObservationsReasonable := by
  exact novemberParentDense

theorem ParentMatchStridedObservationsReasonable_proven :
    ParentMatchStridedObservationsReasonable := by
  exact novemberParentStrided

theorem ParentMatchDenseObservations_proven : ParentMatchDenseObservations :=
  novemberParentDense

theorem ParentMatchStridedObservations_proven : ParentMatchStridedObservations :=
  novemberParentStrided

end JuliaLean.Proofs.base.multidimensional.Models2Group3
