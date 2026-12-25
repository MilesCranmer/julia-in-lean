import JuliaLean.Proofs.base.multidimensional.partition_dispatch_contracts

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models2Group3

local instance circshiftObservationError {E S : Type} :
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

private theorem novemberNativeZero : (int 0).val = 0 := rfl

local macro "circshift_finish" : tactic => `(tactic|
  (simp [AccessStateThread, CircshiftDataflow, CircshiftOutcome,
    novemberForallGet_cons, novemberForallGetPair_cons, novemberNativeZero,
    circshiftEventPhase, circshiftEventError, circshiftControlNonBool,
    regionQueryBool, accessRun, accessResult, ExceptT.run, ExceptT.mk,
    Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind,
    Pure.pure, ExceptT.pure, StateT.pure, throwThe, MonadExceptOf.throw]
   all_goals
     intro k _ _ _ _ _ _ _ _
     cases k with
     | zero => simp_all
     | succ k =>
       cases k with
       | zero => simp_all
       | succ k =>
         cases k with
         | zero => simp_all
         | succ k =>
           cases k with
           | zero => simp_all
           | succ k =>
             cases k with
             | zero => simp_all
             | succ k =>
               cases k with
               | zero => simp_all
               | succ k =>
                 simp_all))
private theorem novemberCircshift : CircshiftGenericObservations := by
  intro E S Dest Src Integer Rank V Output ops dest src rank shifts initial _
  dsimp only
  cases identical : ops.same dest src with
  | true =>
      simp [circshiftGeneric, observeCircshiftGenericOps, identical, accessRun, accessResult,
        ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind,
        Option.bind, Pure.pure, ExceptT.pure, StateT.pure, throwThe, MonadExceptOf.throw]
  | false =>
      simp only [identical, Bool.false_eq_true, ↓reduceIte]
      unfold circshiftGeneric observeCircshiftGenericOps
      simp only [identical, Bool.false_eq_true, ↓reduceIte, pure_bind]
      rw [novemberAccessBindRun]
      cases accessRun (ops.axesSrc src) initial with
      | none => trivial
      | some pair =>
          rcases pair with ⟨reply, s1⟩
          cases reply with
          | error error =>
              circshift_finish
          | ok sourceAxes =>
              dsimp only
              rw [novemberAccessBindRun]
              cases accessRun (ops.axesDest dest) s1 with
              | none => trivial
              | some pair =>
                  rcases pair with ⟨reply, s2⟩
                  cases reply with
                  | error error =>
                      circshift_finish
                  | ok destAxes =>
                      dsimp only
                      rw [novemberAccessBindRun]
                      cases accessRun (ops.equalAxes destAxes sourceAxes) s2 with
                      | none => trivial
                      | some pair =>
                          rcases pair with ⟨reply, s3⟩
                          cases reply with
                          | error error =>
                              circshift_finish
                          | ok equal =>
                              dsimp only
                              cases equal with
                              | inr other =>
                                  circshift_finish
                              | inl flag =>
                                  cases flag with
                                  | false =>
                                      simp only [regionQueryBool, pure_bind, Bool.not_false, ↓reduceIte]
                                      rw [novemberAccessBindRun]
                                      cases accessRun (ops.axesDest dest) s3 with
                                      | none => trivial
                                      | some pair =>
                                          rcases pair with ⟨reply, s4⟩
                                          cases reply with
                                          | error error =>
                                              circshift_finish
                                          | ok repeatedAxes =>
                                              dsimp only
                                              rw [novemberAccessBindRun]
                                              cases accessRun (ops.formatMismatch "indices of src and dest must match (got " sourceAxes " and " repeatedAxes ")") s4 with
                                              | none => trivial
                                              | some pair =>
                                                  rcases pair with ⟨reply, s5⟩
                                                  cases reply with
                                                  | error error =>
                                                      circshift_finish
                                                  | ok message =>
                                                      dsimp only
                                                      cases message with
                                                      | inl text =>
                                                          circshift_finish
                                                      | inr other =>
                                                          rw [novemberAccessBindRun]
                                                          cases accessRun (ops.argumentError other) s5 with
                                                          | none => trivial
                                                          | some pair =>
                                                              rcases pair with ⟨reply, s6⟩
                                                              cases reply with
                                                              | error error =>
                                                                  circshift_finish
                                                              | ok thrown =>
                                                                  dsimp only
                                                                  cases thrown <;>
                                                                    circshift_finish
                                  | true =>
                                      simp only [regionQueryBool, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                      rw [novemberAccessBindRun]
                                      cases accessRun (ops.isempty src) s3 with
                                      | none => trivial
                                      | some pair =>
                                          rcases pair with ⟨reply, s4⟩
                                          cases reply with
                                          | error error =>
                                              circshift_finish
                                          | ok isEmpty =>
                                              dsimp only
                                              cases isEmpty with
                                              | inr other =>
                                                  circshift_finish
                                              | inl flag =>
                                                  cases flag with
                                                  | true =>
                                                      circshift_finish
                                                  | false =>
                                                      simp only [regionQueryBool, pure_bind, Bool.false_eq_true, ↓reduceIte]
                                                      rw [novemberAccessBindRun]
                                                      cases accessRun (ops.val rank) s4 with
                                                      | none => trivial
                                                      | some pair =>
                                                          rcases pair with ⟨reply, s5⟩
                                                          cases reply with
                                                          | error error =>
                                                              circshift_finish
                                                          | ok val =>
                                                              dsimp only
                                                              rw [novemberAccessBindRun]
                                                              cases accessRun (ops.fill shifts (int 0) val) s5 with
                                                              | none => trivial
                                                              | some pair =>
                                                                  rcases pair with ⟨reply, s6⟩
                                                                  cases reply with
                                                                  | error error =>
                                                                      circshift_finish
                                                                  | ok padded =>
                                                                      dsimp only
                                                                      rw [novemberAccessBindRun]
                                                                      cases accessRun (ops.shift dest [] src [] sourceAxes padded) s6 with
                                                                      | none => trivial
                                                                      | some pair =>
                                                                          rcases pair with ⟨reply, s7⟩
                                                                          cases reply with
                                                                          | error error =>
                                                                              circshift_finish
                                                                          | ok answer =>
                                                                              circshift_finish

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

theorem CircshiftGenericObservationsReasonable_proven : CircshiftGenericObservationsReasonable := by
  intro E S Dest Src Integer Rank V Output ops dest src rank shifts initial _ arity
  exact novemberCircshift E S Dest Src Integer Rank V Output ops dest src rank shifts initial arity

theorem CircshiftGenericObservations_proven : CircshiftGenericObservations :=
  novemberCircshift

end JuliaLean.Proofs.base.multidimensional.Models2Group3
