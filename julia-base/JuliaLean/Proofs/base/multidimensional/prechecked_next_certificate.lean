import JuliaLean.Proofs.base.multidimensional.partition_dispatch_contracts

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models2Group3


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

local instance novemberPrecheckedError {E S : Type} :
    MonadExceptOf Error (ConstructorObservationM E S) := constructorObservationError

private theorem novemberNativeOne : (int 1).val = 1 := rfl

local macro "prechecked_thread" : tactic => `(tactic|
  (intro k _ _ _ _ _ _ left right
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
         | succ k => simp_all))
private theorem novemberPrecheckedNext : PrecheckedSpecialNextObservations := by
  intro Extra World Parameter Range State I J Other NextI NextJ Value
    ops parameter range state world
  unfold precheckedSpecialNextGeneric observePrecheckedSpecialNextOps
  rw [observeConstructorAction_bind_run]
  cases (ops.getI state).run world with
  | none => trivial
  | some pair =>
      rcases pair with ⟨reply, w1⟩
      cases reply with
      | error error =>
          simp [ConstructorStateThread, PrecheckedSpecialNextArguments,
            novemberForallGet_cons, novemberForallGetPair_cons, novemberNativeOne,
            precheckedSpecialNextPhase, precheckedSpecialNextError,
            regionQueryBool, constructorObservationError, ExceptT.run, ExceptT.mk,
            Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind,
            Pure.pure, ExceptT.pure, StateT.pure, MonadExceptOf.throw] <;> prechecked_thread
      | ok i =>
          dsimp only
          rw [observeConstructorAction_bind_run]
          cases (ops.getJ state).run w1 with
          | none => trivial
          | some pair =>
              rcases pair with ⟨reply, w2⟩
              cases reply with
              | error error =>
                  simp [ConstructorStateThread, PrecheckedSpecialNextArguments,
                    novemberForallGet_cons, novemberForallGetPair_cons, novemberNativeOne,
                    precheckedSpecialNextPhase, precheckedSpecialNextError,
                    regionQueryBool, constructorObservationError, ExceptT.run, ExceptT.mk,
                    Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind,
                    Pure.pure, ExceptT.pure, StateT.pure, MonadExceptOf.throw] <;> prechecked_thread
              | ok j =>
                  dsimp only
                  rw [observeConstructorAction_bind_run]
                  cases (ops.less i parameter).run w2 with
                  | none => trivial
                  | some pair =>
                      rcases pair with ⟨reply, w3⟩
                      cases reply with
                      | error error =>
                          simp [ConstructorStateThread, PrecheckedSpecialNextArguments,
                            novemberForallGet_cons, novemberForallGetPair_cons, novemberNativeOne,
                            precheckedSpecialNextPhase, precheckedSpecialNextError,
                            regionQueryBool, constructorObservationError, ExceptT.run, ExceptT.mk,
                            Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind,
                            Pure.pure, ExceptT.pure, StateT.pure, MonadExceptOf.throw] <;> prechecked_thread
                      | ok test =>
                          dsimp only
                          cases test with
                          | inr other =>
                              simp [ConstructorStateThread, PrecheckedSpecialNextArguments,
                                novemberForallGet_cons, novemberForallGetPair_cons, novemberNativeOne,
                                precheckedSpecialNextPhase, precheckedSpecialNextError,
                                regionQueryBool, constructorObservationError, ExceptT.run, ExceptT.mk,
                                Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind,
                                Pure.pure, ExceptT.pure, StateT.pure, MonadExceptOf.throw] <;> prechecked_thread
                          | inl flag =>
                              cases flag with
                              | false =>
                                  simp only [regionQueryBool, pure_bind, Bool.false_eq_true, if_false, bind_assoc]
                                  rw [observeConstructorAction_bind_run]
                                  cases (ops.addJ j (int 1)).run w3 with
                                  | none => trivial
                                  | some pair =>
                                      rcases pair with ⟨reply, w4⟩
                                      cases reply with
                                      | error error =>
                                          simp [ConstructorStateThread, PrecheckedSpecialNextArguments,
                                            novemberForallGet_cons, novemberForallGetPair_cons, novemberNativeOne,
                                            precheckedSpecialNextPhase, precheckedSpecialNextError,
                                            regionQueryBool, constructorObservationError, ExceptT.run, ExceptT.mk,
                                            Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind,
                                            Pure.pure, ExceptT.pure, StateT.pure, MonadExceptOf.throw] <;> prechecked_thread
                                      | ok nextJ =>
                                          dsimp only
                                          rw [observeConstructorAction_bind_run]
                                          cases (ops.constructRight parameter (int 1) nextJ).run w4 with
                                          | none => trivial
                                          | some pair =>
                                              rcases pair with ⟨reply, w5⟩
                                              cases reply with
                                              | error error =>
                                                  simp [ConstructorStateThread, PrecheckedSpecialNextArguments,
                                                    novemberForallGet_cons, novemberForallGetPair_cons, novemberNativeOne,
                                                    precheckedSpecialNextPhase, precheckedSpecialNextError,
                                                    regionQueryBool, constructorObservationError, ExceptT.run, ExceptT.mk,
                                                    Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind,
                                                    Pure.pure, ExceptT.pure, StateT.pure, MonadExceptOf.throw] <;> prechecked_thread
                                              | ok value =>
                                                  simp [ConstructorStateThread, PrecheckedSpecialNextArguments,
                                                    novemberForallGet_cons, novemberForallGetPair_cons, novemberNativeOne,
                                                    precheckedSpecialNextPhase, precheckedSpecialNextError,
                                                    regionQueryBool, constructorObservationError, ExceptT.run, ExceptT.mk,
                                                    Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind,
                                                    Pure.pure, ExceptT.pure, StateT.pure, MonadExceptOf.throw] <;> prechecked_thread
                              | true =>
                                  simp only [regionQueryBool, pure_bind, ↓reduceIte, bind_assoc]
                                  rw [observeConstructorAction_bind_run]
                                  cases (ops.addI i (int 1)).run w3 with
                                  | none => trivial
                                  | some pair =>
                                      rcases pair with ⟨reply, w4⟩
                                      cases reply with
                                      | error error =>
                                          simp [ConstructorStateThread, PrecheckedSpecialNextArguments,
                                            novemberForallGet_cons, novemberForallGetPair_cons, novemberNativeOne,
                                            precheckedSpecialNextPhase, precheckedSpecialNextError,
                                            regionQueryBool, constructorObservationError, ExceptT.run, ExceptT.mk,
                                            Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind,
                                            Pure.pure, ExceptT.pure, StateT.pure, MonadExceptOf.throw] <;> prechecked_thread
                                      | ok nextI =>
                                          dsimp only
                                          rw [observeConstructorAction_bind_run]
                                          cases (ops.constructLeft parameter nextI j).run w4 with
                                          | none => trivial
                                          | some pair =>
                                              rcases pair with ⟨reply, w5⟩
                                              cases reply with
                                              | error error =>
                                                  simp [ConstructorStateThread, PrecheckedSpecialNextArguments,
                                                    novemberForallGet_cons, novemberForallGetPair_cons, novemberNativeOne,
                                                    precheckedSpecialNextPhase, precheckedSpecialNextError,
                                                    regionQueryBool, constructorObservationError, ExceptT.run, ExceptT.mk,
                                                    Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind,
                                                    Pure.pure, ExceptT.pure, StateT.pure, MonadExceptOf.throw] <;> prechecked_thread
                                              | ok value =>
                                                  simp [ConstructorStateThread, PrecheckedSpecialNextArguments,
                                                    novemberForallGet_cons, novemberForallGetPair_cons, novemberNativeOne,
                                                    precheckedSpecialNextPhase, precheckedSpecialNextError,
                                                    regionQueryBool, constructorObservationError, ExceptT.run, ExceptT.mk,
                                                    Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind,
                                                    Pure.pure, ExceptT.pure, StateT.pure, MonadExceptOf.throw] <;> prechecked_thread

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
attribute [local instance] novemberPrecheckedError

theorem PrecheckedSpecialNextObservationsReasonable_proven :
    PrecheckedSpecialNextObservationsReasonable := by
  exact novemberPrecheckedNext

theorem PrecheckedSpecialNextObservations_proven : PrecheckedSpecialNextObservations :=
  novemberPrecheckedNext

end JuliaLean.Proofs.base.multidimensional.Models2Group3
