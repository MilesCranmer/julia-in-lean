import JuliaLean.Proofs.base.multidimensional.partition_dispatch_contracts

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.Reasonable

private def novemberReasonableCI (xs : CI) : Prop :=
  ReasonableInt (xs.length : Int) ∧ ∀ x ∈ xs, ReasonableJInt x

end JuliaLean.Proofs.base.multidimensional.Models2Group3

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

private theorem novemberNativeOne : (int 1).val = 1 := rfl

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

attribute [local instance] partitionObservationError

private def novemberErases {E S Event A : Type}
    (observed : ConstructorObservationM E (S × List (S × S × Event)) A)
    (plain : ConstructorObservationM E S A) : Prop :=
  ∀ state records,
    (observed.run (state, records)).map (fun (reply, (final, _)) => (reply, final)) =
      plain.run state

private theorem novemberErasePure {E S Event A : Type} (value : A) :
    novemberErases (E := E) (S := S) (Event := Event) (pure value) (pure value) := by
  intro state records
  rfl

private theorem novemberEraseThrow {E S Event A : Type} (error : Error) :
    novemberErases (E := E) (S := S) (Event := Event) (A := A)
      (throw error) (throw error) := by
  intro state records
  rfl

private theorem novemberEraseObserve {E S Event A : Type}
    (action : ConstructorObservationM E S A) (event : Except (Sum Error E) A → Event) :
    novemberErases (observeConstructorAction action event) action := by
  intro state records
  rw [observeConstructorAction_run]
  cases action.run state with
  | none => rfl
  | some pair => cases pair; rfl

private theorem partitionBindRun {E S A B : Type}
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

private theorem novemberEraseBind {E S Event A B : Type}
    (observed : ConstructorObservationM E (S × List (S × S × Event)) A)
    (plain : ConstructorObservationM E S A)
    (observedNext : A → ConstructorObservationM E (S × List (S × S × Event)) B)
    (plainNext : A → ConstructorObservationM E S B)
    (first : novemberErases observed plain)
    (next : ∀ value, novemberErases (observedNext value) (plainNext value)) :
    novemberErases (Bind.bind observed observedNext) (Bind.bind plain plainNext) := by
  intro state records
  have initial := first state records
  rw [partitionBindRun, partitionBindRun]
  cases actual : observed.run (state, records) with
  | none =>
      have unobserved : plain.run state = none := by
        simpa only [actual, Option.map_none] using initial.symm
      simp only [unobserved]
      rfl
  | some pair =>
      rcases pair with ⟨reply, final, history⟩
      have unobserved : plain.run state = some (reply, final) := by
        simpa only [actual, Option.map_some] using initial.symm
      simp only [unobserved]
      cases reply with
      | error error => rfl
      | ok value => exact next value final history

private theorem novemberEraseQueryBool {E S Event Other : Type} (value : Sum Bool Other) :
    novemberErases (E := E) (S := S) (Event := Event)
      (regionQueryBool value) (regionQueryBool value) := by
  cases value with
  | inl boolean => exact novemberErasePure boolean
  | inr other => exact novemberEraseThrow .typeError

private theorem partitionIfBind {m : Type → Type} [Monad m] [LawfulMonad m] {A B : Type}
    (condition : Prop) [Decidable condition]
    (value : A) (action : m A) (next : A → m B) :
    (if condition then pure value >>= next else action >>= next) =
      ((if condition then pure value else action) >>= next) := by
  split <;> simp_all only [ite_true, ite_false, pure_bind]

private theorem novemberPartitionIndexedErase {E S A O V D C H X : Type}
    (ops : PartitionSkipIndexedOps (ConstructorObservationM E S) A O V D C H X)
    (axis : A) (outer : O) (fl fr : V) (i : I64) (index : CI) :
    novemberErases
      (partitionSkipIndexed (observePartitionIndexed ops) axis outer fl fr i index)
      (partitionSkipIndexed ops axis outer fl fr i index) := by
  unfold partitionSkipIndexed observePartitionIndexed observePartitionArithmetic
  dsimp only
  rw [partitionIfBind, partitionIfBind]
  apply novemberEraseBind
  · cases condition : JuliaLean.base.int.eqSame i (int 1) with
    | false =>
        simp only [condition, Bool.false_eq_true, ↓reduceIte]
        exact novemberEraseObserve _ _
    | true =>
        simp only [condition, ↓reduceIte]
        exact novemberErasePure fl
  · intro left
    apply novemberEraseBind
    · exact novemberEraseObserve _ _
    · intro count
      apply novemberEraseBind
      · exact novemberEraseObserve _ _
      · intro reply
        apply novemberEraseBind
        · exact novemberEraseQueryBool reply
        · intro ending
          rw [partitionIfBind, partitionIfBind]
          apply novemberEraseBind
          · cases ending with
            | false => exact novemberEraseObserve _ _
            | true => exact novemberErasePure fr
          · intro right
            apply novemberEraseBind
            · exact novemberEraseObserve _ _
            · intro origin
              apply novemberEraseBind
              · exact novemberEraseObserve _ _
              · intro skipped
                apply novemberEraseBind
                · exact novemberEraseObserve _ _
                · intro width
                  apply novemberEraseBind
                  · exact novemberEraseObserve _ _
                  · intro count
                    exact novemberErasePure (skipped, count, index)

private theorem partitionThreadCons {S Event : Type}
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

local macro "finish_partition_trace" : tactic => `(tactic|
  (simp [PartitionSkipCommon, novemberForallGet_cons, novemberForallGetPair_cons,
      partitionSkipEventError, partitionSkipNonBool, novemberNativeOne, regionQueryBool,
      partitionObservationError, constructorObservationError, ExceptT.run, ExceptT.mk, Bind.bind,
      ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind,
      Pure.pure, ExceptT.pure, StateT.pure, MonadExceptOf.throw]
   all_goals
     repeat' first
     | apply partitionThreadCons
     | simp [ConstructorStateThread]))

private theorem novemberPartitionIndexedTrace {E S A O V D C H X : Type}
    (ops : PartitionSkipIndexedOps (ConstructorObservationM E S) A O V D C H X)
    (axis : A) (outer : O) (fl fr : V) (i : I64) (index : CI) (initial : S) :
    match (partitionSkipIndexed (observePartitionIndexed ops) axis outer fl fr i index).run (initial, []) with
    | none => True
    | some (result, (final, records)) =>
        PartitionSkipCommon axis outer initial final 8 records result ∧
        (∀ answer, result = .ok answer →
          PartitionIndexedSuccess axis outer fl fr i index
            (records.map (fun record => record.2.2)) answer) := by
  unfold partitionSkipIndexed observePartitionIndexed observePartitionArithmetic
  by_cases beginning : i.val = 1
  · simp only [Models1Group5.Topic9.scalar7_eqSame, novemberNativeOne,
      beginning, decide_true, ↓reduceIte, pure_bind]
    rw [observeConstructorAction_bind_run]
    cases (ops.length outer).run initial with
    | none => trivial
    | some pair =>
        rcases pair with ⟨reply, afterLength⟩
        cases reply with
        | error error =>
            finish_partition_trace
        | ok outerCount =>
            dsimp only
            rw [observeConstructorAction_bind_run]
            cases (ops.equal i outerCount).run afterLength with
            | none => trivial
            | some pair =>
                rcases pair with ⟨reply, afterEqual⟩
                cases reply with
                | error error =>
                    finish_partition_trace
                | ok comparison =>
                    dsimp only
                    cases comparison with
                    | inr other =>
                        finish_partition_trace
                    | inl ending =>
                        cases ending with
                        | false =>
                            simp only [regionQueryBool, pure_bind, Bool.false_eq_true, ↓reduceIte, bind_assoc]
                            rw [observeConstructorAction_bind_run]
                            cases (ops.arithmetic.last axis).run afterEqual with
                            | none => trivial
                            | some pair =>
                                rcases pair with ⟨reply, afterRight⟩
                                cases reply with
                                | error error =>
                                    finish_partition_trace
                                | ok right =>
                                    dsimp only
                                    rw [observeConstructorAction_bind_run]
                                    cases (ops.arithmetic.first axis).run afterRight with
                                    | none => trivial
                                    | some pair =>
                                        rcases pair with ⟨reply, afterOrigin⟩
                                        cases reply with
                                        | error error =>
                                            finish_partition_trace
                                        | ok origin =>
                                            dsimp only
                                            rw [observeConstructorAction_bind_run]
                                            cases (ops.arithmetic.subtract fl origin).run afterOrigin with
                                            | none => trivial
                                            | some pair =>
                                                rcases pair with ⟨reply, afterSkipped⟩
                                                cases reply with
                                                | error error =>
                                                    finish_partition_trace
                                                | ok skipped =>
                                                    dsimp only
                                                    rw [observeConstructorAction_bind_run]
                                                    cases (ops.arithmetic.subtract right fl).run afterSkipped with
                                                    | none => trivial
                                                    | some pair =>
                                                        rcases pair with ⟨reply, afterWidth⟩
                                                        cases reply with
                                                        | error error =>
                                                            finish_partition_trace
                                                        | ok width =>
                                                            dsimp only
                                                            rw [observeConstructorAction_bind_run]
                                                            cases (ops.arithmetic.add width (int 1)).run afterWidth with
                                                            | none => trivial
                                                            | some pair =>
                                                                rcases pair with ⟨reply, afterCount⟩
                                                                cases reply with
                                                                | error error =>
                                                                    finish_partition_trace
                                                                | ok count =>
                                                                    dsimp only
                                                                    constructor
                                                                    ·
                                                                      finish_partition_trace
                                                                    · intro answer equal
                                                                      have same : (skipped, count, index) = answer := Except.ok.inj equal
                                                                      subst answer
                                                                      refine ⟨rfl, fl, right, origin, outerCount, false, width, ?_, ?_, ?_⟩ <;>
                                                                        simp [beginning]
                        | true =>
                            simp only [regionQueryBool, pure_bind, Bool.false_eq_true, ↓reduceIte, bind_assoc]
                            rw [observeConstructorAction_bind_run]
                            cases (ops.arithmetic.first axis).run afterEqual with
                            | none => trivial
                            | some pair =>
                                rcases pair with ⟨reply, afterOrigin⟩
                                cases reply with
                                | error error =>
                                    finish_partition_trace
                                | ok origin =>
                                    dsimp only
                                    rw [observeConstructorAction_bind_run]
                                    cases (ops.arithmetic.subtract fl origin).run afterOrigin with
                                    | none => trivial
                                    | some pair =>
                                        rcases pair with ⟨reply, afterSkipped⟩
                                        cases reply with
                                        | error error =>
                                            finish_partition_trace
                                        | ok skipped =>
                                            dsimp only
                                            rw [observeConstructorAction_bind_run]
                                            cases (ops.arithmetic.subtract fr fl).run afterSkipped with
                                            | none => trivial
                                            | some pair =>
                                                rcases pair with ⟨reply, afterWidth⟩
                                                cases reply with
                                                | error error =>
                                                    finish_partition_trace
                                                | ok width =>
                                                    dsimp only
                                                    rw [observeConstructorAction_bind_run]
                                                    cases (ops.arithmetic.add width (int 1)).run afterWidth with
                                                    | none => trivial
                                                    | some pair =>
                                                        rcases pair with ⟨reply, afterCount⟩
                                                        cases reply with
                                                        | error error =>
                                                            finish_partition_trace
                                                        | ok count =>
                                                            dsimp only
                                                            constructor
                                                            ·
                                                              finish_partition_trace
                                                            · intro answer equal
                                                              have same : (skipped, count, index) = answer := Except.ok.inj equal
                                                              subst answer
                                                              refine ⟨rfl, fl, fr, origin, outerCount, true, width, ?_, ?_, ?_⟩ <;>
                                                                simp [beginning]
  · simp only [Models1Group5.Topic9.scalar7_eqSame, novemberNativeOne,
        beginning, decide_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
    rw [observeConstructorAction_bind_run]
    cases (ops.arithmetic.first axis).run initial with
    | none => trivial
    | some pair =>
        rcases pair with ⟨reply, afterLeft⟩
        cases reply with
        | error error =>
            finish_partition_trace
        | ok left =>
            dsimp only
            rw [observeConstructorAction_bind_run]
            cases (ops.length outer).run afterLeft with
            | none => trivial
            | some pair =>
                rcases pair with ⟨reply, afterLength⟩
                cases reply with
                | error error =>
                    finish_partition_trace
                | ok outerCount =>
                    dsimp only
                    rw [observeConstructorAction_bind_run]
                    cases (ops.equal i outerCount).run afterLength with
                    | none => trivial
                    | some pair =>
                        rcases pair with ⟨reply, afterEqual⟩
                        cases reply with
                        | error error =>
                            finish_partition_trace
                        | ok comparison =>
                            dsimp only
                            cases comparison with
                            | inr other =>
                                finish_partition_trace
                            | inl ending =>
                                cases ending with
                                | false =>
                                    simp only [regionQueryBool, pure_bind, Bool.false_eq_true, ↓reduceIte, bind_assoc]
                                    rw [observeConstructorAction_bind_run]
                                    cases (ops.arithmetic.last axis).run afterEqual with
                                    | none => trivial
                                    | some pair =>
                                        rcases pair with ⟨reply, afterRight⟩
                                        cases reply with
                                        | error error =>
                                            finish_partition_trace
                                        | ok right =>
                                            dsimp only
                                            rw [observeConstructorAction_bind_run]
                                            cases (ops.arithmetic.first axis).run afterRight with
                                            | none => trivial
                                            | some pair =>
                                                rcases pair with ⟨reply, afterOrigin⟩
                                                cases reply with
                                                | error error =>
                                                    finish_partition_trace
                                                | ok origin =>
                                                    dsimp only
                                                    rw [observeConstructorAction_bind_run]
                                                    cases (ops.arithmetic.subtract left origin).run afterOrigin with
                                                    | none => trivial
                                                    | some pair =>
                                                        rcases pair with ⟨reply, afterSkipped⟩
                                                        cases reply with
                                                        | error error =>
                                                            finish_partition_trace
                                                        | ok skipped =>
                                                            dsimp only
                                                            rw [observeConstructorAction_bind_run]
                                                            cases (ops.arithmetic.subtract right left).run afterSkipped with
                                                            | none => trivial
                                                            | some pair =>
                                                                rcases pair with ⟨reply, afterWidth⟩
                                                                cases reply with
                                                                | error error =>
                                                                    finish_partition_trace
                                                                | ok width =>
                                                                    dsimp only
                                                                    rw [observeConstructorAction_bind_run]
                                                                    cases (ops.arithmetic.add width (int 1)).run afterWidth with
                                                                    | none => trivial
                                                                    | some pair =>
                                                                        rcases pair with ⟨reply, afterCount⟩
                                                                        cases reply with
                                                                        | error error =>
                                                                            finish_partition_trace
                                                                        | ok count =>
                                                                            dsimp only
                                                                            constructor
                                                                            ·
                                                                              finish_partition_trace
                                                                            · intro answer equal
                                                                              have same : (skipped, count, index) = answer := Except.ok.inj equal
                                                                              subst answer
                                                                              refine ⟨rfl, left, right, origin, outerCount, false, width, ?_, ?_, ?_⟩ <;>
                                                                                simp [beginning]
                                | true =>
                                    simp only [regionQueryBool, pure_bind, Bool.false_eq_true, ↓reduceIte, bind_assoc]
                                    rw [observeConstructorAction_bind_run]
                                    cases (ops.arithmetic.first axis).run afterEqual with
                                    | none => trivial
                                    | some pair =>
                                        rcases pair with ⟨reply, afterOrigin⟩
                                        cases reply with
                                        | error error =>
                                            finish_partition_trace
                                        | ok origin =>
                                            dsimp only
                                            rw [observeConstructorAction_bind_run]
                                            cases (ops.arithmetic.subtract left origin).run afterOrigin with
                                            | none => trivial
                                            | some pair =>
                                                rcases pair with ⟨reply, afterSkipped⟩
                                                cases reply with
                                                | error error =>
                                                    finish_partition_trace
                                                | ok skipped =>
                                                    dsimp only
                                                    rw [observeConstructorAction_bind_run]
                                                    cases (ops.arithmetic.subtract fr left).run afterSkipped with
                                                    | none => trivial
                                                    | some pair =>
                                                        rcases pair with ⟨reply, afterWidth⟩
                                                        cases reply with
                                                        | error error =>
                                                            finish_partition_trace
                                                        | ok width =>
                                                            dsimp only
                                                            rw [observeConstructorAction_bind_run]
                                                            cases (ops.arithmetic.add width (int 1)).run afterWidth with
                                                            | none => trivial
                                                            | some pair =>
                                                                rcases pair with ⟨reply, afterCount⟩
                                                                cases reply with
                                                                | error error =>
                                                                    finish_partition_trace
                                                                | ok count =>
                                                                    dsimp only
                                                                    constructor
                                                                    ·
                                                                      finish_partition_trace
                                                                    · intro answer equal
                                                                      have same : (skipped, count, index) = answer := Except.ok.inj equal
                                                                      subst answer
                                                                      refine ⟨rfl, left, fr, origin, outerCount, true, width, ?_, ?_, ?_⟩ <;>
                                                                        simp [beginning]
private theorem novemberPartitionIndexedProtocol : PartitionIndexedObservations := by
  intro E S A O V D C H X ops axis outer fl fr i index initial _
  exact ⟨novemberPartitionIndexedErase ops axis outer fl fr i index initial [],
    novemberPartitionIndexedTrace ops axis outer fl fr i index initial⟩

private theorem novemberPartitionCartesianErase {E S A O V D C H X : Type}
    (ops : PartitionSkipCartesianOps (ConstructorObservationM E S) A O V D C H X)
    (axis : A) (outer : O) (fl fr : V) (coordinate : I64) :
    novemberErases
      (partitionSkipCartesian (observePartitionCartesian ops) axis outer fl fr coordinate)
      (partitionSkipCartesian ops axis outer fl fr coordinate) := by
  unfold partitionSkipCartesian observePartitionCartesian observePartitionArithmetic
  dsimp only
  apply novemberEraseBind
  · exact novemberEraseObserve _ _
  · intro first
    apply novemberEraseBind
    · exact novemberEraseObserve _ _
    · intro reply
      apply novemberEraseBind
      · exact novemberEraseQueryBool reply
      · intro starting
        rw [partitionIfBind, partitionIfBind]
        apply novemberEraseBind
        · cases starting with
          | false => exact novemberEraseObserve _ _
          | true => exact novemberErasePure fl
        · intro left
          apply novemberEraseBind
          · exact novemberEraseObserve _ _
          · intro last
            apply novemberEraseBind
            · exact novemberEraseObserve _ _
            · intro reply
              apply novemberEraseBind
              · exact novemberEraseQueryBool reply
              · intro ending
                rw [partitionIfBind, partitionIfBind]
                apply novemberEraseBind
                · cases ending with
                  | false => exact novemberEraseObserve _ _
                  | true => exact novemberErasePure fr
                · intro right
                  apply novemberEraseBind
                  · exact novemberEraseObserve _ _
                  · intro origin
                    apply novemberEraseBind
                    · exact novemberEraseObserve _ _
                    · intro skipped
                      apply novemberEraseBind
                      · exact novemberEraseObserve _ _
                      · intro width
                        apply novemberEraseBind
                        · exact novemberEraseObserve _ _
                        · intro count
                          exact novemberErasePure (skipped, count, [coordinate])

private theorem partitionCartesianFirstDifferent {E S A O V D C H X : Type}
    (ops : PartitionSkipCartesianOps (ConstructorObservationM E S) A O V D C H X)
    (axis : A) (outer : O) (fl fr : V) (coordinate : I64) (initial afterOuterFirst afterFirstEqual : S)
    (outerFirst : H)
    (firstRun : (ops.first outer).run initial = some (.ok outerFirst, afterOuterFirst))
    (compareRun : (ops.equal [coordinate] outerFirst).run afterOuterFirst =
      some (.ok (.inl false), afterFirstEqual)) :
    match (partitionSkipCartesian (observePartitionCartesian ops) axis outer fl fr coordinate).run (initial, []) with
    | none => True
    | some (result, (final, records)) =>
        PartitionSkipCommon axis outer initial final 10 records result ∧
        (∀ answer, result = .ok answer →
          PartitionCartesianSuccess axis outer fl fr coordinate
            (records.map (fun record => record.2.2)) answer) := by
  unfold partitionSkipCartesian observePartitionCartesian observePartitionArithmetic
  dsimp only
  rw [observeConstructorAction_bind_run]
  rw [firstRun]
  dsimp only
  rw [observeConstructorAction_bind_run, compareRun]
  dsimp only
  simp only [regionQueryBool, pure_bind, Bool.false_eq_true, ↓reduceIte, bind_assoc]
  rw [observeConstructorAction_bind_run]
  cases (ops.arithmetic.first axis).run afterFirstEqual with
  | none => trivial
  | some pair =>
      rcases pair with ⟨reply, afterLeft⟩
      cases reply with
      | error error =>
          finish_partition_trace
      | ok left =>
          dsimp only
          rw [observeConstructorAction_bind_run]
          cases (ops.last outer).run afterLeft with
          | none => trivial
          | some pair =>
              rcases pair with ⟨reply, afterOuterLast⟩
              cases reply with
              | error error =>
                  finish_partition_trace
              | ok outerLast =>
                  dsimp only
                  rw [observeConstructorAction_bind_run]
                  cases (ops.equal [coordinate] outerLast).run afterOuterLast with
                  | none => trivial
                  | some pair =>
                      rcases pair with ⟨reply, afterLastEqual⟩
                      cases reply with
                      | error error =>
                          finish_partition_trace
                      | ok comparison =>
                          dsimp only
                          cases comparison with
                          | inr other =>
                              finish_partition_trace
                          | inl ending =>
                              cases ending with
                              | false =>
                                  simp only [regionQueryBool, pure_bind, Bool.false_eq_true, ↓reduceIte, bind_assoc]
                                  rw [observeConstructorAction_bind_run]
                                  cases (ops.arithmetic.last axis).run afterLastEqual with
                                  | none => trivial
                                  | some pair =>
                                      rcases pair with ⟨reply, afterRight⟩
                                      cases reply with
                                      | error error =>
                                          finish_partition_trace
                                      | ok right =>
                                          dsimp only
                                          rw [observeConstructorAction_bind_run]
                                          cases (ops.arithmetic.first axis).run afterRight with
                                          | none => trivial
                                          | some pair =>
                                              rcases pair with ⟨reply, afterOrigin⟩
                                              cases reply with
                                              | error error =>
                                                  finish_partition_trace
                                              | ok origin =>
                                                  dsimp only
                                                  rw [observeConstructorAction_bind_run]
                                                  cases (ops.arithmetic.subtract left origin).run afterOrigin with
                                                  | none => trivial
                                                  | some pair =>
                                                      rcases pair with ⟨reply, afterSkipped⟩
                                                      cases reply with
                                                      | error error =>
                                                          finish_partition_trace
                                                      | ok skipped =>
                                                          dsimp only
                                                          rw [observeConstructorAction_bind_run]
                                                          cases (ops.arithmetic.subtract right left).run afterSkipped with
                                                          | none => trivial
                                                          | some pair =>
                                                              rcases pair with ⟨reply, afterWidth⟩
                                                              cases reply with
                                                              | error error =>
                                                                  finish_partition_trace
                                                              | ok width =>
                                                                  dsimp only
                                                                  rw [observeConstructorAction_bind_run]
                                                                  cases (ops.arithmetic.add width (int 1)).run afterWidth with
                                                                  | none => trivial
                                                                  | some pair =>
                                                                      rcases pair with ⟨reply, afterCount⟩
                                                                      cases reply with
                                                                      | error error =>
                                                                          finish_partition_trace
                                                                      | ok count =>
                                                                          dsimp only
                                                                          constructor
                                                                          ·
                                                                            finish_partition_trace
                                                                          · intro answer equal
                                                                            have same : (skipped, count, [coordinate]) = answer := Except.ok.inj equal
                                                                            subst answer
                                                                            refine ⟨rfl, left, right, origin, outerFirst, outerLast, false, false, width, ?_, ?_, ?_⟩ <;>
                                                                              simp
                              | true =>
                                  simp only [regionQueryBool, pure_bind, Bool.false_eq_true, ↓reduceIte, bind_assoc]
                                  rw [observeConstructorAction_bind_run]
                                  cases (ops.arithmetic.first axis).run afterLastEqual with
                                  | none => trivial
                                  | some pair =>
                                      rcases pair with ⟨reply, afterOrigin⟩
                                      cases reply with
                                      | error error =>
                                          finish_partition_trace
                                      | ok origin =>
                                          dsimp only
                                          rw [observeConstructorAction_bind_run]
                                          cases (ops.arithmetic.subtract left origin).run afterOrigin with
                                          | none => trivial
                                          | some pair =>
                                              rcases pair with ⟨reply, afterSkipped⟩
                                              cases reply with
                                              | error error =>
                                                  finish_partition_trace
                                              | ok skipped =>
                                                  dsimp only
                                                  rw [observeConstructorAction_bind_run]
                                                  cases (ops.arithmetic.subtract fr left).run afterSkipped with
                                                  | none => trivial
                                                  | some pair =>
                                                      rcases pair with ⟨reply, afterWidth⟩
                                                      cases reply with
                                                      | error error =>
                                                          finish_partition_trace
                                                      | ok width =>
                                                          dsimp only
                                                          rw [observeConstructorAction_bind_run]
                                                          cases (ops.arithmetic.add width (int 1)).run afterWidth with
                                                          | none => trivial
                                                          | some pair =>
                                                              rcases pair with ⟨reply, afterCount⟩
                                                              cases reply with
                                                              | error error =>
                                                                  finish_partition_trace
                                                              | ok count =>
                                                                  dsimp only
                                                                  constructor
                                                                  ·
                                                                    finish_partition_trace
                                                                  · intro answer equal
                                                                    have same : (skipped, count, [coordinate]) = answer := Except.ok.inj equal
                                                                    subst answer
                                                                    refine ⟨rfl, left, fr, origin, outerFirst, outerLast, false, true, width, ?_, ?_, ?_⟩ <;>
                                                                      simp

private theorem partitionCartesianFirstEqual {E S A O V D C H X : Type}
    (ops : PartitionSkipCartesianOps (ConstructorObservationM E S) A O V D C H X)
    (axis : A) (outer : O) (fl fr : V) (coordinate : I64) (initial afterOuterFirst afterFirstEqual : S)
    (outerFirst : H)
    (firstRun : (ops.first outer).run initial = some (.ok outerFirst, afterOuterFirst))
    (compareRun : (ops.equal [coordinate] outerFirst).run afterOuterFirst =
      some (.ok (.inl true), afterFirstEqual)) :
    match (partitionSkipCartesian (observePartitionCartesian ops) axis outer fl fr coordinate).run (initial, []) with
    | none => True
    | some (result, (final, records)) =>
        PartitionSkipCommon axis outer initial final 10 records result ∧
        (∀ answer, result = .ok answer →
          PartitionCartesianSuccess axis outer fl fr coordinate
            (records.map (fun record => record.2.2)) answer) := by
  unfold partitionSkipCartesian observePartitionCartesian observePartitionArithmetic
  dsimp only
  rw [observeConstructorAction_bind_run]
  rw [firstRun]
  dsimp only
  rw [observeConstructorAction_bind_run, compareRun]
  dsimp only
  simp only [regionQueryBool, pure_bind, Bool.false_eq_true, ↓reduceIte, bind_assoc]
  rw [observeConstructorAction_bind_run]
  cases (ops.last outer).run afterFirstEqual with
  | none => trivial
  | some pair =>
      rcases pair with ⟨reply, afterOuterLast⟩
      cases reply with
      | error error =>
          finish_partition_trace
      | ok outerLast =>
          dsimp only
          rw [observeConstructorAction_bind_run]
          cases (ops.equal [coordinate] outerLast).run afterOuterLast with
          | none => trivial
          | some pair =>
              rcases pair with ⟨reply, afterLastEqual⟩
              cases reply with
              | error error =>
                  finish_partition_trace
              | ok comparison =>
                  dsimp only
                  cases comparison with
                  | inr other =>
                      finish_partition_trace
                  | inl ending =>
                      cases ending with
                      | false =>
                          simp only [regionQueryBool, pure_bind, Bool.false_eq_true, ↓reduceIte, bind_assoc]
                          rw [observeConstructorAction_bind_run]
                          cases (ops.arithmetic.last axis).run afterLastEqual with
                          | none => trivial
                          | some pair =>
                              rcases pair with ⟨reply, afterRight⟩
                              cases reply with
                              | error error =>
                                  finish_partition_trace
                              | ok right =>
                                  dsimp only
                                  rw [observeConstructorAction_bind_run]
                                  cases (ops.arithmetic.first axis).run afterRight with
                                  | none => trivial
                                  | some pair =>
                                      rcases pair with ⟨reply, afterOrigin⟩
                                      cases reply with
                                      | error error =>
                                          finish_partition_trace
                                      | ok origin =>
                                          dsimp only
                                          rw [observeConstructorAction_bind_run]
                                          cases (ops.arithmetic.subtract fl origin).run afterOrigin with
                                          | none => trivial
                                          | some pair =>
                                              rcases pair with ⟨reply, afterSkipped⟩
                                              cases reply with
                                              | error error =>
                                                  finish_partition_trace
                                              | ok skipped =>
                                                  dsimp only
                                                  rw [observeConstructorAction_bind_run]
                                                  cases (ops.arithmetic.subtract right fl).run afterSkipped with
                                                  | none => trivial
                                                  | some pair =>
                                                      rcases pair with ⟨reply, afterWidth⟩
                                                      cases reply with
                                                      | error error =>
                                                          finish_partition_trace
                                                      | ok width =>
                                                          dsimp only
                                                          rw [observeConstructorAction_bind_run]
                                                          cases (ops.arithmetic.add width (int 1)).run afterWidth with
                                                          | none => trivial
                                                          | some pair =>
                                                              rcases pair with ⟨reply, afterCount⟩
                                                              cases reply with
                                                              | error error =>
                                                                  finish_partition_trace
                                                              | ok count =>
                                                                  dsimp only
                                                                  constructor
                                                                  ·
                                                                    finish_partition_trace
                                                                  · intro answer equal
                                                                    have same : (skipped, count, [coordinate]) = answer := Except.ok.inj equal
                                                                    subst answer
                                                                    refine ⟨rfl, fl, right, origin, outerFirst, outerLast, true, false, width, ?_, ?_, ?_⟩ <;>
                                                                      simp
                      | true =>
                          simp only [regionQueryBool, pure_bind, Bool.false_eq_true, ↓reduceIte, bind_assoc]
                          rw [observeConstructorAction_bind_run]
                          cases (ops.arithmetic.first axis).run afterLastEqual with
                          | none => trivial
                          | some pair =>
                              rcases pair with ⟨reply, afterOrigin⟩
                              cases reply with
                              | error error =>
                                  finish_partition_trace
                              | ok origin =>
                                  dsimp only
                                  rw [observeConstructorAction_bind_run]
                                  cases (ops.arithmetic.subtract fl origin).run afterOrigin with
                                  | none => trivial
                                  | some pair =>
                                      rcases pair with ⟨reply, afterSkipped⟩
                                      cases reply with
                                      | error error =>
                                          finish_partition_trace
                                      | ok skipped =>
                                          dsimp only
                                          rw [observeConstructorAction_bind_run]
                                          cases (ops.arithmetic.subtract fr fl).run afterSkipped with
                                          | none => trivial
                                          | some pair =>
                                              rcases pair with ⟨reply, afterWidth⟩
                                              cases reply with
                                              | error error =>
                                                  finish_partition_trace
                                              | ok width =>
                                                  dsimp only
                                                  rw [observeConstructorAction_bind_run]
                                                  cases (ops.arithmetic.add width (int 1)).run afterWidth with
                                                  | none => trivial
                                                  | some pair =>
                                                      rcases pair with ⟨reply, afterCount⟩
                                                      cases reply with
                                                      | error error =>
                                                          finish_partition_trace
                                                      | ok count =>
                                                          dsimp only
                                                          constructor
                                                          ·
                                                            finish_partition_trace
                                                          · intro answer equal
                                                            have same : (skipped, count, [coordinate]) = answer := Except.ok.inj equal
                                                            subst answer
                                                            refine ⟨rfl, fl, fr, origin, outerFirst, outerLast, true, true, width, ?_, ?_, ?_⟩ <;>
                                                              simp

private theorem novemberPartitionCartesianTrace {E S A O V D C H X : Type}
    (ops : PartitionSkipCartesianOps (ConstructorObservationM E S) A O V D C H X)
    (axis : A) (outer : O) (fl fr : V) (coordinate : I64) (initial : S) :
    match (partitionSkipCartesian (observePartitionCartesian ops) axis outer fl fr coordinate).run (initial, []) with
    | none => True
    | some (result, (final, records)) =>
        PartitionSkipCommon axis outer initial final 10 records result ∧
        (∀ answer, result = .ok answer →
          PartitionCartesianSuccess axis outer fl fr coordinate
            (records.map (fun record => record.2.2)) answer) := by
  unfold partitionSkipCartesian observePartitionCartesian observePartitionArithmetic
  dsimp only
  rw [observeConstructorAction_bind_run]
  cases firstRun : (ops.first outer).run initial with
  | none => trivial
  | some pair =>
      rcases pair with ⟨reply, afterOuterFirst⟩
      cases reply with
      | error error =>
          finish_partition_trace
      | ok outerFirst =>
          dsimp only
          rw [observeConstructorAction_bind_run]
          cases compareRun : (ops.equal [coordinate] outerFirst).run afterOuterFirst with
          | none => trivial
          | some pair =>
              rcases pair with ⟨reply, afterFirstEqual⟩
              cases reply with
              | error error =>
                  finish_partition_trace
              | ok comparison =>
                  dsimp only
                  cases comparison with
                  | inr other =>
                      finish_partition_trace
                  | inl starting =>
                      cases starting with
                      | false =>
                          have finished := partitionCartesianFirstDifferent ops axis outer fl fr coordinate
                            initial afterOuterFirst afterFirstEqual outerFirst firstRun compareRun
                          unfold partitionSkipCartesian observePartitionCartesian observePartitionArithmetic at finished
                          dsimp only at finished
                          rw [observeConstructorAction_bind_run, firstRun] at finished
                          dsimp only at finished
                          rw [observeConstructorAction_bind_run, compareRun] at finished
                          exact finished
                      | true =>
                          have finished := partitionCartesianFirstEqual ops axis outer fl fr coordinate
                            initial afterOuterFirst afterFirstEqual outerFirst firstRun compareRun
                          unfold partitionSkipCartesian observePartitionCartesian observePartitionArithmetic at finished
                          dsimp only at finished
                          rw [observeConstructorAction_bind_run, firstRun] at finished
                          dsimp only at finished
                          rw [observeConstructorAction_bind_run, compareRun] at finished
                          exact finished

private theorem novemberPartitionCartesianProtocol : PartitionCartesianObservations := by
  intro E S A O V D C H X ops axis outer fl fr coordinate initial
  exact ⟨novemberPartitionCartesianErase ops axis outer fl fr coordinate initial [],
    novemberPartitionCartesianTrace ops axis outer fl fr coordinate initial⟩

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
attribute [local instance] partitionObservationError

theorem PartitionIndexedObservationsReasonable_proven : PartitionIndexedObservationsReasonable := by
  intro E S A O V D C H X ops axis outer fl fr i index initial _ _ arity
  exact novemberPartitionIndexedProtocol E S A O V D C H X ops axis outer fl fr i index initial arity

theorem PartitionIndexedObservations_proven : PartitionIndexedObservations :=
  novemberPartitionIndexedProtocol

theorem PartitionCartesianObservationsReasonable_proven : PartitionCartesianObservationsReasonable := by
  intro E S A O V D C H X ops axis outer fl fr coordinate initial _
  exact novemberPartitionCartesianProtocol E S A O V D C H X ops axis outer fl fr coordinate initial

theorem PartitionCartesianObservations_proven : PartitionCartesianObservations :=
  novemberPartitionCartesianProtocol

end JuliaLean.Proofs.base.multidimensional.Models2Group3
