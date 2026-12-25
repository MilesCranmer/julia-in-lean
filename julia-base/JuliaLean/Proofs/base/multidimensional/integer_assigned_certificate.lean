import JuliaLean.Proofs.base.multidimensional.partition_dispatch_contracts

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
attribute [local instance] constructorObservationError lateWrapperError

private theorem assignedThreadCons {S Event : Type}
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

local macro "assigned_thread" : tactic => `(tactic|
  (dsimp (config := { zetaDelta := true }) only
   repeat apply assignedThreadCons
   simp [ConstructorStateThread]))

private theorem novemberNativeOne : (int 1).val = 1 := rfl

private theorem novemberForallSplitError_cons {A B : Type} (head : A) (tail : List A)
    (property : List A → A → List A → B → Prop) :
    (∀ before event after other,
      head :: tail = before ++ event :: after → property before event after other) ↔
    (∀ other, property [] head tail other) ∧
    (∀ before event after other,
      tail = before ++ event :: after → property (head :: before) event after other) := by
  constructor
  · intro all
    refine ⟨?_, ?_⟩
    · intro other
      exact all [] head tail other rfl
    · intro before event after other equality
      exact all (head :: before) event after other (congrArg (List.cons head) equality)
  · rintro ⟨first, remaining⟩ before event after other equality
    cases before with
    | nil =>
        have same : head = event ∧ tail = after := List.cons.inj equality
        rcases same with ⟨rfl, rfl⟩
        exact first other
    | cons item before =>
        have same : head = item ∧ tail = before ++ event :: after := List.cons.inj equality
        rcases same with ⟨rfl, rest⟩
        exact remaining before event after other rest

private theorem novemberObservedAccessCatch {Extra S A Integer Value Other : Type}
    (ops : IntegerAssignedOps (ConstructorObservationM Extra S) A Integer Value Other)
    (array : A) (indices : Value) (initial : S)
    (records : List (S × S × IntegerAssignedEvent Extra A Integer Value Other)) :
    match (ops.getindexSplat array indices).run initial with
    | none =>
        (assignedAccessCatch (Extra := Extra) (observeIntegerAssignedOps ops) array indices).run
          (initial, records) = none
    | some (.ok value, final) =>
        (assignedAccessCatch (Extra := Extra) (observeIntegerAssignedOps ops) array indices).run
          (initial, records) =
          some (.ok (.inl true),
            (final, records ++ [(initial, final, .access array indices (.ok value))]))
    | some (.error (.inl error), final) =>
        (AssignedCaughtClass error ∧
          (assignedAccessCatch (Extra := Extra) (observeIntegerAssignedOps ops) array indices).run
            (initial, records) =
            some (.ok (.inl false),
              (final, records ++ [(initial, final, .access array indices (.error (.inl error)))]))) ∨
        (¬ AssignedCaughtClass error ∧
          (assignedAccessCatch (Extra := Extra) (observeIntegerAssignedOps ops) array indices).run
            (initial, records) =
            some (.error (.inl error),
              (final, records ++ [(initial, final, .access array indices (.error (.inl error)))])))
    | some (.error (.inr error), final) =>
        (assignedAccessCatch (Extra := Extra) (observeIntegerAssignedOps ops) array indices).run
          (initial, records) =
          some (.error (.inr error),
            (final, records ++ [(initial, final, .access array indices (.error (.inr error)))])) := by
  have fact := assignedCatchObservations_proven Extra
    (S × List (S × S × IntegerAssignedEvent Extra A Integer Value Other))
    A Integer Value Other (observeIntegerAssignedOps ops) array indices (initial, records)
  dsimp only [observeIntegerAssignedOps] at fact
  rw [observeConstructorAction_run] at fact
  cases actual : (ops.getindexSplat array indices).run initial with
  | none => simpa only [actual, observeIntegerAssignedOps] using fact
  | some pair =>
      rcases pair with ⟨reply, final⟩
      cases reply with
      | ok value => simpa only [actual, observeIntegerAssignedOps] using fact
      | error error =>
          cases error with
          | inl builtin => simpa only [actual, observeIntegerAssignedOps] using fact
          | inr custom => simpa only [actual, observeIntegerAssignedOps] using fact

private theorem assignedUnchecked {Extra S A Integer Value Other : Type}
    (ops : IntegerAssignedOps (ConstructorObservationM Extra S) A Integer Value Other)
    (array : A) (indices : List Integer) (initial : S) :
    match (isassignedIntegersOpen (Extra := Extra) (observeIntegerAssignedOps ops) false array indices).run
        (initial, []) with
    | none => True
    | some (result, (final, records)) =>
        ConstructorStateThread initial final records ∧
        IntegerAssignedOrder false (records.map (fun record => record.2.2)) ∧
        IntegerAssignedDataflow array indices (records.map (fun record => record.2.2)) ∧
        IntegerAssignedTerminal result (records.map (fun record => record.2.2)) := by
  unfold isassignedIntegersOpen observeIntegerAssignedOps
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [observeConstructorAction_bind_run]
  cases (ops.toIndices array indices).run initial with
  | none => trivial
  | some pair =>
      rcases pair with ⟨reply, afterConvert⟩
      cases reply with
      | error error =>
          let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
            [(initial, afterConvert, .convert array indices (.error error))]
          change ConstructorStateThread initial afterConvert recorded ∧
            IntegerAssignedOrder false (recorded.map (fun record => record.2.2)) ∧
            IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
            IntegerAssignedTerminal (.error error) (recorded.map (fun record => record.2.2))
          refine ⟨?_, ?_, ?_, ?_⟩
          · assigned_thread
          · constructor
            · exact ⟨[2, 3, 4, 7, 8], Or.inl rfl⟩
            · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
              intros <;> subst_vars <;> trivial
          · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
          · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
              integerAssignedError]
      | ok converted =>
          dsimp only
          rw [observeConstructorAction_bind_run]
          cases (ops.indexStyle array).run afterConvert with
          | none => trivial
          | some pair =>
              rcases pair with ⟨reply, afterStyle⟩
              cases reply with
              | error error =>
                  let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                    [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterStyle, .style array (.error error))]
                  change ConstructorStateThread initial afterStyle recorded ∧
                    IntegerAssignedOrder false (recorded.map (fun record => record.2.2)) ∧
                    IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                    IntegerAssignedTerminal (.error error) (recorded.map (fun record => record.2.2))
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · assigned_thread
                  · constructor
                    · exact ⟨[3, 4, 7, 8], Or.inl rfl⟩
                    · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                      intros <;> subst_vars <;> trivial
                  · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                  · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                      integerAssignedError]
              | ok style =>
                  dsimp only
                  cases style with
                  | inl unit =>
                      rw [observeConstructorAction_bind_run]
                      cases (ops.length converted).run afterStyle with
                      | none => trivial
                      | some pair =>
                          rcases pair with ⟨reply, afterLength⟩
                          cases reply with
                          | error error =>
                              let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterStyle, .style array (.ok (.inl unit))), (afterStyle, afterLength, .length converted (.error error))]
                              change ConstructorStateThread initial afterLength recorded ∧
                                IntegerAssignedOrder false (recorded.map (fun record => record.2.2)) ∧
                                IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                IntegerAssignedTerminal (.error error) (recorded.map (fun record => record.2.2))
                              refine ⟨?_, ?_, ?_, ?_⟩
                              · assigned_thread
                              · constructor
                                · exact ⟨[4, 7, 8], Or.inl rfl⟩
                                · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                  intros <;> subst_vars <;> trivial
                              · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                              · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                  integerAssignedError]
                          | ok count =>
                              dsimp only
                              rw [observeConstructorAction_bind_run]
                              cases (ops.notEqualOne count (int 1)).run afterLength with
                              | none => trivial
                              | some pair =>
                                  rcases pair with ⟨reply, afterComparison⟩
                                  cases reply with
                                  | error error =>
                                      let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                        [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterStyle, .style array (.ok (.inl unit))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterComparison, .notOne count (int 1) (.error error))]
                                      change ConstructorStateThread initial afterComparison recorded ∧
                                        IntegerAssignedOrder false (recorded.map (fun record => record.2.2)) ∧
                                        IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                        IntegerAssignedTerminal (.error error) (recorded.map (fun record => record.2.2))
                                      refine ⟨?_, ?_, ?_, ?_⟩
                                      · assigned_thread
                                      · constructor
                                        · exact ⟨[7, 8], Or.inl rfl⟩
                                        · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                          intros <;> subst_vars <;> trivial
                                      · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                      · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                          integerAssignedError]
                                  | ok comparison =>
                                      dsimp only
                                      cases comparison with
                                      | inr other =>
                                          let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                            [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterStyle, .style array (.ok (.inl unit))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterComparison, .notOne count (int 1) (.ok (.inr other)))]
                                          change ConstructorStateThread initial afterComparison recorded ∧
                                            IntegerAssignedOrder false (recorded.map (fun record => record.2.2)) ∧
                                            IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                            IntegerAssignedTerminal (.error (.inl .typeError)) (recorded.map (fun record => record.2.2))
                                          refine ⟨?_, ?_, ?_, ?_⟩
                                          · assigned_thread
                                          · constructor
                                            · exact ⟨[7, 8], Or.inl rfl⟩
                                            · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                              intros <;> subst_vars <;> trivial
                                          · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                          · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                              integerAssignedError]
                                      | inl different =>
                                          cases different with
                                          | false =>
                                              simp only [regionQueryBool, pure_bind, Bool.false_eq_true, ↓reduceIte, bind_assoc]
                                              have caught := novemberObservedAccessCatch ops array converted afterComparison [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterStyle, .style array (.ok (.inl unit))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterComparison, .notOne count (int 1) (.ok (.inl false)))]
                                              simp only [observeIntegerAssignedOps] at caught
                                              simp only [List.nil_append, List.cons_append]
                                              cases actual : (ops.getindexSplat array converted).run afterComparison with
                                              | none =>
                                                  rw [actual] at caught
                                                  rw [caught]
                                                  trivial
                                              | some pair =>
                                                  rcases pair with ⟨reply, afterAccess⟩
                                                  cases reply with
                                                  | ok value =>
                                                      rw [actual] at caught
                                                      rw [caught]
                                                      let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                        [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterStyle, .style array (.ok (.inl unit))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterComparison, .notOne count (int 1) (.ok (.inl false))), (afterComparison, afterAccess, .access array converted (.ok value))]
                                                      change ConstructorStateThread initial afterAccess recorded ∧
                                                        IntegerAssignedOrder false (recorded.map (fun record => record.2.2)) ∧
                                                        IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                        IntegerAssignedTerminal (.ok (.inl true)) (recorded.map (fun record => record.2.2))
                                                      refine ⟨?_, ?_, ?_, ?_⟩
                                                      · assigned_thread
                                                      · constructor
                                                        · exact ⟨[], Or.inr (Or.inl rfl)⟩
                                                        · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                          intros <;> subst_vars <;> trivial
                                                      · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                      · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                          integerAssignedError]
                                                  | error error =>
                                                      cases error with
                                                      | inr custom =>
                                                          rw [actual] at caught
                                                          rw [caught]
                                                          let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                            [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterStyle, .style array (.ok (.inl unit))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterComparison, .notOne count (int 1) (.ok (.inl false))), (afterComparison, afterAccess, .access array converted (.error (.inr custom)))]
                                                          change ConstructorStateThread initial afterAccess recorded ∧
                                                            IntegerAssignedOrder false (recorded.map (fun record => record.2.2)) ∧
                                                            IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                            IntegerAssignedTerminal (.error (.inr custom)) (recorded.map (fun record => record.2.2))
                                                          refine ⟨?_, ?_, ?_, ?_⟩
                                                          · assigned_thread
                                                          · constructor
                                                            · exact ⟨[], Or.inr (Or.inl rfl)⟩
                                                            · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                              intros <;> subst_vars <;> trivial
                                                          · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                          · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                              integerAssignedError]
                                                      | inl builtin =>
                                                          rw [actual] at caught
                                                          rcases caught with ⟨classed, equality⟩ | ⟨classed, equality⟩
                                                          · rw [equality]
                                                            let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                              [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterStyle, .style array (.ok (.inl unit))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterComparison, .notOne count (int 1) (.ok (.inl false))), (afterComparison, afterAccess, .access array converted (.error (.inl builtin)))]
                                                            change ConstructorStateThread initial afterAccess recorded ∧
                                                              IntegerAssignedOrder false (recorded.map (fun record => record.2.2)) ∧
                                                              IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                              IntegerAssignedTerminal (.ok (.inl false)) (recorded.map (fun record => record.2.2))
                                                            refine ⟨?_, ?_, ?_, ?_⟩
                                                            · assigned_thread
                                                            · constructor
                                                              · exact ⟨[], Or.inr (Or.inl rfl)⟩
                                                              · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                                intros <;> subst_vars <;> trivial
                                                            · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                            · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                                integerAssignedError, classed]
                                                              exact ⟨array, converted, builtin, ⟨rfl, rfl, rfl⟩, classed⟩
                                                          · rw [equality]
                                                            let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                              [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterStyle, .style array (.ok (.inl unit))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterComparison, .notOne count (int 1) (.ok (.inl false))), (afterComparison, afterAccess, .access array converted (.error (.inl builtin)))]
                                                            change ConstructorStateThread initial afterAccess recorded ∧
                                                              IntegerAssignedOrder false (recorded.map (fun record => record.2.2)) ∧
                                                              IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                              IntegerAssignedTerminal (.error (.inl builtin)) (recorded.map (fun record => record.2.2))
                                                            refine ⟨?_, ?_, ?_, ?_⟩
                                                            · assigned_thread
                                                            · constructor
                                                              · exact ⟨[], Or.inr (Or.inl rfl)⟩
                                                              · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                                intros <;> subst_vars <;> trivial
                                                            · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                            · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                                integerAssignedError, classed]
                                          | true =>
                                              simp only [regionQueryBool, pure_bind, Bool.false_eq_true, ↓reduceIte, bind_assoc]
                                              rw [observeConstructorAction_bind_run]
                                              cases (ops.toLinearSplat array converted).run afterComparison with
                                              | none => trivial
                                              | some pair =>
                                                  rcases pair with ⟨reply, afterIndex⟩
                                                  cases reply with
                                                  | error error =>
                                                      let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                        [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterStyle, .style array (.ok (.inl unit))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterComparison, .notOne count (int 1) (.ok (.inl true))), (afterComparison, afterIndex, .linear array converted (.error error))]
                                                      change ConstructorStateThread initial afterIndex recorded ∧
                                                        IntegerAssignedOrder false (recorded.map (fun record => record.2.2)) ∧
                                                        IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                        IntegerAssignedTerminal (.error error) (recorded.map (fun record => record.2.2))
                                                      refine ⟨?_, ?_, ?_, ?_⟩
                                                      · assigned_thread
                                                      · constructor
                                                        · exact ⟨[8], Or.inl rfl⟩
                                                        · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                          intros <;> subst_vars <;> trivial
                                                      · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                      · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                          integerAssignedError]
                                                  | ok linear =>
                                                      dsimp only
                                                      rw [observeConstructorAction_run]
                                                      cases (ops.assignedScalar false array linear).run afterIndex with
                                                      | none => trivial
                                                      | some pair =>
                                                          rcases pair with ⟨reply, afterAssigned⟩
                                                          cases reply with
                                                          | error error =>
                                                              let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                                [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterStyle, .style array (.ok (.inl unit))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterComparison, .notOne count (int 1) (.ok (.inl true))), (afterComparison, afterIndex, .linear array converted (.ok linear)), (afterIndex, afterAssigned, .scalar false array linear (.error error))]
                                                              change ConstructorStateThread initial afterAssigned recorded ∧
                                                                IntegerAssignedOrder false (recorded.map (fun record => record.2.2)) ∧
                                                                IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                                IntegerAssignedTerminal (.error error) (recorded.map (fun record => record.2.2))
                                                              refine ⟨?_, ?_, ?_, ?_⟩
                                                              · assigned_thread
                                                              · constructor
                                                                · exact ⟨[], Or.inl rfl⟩
                                                                · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                                  intros <;> subst_vars <;> trivial
                                                              · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                              · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                                  integerAssignedError]
                                                          | ok answer =>
                                                              dsimp only
                                                              let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                                [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterStyle, .style array (.ok (.inl unit))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterComparison, .notOne count (int 1) (.ok (.inl true))), (afterComparison, afterIndex, .linear array converted (.ok linear)), (afterIndex, afterAssigned, .scalar false array linear (.ok answer))]
                                                              change ConstructorStateThread initial afterAssigned recorded ∧
                                                                IntegerAssignedOrder false (recorded.map (fun record => record.2.2)) ∧
                                                                IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                                IntegerAssignedTerminal (.ok answer) (recorded.map (fun record => record.2.2))
                                                              refine ⟨?_, ?_, ?_, ?_⟩
                                                              · assigned_thread
                                                              · constructor
                                                                · exact ⟨[], Or.inl rfl⟩
                                                                · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                                  intros <;> subst_vars <;> trivial
                                                              · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                              · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                                  integerAssignedError]
                  | inr styleValue =>
                      rw [observeConstructorAction_bind_run]
                      cases (ops.length converted).run afterStyle with
                      | none => trivial
                      | some pair =>
                          rcases pair with ⟨reply, afterLength⟩
                          cases reply with
                          | error error =>
                              let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterStyle, .style array (.ok (.inr styleValue))), (afterStyle, afterLength, .length converted (.error error))]
                              change ConstructorStateThread initial afterLength recorded ∧
                                IntegerAssignedOrder false (recorded.map (fun record => record.2.2)) ∧
                                IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                IntegerAssignedTerminal (.error error) (recorded.map (fun record => record.2.2))
                              refine ⟨?_, ?_, ?_, ?_⟩
                              · assigned_thread
                              · constructor
                                · exact ⟨[4, 7, 8], Or.inl rfl⟩
                                · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                  intros <;> subst_vars <;> trivial
                              · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                              · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                  integerAssignedError]
                          | ok count =>
                              dsimp only
                              rw [observeConstructorAction_bind_run]
                              cases (ops.ndims array).run afterLength with
                              | none => trivial
                              | some pair =>
                                  rcases pair with ⟨reply, afterDimensions⟩
                                  cases reply with
                                  | error error =>
                                      let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                        [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterStyle, .style array (.ok (.inr styleValue))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterDimensions, .dimensions array (.error error))]
                                      change ConstructorStateThread initial afterDimensions recorded ∧
                                        IntegerAssignedOrder false (recorded.map (fun record => record.2.2)) ∧
                                        IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                        IntegerAssignedTerminal (.error error) (recorded.map (fun record => record.2.2))
                                      refine ⟨?_, ?_, ?_, ?_⟩
                                      · assigned_thread
                                      · constructor
                                        · exact ⟨[6, 9, 10], Or.inr (Or.inr (Or.inl rfl))⟩
                                        · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                          intros <;> subst_vars <;> trivial
                                      · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                      · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                          integerAssignedError]
                                  | ok dimensions =>
                                      dsimp only
                                      rw [observeConstructorAction_bind_run]
                                      cases (ops.notEqualDimensions count dimensions).run afterDimensions with
                                      | none => trivial
                                      | some pair =>
                                          rcases pair with ⟨reply, afterComparison⟩
                                          cases reply with
                                          | error error =>
                                              let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterStyle, .style array (.ok (.inr styleValue))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterDimensions, .dimensions array (.ok dimensions)), (afterDimensions, afterComparison, .notDimensions count dimensions (.error error))]
                                              change ConstructorStateThread initial afterComparison recorded ∧
                                                IntegerAssignedOrder false (recorded.map (fun record => record.2.2)) ∧
                                                IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                IntegerAssignedTerminal (.error error) (recorded.map (fun record => record.2.2))
                                              refine ⟨?_, ?_, ?_, ?_⟩
                                              · assigned_thread
                                              · constructor
                                                · exact ⟨[9, 10], Or.inr (Or.inr (Or.inl rfl))⟩
                                                · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                  intros <;> subst_vars <;> trivial
                                              · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                              · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                  integerAssignedError]
                                          | ok comparison =>
                                              dsimp only
                                              cases comparison with
                                              | inr other =>
                                                  let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                    [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterStyle, .style array (.ok (.inr styleValue))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterDimensions, .dimensions array (.ok dimensions)), (afterDimensions, afterComparison, .notDimensions count dimensions (.ok (.inr other)))]
                                                  change ConstructorStateThread initial afterComparison recorded ∧
                                                    IntegerAssignedOrder false (recorded.map (fun record => record.2.2)) ∧
                                                    IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                    IntegerAssignedTerminal (.error (.inl .typeError)) (recorded.map (fun record => record.2.2))
                                                  refine ⟨?_, ?_, ?_, ?_⟩
                                                  · assigned_thread
                                                  · constructor
                                                    · exact ⟨[9, 10], Or.inr (Or.inr (Or.inl rfl))⟩
                                                    · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                      intros <;> subst_vars <;> trivial
                                                  · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                  · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                      integerAssignedError]
                                              | inl different =>
                                                  cases different with
                                                  | false =>
                                                      simp only [regionQueryBool, pure_bind, Bool.false_eq_true, ↓reduceIte, bind_assoc]
                                                      have caught := novemberObservedAccessCatch ops array converted afterComparison [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterStyle, .style array (.ok (.inr styleValue))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterDimensions, .dimensions array (.ok dimensions)), (afterDimensions, afterComparison, .notDimensions count dimensions (.ok (.inl false)))]
                                                      simp only [observeIntegerAssignedOps] at caught
                                                      simp only [List.nil_append, List.cons_append]
                                                      cases actual : (ops.getindexSplat array converted).run afterComparison with
                                                      | none =>
                                                          rw [actual] at caught
                                                          rw [caught]
                                                          trivial
                                                      | some pair =>
                                                          rcases pair with ⟨reply, afterAccess⟩
                                                          cases reply with
                                                          | ok value =>
                                                              rw [actual] at caught
                                                              rw [caught]
                                                              let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                                [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterStyle, .style array (.ok (.inr styleValue))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterDimensions, .dimensions array (.ok dimensions)), (afterDimensions, afterComparison, .notDimensions count dimensions (.ok (.inl false))), (afterComparison, afterAccess, .access array converted (.ok value))]
                                                              change ConstructorStateThread initial afterAccess recorded ∧
                                                                IntegerAssignedOrder false (recorded.map (fun record => record.2.2)) ∧
                                                                IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                                IntegerAssignedTerminal (.ok (.inl true)) (recorded.map (fun record => record.2.2))
                                                              refine ⟨?_, ?_, ?_, ?_⟩
                                                              · assigned_thread
                                                              · constructor
                                                                · exact ⟨[], Or.inr (Or.inr (Or.inr (rfl)))⟩
                                                                · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                                  intros <;> subst_vars <;> trivial
                                                              · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                              · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                                  integerAssignedError]
                                                          | error error =>
                                                              cases error with
                                                              | inr custom =>
                                                                  rw [actual] at caught
                                                                  rw [caught]
                                                                  let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                                    [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterStyle, .style array (.ok (.inr styleValue))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterDimensions, .dimensions array (.ok dimensions)), (afterDimensions, afterComparison, .notDimensions count dimensions (.ok (.inl false))), (afterComparison, afterAccess, .access array converted (.error (.inr custom)))]
                                                                  change ConstructorStateThread initial afterAccess recorded ∧
                                                                    IntegerAssignedOrder false (recorded.map (fun record => record.2.2)) ∧
                                                                    IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                                    IntegerAssignedTerminal (.error (.inr custom)) (recorded.map (fun record => record.2.2))
                                                                  refine ⟨?_, ?_, ?_, ?_⟩
                                                                  · assigned_thread
                                                                  · constructor
                                                                    · exact ⟨[], Or.inr (Or.inr (Or.inr (rfl)))⟩
                                                                    · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                                      intros <;> subst_vars <;> trivial
                                                                  · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                                  · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                                      integerAssignedError]
                                                              | inl builtin =>
                                                                  rw [actual] at caught
                                                                  rcases caught with ⟨classed, equality⟩ | ⟨classed, equality⟩
                                                                  · rw [equality]
                                                                    let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                                      [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterStyle, .style array (.ok (.inr styleValue))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterDimensions, .dimensions array (.ok dimensions)), (afterDimensions, afterComparison, .notDimensions count dimensions (.ok (.inl false))), (afterComparison, afterAccess, .access array converted (.error (.inl builtin)))]
                                                                    change ConstructorStateThread initial afterAccess recorded ∧
                                                                      IntegerAssignedOrder false (recorded.map (fun record => record.2.2)) ∧
                                                                      IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                                      IntegerAssignedTerminal (.ok (.inl false)) (recorded.map (fun record => record.2.2))
                                                                    refine ⟨?_, ?_, ?_, ?_⟩
                                                                    · assigned_thread
                                                                    · constructor
                                                                      · exact ⟨[], Or.inr (Or.inr (Or.inr (rfl)))⟩
                                                                      · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                                        intros <;> subst_vars <;> trivial
                                                                    · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                                    · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                                        integerAssignedError, classed]
                                                                      exact ⟨array, converted, builtin, ⟨rfl, rfl, rfl⟩, classed⟩
                                                                  · rw [equality]
                                                                    let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                                      [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterStyle, .style array (.ok (.inr styleValue))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterDimensions, .dimensions array (.ok dimensions)), (afterDimensions, afterComparison, .notDimensions count dimensions (.ok (.inl false))), (afterComparison, afterAccess, .access array converted (.error (.inl builtin)))]
                                                                    change ConstructorStateThread initial afterAccess recorded ∧
                                                                      IntegerAssignedOrder false (recorded.map (fun record => record.2.2)) ∧
                                                                      IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                                      IntegerAssignedTerminal (.error (.inl builtin)) (recorded.map (fun record => record.2.2))
                                                                    refine ⟨?_, ?_, ?_, ?_⟩
                                                                    · assigned_thread
                                                                    · constructor
                                                                      · exact ⟨[], Or.inr (Or.inr (Or.inr (rfl)))⟩
                                                                      · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                                        intros <;> subst_vars <;> trivial
                                                                    · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                                    · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                                        integerAssignedError, classed]
                                                  | true =>
                                                      simp only [regionQueryBool, pure_bind, Bool.false_eq_true, ↓reduceIte, bind_assoc]
                                                      rw [observeConstructorAction_bind_run]
                                                      cases (ops.toSubscriptsSplat array converted).run afterComparison with
                                                      | none => trivial
                                                      | some pair =>
                                                          rcases pair with ⟨reply, afterIndex⟩
                                                          cases reply with
                                                          | error error =>
                                                              let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                                [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterStyle, .style array (.ok (.inr styleValue))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterDimensions, .dimensions array (.ok dimensions)), (afterDimensions, afterComparison, .notDimensions count dimensions (.ok (.inl true))), (afterComparison, afterIndex, .subscripts array converted (.error error))]
                                                              change ConstructorStateThread initial afterIndex recorded ∧
                                                                IntegerAssignedOrder false (recorded.map (fun record => record.2.2)) ∧
                                                                IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                                IntegerAssignedTerminal (.error error) (recorded.map (fun record => record.2.2))
                                                              refine ⟨?_, ?_, ?_, ?_⟩
                                                              · assigned_thread
                                                              · constructor
                                                                · exact ⟨[10], Or.inr (Or.inr (Or.inl rfl))⟩
                                                                · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                                  intros <;> subst_vars <;> trivial
                                                              · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                              · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                                  integerAssignedError]
                                                          | ok subscripts =>
                                                              dsimp only
                                                              rw [observeConstructorAction_run]
                                                              cases (ops.assignedSplat false array subscripts).run afterIndex with
                                                              | none => trivial
                                                              | some pair =>
                                                                  rcases pair with ⟨reply, afterAssigned⟩
                                                                  cases reply with
                                                                  | error error =>
                                                                      let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                                        [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterStyle, .style array (.ok (.inr styleValue))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterDimensions, .dimensions array (.ok dimensions)), (afterDimensions, afterComparison, .notDimensions count dimensions (.ok (.inl true))), (afterComparison, afterIndex, .subscripts array converted (.ok subscripts)), (afterIndex, afterAssigned, .splat false array subscripts (.error error))]
                                                                      change ConstructorStateThread initial afterAssigned recorded ∧
                                                                        IntegerAssignedOrder false (recorded.map (fun record => record.2.2)) ∧
                                                                        IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                                        IntegerAssignedTerminal (.error error) (recorded.map (fun record => record.2.2))
                                                                      refine ⟨?_, ?_, ?_, ?_⟩
                                                                      · assigned_thread
                                                                      · constructor
                                                                        · exact ⟨[], Or.inr (Or.inr (Or.inl rfl))⟩
                                                                        · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                                          intros <;> subst_vars <;> trivial
                                                                      · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                                      · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                                          integerAssignedError]
                                                                  | ok answer =>
                                                                      dsimp only
                                                                      let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                                        [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterStyle, .style array (.ok (.inr styleValue))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterDimensions, .dimensions array (.ok dimensions)), (afterDimensions, afterComparison, .notDimensions count dimensions (.ok (.inl true))), (afterComparison, afterIndex, .subscripts array converted (.ok subscripts)), (afterIndex, afterAssigned, .splat false array subscripts (.ok answer))]
                                                                      change ConstructorStateThread initial afterAssigned recorded ∧
                                                                        IntegerAssignedOrder false (recorded.map (fun record => record.2.2)) ∧
                                                                        IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                                        IntegerAssignedTerminal (.ok answer) (recorded.map (fun record => record.2.2))
                                                                      refine ⟨?_, ?_, ?_, ?_⟩
                                                                      · assigned_thread
                                                                      · constructor
                                                                        · exact ⟨[], Or.inr (Or.inr (Or.inl rfl))⟩
                                                                        · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                                          intros <;> subst_vars <;> trivial
                                                                      · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                                      · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                                          integerAssignedError]

private theorem assignedChecked {Extra S A Integer Value Other : Type}
    (ops : IntegerAssignedOps (ConstructorObservationM Extra S) A Integer Value Other)
    (array : A) (indices : List Integer) (initial : S) :
    match (isassignedIntegersOpen (Extra := Extra) (observeIntegerAssignedOps ops) true array indices).run
        (initial, []) with
    | none => True
    | some (result, (final, records)) =>
        ConstructorStateThread initial final records ∧
        IntegerAssignedOrder true (records.map (fun record => record.2.2)) ∧
        IntegerAssignedDataflow array indices (records.map (fun record => record.2.2)) ∧
        IntegerAssignedTerminal result (records.map (fun record => record.2.2)) := by
  unfold isassignedIntegersOpen observeIntegerAssignedOps
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [observeConstructorAction_bind_run]
  cases (ops.toIndices array indices).run initial with
  | none => trivial
  | some pair =>
      rcases pair with ⟨reply, afterConvert⟩
      cases reply with
      | error error =>
          let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
            [(initial, afterConvert, .convert array indices (.error error))]
          change ConstructorStateThread initial afterConvert recorded ∧
            IntegerAssignedOrder true (recorded.map (fun record => record.2.2)) ∧
            IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
            IntegerAssignedTerminal (.error error) (recorded.map (fun record => record.2.2))
          refine ⟨?_, ?_, ?_, ?_⟩
          · assigned_thread
          · constructor
            · exact ⟨[1, 2, 3, 4, 7, 8], Or.inl rfl⟩
            · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
              intros <;> subst_vars <;> trivial
          · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
          · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
              integerAssignedError]
      | ok converted =>
          dsimp only
          rw [observeConstructorAction_bind_run]
          cases (ops.checkboundsSplat array converted).run afterConvert with
          | none => trivial
          | some pair =>
              rcases pair with ⟨reply, afterBounds⟩
              cases reply with
              | error error =>
                  let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                    [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterBounds, .bounds array converted (.error error))]
                  change ConstructorStateThread initial afterBounds recorded ∧
                    IntegerAssignedOrder true (recorded.map (fun record => record.2.2)) ∧
                    IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                    IntegerAssignedTerminal (.error error) (recorded.map (fun record => record.2.2))
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · assigned_thread
                  · constructor
                    · exact ⟨[2, 3, 4, 7, 8], Or.inl rfl⟩
                    · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                      intros <;> subst_vars <;> trivial
                  · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                  · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                      integerAssignedError]
              | ok boundsResult =>
                  dsimp only
                  cases boundsResult with
                  | inr other =>
                      let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                        [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterBounds, .bounds array converted (.ok (.inr other)))]
                      change ConstructorStateThread initial afterBounds recorded ∧
                        IntegerAssignedOrder true (recorded.map (fun record => record.2.2)) ∧
                        IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                        IntegerAssignedTerminal (.error (.inl .typeError)) (recorded.map (fun record => record.2.2))
                      refine ⟨?_, ?_, ?_, ?_⟩
                      · assigned_thread
                      · constructor
                        · exact ⟨[2, 3, 4, 7, 8], Or.inl rfl⟩
                        · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                          intros <;> subst_vars <;> trivial
                      · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                      · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                          integerAssignedError]
                  | inl bounded =>
                      cases bounded with
                      | false =>
                          let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                            [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterBounds, .bounds array converted (.ok (.inl false)))]
                          change ConstructorStateThread initial afterBounds recorded ∧
                            IntegerAssignedOrder true (recorded.map (fun record => record.2.2)) ∧
                            IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                            IntegerAssignedTerminal (.ok (.inl false)) (recorded.map (fun record => record.2.2))
                          refine ⟨?_, ?_, ?_, ?_⟩
                          · assigned_thread
                          · constructor
                            · exact ⟨[2, 3, 4, 7, 8], Or.inl rfl⟩
                            · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                              intros <;> subst_vars <;> trivial
                          · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                          · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                              integerAssignedError]
                      | true =>
                          simp only [regionQueryBool, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc]
                          rw [observeConstructorAction_bind_run]
                          cases (ops.indexStyle array).run afterBounds with
                          | none => trivial
                          | some pair =>
                              rcases pair with ⟨reply, afterStyle⟩
                              cases reply with
                              | error error =>
                                  let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                    [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterBounds, .bounds array converted (.ok (.inl true))), (afterBounds, afterStyle, .style array (.error error))]
                                  change ConstructorStateThread initial afterStyle recorded ∧
                                    IntegerAssignedOrder true (recorded.map (fun record => record.2.2)) ∧
                                    IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                    IntegerAssignedTerminal (.error error) (recorded.map (fun record => record.2.2))
                                  refine ⟨?_, ?_, ?_, ?_⟩
                                  · assigned_thread
                                  · constructor
                                    · exact ⟨[3, 4, 7, 8], Or.inl rfl⟩
                                    · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                      intros <;> subst_vars <;> trivial
                                  · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                  · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                      integerAssignedError]
                              | ok style =>
                                  dsimp only
                                  cases style with
                                  | inl unit =>
                                      rw [observeConstructorAction_bind_run]
                                      cases (ops.length converted).run afterStyle with
                                      | none => trivial
                                      | some pair =>
                                          rcases pair with ⟨reply, afterLength⟩
                                          cases reply with
                                          | error error =>
                                              let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterBounds, .bounds array converted (.ok (.inl true))), (afterBounds, afterStyle, .style array (.ok (.inl unit))), (afterStyle, afterLength, .length converted (.error error))]
                                              change ConstructorStateThread initial afterLength recorded ∧
                                                IntegerAssignedOrder true (recorded.map (fun record => record.2.2)) ∧
                                                IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                IntegerAssignedTerminal (.error error) (recorded.map (fun record => record.2.2))
                                              refine ⟨?_, ?_, ?_, ?_⟩
                                              · assigned_thread
                                              · constructor
                                                · exact ⟨[4, 7, 8], Or.inl rfl⟩
                                                · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                  intros <;> subst_vars <;> trivial
                                              · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                              · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                  integerAssignedError]
                                          | ok count =>
                                              dsimp only
                                              rw [observeConstructorAction_bind_run]
                                              cases (ops.notEqualOne count (int 1)).run afterLength with
                                              | none => trivial
                                              | some pair =>
                                                  rcases pair with ⟨reply, afterComparison⟩
                                                  cases reply with
                                                  | error error =>
                                                      let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                        [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterBounds, .bounds array converted (.ok (.inl true))), (afterBounds, afterStyle, .style array (.ok (.inl unit))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterComparison, .notOne count (int 1) (.error error))]
                                                      change ConstructorStateThread initial afterComparison recorded ∧
                                                        IntegerAssignedOrder true (recorded.map (fun record => record.2.2)) ∧
                                                        IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                        IntegerAssignedTerminal (.error error) (recorded.map (fun record => record.2.2))
                                                      refine ⟨?_, ?_, ?_, ?_⟩
                                                      · assigned_thread
                                                      · constructor
                                                        · exact ⟨[7, 8], Or.inl rfl⟩
                                                        · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                          intros <;> subst_vars <;> trivial
                                                      · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                      · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                          integerAssignedError]
                                                  | ok comparison =>
                                                      dsimp only
                                                      cases comparison with
                                                      | inr other =>
                                                          let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                            [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterBounds, .bounds array converted (.ok (.inl true))), (afterBounds, afterStyle, .style array (.ok (.inl unit))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterComparison, .notOne count (int 1) (.ok (.inr other)))]
                                                          change ConstructorStateThread initial afterComparison recorded ∧
                                                            IntegerAssignedOrder true (recorded.map (fun record => record.2.2)) ∧
                                                            IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                            IntegerAssignedTerminal (.error (.inl .typeError)) (recorded.map (fun record => record.2.2))
                                                          refine ⟨?_, ?_, ?_, ?_⟩
                                                          · assigned_thread
                                                          · constructor
                                                            · exact ⟨[7, 8], Or.inl rfl⟩
                                                            · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                              intros <;> subst_vars <;> trivial
                                                          · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                          · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                              integerAssignedError]
                                                      | inl different =>
                                                          cases different with
                                                          | false =>
                                                              simp only [regionQueryBool, pure_bind, Bool.false_eq_true, ↓reduceIte, bind_assoc]
                                                              have caught := novemberObservedAccessCatch ops array converted afterComparison [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterBounds, .bounds array converted (.ok (.inl true))), (afterBounds, afterStyle, .style array (.ok (.inl unit))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterComparison, .notOne count (int 1) (.ok (.inl false)))]
                                                              simp only [observeIntegerAssignedOps] at caught
                                                              simp only [List.nil_append, List.cons_append]
                                                              cases actual : (ops.getindexSplat array converted).run afterComparison with
                                                              | none =>
                                                                  rw [actual] at caught
                                                                  rw [caught]
                                                                  trivial
                                                              | some pair =>
                                                                  rcases pair with ⟨reply, afterAccess⟩
                                                                  cases reply with
                                                                  | ok value =>
                                                                      rw [actual] at caught
                                                                      rw [caught]
                                                                      let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                                        [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterBounds, .bounds array converted (.ok (.inl true))), (afterBounds, afterStyle, .style array (.ok (.inl unit))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterComparison, .notOne count (int 1) (.ok (.inl false))), (afterComparison, afterAccess, .access array converted (.ok value))]
                                                                      change ConstructorStateThread initial afterAccess recorded ∧
                                                                        IntegerAssignedOrder true (recorded.map (fun record => record.2.2)) ∧
                                                                        IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                                        IntegerAssignedTerminal (.ok (.inl true)) (recorded.map (fun record => record.2.2))
                                                                      refine ⟨?_, ?_, ?_, ?_⟩
                                                                      · assigned_thread
                                                                      · constructor
                                                                        · exact ⟨[], Or.inr (Or.inl rfl)⟩
                                                                        · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                                          intros <;> subst_vars <;> trivial
                                                                      · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                                      · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                                          integerAssignedError]
                                                                  | error error =>
                                                                      cases error with
                                                                      | inr custom =>
                                                                          rw [actual] at caught
                                                                          rw [caught]
                                                                          let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                                            [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterBounds, .bounds array converted (.ok (.inl true))), (afterBounds, afterStyle, .style array (.ok (.inl unit))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterComparison, .notOne count (int 1) (.ok (.inl false))), (afterComparison, afterAccess, .access array converted (.error (.inr custom)))]
                                                                          change ConstructorStateThread initial afterAccess recorded ∧
                                                                            IntegerAssignedOrder true (recorded.map (fun record => record.2.2)) ∧
                                                                            IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                                            IntegerAssignedTerminal (.error (.inr custom)) (recorded.map (fun record => record.2.2))
                                                                          refine ⟨?_, ?_, ?_, ?_⟩
                                                                          · assigned_thread
                                                                          · constructor
                                                                            · exact ⟨[], Or.inr (Or.inl rfl)⟩
                                                                            · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                                              intros <;> subst_vars <;> trivial
                                                                          · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                                          · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                                              integerAssignedError]
                                                                      | inl builtin =>
                                                                          rw [actual] at caught
                                                                          rcases caught with ⟨classed, equality⟩ | ⟨classed, equality⟩
                                                                          · rw [equality]
                                                                            let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                                              [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterBounds, .bounds array converted (.ok (.inl true))), (afterBounds, afterStyle, .style array (.ok (.inl unit))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterComparison, .notOne count (int 1) (.ok (.inl false))), (afterComparison, afterAccess, .access array converted (.error (.inl builtin)))]
                                                                            change ConstructorStateThread initial afterAccess recorded ∧
                                                                              IntegerAssignedOrder true (recorded.map (fun record => record.2.2)) ∧
                                                                              IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                                              IntegerAssignedTerminal (.ok (.inl false)) (recorded.map (fun record => record.2.2))
                                                                            refine ⟨?_, ?_, ?_, ?_⟩
                                                                            · assigned_thread
                                                                            · constructor
                                                                              · exact ⟨[], Or.inr (Or.inl rfl)⟩
                                                                              · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                                                intros <;> subst_vars <;> trivial
                                                                            · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                                            · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                                                integerAssignedError, classed]
                                                                              exact ⟨array, converted, builtin, ⟨rfl, rfl, rfl⟩, classed⟩
                                                                          · rw [equality]
                                                                            let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                                              [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterBounds, .bounds array converted (.ok (.inl true))), (afterBounds, afterStyle, .style array (.ok (.inl unit))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterComparison, .notOne count (int 1) (.ok (.inl false))), (afterComparison, afterAccess, .access array converted (.error (.inl builtin)))]
                                                                            change ConstructorStateThread initial afterAccess recorded ∧
                                                                              IntegerAssignedOrder true (recorded.map (fun record => record.2.2)) ∧
                                                                              IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                                              IntegerAssignedTerminal (.error (.inl builtin)) (recorded.map (fun record => record.2.2))
                                                                            refine ⟨?_, ?_, ?_, ?_⟩
                                                                            · assigned_thread
                                                                            · constructor
                                                                              · exact ⟨[], Or.inr (Or.inl rfl)⟩
                                                                              · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                                                intros <;> subst_vars <;> trivial
                                                                            · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                                            · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                                                integerAssignedError, classed]
                                                          | true =>
                                                              simp only [regionQueryBool, pure_bind, Bool.false_eq_true, ↓reduceIte, bind_assoc]
                                                              rw [observeConstructorAction_bind_run]
                                                              cases (ops.toLinearSplat array converted).run afterComparison with
                                                              | none => trivial
                                                              | some pair =>
                                                                  rcases pair with ⟨reply, afterIndex⟩
                                                                  cases reply with
                                                                  | error error =>
                                                                      let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                                        [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterBounds, .bounds array converted (.ok (.inl true))), (afterBounds, afterStyle, .style array (.ok (.inl unit))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterComparison, .notOne count (int 1) (.ok (.inl true))), (afterComparison, afterIndex, .linear array converted (.error error))]
                                                                      change ConstructorStateThread initial afterIndex recorded ∧
                                                                        IntegerAssignedOrder true (recorded.map (fun record => record.2.2)) ∧
                                                                        IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                                        IntegerAssignedTerminal (.error error) (recorded.map (fun record => record.2.2))
                                                                      refine ⟨?_, ?_, ?_, ?_⟩
                                                                      · assigned_thread
                                                                      · constructor
                                                                        · exact ⟨[8], Or.inl rfl⟩
                                                                        · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                                          intros <;> subst_vars <;> trivial
                                                                      · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                                      · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                                          integerAssignedError]
                                                                  | ok linear =>
                                                                      dsimp only
                                                                      rw [observeConstructorAction_run]
                                                                      cases (ops.assignedScalar false array linear).run afterIndex with
                                                                      | none => trivial
                                                                      | some pair =>
                                                                          rcases pair with ⟨reply, afterAssigned⟩
                                                                          cases reply with
                                                                          | error error =>
                                                                              let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                                                [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterBounds, .bounds array converted (.ok (.inl true))), (afterBounds, afterStyle, .style array (.ok (.inl unit))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterComparison, .notOne count (int 1) (.ok (.inl true))), (afterComparison, afterIndex, .linear array converted (.ok linear)), (afterIndex, afterAssigned, .scalar false array linear (.error error))]
                                                                              change ConstructorStateThread initial afterAssigned recorded ∧
                                                                                IntegerAssignedOrder true (recorded.map (fun record => record.2.2)) ∧
                                                                                IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                                                IntegerAssignedTerminal (.error error) (recorded.map (fun record => record.2.2))
                                                                              refine ⟨?_, ?_, ?_, ?_⟩
                                                                              · assigned_thread
                                                                              · constructor
                                                                                · exact ⟨[], Or.inl rfl⟩
                                                                                · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                                                  intros <;> subst_vars <;> trivial
                                                                              · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                                              · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                                                  integerAssignedError]
                                                                          | ok answer =>
                                                                              dsimp only
                                                                              let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                                                [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterBounds, .bounds array converted (.ok (.inl true))), (afterBounds, afterStyle, .style array (.ok (.inl unit))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterComparison, .notOne count (int 1) (.ok (.inl true))), (afterComparison, afterIndex, .linear array converted (.ok linear)), (afterIndex, afterAssigned, .scalar false array linear (.ok answer))]
                                                                              change ConstructorStateThread initial afterAssigned recorded ∧
                                                                                IntegerAssignedOrder true (recorded.map (fun record => record.2.2)) ∧
                                                                                IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                                                IntegerAssignedTerminal (.ok answer) (recorded.map (fun record => record.2.2))
                                                                              refine ⟨?_, ?_, ?_, ?_⟩
                                                                              · assigned_thread
                                                                              · constructor
                                                                                · exact ⟨[], Or.inl rfl⟩
                                                                                · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                                                  intros <;> subst_vars <;> trivial
                                                                              · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                                              · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                                                  integerAssignedError]
                                  | inr styleValue =>
                                      rw [observeConstructorAction_bind_run]
                                      cases (ops.length converted).run afterStyle with
                                      | none => trivial
                                      | some pair =>
                                          rcases pair with ⟨reply, afterLength⟩
                                          cases reply with
                                          | error error =>
                                              let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterBounds, .bounds array converted (.ok (.inl true))), (afterBounds, afterStyle, .style array (.ok (.inr styleValue))), (afterStyle, afterLength, .length converted (.error error))]
                                              change ConstructorStateThread initial afterLength recorded ∧
                                                IntegerAssignedOrder true (recorded.map (fun record => record.2.2)) ∧
                                                IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                IntegerAssignedTerminal (.error error) (recorded.map (fun record => record.2.2))
                                              refine ⟨?_, ?_, ?_, ?_⟩
                                              · assigned_thread
                                              · constructor
                                                · exact ⟨[4, 7, 8], Or.inl rfl⟩
                                                · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                  intros <;> subst_vars <;> trivial
                                              · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                              · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                  integerAssignedError]
                                          | ok count =>
                                              dsimp only
                                              rw [observeConstructorAction_bind_run]
                                              cases (ops.ndims array).run afterLength with
                                              | none => trivial
                                              | some pair =>
                                                  rcases pair with ⟨reply, afterDimensions⟩
                                                  cases reply with
                                                  | error error =>
                                                      let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                        [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterBounds, .bounds array converted (.ok (.inl true))), (afterBounds, afterStyle, .style array (.ok (.inr styleValue))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterDimensions, .dimensions array (.error error))]
                                                      change ConstructorStateThread initial afterDimensions recorded ∧
                                                        IntegerAssignedOrder true (recorded.map (fun record => record.2.2)) ∧
                                                        IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                        IntegerAssignedTerminal (.error error) (recorded.map (fun record => record.2.2))
                                                      refine ⟨?_, ?_, ?_, ?_⟩
                                                      · assigned_thread
                                                      · constructor
                                                        · exact ⟨[6, 9, 10], Or.inr (Or.inr (Or.inl rfl))⟩
                                                        · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                          intros <;> subst_vars <;> trivial
                                                      · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                      · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                          integerAssignedError]
                                                  | ok dimensions =>
                                                      dsimp only
                                                      rw [observeConstructorAction_bind_run]
                                                      cases (ops.notEqualDimensions count dimensions).run afterDimensions with
                                                      | none => trivial
                                                      | some pair =>
                                                          rcases pair with ⟨reply, afterComparison⟩
                                                          cases reply with
                                                          | error error =>
                                                              let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                                [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterBounds, .bounds array converted (.ok (.inl true))), (afterBounds, afterStyle, .style array (.ok (.inr styleValue))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterDimensions, .dimensions array (.ok dimensions)), (afterDimensions, afterComparison, .notDimensions count dimensions (.error error))]
                                                              change ConstructorStateThread initial afterComparison recorded ∧
                                                                IntegerAssignedOrder true (recorded.map (fun record => record.2.2)) ∧
                                                                IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                                IntegerAssignedTerminal (.error error) (recorded.map (fun record => record.2.2))
                                                              refine ⟨?_, ?_, ?_, ?_⟩
                                                              · assigned_thread
                                                              · constructor
                                                                · exact ⟨[9, 10], Or.inr (Or.inr (Or.inl rfl))⟩
                                                                · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                                  intros <;> subst_vars <;> trivial
                                                              · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                              · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                                  integerAssignedError]
                                                          | ok comparison =>
                                                              dsimp only
                                                              cases comparison with
                                                              | inr other =>
                                                                  let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                                    [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterBounds, .bounds array converted (.ok (.inl true))), (afterBounds, afterStyle, .style array (.ok (.inr styleValue))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterDimensions, .dimensions array (.ok dimensions)), (afterDimensions, afterComparison, .notDimensions count dimensions (.ok (.inr other)))]
                                                                  change ConstructorStateThread initial afterComparison recorded ∧
                                                                    IntegerAssignedOrder true (recorded.map (fun record => record.2.2)) ∧
                                                                    IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                                    IntegerAssignedTerminal (.error (.inl .typeError)) (recorded.map (fun record => record.2.2))
                                                                  refine ⟨?_, ?_, ?_, ?_⟩
                                                                  · assigned_thread
                                                                  · constructor
                                                                    · exact ⟨[9, 10], Or.inr (Or.inr (Or.inl rfl))⟩
                                                                    · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                                      intros <;> subst_vars <;> trivial
                                                                  · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                                  · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                                      integerAssignedError]
                                                              | inl different =>
                                                                  cases different with
                                                                  | false =>
                                                                      simp only [regionQueryBool, pure_bind, Bool.false_eq_true, ↓reduceIte, bind_assoc]
                                                                      have caught := novemberObservedAccessCatch ops array converted afterComparison [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterBounds, .bounds array converted (.ok (.inl true))), (afterBounds, afterStyle, .style array (.ok (.inr styleValue))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterDimensions, .dimensions array (.ok dimensions)), (afterDimensions, afterComparison, .notDimensions count dimensions (.ok (.inl false)))]
                                                                      simp only [observeIntegerAssignedOps] at caught
                                                                      simp only [List.nil_append, List.cons_append]
                                                                      cases actual : (ops.getindexSplat array converted).run afterComparison with
                                                                      | none =>
                                                                          rw [actual] at caught
                                                                          rw [caught]
                                                                          trivial
                                                                      | some pair =>
                                                                          rcases pair with ⟨reply, afterAccess⟩
                                                                          cases reply with
                                                                          | ok value =>
                                                                              rw [actual] at caught
                                                                              rw [caught]
                                                                              let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                                                [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterBounds, .bounds array converted (.ok (.inl true))), (afterBounds, afterStyle, .style array (.ok (.inr styleValue))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterDimensions, .dimensions array (.ok dimensions)), (afterDimensions, afterComparison, .notDimensions count dimensions (.ok (.inl false))), (afterComparison, afterAccess, .access array converted (.ok value))]
                                                                              change ConstructorStateThread initial afterAccess recorded ∧
                                                                                IntegerAssignedOrder true (recorded.map (fun record => record.2.2)) ∧
                                                                                IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                                                IntegerAssignedTerminal (.ok (.inl true)) (recorded.map (fun record => record.2.2))
                                                                              refine ⟨?_, ?_, ?_, ?_⟩
                                                                              · assigned_thread
                                                                              · constructor
                                                                                · exact ⟨[], Or.inr (Or.inr (Or.inr (rfl)))⟩
                                                                                · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                                                  intros <;> subst_vars <;> trivial
                                                                              · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                                              · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                                                  integerAssignedError]
                                                                          | error error =>
                                                                              cases error with
                                                                              | inr custom =>
                                                                                  rw [actual] at caught
                                                                                  rw [caught]
                                                                                  let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                                                    [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterBounds, .bounds array converted (.ok (.inl true))), (afterBounds, afterStyle, .style array (.ok (.inr styleValue))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterDimensions, .dimensions array (.ok dimensions)), (afterDimensions, afterComparison, .notDimensions count dimensions (.ok (.inl false))), (afterComparison, afterAccess, .access array converted (.error (.inr custom)))]
                                                                                  change ConstructorStateThread initial afterAccess recorded ∧
                                                                                    IntegerAssignedOrder true (recorded.map (fun record => record.2.2)) ∧
                                                                                    IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                                                    IntegerAssignedTerminal (.error (.inr custom)) (recorded.map (fun record => record.2.2))
                                                                                  refine ⟨?_, ?_, ?_, ?_⟩
                                                                                  · assigned_thread
                                                                                  · constructor
                                                                                    · exact ⟨[], Or.inr (Or.inr (Or.inr (rfl)))⟩
                                                                                    · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                                                      intros <;> subst_vars <;> trivial
                                                                                  · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                                                  · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                                                      integerAssignedError]
                                                                              | inl builtin =>
                                                                                  rw [actual] at caught
                                                                                  rcases caught with ⟨classed, equality⟩ | ⟨classed, equality⟩
                                                                                  · rw [equality]
                                                                                    let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                                                      [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterBounds, .bounds array converted (.ok (.inl true))), (afterBounds, afterStyle, .style array (.ok (.inr styleValue))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterDimensions, .dimensions array (.ok dimensions)), (afterDimensions, afterComparison, .notDimensions count dimensions (.ok (.inl false))), (afterComparison, afterAccess, .access array converted (.error (.inl builtin)))]
                                                                                    change ConstructorStateThread initial afterAccess recorded ∧
                                                                                      IntegerAssignedOrder true (recorded.map (fun record => record.2.2)) ∧
                                                                                      IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                                                      IntegerAssignedTerminal (.ok (.inl false)) (recorded.map (fun record => record.2.2))
                                                                                    refine ⟨?_, ?_, ?_, ?_⟩
                                                                                    · assigned_thread
                                                                                    · constructor
                                                                                      · exact ⟨[], Or.inr (Or.inr (Or.inr (rfl)))⟩
                                                                                      · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                                                        intros <;> subst_vars <;> trivial
                                                                                    · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                                                    · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                                                        integerAssignedError, classed]
                                                                                      exact ⟨array, converted, builtin, ⟨rfl, rfl, rfl⟩, classed⟩
                                                                                  · rw [equality]
                                                                                    let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                                                      [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterBounds, .bounds array converted (.ok (.inl true))), (afterBounds, afterStyle, .style array (.ok (.inr styleValue))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterDimensions, .dimensions array (.ok dimensions)), (afterDimensions, afterComparison, .notDimensions count dimensions (.ok (.inl false))), (afterComparison, afterAccess, .access array converted (.error (.inl builtin)))]
                                                                                    change ConstructorStateThread initial afterAccess recorded ∧
                                                                                      IntegerAssignedOrder true (recorded.map (fun record => record.2.2)) ∧
                                                                                      IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                                                      IntegerAssignedTerminal (.error (.inl builtin)) (recorded.map (fun record => record.2.2))
                                                                                    refine ⟨?_, ?_, ?_, ?_⟩
                                                                                    · assigned_thread
                                                                                    · constructor
                                                                                      · exact ⟨[], Or.inr (Or.inr (Or.inr (rfl)))⟩
                                                                                      · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                                                        intros <;> subst_vars <;> trivial
                                                                                    · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                                                    · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                                                        integerAssignedError, classed]
                                                                  | true =>
                                                                      simp only [regionQueryBool, pure_bind, Bool.false_eq_true, ↓reduceIte, bind_assoc]
                                                                      rw [observeConstructorAction_bind_run]
                                                                      cases (ops.toSubscriptsSplat array converted).run afterComparison with
                                                                      | none => trivial
                                                                      | some pair =>
                                                                          rcases pair with ⟨reply, afterIndex⟩
                                                                          cases reply with
                                                                          | error error =>
                                                                              let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                                                [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterBounds, .bounds array converted (.ok (.inl true))), (afterBounds, afterStyle, .style array (.ok (.inr styleValue))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterDimensions, .dimensions array (.ok dimensions)), (afterDimensions, afterComparison, .notDimensions count dimensions (.ok (.inl true))), (afterComparison, afterIndex, .subscripts array converted (.error error))]
                                                                              change ConstructorStateThread initial afterIndex recorded ∧
                                                                                IntegerAssignedOrder true (recorded.map (fun record => record.2.2)) ∧
                                                                                IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                                                IntegerAssignedTerminal (.error error) (recorded.map (fun record => record.2.2))
                                                                              refine ⟨?_, ?_, ?_, ?_⟩
                                                                              · assigned_thread
                                                                              · constructor
                                                                                · exact ⟨[10], Or.inr (Or.inr (Or.inl rfl))⟩
                                                                                · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                                                  intros <;> subst_vars <;> trivial
                                                                              · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                                              · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                                                  integerAssignedError]
                                                                          | ok subscripts =>
                                                                              dsimp only
                                                                              rw [observeConstructorAction_run]
                                                                              cases (ops.assignedSplat false array subscripts).run afterIndex with
                                                                              | none => trivial
                                                                              | some pair =>
                                                                                  rcases pair with ⟨reply, afterAssigned⟩
                                                                                  cases reply with
                                                                                  | error error =>
                                                                                      let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                                                        [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterBounds, .bounds array converted (.ok (.inl true))), (afterBounds, afterStyle, .style array (.ok (.inr styleValue))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterDimensions, .dimensions array (.ok dimensions)), (afterDimensions, afterComparison, .notDimensions count dimensions (.ok (.inl true))), (afterComparison, afterIndex, .subscripts array converted (.ok subscripts)), (afterIndex, afterAssigned, .splat false array subscripts (.error error))]
                                                                                      change ConstructorStateThread initial afterAssigned recorded ∧
                                                                                        IntegerAssignedOrder true (recorded.map (fun record => record.2.2)) ∧
                                                                                        IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                                                        IntegerAssignedTerminal (.error error) (recorded.map (fun record => record.2.2))
                                                                                      refine ⟨?_, ?_, ?_, ?_⟩
                                                                                      · assigned_thread
                                                                                      · constructor
                                                                                        · exact ⟨[], Or.inr (Or.inr (Or.inl rfl))⟩
                                                                                        · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                                                          intros <;> subst_vars <;> trivial
                                                                                      · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                                                      · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                                                          integerAssignedError]
                                                                                  | ok answer =>
                                                                                      dsimp only
                                                                                      let recorded : List (S × S × IntegerAssignedEvent Extra A Integer Value Other) :=
                                                                                        [(initial, afterConvert, .convert array indices (.ok converted)), (afterConvert, afterBounds, .bounds array converted (.ok (.inl true))), (afterBounds, afterStyle, .style array (.ok (.inr styleValue))), (afterStyle, afterLength, .length converted (.ok count)), (afterLength, afterDimensions, .dimensions array (.ok dimensions)), (afterDimensions, afterComparison, .notDimensions count dimensions (.ok (.inl true))), (afterComparison, afterIndex, .subscripts array converted (.ok subscripts)), (afterIndex, afterAssigned, .splat false array subscripts (.ok answer))]
                                                                                      change ConstructorStateThread initial afterAssigned recorded ∧
                                                                                        IntegerAssignedOrder true (recorded.map (fun record => record.2.2)) ∧
                                                                                        IntegerAssignedDataflow array indices (recorded.map (fun record => record.2.2)) ∧
                                                                                        IntegerAssignedTerminal (.ok answer) (recorded.map (fun record => record.2.2))
                                                                                      refine ⟨?_, ?_, ?_, ?_⟩
                                                                                      · assigned_thread
                                                                                      · constructor
                                                                                        · exact ⟨[], Or.inr (Or.inr (Or.inl rfl))⟩
                                                                                        · simp [recorded, integerAssignedPhase] <;> (repeat' apply And.intro) <;>
                                                                                          intros <;> subst_vars <;> trivial
                                                                                      · simp [recorded, IntegerAssignedDataflow, novemberNativeOne]
                                                                                      · simp [recorded, IntegerAssignedTerminal, novemberForallSplitError_cons,
                                                                                          integerAssignedError]

private theorem novemberIntegerAssigned : IntegerAssignedObservations := by
  intro Extra S A Integer Value Other ops check array indices initial _
  cases check
  · exact assignedUnchecked ops array indices initial
  · exact assignedChecked ops array indices initial

theorem IntegerAssignedObservationsReasonable_proven : IntegerAssignedObservationsReasonable := by
  intro Extra S A Integer Value Other ops check array indices initial _ arity
  exact novemberIntegerAssigned Extra S A Integer Value Other ops check array indices initial arity

theorem IntegerAssignedObservations_proven : IntegerAssignedObservations :=
  novemberIntegerAssigned

end JuliaLean.Proofs.base.multidimensional.Models2Group3
