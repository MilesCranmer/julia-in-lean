import JuliaLean.Proofs.base.multidimensional.predicate_contracts

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Reasonable

private theorem earlyIntOneValue : (int 1).val = 1 := by
  exact wrapInt_of_inRange .i64 1 (by decide)

private def earlyAllAnswer {E O : Type} (missing : Bool) :
    List (RegionTruth O) → Except (RegionPredicateException E) (RegionTruth O)
  | [] => .ok (regionAllDone missing)
  | .bool false :: _ => .ok (.bool false)
  | .bool true :: rest => earlyAllAnswer missing rest
  | .missing :: rest => earlyAllAnswer true rest
  | .other _ :: _ => .error (.inl (.inl .typeError))

private theorem regionAndBool (a b : Bool) :
    JuliaLean.base.bool.andBool a b = (a && b) := by
  cases a <;> cases b <;> rfl

private theorem earlyAllBoolAnswer {E O : Type} (values : List Bool) :
    earlyAllAnswer (E := E) false
      (values.map (Models1Group6.MaskTruth.bool (Other := O))) =
      .ok (.bool (regionAllBoolTuple values)) := by
  induction values with
  | nil => rfl
  | cons value rest ih =>
      cases value with
      | true => simpa [earlyAllAnswer, regionAllBoolTuple, regionAndBool] using ih
      | false =>
          have fold : ∀ remaining : List Bool,
              remaining.foldl JuliaLean.base.bool.andBool false = false := by
            intro remaining
            induction remaining with
            | nil => rfl
            | cons head tail ih => simpa [regionAndBool] using ih
          simp [earlyAllAnswer, regionAllBoolTuple, regionAndBool, fold]

private theorem earlyAllBoolProjection {O : Type} (fields : List (RegionTruth O))
    (values : List Bool)
    (projection : fields.mapM (fun value => match value with
      | .bool value => some value | _ => none) = some values) :
    fields = values.map (Models1Group6.MaskTruth.bool (Other := O)) := by
  induction fields generalizing values with
  | nil =>
      have empty : values = [] := Option.some.inj projection.symm
      subst values
      rfl
  | cons field rest ih =>
      cases field with
      | missing => simp at projection
      | other other => simp at projection
      | bool value =>
          cases remaining : rest.mapM (fun value => match value with
              | .bool value => some value | _ => none) with
          | none => simp [remaining] at projection
          | some tail =>
              have shape : value :: tail = values := by simpa [remaining] using projection
              subst values
              simp only [List.map_cons]
              rw [ih tail remaining]

section
attribute [local instance] regionPredicateError regionPredicateRangeError

private theorem earlyAllRecursiveRun {E S Tag O : Type} (tag : O → Tag)
    (fields : List (RegionTruth O)) (missing : Bool) (state : S) :
    (regionAllTupleRecursive (defaultRegionAllOps (E := E) tag) missing fields).run state =
      some (earlyAllAnswer missing fields, state) := by
  induction fields generalizing missing with
  | nil =>
      simp [regionAllTupleRecursive, defaultRegionAllOps, earlyAllAnswer,
        ExceptT.run, ExceptT.mk, Pure.pure, ExceptT.pure, StateT.pure]
  | cons field rest ih =>
      rw [regionAllTupleRecursive]
      simp only [defaultRegionAllOps, ite_self]
      cases field with
      | bool value =>
          cases value <;>
            simp [regionTruthIdentity, regionTruthIsMissing, JuliaLean.base.operators.identity,
              JuliaLean.base.essentials.ismissing, Models1Group6.maskRequireBool,
              earlyAllAnswer, ih, ExceptT.run, ExceptT.mk,
              Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind,
              Pure.pure, ExceptT.pure, StateT.pure]
          exact ih missing
      | missing =>
          simp [regionTruthIdentity, regionTruthIsMissing, JuliaLean.base.operators.identity,
            JuliaLean.base.essentials.ismissing, Models1Group6.maskRequireBool,
            earlyAllAnswer, ih, ExceptT.run, ExceptT.mk,
            Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind,
            Pure.pure, ExceptT.pure, StateT.pure]
          exact ih true
      | other other =>
          simp [regionTruthIdentity, regionTruthIsMissing, Models1Group6.maskRequireBool,
            defaultRegionAllOps, regionPredicateError, earlyAllAnswer,
            ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
            StateT.bind, Option.bind, Pure.pure, ExceptT.pure, StateT.pure,
            MonadExceptOf.throw]
          rfl

private theorem wrapAfterMaximum :
    wrapInt .i64 9223372036854775808 = -9223372036854775808 := by
  have bounds := (int 9223372036854775808).property
  have congruent := Models1Group5.Topic9.scalar7_wrap_mod 9223372036854775808
  change -9223372036854775808 ≤ wrapInt .i64 9223372036854775808 ∧
    wrapInt .i64 9223372036854775808 ≤ 9223372036854775807 at bounds
  change wrapInt .i64 9223372036854775808 % 18446744073709551616 =
    9223372036854775808 % 18446744073709551616 at congruent
  omega

private theorem earlyAllLoopRunFull {E S Tag O : Type} (tag : O → Tag)
    (fields rest : List (RegionTruth O)) (arity : (fields.length : Int) ≤ IntTy.max .i64)
    (position : Nat) (count : position + rest.length = fields.length)
    (index : I64) (indexValue : index.val = wrapInt .i64 ((position : Int) + 1))
    (missing : Bool) (state : S) :
    (regionAllTupleLoop.loop (defaultRegionAllOps (E := E) tag) fields missing index rest).run state =
      some (earlyAllAnswer missing rest, state) := by
  have lengthValue : (int (fields.length : Int)).val = (fields.length : Int) :=
    wrapInt_of_inRange .i64 _ ⟨Int.le_trans (by decide) (Int.natCast_nonneg _), arity⟩
  change (fields.length : Int) ≤ 9223372036854775807 at arity
  induction rest generalizing position index missing with
  | nil =>
      simp only [List.length_nil, Nat.add_zero] at count
      have outside : ¬1 ≤ index.val ∨ ¬index.val ≤ (fields.length : Int) := by
        by_cases room : (fields.length : Int) < 9223372036854775807
        · have fits : IntTy.min .i64 ≤ (fields.length : Int) + 1 ∧
              (fields.length : Int) + 1 ≤ IntTy.max .i64 := by
            change -9223372036854775808 ≤ (fields.length : Int) + 1 ∧
              (fields.length : Int) + 1 ≤ 9223372036854775807
            omega
          have after : index.val = (fields.length : Int) + 1 := by
            rw [indexValue, count, wrapInt_of_inRange .i64 _ fits]
          exact Or.inr (by omega)
        · have boundary : (fields.length : Int) = 9223372036854775807 := by omega
          have wrapped : index.val = -9223372036854775808 := by
            rw [indexValue, count, boundary]
            exact wrapAfterMaximum
          exact Or.inl (by omega)
      rw [regionAllTupleLoop.loop]
      rcases outside with below | above
      · simp [JuliaLean.Proofs.base.int.le_eq, earlyIntOneValue, below,
          earlyAllAnswer, ExceptT.run, ExceptT.mk, Pure.pure, ExceptT.pure, StateT.pure]
      · simp [JuliaLean.Proofs.base.int.le_eq, lengthValue, above,
          earlyAllAnswer, ExceptT.run, ExceptT.mk, Pure.pure, ExceptT.pure, StateT.pure]
  | cons field rest ih =>
      have fits : IntTy.min .i64 ≤ (position : Int) + 1 ∧
          (position : Int) + 1 ≤ IntTy.max .i64 := by
        change -9223372036854775808 ≤ (position : Int) + 1 ∧
          (position : Int) + 1 ≤ 9223372036854775807
        simp only [List.length_cons] at count
        omega
      have indexPlain : index.val = (position : Int) + 1 := by
        rw [indexValue, wrapInt_of_inRange .i64 _ fits]
      have lower : 1 ≤ index.val := by omega
      have upper : index.val ≤ (fields.length : Int) := by
        simp only [List.length_cons] at count
        omega
      have nextValue : (JuliaLean.base.int.add index (int 1)).val =
          wrapInt .i64 (((position + 1 : Nat) : Int) + 1) := by
        rw [JuliaLean.base.int.add, JuliaLean.Proofs.base.int.add_int_val,
          earlyIntOneValue, indexPlain]
        congr 1 <;> omega
      have nextCount : position + 1 + rest.length = fields.length := by
        simp only [List.length_cons] at count
        omega
      rw [regionAllTupleLoop.loop]
      simp only [JuliaLean.Proofs.base.int.le_eq, earlyIntOneValue, lengthValue,
        lower, upper, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases field with
      | bool value =>
          cases value <;>
            simp [regionTruthIdentity, regionTruthIsMissing, JuliaLean.base.operators.identity,
              JuliaLean.base.essentials.ismissing, Models1Group6.maskRequireBool,
              earlyAllAnswer, ih (position + 1) nextCount _ nextValue,
              ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
              StateT.bind, Option.bind, Pure.pure, ExceptT.pure, StateT.pure]
          exact ih (position + 1) nextCount _ nextValue missing
      | missing =>
          simp [regionTruthIdentity, regionTruthIsMissing, JuliaLean.base.operators.identity,
            JuliaLean.base.essentials.ismissing, Models1Group6.maskRequireBool,
            earlyAllAnswer, ih (position + 1) nextCount _ nextValue,
            ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
            StateT.bind, Option.bind, Pure.pure, ExceptT.pure, StateT.pure]
          exact ih (position + 1) nextCount _ nextValue true
      | other other =>
          simp [regionTruthIdentity, regionTruthIsMissing, Models1Group6.maskRequireBool,
            defaultRegionAllOps, regionPredicateError, earlyAllAnswer,
            ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
            StateT.bind, Option.bind, Pure.pure, ExceptT.pure, StateT.pure,
            MonadExceptOf.throw]
          rfl

private theorem earlyAllDefaultRunFull {E S Tag O : Type} [DecidableEq Tag] (tag : O → Tag)
    (fields : List (RegionTruth O)) (arity : (fields.length : Int) ≤ IntTy.max .i64) (state : S) :
    (regionAllResult (defaultRegionAllOps (E := E) tag) (.inl fields)).run state =
      some (earlyAllAnswer false fields, state) := by
  unfold regionAllResult regionAllTupleTwo
  simp only [defaultRegionAllOps, ite_self]
  let ops := defaultRegionAllOps (E := E) (S := S) tag
  let useLoop := regionAllIsNTuple ops fields ||
    JuliaLean.base.int.lt (int 32) (int (fields.length : Int))
  change (if useLoop then regionAllTupleLoop ops fields
    else regionAllTupleRecursive ops false fields).run state = _
  by_cases h : useLoop = true
  · rw [if_pos h]
    unfold regionAllTupleLoop
    simp only [ops, defaultRegionAllOps, ite_self]
    let projected := fields.mapM (fun value => match value with
      | .bool value => some value | _ => none)
    change (match projected with
      | some values => (pure (.bool (regionAllBoolTuple values)) :
          RegionPredicateM E S (RegionTruth O))
      | none => regionAllTupleLoop.loop ops fields false (int 1) fields).run state = _
    cases projection : projected with
    | none =>
        exact earlyAllLoopRunFull tag fields fields arity 0 (by omega) (int 1) rfl false state
    | some values =>
        have shape := earlyAllBoolProjection fields values projection
        rw [shape, earlyAllBoolAnswer]
        rfl
  · rw [if_neg h]
    exact earlyAllRecursiveRun tag fields false state

end

private theorem earlyForallGetCons {A : Type} (head : A) (tail : List A)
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

private def earlyAllErases {E S Event A : Type}
    (plain : RegionPredicateM E S A)
    (observed : RegionPredicateM E (S × List (S × S × Event)) A) : Prop :=
  ∀ state prior,
    ((observed.run (state, prior)).map fun (answer, (final, _)) => (answer, final)) =
      plain.run state

private theorem earlyAllErasesPure {E S Event A : Type} (value : A) :
    earlyAllErases (E := E) (S := S) (Event := Event) (pure value) (pure value) := by
  intro state prior
  rfl

private theorem earlyAllErasesThrow {E S Event A : Type} (error : RegionPredicateException E) :
    earlyAllErases (S := S) (Event := Event)
      (throw error : RegionPredicateM E S A) (throw error) := by
  intro state prior
  rfl

private theorem earlyAllPredicateBindRun {E S A B : Type}
    (action : RegionPredicateM E S A) (next : A → RegionPredicateM E S B) (state : S) :
    (action >>= next).run state =
      match action.run state with
      | none => none
      | some (.error error, final) => some (.error error, final)
      | some (.ok value, final) => (next value).run final := by
  simp only [ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
    StateT.bind, Option.bind, Pure.pure, StateT.pure]
  cases action state with
  | none => rfl
  | some pair => rcases pair with ⟨reply, final⟩; cases reply <;> rfl

private theorem earlyAllObservedBindRun {E S Event A B : Type}
    (action : RegionPredicateM E S A) (event : Except (RegionPredicateException E) A → Event)
    (next : A → RegionPredicateM E (S × List (S × S × Event)) B)
    (state : S) (prior : List (S × S × Event)) :
    (observeRegionPredicateAction action event >>= next).run (state, prior) =
      match action.run state with
      | none => none
      | some (.error error, final) =>
          some (.error error, (final, prior ++ [(state, final, event (.error error))]))
      | some (.ok value, final) =>
          (next value).run (final, prior ++ [(state, final, event (.ok value))]) := by
  rw [earlyAllPredicateBindRun]
  unfold observeRegionPredicateAction
  simp only [ExceptT.run, ExceptT.mk]
  cases action state with
  | none => rfl
  | some pair => rcases pair with ⟨reply, final⟩; cases reply <;> rfl

private theorem earlyAllErasesBind {E S Event A B : Type}
    (plain : RegionPredicateM E S A)
    (observed : RegionPredicateM E (S × List (S × S × Event)) A)
    (plainNext : A → RegionPredicateM E S B)
    (observedNext : A → RegionPredicateM E (S × List (S × S × Event)) B)
    (first : earlyAllErases plain observed)
    (remaining : ∀ value, earlyAllErases (plainNext value) (observedNext value)) :
    earlyAllErases (plain >>= plainNext) (observed >>= observedNext) := by
  intro state prior
  rw [earlyAllPredicateBindRun, earlyAllPredicateBindRun]
  have erased := first state prior
  cases actual : observed.run (state, prior) with
  | none =>
      simp only [actual, Option.map_none] at erased
      rw [← erased]
      rfl
  | some pair =>
      rcases pair with ⟨reply, middle, records⟩
      simp only [actual, Option.map_some] at erased
      rw [← erased]
      cases reply with
      | error error => rfl
      | ok value => exact remaining value middle records

private theorem earlyAllErasesObserve {E S Event A : Type}
    (action : RegionPredicateM E S A) (event : Except (RegionPredicateException E) A → Event) :
    earlyAllErases action (observeRegionPredicateAction action event) := by
  intro state prior
  unfold observeRegionPredicateAction
  simp only [ExceptT.run, ExceptT.mk]
  cases action state with
  | none => rfl
  | some pair => rcases pair with ⟨reply, final⟩; rfl

private theorem earlyAllIdentityErases {E S Tag O T : Type}
    (ops : RegionAllOps (RegionPredicateM E S) Tag O T) (field : RegionTruth O) :
    earlyAllErases (regionTruthIdentity ops field)
      (regionTruthIdentity (observeRegionAllOps id ops) field) := by
  cases field with
  | bool value => exact earlyAllErasesPure _
  | missing => exact earlyAllErasesPure _
  | other value => exact earlyAllErasesObserve _ _

private theorem earlyAllIsMissingErases {E S Tag O T : Type}
    (ops : RegionAllOps (RegionPredicateM E S) Tag O T) (field : RegionTruth O) :
    earlyAllErases (regionTruthIsMissing ops field)
      (regionTruthIsMissing (observeRegionAllOps id ops) field) := by
  cases field with
  | bool value => exact earlyAllErasesPure _
  | missing => exact earlyAllErasesPure _
  | other value => exact earlyAllErasesObserve _ _

section
attribute [local instance] regionPredicateError regionPredicateRangeError

private def earlyAllStep {m : Type → Type} [Monad m] [MonadExceptOf Error m]
    {Tag O T : Type} (ops : RegionAllOps m Tag O T) (field : RegionTruth O)
    (missing : Bool) (next : Bool → m (RegionTruth O)) : m (RegionTruth O) := do
  let value ← regionTruthIdentity ops field
  if ← Models1Group6.maskRequireBool (← regionTruthIsMissing ops value) then next true
  else if ← Models1Group6.maskRequireBool value then next missing
  else pure (.bool false)

private theorem earlyAllStepErases {E S Tag O T : Type}
    (ops : RegionAllOps (RegionPredicateM E S) Tag O T) (field : RegionTruth O) (missing : Bool)
    (plainNext : Bool → RegionPredicateM E S (RegionTruth O))
    (observedNext : Bool → RegionPredicateM E
      (S × List (S × S × RegionAllEvent E O T)) (RegionTruth O))
    (remaining : ∀ flag, earlyAllErases (plainNext flag) (observedNext flag)) :
    earlyAllErases (earlyAllStep ops field missing plainNext)
      (earlyAllStep (observeRegionAllOps id ops) field missing observedNext) := by
  unfold earlyAllStep
  apply earlyAllErasesBind
  · exact earlyAllIdentityErases ops field
  · intro value
    apply earlyAllErasesBind
    · exact earlyAllIsMissingErases ops value
    · intro missingResult
      cases missingResult with
      | missing => exact earlyAllErasesThrow _
      | other _ => exact earlyAllErasesThrow _
      | bool answer =>
          cases answer with
          | true => simpa only [Models1Group6.maskRequireBool, pure_bind, ↓reduceIte] using remaining true
          | false =>
              cases value with
              | missing => exact earlyAllErasesThrow _
              | other _ => exact earlyAllErasesThrow _
              | bool answer =>
                  cases answer with
                  | true => simpa only [Models1Group6.maskRequireBool, pure_bind, Bool.false_eq_true, ↓reduceIte] using remaining missing
                  | false => exact earlyAllErasesPure _

private theorem earlyAllRecursiveErases {E S Tag O T : Type}
    (ops : RegionAllOps (RegionPredicateM E S) Tag O T)
    (fields : List (RegionTruth O)) (missing : Bool) :
    earlyAllErases (regionAllTupleRecursive ops missing fields)
      (regionAllTupleRecursive (observeRegionAllOps id ops) missing fields) := by
  induction fields generalizing missing with
  | nil => simp only [regionAllTupleRecursive.eq_def]; exact earlyAllErasesPure _
  | cons field rest ih =>
      rw [regionAllTupleRecursive.eq_def (ops := ops),
        regionAllTupleRecursive.eq_def (ops := observeRegionAllOps id ops)]
      by_cases custom : regionTruthHasOther (field :: rest) = true
      · simp only [custom, ↓reduceIte, observeRegionAllOps]
        cases selected : ops.selectedRecursive (regionTruthIdentity ops) missing (field :: rest) with
        | some action =>
            simp only [selected, Option.map_some]
            exact earlyAllErasesObserve _ _
        | none =>
            simp only [selected, Option.map_none]
            have step := earlyAllStepErases ops field missing
              (fun flag => regionAllTupleRecursive ops flag rest)
              (fun flag => regionAllTupleRecursive (observeRegionAllOps id ops) flag rest) ih
            simpa only [earlyAllStep, observeRegionAllOps, id_eq] using step
      · have native : regionTruthHasOther (field :: rest) = false := by
          cases actual : regionTruthHasOther (field :: rest) <;> simp_all
        simp only [native, Bool.false_eq_true, ↓reduceIte]
        exact earlyAllStepErases ops field missing
          (fun flag => regionAllTupleRecursive ops flag rest)
          (fun flag => regionAllTupleRecursive (observeRegionAllOps id ops) flag rest) ih

private theorem earlyAllLoopErases {E S Tag O T : Type}
    (ops : RegionAllOps (RegionPredicateM E S) Tag O T)
    (fields rest : List (RegionTruth O)) (missing : Bool) (index : I64) :
    earlyAllErases (regionAllTupleLoop.loop ops fields missing index rest)
      (regionAllTupleLoop.loop (observeRegionAllOps id ops) fields missing index rest) := by
  induction rest generalizing missing index with
  | nil =>
      rw [regionAllTupleLoop.loop, regionAllTupleLoop.loop]
      split
      · exact earlyAllErasesPure _
      · exact earlyAllErasesThrow _
  | cons field tail ih =>
      rw [regionAllTupleLoop.loop, regionAllTupleLoop.loop]
      split
      · exact earlyAllErasesPure _
      · exact earlyAllStepErases ops field missing
          (fun flag => regionAllTupleLoop.loop ops fields flag (JuliaLean.base.int.add index (int 1)) tail)
          (fun flag => regionAllTupleLoop.loop (observeRegionAllOps id ops) fields flag
            (JuliaLean.base.int.add index (int 1)) tail) (fun flag => ih flag _)

private theorem earlyAllTupleLoopErases {E S Tag O T : Type}
    (ops : RegionAllOps (RegionPredicateM E S) Tag O T) (fields : List (RegionTruth O)) :
    earlyAllErases (regionAllTupleLoop ops fields)
      (regionAllTupleLoop (observeRegionAllOps id ops) fields) := by
  unfold regionAllTupleLoop
  let projection := fields.mapM (fun value => match value with | .bool b => some b | _ => none)
  have fallback : earlyAllErases
      (match projection with
      | some values => pure (.bool (regionAllBoolTuple values))
      | none => regionAllTupleLoop.loop ops fields false (int 1) fields)
      (match projection with
      | some values => pure (.bool (regionAllBoolTuple values))
      | none => regionAllTupleLoop.loop (observeRegionAllOps id ops) fields false (int 1) fields) := by
    cases projection with
    | some values => exact earlyAllErasesPure _
    | none => exact earlyAllLoopErases ops fields fields false (int 1)
  by_cases custom : regionTruthHasOther fields = true
  · simp only [custom, ↓reduceIte, observeRegionAllOps]
    cases selected : ops.selectedLoop (regionTruthIdentity ops) fields with
    | some action =>
        simp only [selected, Option.map_some]
        exact earlyAllErasesObserve _ _
    | none =>
        simp only [selected, Option.map_none]
        exact fallback
  · have native : regionTruthHasOther fields = false := by
      cases actual : regionTruthHasOther fields <;> simp_all
    simp only [native, Bool.false_eq_true, ↓reduceIte]
    exact fallback

private theorem earlyAllTupleTwoErases {E S Tag O T : Type} [DecidableEq Tag]
    (ops : RegionAllOps (RegionPredicateM E S) Tag O T) (fields : List (RegionTruth O)) :
    earlyAllErases (regionAllTupleTwo ops fields)
      (regionAllTupleTwo (observeRegionAllOps id ops) fields) := by
  unfold regionAllTupleTwo
  by_cases custom : regionTruthHasOther fields = true
  · simp only [custom, ↓reduceIte, observeRegionAllOps]
    cases selected : ops.selectedTwo (regionTruthIdentity ops) fields with
    | some action =>
        simp only [selected, Option.map_some]
        exact earlyAllErasesObserve _ _
    | none =>
        simp only [selected, Option.map_none]
        change earlyAllErases
          (if regionAllIsNTuple ops fields || JuliaLean.base.int.lt (int 32) (int (fields.length : Int)) then
            regionAllTupleLoop ops fields else regionAllTupleRecursive ops false fields)
          (if regionAllIsNTuple ops fields || JuliaLean.base.int.lt (int 32) (int (fields.length : Int)) then
            regionAllTupleLoop (observeRegionAllOps id ops) fields
            else regionAllTupleRecursive (observeRegionAllOps id ops) false fields)
        split
        · exact earlyAllTupleLoopErases ops fields
        · exact earlyAllRecursiveErases ops fields false
  · have native : regionTruthHasOther fields = false := by
      cases actual : regionTruthHasOther fields <;> simp_all
    simp only [native, Bool.false_eq_true, ↓reduceIte]
    have same : regionAllIsNTuple (observeRegionAllOps id ops) fields = regionAllIsNTuple ops fields := rfl
    rw [same]
    split
    · exact earlyAllTupleLoopErases ops fields
    · exact earlyAllRecursiveErases ops fields false

private theorem earlyAllResultErases {E S Tag O T : Type} [DecidableEq Tag]
    (ops : RegionAllOps (RegionPredicateM E S) Tag O T)
    (argument : Sum (List (RegionTruth O)) T) :
    earlyAllErases (regionAllResult ops argument)
      (regionAllResult (observeRegionAllOps id ops) argument) := by
  cases argument with
  | inr other => exact earlyAllErasesObserve _ _
  | inl fields =>
      unfold regionAllResult
      by_cases custom : regionTruthHasOther fields = true
      · simp only [custom, ↓reduceIte, observeRegionAllOps]
        cases selected : ops.selectedOne fields with
        | some action =>
            simp only [selected, Option.map_some]
            exact earlyAllErasesObserve _ _
        | none =>
            simp only [selected, Option.map_none]
            exact earlyAllTupleTwoErases ops fields
      · have native : regionTruthHasOther fields = false := by
          cases actual : regionTruthHasOther fields <;> simp_all
        simp only [native, Bool.false_eq_true, ↓reduceIte]
        exact earlyAllTupleTwoErases ops fields

end

private def earlyAllInternal {E O T : Type} (events : List (RegionAllEvent E O T)) : Prop :=
  ∀ event ∈ events, match event with
    | .identity _ _ | .ismissing _ _ | .recursive _ _ _ => True
    | _ => False

private theorem earlyAllMember {A : Type} (values : List A) (position : Nat) (value : A)
    (present : values[position]? = some value) : value ∈ values := by
  induction values generalizing position with
  | nil => simp at present
  | cons first rest ih =>
      cases position with
      | zero =>
          have same : first = value := Option.some.inj present
          subst value
          exact List.mem_cons_self
      | succ position => exact List.mem_cons_of_mem first (ih position present)

private theorem earlyAllOrderEmpty {E O T : Type} (fields : List (RegionTruth O))
    (result : Except (RegionPredicateException E) (RegionTruth O)) :
    RegionAllCallOrder (T := T) fields [] result := by
  refine ⟨⟨regionTruthOthers fields, rfl⟩, ?_⟩
  intro position event present
  cases present

private theorem earlyAllOrderNativeHead {E O T : Type} (head : RegionTruth O)
    (fields : List (RegionTruth O)) (events : List (RegionAllEvent E O T))
    (result : Except (RegionPredicateException E) (RegionTruth O))
    (native : ∀ other, head ≠ .other other)
    (order : RegionAllCallOrder fields events result) (internal : earlyAllInternal events) :
    RegionAllCallOrder (head :: fields) events result := by
  rcases order with ⟨⟨remaining, prior⟩, calls⟩
  refine ⟨⟨remaining, ?_⟩, ?_⟩
  · cases head with
    | bool value => exact prior
    | missing => exact prior
    | other value => exact False.elim (native value rfl)
  · intro position event present
    have old := calls position event present
    refine ⟨old.1, old.2.1, ?_⟩
    have allowed := internal event (earlyAllMember _ position event present)
    cases event with
    | recursive missing actual reply =>
        rcases old.2.2 with ⟨custom, before, suffix⟩
        exact ⟨custom, head :: before, congrArg (List.cons head) suffix⟩
    | one _ _ | two _ _ | loop _ _ | other _ _ => exact False.elim allowed
    | ismissing _ _ => exact old.2.2
    | identity _ outcome =>
        cases outcome with
        | error _ => trivial
        | ok value => cases value with
          | bool value => cases value <;> exact old.2.2
          | missing => trivial
          | other _ => trivial

private theorem earlyAllOrderIdentityHead {E O T : Type} (input : O) (reply : RegionTruth O)
    (fields : List (RegionTruth O)) (events : List (RegionAllEvent E O T))
    (result : Except (RegionPredicateException E) (RegionTruth O))
    (notFalse : reply ≠ .bool false)
    (order : RegionAllCallOrder fields events result) (internal : earlyAllInternal events) :
    RegionAllCallOrder (.other input :: fields) (.identity input (.ok reply) :: events) result := by
  rcases order with ⟨⟨remaining, prior⟩, calls⟩
  refine ⟨⟨remaining, congrArg (List.cons input) prior⟩, ?_⟩
  intro position event present
  cases position with
  | zero =>
      have same : RegionAllEvent.identity input (.ok reply) = event := Option.some.inj present
      subst event
      refine ⟨?_, ?_, ?_⟩
      · intro error impossible; cases impossible
      · intro answer impossible; cases impossible
      · cases reply with
        | bool answer => cases answer <;> simp_all
        | missing | other _ => trivial
  | succ position =>
      have old := calls position event present
      refine ⟨?_, ?_, ?_⟩
      · intro error failed
        have terminal := old.1 error failed
        exact ⟨by simpa only [List.length_cons, Nat.add_assoc] using congrArg Nat.succ terminal.1,
          terminal.2⟩
      · intro answer direct
        have terminal := old.2.1 answer direct
        exact ⟨by simpa only [List.length_cons, Nat.add_assoc] using congrArg Nat.succ terminal.1,
          terminal.2⟩
      · have allowed := internal event (earlyAllMember _ position event present)
        cases event with
        | identity value answer =>
            cases answer with
            | error error => trivial
            | ok answer =>
                cases answer with
                | missing | other _ => trivial
                | bool flag =>
                    cases flag with
                    | true => trivial
                    | false =>
                        exact ⟨by simpa only [List.length_cons, Nat.add_assoc]
                          using congrArg Nat.succ old.2.2.1, old.2.2.2⟩
        | ismissing value answer =>
            rcases old.2.2 with ⟨⟨original, previous⟩, terminal⟩
            have positive : 0 < position := by
              by_cases zero : position = 0
              · subst position
                have same := present.symm.trans previous
                cases same
              · omega
            refine ⟨⟨original, ?_⟩, ?_⟩
            · have step : position = (position - 1) + 1 := by omega
              change (RegionAllEvent.identity input (.ok reply) :: events)[position]? =
                some (.identity original (.ok (.other value)))
              rw [step]
              exact previous
            · intro value returned invalid
              have endNow := terminal value returned invalid
              exact ⟨by simpa only [List.length_cons, Nat.add_assoc]
                using congrArg Nat.succ endNow.1, endNow.2⟩
        | recursive missing actual answer =>
            rcases old.2.2 with ⟨custom, before, suffix⟩
            exact ⟨custom, .other input :: before, congrArg (List.cons (.other input)) suffix⟩
        | one _ _ | two _ _ | loop _ _ | other _ _ => exact False.elim allowed

private theorem earlyAllOrderMissingHeads {E O T : Type} (input returned : O)
    (fields : List (RegionTruth O)) (events : List (RegionAllEvent E O T))
    (result : Except (RegionPredicateException E) (RegionTruth O))
    (order : RegionAllCallOrder fields events result) (internal : earlyAllInternal events) :
    RegionAllCallOrder (.other input :: fields)
      (.identity input (.ok (.other returned)) :: .ismissing returned (.ok (.bool true)) :: events) result := by
  rcases order with ⟨⟨remaining, prior⟩, calls⟩
  refine ⟨⟨remaining, congrArg (List.cons input) prior⟩, ?_⟩
  intro position event present
  cases position with
  | zero =>
      have same : RegionAllEvent.identity input (.ok (.other returned)) = event := Option.some.inj present
      subst event
      simp [regionAllEventResult, regionAllDirectResult]
  | succ position =>
      cases position with
      | zero =>
          have same : RegionAllEvent.ismissing returned (.ok (.bool true)) = event := Option.some.inj present
          subst event
          refine ⟨?_, ?_, ⟨input, rfl⟩, ?_⟩
          · intro error impossible; cases impossible
          · intro answer impossible; cases impossible
          · intro answer equal invalid
            cases equal
            exact False.elim invalid
      | succ position =>
          have old := calls position event present
          refine ⟨?_, ?_, ?_⟩
          · intro error failed
            have terminal := old.1 error failed
            exact ⟨by simpa only [List.length_cons, Nat.add_assoc]
              using congrArg (fun n => n + 2) terminal.1, terminal.2⟩
          · intro answer direct
            have terminal := old.2.1 answer direct
            exact ⟨by simpa only [List.length_cons, Nat.add_assoc]
              using congrArg (fun n => n + 2) terminal.1, terminal.2⟩
          · have allowed := internal event (earlyAllMember _ position event present)
            cases event with
            | identity value answer =>
                cases answer with
                | error error => trivial
                | ok answer =>
                    cases answer with
                    | missing | other _ => trivial
                    | bool flag =>
                        cases flag with
                        | true => trivial
                        | false =>
                            exact ⟨by simpa only [List.length_cons, Nat.add_assoc]
                              using congrArg (fun n => n + 2) old.2.2.1, old.2.2.2⟩
            | ismissing value answer =>
                rcases old.2.2 with ⟨⟨original, previous⟩, terminal⟩
                have positive : 0 < position := by
                  by_cases zero : position = 0
                  · subst position
                    have same := present.symm.trans previous
                    cases same
                  · omega
                refine ⟨⟨original, ?_⟩, ?_⟩
                · have step : position + 1 = (position - 1) + 2 := by omega
                  change (RegionAllEvent.identity input (.ok (.other returned)) ::
                    RegionAllEvent.ismissing returned (.ok (.bool true)) :: events)[position + 1]? =
                      some (.identity original (.ok (.other value)))
                  rw [step]
                  exact previous
                · intro value returned invalid
                  have endNow := terminal value returned invalid
                  exact ⟨by simpa only [List.length_cons, Nat.add_assoc]
                    using congrArg (fun n => n + 2) endNow.1, endNow.2⟩
            | recursive missing actual answer =>
                rcases old.2.2 with ⟨custom, before, suffix⟩
                exact ⟨custom, .other input :: before, congrArg (List.cons (.other input)) suffix⟩
            | one _ _ | two _ _ | loop _ _ | other _ _ => exact False.elim allowed

private theorem earlyAllOrderIdentityError {E O T : Type} (input : O)
    (fields : List (RegionTruth O)) (error : RegionPredicateException E) :
    RegionAllCallOrder (T := T) (.other input :: fields) [.identity input (.error error)] (.error error) := by
  refine ⟨⟨regionTruthOthers fields, rfl⟩, ?_⟩
  simp [earlyForallGetCons, regionAllEventResult, regionAllDirectResult]

private theorem earlyAllOrderIdentityFalse {E O T : Type} (input : O)
    (fields : List (RegionTruth O)) :
    RegionAllCallOrder (E := E) (T := T) (.other input :: fields)
      [.identity input (.ok (.bool false))] (.ok (.bool false)) := by
  refine ⟨⟨regionTruthOthers fields, rfl⟩, ?_⟩
  simp [earlyForallGetCons, regionAllEventResult, regionAllDirectResult]

private theorem earlyAllOrderMissingError {E O T : Type} (input value : O)
    (fields : List (RegionTruth O)) (error : RegionPredicateException E) :
    RegionAllCallOrder (T := T) (.other input :: fields)
      [.identity input (.ok (.other value)), .ismissing value (.error error)] (.error error) := by
  refine ⟨⟨regionTruthOthers fields, rfl⟩, ?_⟩
  simp [earlyForallGetCons, regionAllEventResult, regionAllDirectResult]

private theorem earlyAllOrderMissingTypeError {E O T : Type} (input value : O)
    (fields : List (RegionTruth O)) (answer : RegionTruth O) (invalid : answer ≠ .bool true) :
    RegionAllCallOrder (T := T) (.other input :: fields)
      [.identity input (.ok (.other value)), .ismissing value (.ok answer)]
      (.error (.inl (.inl .typeError)) : Except (RegionPredicateException E) _) := by
  refine ⟨⟨regionTruthOthers fields, rfl⟩, ?_⟩
  simp [earlyForallGetCons, regionAllEventResult, regionAllDirectResult, invalid]

private theorem earlyAllOrderRecursive {E O T : Type} (fields : List (RegionTruth O))
    (missing : Bool) (result : Except (RegionPredicateException E) (RegionTruth O))
    (custom : regionTruthHasOther fields = true) :
    RegionAllCallOrder (T := T) fields [.recursive missing fields result] result := by
  refine ⟨⟨regionTruthOthers fields, rfl⟩, ?_⟩
  simp [earlyForallGetCons, regionAllEventResult, regionAllDirectResult, custom]

private theorem earlyAllRegionThreadCtor {S Event : Type} (initial final : S)
    (records : List (S × S × Event)) :
    RegionConversionStateThread initial final records ↔ ConstructorStateThread initial final records := by
  constructor
  · intro thread
    refine ⟨?_, ?_, thread.2.2.1⟩
    · cases records with
      | nil => exact thread.1 rfl
      | cons first rest => exact thread.2.1 first rfl
    · intro record last
      exact (thread.2.2.2 record last).symm
  · intro thread
    refine ⟨?_, ?_, thread.2.2, ?_⟩
    · intro empty
      subst records
      exact thread.1
    · intro record atHead
      cases records with
      | nil => cases atHead
      | cons first rest =>
          have same : first = record := Option.some.inj atHead
          subst record
          exact thread.1
    · intro record last
      exact (thread.2.1 record last).symm

private theorem earlyAllRegionThreadOne {S Event : Type} (initial final : S) (event : Event) :
    RegionConversionStateThread initial final [(initial, final, event)] := by
  apply (earlyAllRegionThreadCtor _ _ _).mpr
  exact dimensionStateThread_one _ _ _

private theorem earlyAllRegionThreadTwo {S Event : Type} (initial middle final : S)
    (first second : Event) :
    RegionConversionStateThread initial final [(initial, middle, first), (middle, final, second)] := by
  apply (earlyAllRegionThreadCtor _ _ _).mpr
  exact dimensionStateThread_two _ _ _ _ _

private theorem earlyAllRegionThreadCons {S Event : Type} (initial middle final : S)
    (event : Event) (records : List (S × S × Event))
    (thread : RegionConversionStateThread middle final records) :
    RegionConversionStateThread initial final ((initial, middle, event) :: records) := by
  apply (earlyAllRegionThreadCtor _ _ _).mpr
  exact earlyConstructorThreadCons initial middle final event records
    ((earlyAllRegionThreadCtor _ _ _).mp thread)

private def earlyAllTrace {E S O T : Type} (fields : List (RegionTruth O))
    (action : RegionPredicateM E (S × List (S × S × RegionAllEvent E O T)) (RegionTruth O)) : Prop :=
  ∀ state prior, match action.run (state, prior) with
    | none => True
    | some (result, (final, records)) =>
        ∃ fresh, records = prior ++ fresh ∧
          RegionConversionStateThread state final fresh ∧
          RegionAllCallOrder fields (fresh.map fun record => record.2.2) result ∧
          earlyAllInternal (fresh.map fun record => record.2.2)

private theorem earlyAllTracePure {E S O T : Type} (fields : List (RegionTruth O))
    (value : RegionTruth O) : earlyAllTrace (E := E) (S := S) (T := T) fields (pure value) := by
  intro state prior
  refine ⟨[], by simp, ?_, earlyAllOrderEmpty fields (.ok value), ?_⟩
  · simp [RegionConversionStateThread]
  · simp [earlyAllInternal]

private theorem earlyAllTraceNativeHead {E S O T : Type} (head : RegionTruth O)
    (fields : List (RegionTruth O))
    (action : RegionPredicateM E (S × List (S × S × RegionAllEvent E O T)) (RegionTruth O))
    (native : ∀ other, head ≠ .other other) (trace : earlyAllTrace fields action) :
    earlyAllTrace (head :: fields) action := by
  intro state prior
  have invariant := trace state prior
  cases actual : action.run (state, prior) with
  | none => trivial
  | some pair =>
      rcases pair with ⟨result, final, records⟩
      rw [actual] at invariant
      obtain ⟨fresh, assembly, thread, order, internal⟩ := invariant
      exact ⟨fresh, assembly, thread,
        earlyAllOrderNativeHead head fields _ result native order internal, internal⟩

private theorem earlyAllTraceRecursiveSelected {E S O T : Type}
    (fields : List (RegionTruth O)) (missing : Bool)
    (action : RegionPredicateM E S (RegionTruth O))
    (custom : regionTruthHasOther fields = true) :
    earlyAllTrace (T := T) fields (observeRegionPredicateAction action (.recursive missing fields)) := by
  intro state prior
  unfold observeRegionPredicateAction
  simp only [ExceptT.run, ExceptT.mk]
  cases action state with
  | none => trivial
  | some pair =>
      rcases pair with ⟨result, final⟩
      exact ⟨[(state, final, .recursive missing fields result)], rfl,
        earlyAllRegionThreadOne _ _ _, earlyAllOrderRecursive fields missing result custom,
        by simp [earlyAllInternal]⟩

section
attribute [local instance] regionPredicateError regionPredicateRangeError

private theorem earlyAllStepTrace {E S Tag O T : Type}
    (ops : RegionAllOps (RegionPredicateM E S) Tag O T)
    (field : RegionTruth O) (fields : List (RegionTruth O)) (missing : Bool)
    (next : Bool → RegionPredicateM E (S × List (S × S × RegionAllEvent E O T)) (RegionTruth O))
    (remaining : ∀ flag, earlyAllTrace fields (next flag)) :
    earlyAllTrace (field :: fields) (earlyAllStep (observeRegionAllOps id ops) field missing next) := by
  cases field with
  | bool value =>
      cases value with
      | false => exact earlyAllTracePure _ _
      | true =>
          exact earlyAllTraceNativeHead (.bool true) fields (next missing)
            (fun _ impossible => nomatch impossible) (remaining missing)
  | missing =>
      exact earlyAllTraceNativeHead .missing fields (next true)
        (fun _ impossible => nomatch impossible) (remaining true)
  | other input =>
      intro state prior
      unfold earlyAllStep
      simp only [regionTruthIdentity, observeRegionAllOps]
      rw [earlyAllObservedBindRun]
      cases identityRun : (ops.identity input).run state with
      | none => trivial
      | some pair =>
          rcases pair with ⟨identityReply, afterIdentity⟩
          cases identityReply with
          | error error =>
              exact ⟨[(state, afterIdentity, .identity input (.error error))], rfl,
                earlyAllRegionThreadOne _ _ _, earlyAllOrderIdentityError input fields error,
                by simp [earlyAllInternal]⟩
          | ok value =>
              dsimp only
              cases value with
              | bool answer =>
                  cases answer with
                  | false =>
                      exact ⟨[(state, afterIdentity, .identity input (.ok (.bool false)))], rfl,
                        earlyAllRegionThreadOne _ _ _, earlyAllOrderIdentityFalse input fields,
                        by simp [earlyAllInternal]⟩
                  | true =>
                      simp only [regionTruthIsMissing, JuliaLean.base.essentials.ismissing,
                        Models1Group6.maskRequireBool, pure_bind, Bool.false_eq_true, ↓reduceIte, id_eq]
                      have invariant := remaining missing afterIdentity
                        (prior ++ [(state, afterIdentity, .identity input (.ok (.bool true)))])
                      cases later : (next missing).run (afterIdentity,
                          prior ++ [(state, afterIdentity, .identity input (.ok (.bool true)))]) with
                      | none => trivial
                      | some pair =>
                          rcases pair with ⟨result, final, records⟩
                          rw [later] at invariant
                          obtain ⟨fresh, assembly, thread, order, internal⟩ := invariant
                          refine ⟨(state, afterIdentity, .identity input (.ok (.bool true))) :: fresh,
                            ?_, earlyAllRegionThreadCons _ _ _ _ _ thread, ?_, ?_⟩
                          · rw [assembly, List.append_assoc]; rfl
                          · exact earlyAllOrderIdentityHead input (.bool true) fields _ result
                              (by intro impossible; cases impossible) order internal
                          · simpa [earlyAllInternal] using internal
              | missing =>
                  simp only [regionTruthIsMissing, JuliaLean.base.essentials.ismissing,
                    Models1Group6.maskRequireBool, pure_bind, ↓reduceIte, id_eq]
                  have invariant := remaining true afterIdentity
                    (prior ++ [(state, afterIdentity, .identity input (.ok .missing))])
                  cases later : (next true).run (afterIdentity,
                      prior ++ [(state, afterIdentity, .identity input (.ok .missing))]) with
                  | none => trivial
                  | some pair =>
                      rcases pair with ⟨result, final, records⟩
                      rw [later] at invariant
                      obtain ⟨fresh, assembly, thread, order, internal⟩ := invariant
                      refine ⟨(state, afterIdentity, .identity input (.ok .missing)) :: fresh,
                        ?_, earlyAllRegionThreadCons _ _ _ _ _ thread, ?_, ?_⟩
                      · rw [assembly, List.append_assoc]; rfl
                      · exact earlyAllOrderIdentityHead input .missing fields _ result
                          (by intro impossible; cases impossible) order internal
                      · simpa [earlyAllInternal] using internal
              | other value =>
                  simp only [regionTruthIsMissing, observeRegionAllOps, bind_assoc]
                  rw [earlyAllObservedBindRun]
                  cases missingRun : (ops.ismissing value).run afterIdentity with
                  | none => trivial
                  | some pair =>
                      rcases pair with ⟨missingReply, afterMissing⟩
                      cases missingReply with
                      | error error =>
                          refine ⟨[(state, afterIdentity, .identity input (.ok (.other value))),
                            (afterIdentity, afterMissing, .ismissing value (.error error))], ?_,
                            earlyAllRegionThreadTwo _ _ _ _ _,
                            earlyAllOrderMissingError input value fields error, ?_⟩
                          · rw [List.append_assoc]; rfl
                          · simp [earlyAllInternal]
                      | ok answer =>
                          dsimp only
                          cases answer with
                          | bool answer =>
                              cases answer with
                              | true =>
                                  simp only [Models1Group6.maskRequireBool, pure_bind, ↓reduceIte, id_eq]
                                  have invariant := remaining true afterMissing
                                    ((prior ++ [(state, afterIdentity, .identity input (.ok (.other value)))]) ++
                                      [(afterIdentity, afterMissing, .ismissing value (.ok (.bool true)))])
                                  cases later : (next true).run (afterMissing,
                                      ((prior ++ [(state, afterIdentity, .identity input (.ok (.other value)))]) ++
                                        [(afterIdentity, afterMissing, .ismissing value (.ok (.bool true)))])) with
                                  | none => trivial
                                  | some pair =>
                                      rcases pair with ⟨result, final, records⟩
                                      rw [later] at invariant
                                      obtain ⟨fresh, assembly, thread, order, internal⟩ := invariant
                                      refine ⟨(state, afterIdentity, .identity input (.ok (.other value))) ::
                                        (afterIdentity, afterMissing, .ismissing value (.ok (.bool true))) :: fresh,
                                        ?_, earlyAllRegionThreadCons _ _ _ _ _
                                          (earlyAllRegionThreadCons _ _ _ _ _ thread), ?_, ?_⟩
                                      · rw [assembly, List.append_assoc, List.append_assoc]; rfl
                                      · exact earlyAllOrderMissingHeads input value fields _ result order internal
                                      · simpa [earlyAllInternal] using internal
                              | false =>
                                  refine ⟨[(state, afterIdentity, .identity input (.ok (.other value))),
                                    (afterIdentity, afterMissing, .ismissing value (.ok (.bool false)))], ?_,
                                    earlyAllRegionThreadTwo _ _ _ _ _,
                                    earlyAllOrderMissingTypeError input value fields (.bool false)
                                      (by intro impossible; cases impossible), ?_⟩
                                  · rw [List.append_assoc]; rfl
                                  · simp [earlyAllInternal]
                          | missing =>
                              refine ⟨[(state, afterIdentity, .identity input (.ok (.other value))),
                                (afterIdentity, afterMissing, .ismissing value (.ok .missing))], ?_,
                                earlyAllRegionThreadTwo _ _ _ _ _,
                                earlyAllOrderMissingTypeError input value fields .missing
                                  (by intro impossible; cases impossible), ?_⟩
                              · rw [List.append_assoc]; rfl
                              · simp [earlyAllInternal]
                          | other returned =>
                              refine ⟨[(state, afterIdentity, .identity input (.ok (.other value))),
                                (afterIdentity, afterMissing, .ismissing value (.ok (.other returned)))], ?_,
                                earlyAllRegionThreadTwo _ _ _ _ _,
                                earlyAllOrderMissingTypeError input value fields (.other returned)
                                  (by intro impossible; cases impossible), ?_⟩
                              · rw [List.append_assoc]; rfl
                              · simp [earlyAllInternal]

private theorem earlyAllRecursiveTrace {E S Tag O T : Type}
    (ops : RegionAllOps (RegionPredicateM E S) Tag O T)
    (fields : List (RegionTruth O)) (missing : Bool) :
    earlyAllTrace fields (regionAllTupleRecursive (observeRegionAllOps id ops) missing fields) := by
  induction fields generalizing missing with
  | nil => simp only [regionAllTupleRecursive.eq_def]; exact earlyAllTracePure _ _
  | cons field rest ih =>
      rw [regionAllTupleRecursive.eq_def]
      by_cases custom : regionTruthHasOther (field :: rest) = true
      · simp only [custom, ↓reduceIte, observeRegionAllOps]
        cases selected : ops.selectedRecursive (regionTruthIdentity ops) missing (field :: rest) with
        | some action =>
            simp only [selected, Option.map_some]
            exact earlyAllTraceRecursiveSelected (field :: rest) missing action custom
        | none =>
            simp only [selected, Option.map_none]
            have step := earlyAllStepTrace ops field rest missing
              (fun flag => regionAllTupleRecursive (observeRegionAllOps id ops) flag rest) ih
            simpa only [earlyAllStep, observeRegionAllOps, id_eq] using step
      · have native : regionTruthHasOther (field :: rest) = false := by
          cases actual : regionTruthHasOther (field :: rest) <;> simp_all
        simp only [native, Bool.false_eq_true, ↓reduceIte]
        exact earlyAllStepTrace ops field rest missing
          (fun flag => regionAllTupleRecursive (observeRegionAllOps id ops) flag rest) ih

end

section
attribute [local instance] regionPredicateError regionPredicateRangeError

private theorem earlyAllTraceThrow {E S O T : Type} (fields : List (RegionTruth O))
    (error : RegionPredicateException E) :
    earlyAllTrace (S := S) (T := T) fields
      (throwThe (RegionPredicateException E) error : RegionPredicateM E (S × List (S × S × RegionAllEvent E O T)) (RegionTruth O)) := by
  intro state prior
  refine ⟨[], by simp, ?_, earlyAllOrderEmpty fields (.error error), ?_⟩
  · simp [RegionConversionStateThread]
  · simp [earlyAllInternal]

private theorem earlyAllLoopTrace {E S Tag O T : Type}
    (ops : RegionAllOps (RegionPredicateM E S) Tag O T)
    (fields rest : List (RegionTruth O)) (missing : Bool) (index : I64) :
    earlyAllTrace rest
      (regionAllTupleLoop.loop (observeRegionAllOps id ops) fields missing index rest) := by
  induction rest generalizing missing index with
  | nil =>
      rw [regionAllTupleLoop.loop]
      split
      · exact earlyAllTracePure _ _
      · exact earlyAllTraceThrow _ _
  | cons field rest ih =>
      rw [regionAllTupleLoop.loop]
      split
      · exact earlyAllTracePure _ _
      · exact earlyAllStepTrace ops field rest missing
          (fun flag => regionAllTupleLoop.loop (observeRegionAllOps id ops) fields flag
            (JuliaLean.base.int.add index (int 1)) rest) (fun flag => ih flag _)

end

private def earlyAllPublicTrace {E S O T : Type} (fields : List (RegionTruth O))
    (action : RegionPredicateM E (S × List (S × S × RegionAllEvent E O T)) (RegionTruth O)) : Prop :=
  ∀ state prior, match action.run (state, prior) with
    | none => True
    | some (result, (final, records)) =>
        ∃ fresh, records = prior ++ fresh ∧
          RegionConversionStateThread state final fresh ∧
          RegionAllCallOrder fields (fresh.map fun record => record.2.2) result

private theorem earlyAllTracePublic {E S O T : Type} (fields : List (RegionTruth O))
    (action : RegionPredicateM E (S × List (S × S × RegionAllEvent E O T)) (RegionTruth O))
    (trace : earlyAllTrace fields action) : earlyAllPublicTrace fields action := by
  intro state prior
  have invariant := trace state prior
  cases actual : action.run (state, prior) with
  | none => trivial
  | some pair =>
      rcases pair with ⟨result, final, records⟩
      rw [actual] at invariant
      obtain ⟨fresh, assembly, thread, order, _⟩ := invariant
      exact ⟨fresh, assembly, thread, order⟩

private inductive EarlyAllRootKind where
  | one | two | loop

private def earlyAllRootEvent {E O T : Type} (kind : EarlyAllRootKind)
    (fields : List (RegionTruth O)) (result : Except (RegionPredicateException E) (RegionTruth O)) :
    RegionAllEvent E O T :=
  match kind with
  | .one => .one fields result
  | .two => .two fields result
  | .loop => .loop fields result

private theorem earlyAllRootOrder {E O T : Type} (kind : EarlyAllRootKind)
    (fields : List (RegionTruth O)) (result : Except (RegionPredicateException E) (RegionTruth O))
    (custom : regionTruthHasOther fields = true) :
    RegionAllCallOrder (T := T) fields [earlyAllRootEvent kind fields result] result := by
  cases kind <;>
    refine ⟨⟨regionTruthOthers fields, rfl⟩, ?_⟩ <;>
    simp [earlyForallGetCons, earlyAllRootEvent, regionAllEventResult, regionAllDirectResult, custom]

private theorem earlyAllRootTrace {E S O T : Type} (kind : EarlyAllRootKind)
    (fields : List (RegionTruth O)) (action : RegionPredicateM E S (RegionTruth O))
    (custom : regionTruthHasOther fields = true) :
    earlyAllPublicTrace (T := T) fields (observeRegionPredicateAction action (earlyAllRootEvent kind fields)) := by
  intro state prior
  unfold observeRegionPredicateAction
  simp only [ExceptT.run, ExceptT.mk]
  cases action state with
  | none => trivial
  | some pair =>
      rcases pair with ⟨result, final⟩
      exact ⟨[(state, final, earlyAllRootEvent kind fields result)], rfl,
        earlyAllRegionThreadOne _ _ _, earlyAllRootOrder kind fields result custom⟩

section
attribute [local instance] regionPredicateError regionPredicateRangeError

private theorem earlyAllTupleLoopTrace {E S Tag O T : Type}
    (ops : RegionAllOps (RegionPredicateM E S) Tag O T) (fields : List (RegionTruth O)) :
    earlyAllPublicTrace fields (regionAllTupleLoop (observeRegionAllOps id ops) fields) := by
  unfold regionAllTupleLoop
  have default : earlyAllPublicTrace fields
      (match fields.mapM (fun field => match field with | .bool value => some value | _ => none) with
       | some values => pure (.bool (regionAllBoolTuple values))
       | none => regionAllTupleLoop.loop (observeRegionAllOps id ops) fields false (int 1) fields) := by
    cases fields.mapM (fun field => match field with | .bool value => some value | _ => none) with
    | some values => exact earlyAllTracePublic fields _ (earlyAllTracePure fields _)
    | none =>
        exact earlyAllTracePublic fields _ (earlyAllLoopTrace ops fields fields false (int 1))
  by_cases custom : regionTruthHasOther fields = true
  · simp only [custom, ↓reduceIte, observeRegionAllOps]
    cases selected : ops.selectedLoop (regionTruthIdentity ops) fields with
    | some action =>
        simp only [selected, Option.map_some]
        exact earlyAllRootTrace .loop fields action custom
    | none =>
        simp only [selected, Option.map_none]
        exact default
  · have native : regionTruthHasOther fields = false := by
      cases actual : regionTruthHasOther fields <;> simp_all
    simp only [native, Bool.false_eq_true, ↓reduceIte]
    exact default

private theorem earlyAllTupleTwoTrace {E S Tag O T : Type} [DecidableEq Tag]
    (ops : RegionAllOps (RegionPredicateM E S) Tag O T) (fields : List (RegionTruth O)) :
    earlyAllPublicTrace fields (regionAllTupleTwo (observeRegionAllOps id ops) fields) := by
  unfold regionAllTupleTwo
  have default : earlyAllPublicTrace fields
      (if regionAllIsNTuple (observeRegionAllOps id ops) fields ||
          JuliaLean.base.int.lt (int 32) (int (fields.length : Int)) then
        regionAllTupleLoop (observeRegionAllOps id ops) fields
      else regionAllTupleRecursive (observeRegionAllOps id ops) false fields) := by
    split
    · exact earlyAllTupleLoopTrace ops fields
    · exact earlyAllTracePublic fields _ (earlyAllRecursiveTrace ops fields false)
  by_cases custom : regionTruthHasOther fields = true
  · simp only [custom, ↓reduceIte, observeRegionAllOps]
    cases selected : ops.selectedTwo (regionTruthIdentity ops) fields with
    | some action =>
        simp only [selected, Option.map_some]
        exact earlyAllRootTrace .two fields action custom
    | none =>
        simp only [selected, Option.map_none]
        exact default
  · have native : regionTruthHasOther fields = false := by
      cases actual : regionTruthHasOther fields <;> simp_all
    simp only [native, Bool.false_eq_true, ↓reduceIte]
    exact default

private theorem earlyAllTupleResultTrace {E S Tag O T : Type} [DecidableEq Tag]
    (ops : RegionAllOps (RegionPredicateM E S) Tag O T) (fields : List (RegionTruth O)) :
    earlyAllPublicTrace fields (regionAllResult (observeRegionAllOps id ops) (.inl fields)) := by
  unfold regionAllResult
  by_cases custom : regionTruthHasOther fields = true
  · simp only [custom, ↓reduceIte, observeRegionAllOps]
    cases selected : ops.selectedOne fields with
    | some action =>
        simp only [selected, Option.map_some]
        exact earlyAllRootTrace .one fields action custom
    | none =>
        simp only [selected, Option.map_none]
        exact earlyAllTupleTwoTrace ops fields
  · have native : regionTruthHasOther fields = false := by
      cases actual : regionTruthHasOther fields <;> simp_all
    simp only [native, Bool.false_eq_true, ↓reduceIte]
    exact earlyAllTupleTwoTrace ops fields

end

private theorem earlyAllNativeTail {O : Type} (field : RegionTruth O)
    (fields : List (RegionTruth O)) (native : regionTruthHasOther (field :: fields) = false) :
    regionTruthHasOther fields = false ∧ ∀ other, field ≠ .other other := by
  cases field <;> simp_all [regionTruthHasOther]

private theorem earlyAllNativeAnswer {E O : Type} (fields : List (RegionTruth O))
    (native : regionTruthHasOther fields = false) (missing : Bool) :
    earlyAllAnswer (E := E) missing fields =
      .ok (if fields.any (fun field => match field with | .bool false => true | _ => false) then
        .bool false
      else if missing || fields.any (fun field => match field with | .missing => true | _ => false) then
        .missing
      else .bool true) := by
  induction fields generalizing missing with
  | nil => cases missing <;> rfl
  | cons field rest ih =>
      have tailNative := (earlyAllNativeTail field rest native).1
      cases field with
      | bool value =>
          cases value with
          | false => rfl
          | true => simpa only [earlyAllAnswer, List.any_cons, Bool.false_or] using ih tailNative missing
      | missing =>
          simpa only [earlyAllAnswer, List.any_cons, Bool.false_or, Bool.true_or, Bool.or_true]
            using ih tailNative true
      | other value => exact False.elim ((earlyAllNativeTail (.other value) rest native).2 value rfl)

section
attribute [local instance] regionPredicateError regionPredicateRangeError

private theorem earlyAllNativeRecursiveEq {E S Tag O T : Type}
    (ops : RegionAllOps (RegionPredicateM E S) Tag O T)
    (fields : List (RegionTruth O)) (native : regionTruthHasOther fields = false) (missing : Bool) :
    regionAllTupleRecursive ops missing fields =
      regionAllTupleRecursive (defaultRegionAllOps ops.otherType) missing fields := by
  induction fields generalizing missing with
  | nil => simp only [regionAllTupleRecursive.eq_def, regionTruthHasOther, List.any_nil, Bool.false_eq_true, ↓reduceIte]
  | cons field rest ih =>
      have tailNative := (earlyAllNativeTail field rest native).1
      rw [regionAllTupleRecursive, regionAllTupleRecursive]
      simp only [native, Bool.false_eq_true, ↓reduceIte]
      cases field with
      | bool value =>
          cases value <;>
            simp [regionTruthIdentity, regionTruthIsMissing, JuliaLean.base.operators.identity,
              JuliaLean.base.essentials.ismissing, Models1Group6.maskRequireBool,
              ih tailNative, pure_bind]
      | missing =>
          simp [regionTruthIdentity, regionTruthIsMissing, JuliaLean.base.operators.identity,
            JuliaLean.base.essentials.ismissing, Models1Group6.maskRequireBool,
            ih tailNative, pure_bind]
      | other value => exact False.elim ((earlyAllNativeTail (.other value) rest native).2 value rfl)

private theorem earlyAllNativeLoopEq {E S Tag O T : Type}
    (ops : RegionAllOps (RegionPredicateM E S) Tag O T)
    (fields rest : List (RegionTruth O)) (native : regionTruthHasOther rest = false)
    (missing : Bool) (index : I64) :
    regionAllTupleLoop.loop ops fields missing index rest =
      regionAllTupleLoop.loop (defaultRegionAllOps ops.otherType) fields missing index rest := by
  induction rest generalizing missing index with
  | nil => rfl
  | cons field rest ih =>
      have tailNative := (earlyAllNativeTail field rest native).1
      rw [regionAllTupleLoop.loop, regionAllTupleLoop.loop]
      split
      · rfl
      · cases field with
        | bool value =>
            cases value <;>
              simp [regionTruthIdentity, regionTruthIsMissing, JuliaLean.base.operators.identity,
                JuliaLean.base.essentials.ismissing, Models1Group6.maskRequireBool,
                ih tailNative, pure_bind]
        | missing =>
            simp [regionTruthIdentity, regionTruthIsMissing, JuliaLean.base.operators.identity,
              JuliaLean.base.essentials.ismissing, Models1Group6.maskRequireBool,
              ih tailNative, pure_bind]
        | other value => exact False.elim ((earlyAllNativeTail (.other value) rest native).2 value rfl)

private theorem earlyAllNativeResultEq {E S Tag O T : Type} [DecidableEq Tag]
    (ops : RegionAllOps (RegionPredicateM E S) Tag O T)
    (fields : List (RegionTruth O)) (native : regionTruthHasOther fields = false) :
    regionAllResult ops (.inl fields) =
      regionAllResult (defaultRegionAllOps ops.otherType) (.inl fields) := by
  unfold regionAllResult regionAllTupleTwo
  simp only [native, Bool.false_eq_true, ↓reduceIte]
  have homogeneous : regionAllIsNTuple ops fields =
      regionAllIsNTuple (defaultRegionAllOps (E := E) (S := S) ops.otherType) fields := rfl
  rw [homogeneous]
  split
  · unfold regionAllTupleLoop
    simp only [native, Bool.false_eq_true, ↓reduceIte]
    let projection := fields.mapM (fun value => match value with | .bool b => some b | _ => none)
    change (match projection with
      | some values => (pure (Models1Group6.MaskTruth.bool (Other := O) (regionAllBoolTuple values)) :
          RegionPredicateM E S (RegionTruth O))
      | none => regionAllTupleLoop.loop ops fields false (int 1) fields) =
      (match projection with
      | some values => pure (Models1Group6.MaskTruth.bool (Other := O) (regionAllBoolTuple values))
      | none => regionAllTupleLoop.loop (defaultRegionAllOps ops.otherType) fields false (int 1) fields)
    cases projection with
    | some values => rfl
    | none => exact earlyAllNativeLoopEq ops fields fields native false (int 1)
  · exact earlyAllNativeRecursiveEq ops fields native false

private theorem earlyAllNativeObserved {E S Tag O T : Type} [DecidableEq Tag]
    (ops : RegionAllOps (RegionPredicateM E S) Tag O T)
    (fields : List (RegionTruth O)) (native : regionTruthHasOther fields = false)
    (arity : (fields.length : Int) ≤ IntTy.max .i64) (state : S) :
    (regionAllResult (observeRegionAllOps id ops) (.inl fields)).run (state, []) =
      some (.ok (regionTruthNativeAnswer fields), (state, [])) := by
  rw [earlyAllNativeResultEq (observeRegionAllOps id ops) fields native]
  rw [earlyAllDefaultRunFull _ fields arity (state, [])]
  have answer := earlyAllNativeAnswer (E := E) fields native false
  rw [answer]
  rfl

private theorem earlyRegionAllFull : RegionAllObservations := by
  intro E S Tag O T inst
  letI : DecidableEq Tag := inst
  intro ops argument initial arity
  refine ⟨earlyAllResultErases ops argument initial [], ?_, ?_⟩
  · cases argument with
    | inr _ => trivial
    | inl fields =>
        intro native
        exact earlyAllNativeObserved ops fields native arity initial
  · cases argument with
    | inr other =>
        unfold regionAllResult observeRegionAllOps observeRegionPredicateAction
        simp only [ExceptT.run, ExceptT.mk]
        cases (ops.otherAll other) initial with
        | none => trivial
        | some pair =>
            rcases pair with ⟨result, final⟩
            exact ⟨earlyAllRegionThreadOne _ _ _, rfl⟩
    | inl fields =>
        have invariant := earlyAllTupleResultTrace ops fields initial []
        cases actual : (regionAllResult (observeRegionAllOps id ops) (.inl fields)).run (initial, []) with
        | none => trivial
        | some pair =>
            rcases pair with ⟨result, final, records⟩
            rw [actual] at invariant
            obtain ⟨fresh, assembly, thread, order⟩ := invariant
            simp only [List.nil_append] at assembly
            subst records
            exact ⟨thread, order⟩

end

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Reasonable

theorem RegionAllObservationsReasonable_proven : RegionAllObservationsReasonable := by
  intro E S Tag O T inst
  letI : DecidableEq Tag := inst
  intro ops argument initial _ arity
  exact earlyRegionAllFull E S Tag O T inst ops argument initial arity

theorem RegionAllObservations_proven : RegionAllObservations :=
  earlyRegionAllFull

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean.base.multidimensional.Models2Group3
attribute [local instance] regionPredicateError regionPredicateRangeError

theorem RegionAllTupleTrace_proven : RegionAllTupleTrace := by
  intro E S Tag O T inst
  letI : DecidableEq Tag := inst
  intro ops fields initial
  have invariant := earlyAllTupleResultTrace ops fields initial []
  cases actual : (regionAllResult (observeRegionAllOps id ops) (.inl fields)).run (initial, []) with
  | none => trivial
  | some pair =>
      rcases pair with ⟨result, final, records⟩
      rw [actual] at invariant
      obtain ⟨fresh, assembly, thread, order⟩ := invariant
      simp only [List.nil_append] at assembly
      subst records
      exact ⟨thread, order⟩

end JuliaLean.Proofs.base.multidimensional.Models2Group3
