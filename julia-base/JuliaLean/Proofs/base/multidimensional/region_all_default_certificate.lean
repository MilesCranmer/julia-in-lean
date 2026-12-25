import JuliaLean.Proofs.base.multidimensional.predicate_contracts

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Reasonable

private def earlyReasonableLength {A : Type} (xs : List A) : Prop :=
  ReasonableInt (xs.length : Int)

private theorem earlyIntOneValue : (int 1).val = 1 := by
  exact wrapInt_of_inRange .i64 1 (by decide)

private def earlyAllAnswer {E O : Type} (missing : Bool) :
    List (RegionTruth O) → Except (RegionPredicateException E) (RegionTruth O)
  | [] => .ok (regionAllDone missing)
  | .bool false :: _ => .ok (.bool false)
  | .bool true :: rest => earlyAllAnswer missing rest
  | .missing :: rest => earlyAllAnswer true rest
  | .other _ :: _ => .error (.inl (.inl .typeError))

private def earlyAllResultInvariant {E O : Type} (missing : Bool)
    (fields : List (RegionTruth O))
    (result : Except (RegionPredicateException E) (RegionTruth O)) : Prop :=
  let harmless := fun value : RegionTruth O => value = .bool true ∨ value = .missing
  (result = .ok (.bool false) ∧
    ∃ initialPart rest, fields = initialPart ++ (.bool false :: rest) ∧
      ∀ value ∈ initialPart, harmless value) ∨
  (result = .error (.inl (.inl .typeError)) ∧
    ∃ initialPart other rest, fields = initialPart ++ (.other other :: rest) ∧
      ∀ value ∈ initialPart, harmless value) ∨
  (result = .ok .missing ∧ (∀ value ∈ fields, harmless value) ∧
    (missing = true ∨ .missing ∈ fields)) ∨
  (result = .ok (.bool true) ∧ missing = false ∧
    ∀ value ∈ fields, value = .bool true)

private theorem earlyAllAnswerInvariant {E O : Type} (fields : List (RegionTruth O))
    (missing : Bool) :
    earlyAllResultInvariant missing fields (earlyAllAnswer (E := E) missing fields) := by
  induction fields generalizing missing with
  | nil =>
      cases missing <;>
        simp [earlyAllAnswer, earlyAllResultInvariant, regionAllDone,
          Models1Group6.maskAllDone]
  | cons field rest ih =>
      cases field with
      | bool value =>
          cases value with
          | false =>
              exact Or.inl ⟨rfl, [], rest, rfl, by simp⟩
          | true =>
              have previous := ih missing
              rcases previous with failure | failure | absent | success
              · rcases failure with ⟨result, prior, tail, shape, harmless⟩
                exact Or.inl ⟨result, .bool true :: prior, tail,
                  congrArg (Models1Group6.MaskTruth.bool true :: ·) shape,
                  by simpa using harmless⟩
              · rcases failure with ⟨result, prior, other, tail, shape, harmless⟩
                exact Or.inr (Or.inl ⟨result, .bool true :: prior, other, tail,
                  congrArg (Models1Group6.MaskTruth.bool true :: ·) shape,
                  by simpa using harmless⟩)
              · rcases absent with ⟨result, harmless, flag⟩
                apply Or.inr; apply Or.inr; apply Or.inl
                exact ⟨result, by simpa using harmless, by simpa using flag⟩
              · rcases success with ⟨result, flag, allTrue⟩
                apply Or.inr; apply Or.inr; apply Or.inr
                exact ⟨result, flag, by simpa using allTrue⟩
      | missing =>
          have previous := ih true
          rcases previous with failure | failure | absent | success
          · rcases failure with ⟨result, prior, tail, shape, harmless⟩
            exact Or.inl ⟨result, .missing :: prior, tail,
              congrArg (Models1Group6.MaskTruth.missing :: ·) shape,
              by simpa using harmless⟩
          · rcases failure with ⟨result, prior, other, tail, shape, harmless⟩
            exact Or.inr (Or.inl ⟨result, .missing :: prior, other, tail,
              congrArg (Models1Group6.MaskTruth.missing :: ·) shape,
              by simpa using harmless⟩)
          · rcases absent with ⟨result, harmless, _⟩
            apply Or.inr; apply Or.inr; apply Or.inl
            exact ⟨result, by simpa using harmless, Or.inr List.mem_cons_self⟩
          · cases success.2.1
      | other other =>
          exact Or.inr (Or.inl ⟨rfl, [], other, rest, rfl, by simp⟩)

private theorem earlyAllAnswerSpecification {E O : Type} (fields : List (RegionTruth O)) :
    RegionDefaultAllResult fields (earlyAllAnswer (E := E) false fields) := by
  simpa [RegionDefaultAllResult, earlyAllResultInvariant] using
    earlyAllAnswerInvariant (E := E) fields false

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

private theorem earlyAllLoopRun {E S Tag O : Type} (tag : O → Tag)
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

private theorem earlyAllDefaultRun {E S Tag O : Type} [DecidableEq Tag] (tag : O → Tag)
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
        exact earlyAllLoopRun tag fields fields arity 0 (by omega) (int 1) rfl false state
    | some values =>
        have shape := earlyAllBoolProjection fields values projection
        rw [shape, earlyAllBoolAnswer]
        rfl
  · rw [if_neg h]
    exact earlyAllRecursiveRun tag fields false state

end

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Reasonable

theorem RegionAllDefaultTruthCorrectReasonable_proven :
    RegionAllDefaultTruthCorrectReasonable := by
  intro E S Tag O inst
  letI : DecidableEq Tag := inst
  intro tag fields state reasonable _
  have small : fields.length ≤ 2147483648 := reasonable
  have arity : (fields.length : Int) ≤ IntTy.max .i64 := by
    change (fields.length : Int) ≤ 9223372036854775807
    omega
  rw [earlyAllDefaultRun tag fields arity state]
  exact ⟨rfl, earlyAllAnswerSpecification fields⟩

theorem RegionAllDefaultTruthCorrect_proven : RegionAllDefaultTruthCorrect := by
  intro E S Tag O inst
  letI : DecidableEq Tag := inst
  intro tag fields state arity
  rw [earlyAllDefaultRun tag fields arity state]
  exact ⟨rfl, earlyAllAnswerSpecification fields⟩

end JuliaLean.Proofs.base.multidimensional.Models2Group3
