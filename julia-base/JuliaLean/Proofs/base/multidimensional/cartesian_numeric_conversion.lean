import JuliaLean.Proofs.base.multidimensional.cartesian_contracts_native
import JuliaLean.Proofs.base.int

namespace JuliaLean.Proofs.base.multidimensional.Models1Group5
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.Proofs.base.int

private theorem numericBits (target : IntTy) (x : I64) :
    match (CartesianConversion.bitsFromInt64 target x).mapError fromCoreError with
    | .ok value => value.val = x.val
    | .error (.inexactError _) => ¬ ConversionValueFits target x.val
    | .error _ => False := by
  by_cases h : IntTy.min target ≤ x.val ∧ x.val ≤ IntTy.max target <;>
    cases target <;>
    simp [CartesianConversion.bitsFromInt64, JuliaLean.base.number.convertNumber_eq,
      JuliaLean.base.number.convertSame, JuliaLean.base.int.convert, JInt.convert, h,
      ConversionValueFits, Except.mapError, fromCoreError]

private theorem numericBool (x : I64) :
    match (CartesianConversion.boolFromInt64 x).mapError fromCoreError with
    | .ok value => x.val = if value then 1 else 0
    | .error (.inexactError _) => x.val ≠ 0 ∧ x.val ≠ 1
    | .error _ => False := by
  unfold CartesianConversion.boolFromInt64
  rw [JuliaLean.base.number.convertNumber_eq]
  unfold JuliaLean.base.bool.boolFromReal
  have h0 : (int 0).val = 0 := rfl
  have h1 : (int 1).val = 1 := rfl
  by_cases zero : x.val = 0 <;> by_cases one : x.val = 1 <;>
    simp [eqSame_eq, h0, h1, zero, one, Bind.bind, Except.bind, Except.mapError, fromCoreError,
      Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

theorem cartesianNumericConversionsCorrect_proven : CartesianNumericConversionsCorrect := by
  constructor
  · intro target x
    change (match (CartesianConversion.bitsFromInt64 target x).mapError fromCoreError with
      | .ok value => value.val = x.val
      | .error (.inexactError _) => ¬ ConversionValueFits target x.val
      | .error _ => False)
    exact numericBits target x
  · intro x
    change (match (CartesianConversion.boolFromInt64 x).mapError fromCoreError with
      | .ok value => x.val = if value then 1 else 0
      | .error (.inexactError _) => x.val ≠ 0 ∧ x.val ≠ 1
      | .error _ => False)
    exact numericBool x

open CartesianConversion

private abbrev TupleIndex := JuliaLean.base.tuple.Index

private def fieldResult (target : TupleScalarTarget) (x : I64) : Result TupleIndex :=
  if acceptsInt64 target then .ok (.integer .i64 x) else convertField target x

private theorem fieldOutcome (target : TupleScalarTarget) (x : I64) :
    match fieldResult target x with
    | .ok value => value.value = x.val ∧ TupleFieldHasOutputType target value
    | .error (.inexactError _) => ¬ TupleFieldValueFits target x.val
    | .error _ => False := by
  cases target with
  | any => exact ⟨rfl, rfl⟩
  | bits t =>
    have h := numericBits t x
    cases t <;>
      simp only [fieldResult, acceptsInt64, Bool.false_eq_true, ↓reduceIte, convertField]
    all_goals first
      | exact ⟨rfl, rfl⟩
      | (split at h <;> rename_i he <;> rw [he] <;>
          simp [Functor.map, Except.map, JuliaLean.base.tuple.Index.value, TupleFieldHasOutputType,
            TupleFieldValueFits, h])
  | boolean =>
    have h := numericBool x
    simp only [fieldResult, acceptsInt64, Bool.false_eq_true, ↓reduceIte, convertField]
    cases hc : (boolFromInt64 x).mapError fromCoreError with
    | ok b =>
      rw [hc] at h
      cases b <;>
        simp [Functor.map, Except.map, JuliaLean.base.tuple.Index.value, TupleFieldHasOutputType] at h ⊢
      all_goals omega
    | error e =>
      rw [hc] at h
      cases e <;> simp_all [Functor.map, Except.map, TupleFieldValueFits]

private theorem fixedFields (fields : List TupleScalarTarget) (index : CI)
    (same : fields.length = index.length) :
    TupleFixedConversionOutcome fields index
      ((fields.zip index).mapM fun pair => fieldResult pair.1 pair.2) := by
  have no : ¬ fields.length ≠ index.length := fun different => different same
  simp only [TupleFixedConversionOutcome, if_neg no]
  clear no
  induction fields generalizing index with
  | nil =>
    cases index with
    | nil => exact ⟨rfl, fun _ _ h => by cases h⟩
    | cons => simp at same
  | cons field fields ih =>
    cases index with
    | nil => simp at same
    | cons x xs =>
      have lengthEq : fields.length = xs.length := by simpa using same
      have ht := ih xs lengthEq
      have hh := fieldOutcome field x
      rw [List.zip_cons_cons, List.mapM_cons]
      cases hf : fieldResult field x with
      | error e =>
        rw [hf] at hh
        cases e <;> try contradiction
        exact ⟨0, field, x, rfl, rfl, hh⟩
      | ok value =>
        rw [hf] at hh
        dsimp only at hh
        cases hr : (fields.zip xs).mapM (fun pair => fieldResult pair.1 pair.2) with
        | error e =>
          rw [hr] at ht
          cases e <;> try contradiction
          obtain ⟨k, target, coord, hField, hCoord, bad⟩ := ht
          exact ⟨k + 1, target, coord, hField, hCoord, bad⟩
        | ok tail =>
          rw [hr] at ht
          change tail.map (fun z : TupleIndex => z.value) = xs.map (fun z => z.val) ∧ _ at ht
          refine ⟨by simp [hh.1, ht.1, Bind.bind, Except.bind, Pure.pure, Except.pure], ?_⟩
          intro k target get
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at get
            subst target
            exact ⟨value, rfl, hh.2⟩
          | succ k =>
            obtain ⟨v, hv, type⟩ := ht.2 k target get
            exact ⟨v, hv, type⟩

private theorem identityFields (fields : List TupleScalarTarget) (index : CI)
    (same : fields.length = index.length) (supported : fields.all acceptsInt64 = true) :
    (fields.zip index).mapM (fun p => fieldResult p.1 p.2) =
      .ok (index.map (JuliaLean.base.tuple.Index.integer .i64)) := by
  induction fields generalizing index with
  | nil =>
    cases index with
    | nil => rfl
    | cons => simp at same
  | cons field fields ih =>
    cases index with
    | nil => simp at same
    | cons x xs =>
      simp only [List.all_cons, Bool.and_eq_true] at supported
      rw [List.zip_cons_cons, List.mapM_cons]
      have hh : fieldResult field x = .ok (.integer .i64 x) := by
        simp only [fieldResult, supported.1, if_true]
      rw [hh, ih xs (by simpa using same) supported.2]
      rfl

theorem cartesianTupleConversionsCorrect_proven : CartesianTupleConversionsCorrect := by
  intro target index _ _
  cases target with
  | tuple =>
    change (index.map (JuliaLean.base.tuple.Index.integer .i64)).map
        JuliaLean.base.tuple.Index.value = index.map (fun x => x.val) ∧
      ∀ value ∈ index.map (JuliaLean.base.tuple.Index.integer .i64), TupleFieldHasOutputType .any value
    refine ⟨List.map_map, ?_⟩
    intro value h
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
    rfl
  | fixed fields =>
    change TupleFixedConversionOutcome fields index (tupleDispatch (.fixed fields) index)
    by_cases same : fields.length = index.length
    · have ok := fixedFields fields index same
      have fallback : fixedTuple fields index = (fields.zip index).mapM (fun p => fieldResult p.1 p.2) := by
        have no : ¬ fields.length ≠ index.length := fun different => different same
        simp only [fixedTuple, if_neg no]
        rfl
      simp only [tupleDispatch]
      by_cases supported : fields.all acceptsInt64 = true
      · rw [if_pos ⟨same, supported⟩]
        rw [identityFields fields index same supported] at ok
        exact ok
      · have no : ¬ (fields.length = index.length ∧ fields.all acceptsInt64) :=
          fun h => supported h.2
        rw [if_neg no, fallback]
        exact ok
    · have unsupported : ¬ (fields.length = index.length ∧ fields.all acceptsInt64) := fun h => same h.1
      simp only [tupleDispatch, if_neg unsupported, TupleFixedConversionOutcome, if_pos same, fixedTuple]
      rfl

end JuliaLean.Proofs.base.multidimensional.Models1Group5
