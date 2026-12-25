import JuliaLean.Proofs.base.multidimensional.cartesian_contracts_native
import JuliaLean.Proofs.base.int

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean.Registry
section
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open Models1Group5

private theorem multidimA_scalar (x : JuliaLean.base.tuple.Index) :
    match (JuliaLean.base.tuple.convertIndex x).mapError adaptTupleError with
    | .ok value => value.val = x.value
    | .error (.inexactError _) => ¬ IntFits x.value
    | .error _ => False := by
  cases x with
  | integer type value =>
    cases type <;> first
      | rfl
      | (by_cases fits : IntTy.min .i64 ≤ value.val ∧ value.val ≤ IntTy.max .i64 <;>
          simp [JuliaLean.base.tuple.convertIndex, JuliaLean.base.tuple.Index.value,
            JuliaLean.base.int.convert, JInt.convert, JuliaLean.base.tuple.liftJ,
            Except.mapError, adaptTupleError,
            fromCoreError, fits, IntFits])
  | big value =>
    by_cases fits : IntTy.min .i64 ≤ value ∧ value ≤ IntTy.max .i64 <;>
      simp [JuliaLean.base.tuple.convertIndex, JuliaLean.base.tuple.Index.value,
        JInt.convert, JuliaLean.base.tuple.liftJ, Except.mapError,
        adaptTupleError, fromCoreError, fits, IntFits]
  | bool value =>
    cases value <;>
      change (JInt.lit .i64 _).val = _
    all_goals decide

private theorem multidimA_construct (xs : List JuliaLean.base.tuple.Index) :
    ConstructorOutcome (InputValues xs) (constructIntegers xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hs := multidimA_scalar x
    unfold constructIntegers cartesianInner at ih ⊢
    rw [List.mapM_cons]
    cases hc : (JuliaLean.base.tuple.convertIndex x).mapError adaptTupleError with
    | error error =>
      rw [hc] at hs
      cases error <;> simp_all [ConstructorOutcome, InputValues, Bind.bind, Except.bind]
    | ok value =>
      rw [hc] at hs
      cases ht : List.mapM
          (fun x => (JuliaLean.base.tuple.convertIndex x).mapError adaptTupleError) xs with
      | error error =>
        rw [ht] at ih
        cases error <;> simp_all [ConstructorOutcome, InputValues, Bind.bind, Except.bind]
      | ok tail =>
        rw [ht] at ih
        simpa [ConstructorOutcome, InputValues, MathematicalCoords, hs, Bind.bind, Except.bind] using
          congrArg (fun values => value.val :: values) ih

theorem multidimA_integerConstructors : IntegerConstructorsCorrect := by
  intro xs _
  exact ⟨multidimA_construct xs, multidimA_construct xs,
    multidimA_construct xs, multidimA_construct xs⟩


theorem multidimA_replacementBounds : Models1Group5.ReplacementBoundsCorrect := by
  intro index replacement position _ _ invalid
  have outside : ¬ (1 ≤ position.value ∧ position.value ≤
      ((cartesianToTuple index).map fun i => MixedArg.scalar (.integer .i64 i)).length) := by
    simp only [cartesianToTuple, List.length_map]
    omega
  simp only [setCoordinate, JuliaLean.base.tuple.setindexTuple, outside, if_false,
    JuliaLean.base.tuple.bounds, Except.mapError, adaptTupleError]
  rfl

end
end JuliaLean.Proofs.base.multidimensional
namespace JuliaLean.Proofs.base.multidimensional

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open Models1Group5

private theorem coordinateConvertedOutcome (index : CI) (i : I64) :
    match (JuliaLean.base.tuple.getfield index i.val).mapError adaptTupleError with
    | .ok value => ∃ k : Nat, (k : Int) + 1 = i.val ∧ index[k]? = some value
    | .error .boundsError => IntFits i.val ∧ (i.val < 1 ∨ (index.length : Int) < i.val)
    | .error (.inexactError _) => ¬IntFits i.val
    | .error _ => False := by
  by_cases hpos : 1 ≤ i.val
  · simp only [JuliaLean.base.tuple.getfield, hpos, ↓reduceIte]
    cases h : index[(i.val - 1).toNat]? with
    | none =>
      have hlen : index.length ≤ (i.val - 1).toNat := by
        by_cases hb : (i.val - 1).toNat < index.length
        · rw [List.getElem?_eq_getElem hb] at h
          cases h
        · omega
      exact ⟨i.property, Or.inr (by omega)⟩
    | some value => exact ⟨(i.val - 1).toNat, by omega, h⟩
  · simp only [JuliaLean.base.tuple.getfield, hpos, ↓reduceIte]
    exact ⟨i.property, Or.inl (by omega)⟩

 theorem coordinatesCorrect_proven : CoordinatesCorrect := by
  intro index i _
  have hc := multidimA_scalar i
  unfold coordinates cartesianGetindex JuliaLean.base.tuple.getindexInteger
  cases h : JuliaLean.base.tuple.convertIndex i with
  | error error =>
    cases error with
    | julia error =>
      cases error <;>
        simp_all [JuliaLean.base.tuple.convertInt_index, Except.mapError,
          adaptTupleError, fromCoreError, Bind.bind, Except.bind]
    | dimensionMismatch | typeError | fieldError | errorException =>
      simp_all [JuliaLean.base.tuple.convertInt_index, Except.mapError,
        adaptTupleError, Bind.bind, Except.bind]
  | ok converted =>
    have hval : converted.val = i.value := by
      simpa only [h, Except.mapError] using hc
    have hout := coordinateConvertedOutcome index converted
    simp only [JuliaLean.base.tuple.convertInt_index, h, Bind.bind, Except.bind]
    cases hg : (JuliaLean.base.tuple.getfield index converted.val).mapError adaptTupleError with
    | ok value =>
      rw [hg] at hout
      simpa only [hval] using hout
    | error error =>
      rw [hg] at hout
      cases error <;> simpa only [hval] using hout

 theorem coordinateIndexBoundsCorrect_proven : CoordinateIndexBoundsCorrect := by
  intro index hfit
  have hlen : (int (index.length : Int)).val = (index.length : Int) := by
    change wrapInt .i64 (index.length : Int) = (index.length : Int)
    apply wrapInt_of_inRange
    exact ⟨by simp [IntTy.min, IntTy.signed, IntTy.bits], hfit⟩
  have hfirst : (firstCoordinateIndex index).val = 1 := by rfl
  have hlast : (lastCoordinateIndex index).val = (index.length : Int) := by
    simpa only [lastCoordinateIndex, cartesianLastindex, JuliaLean.base.tuple.lastindexTuple,
      JuliaLean.base.tuple.lengthTuple] using hlen
  refine ⟨hfirst, hlast, ?_⟩
  intro i
  rw [hfirst, hlast]
  constructor
  · intro hbounds
    have hb : (i.val - 1).toNat < index.length := by omega
    refine ⟨index[(i.val - 1).toNat], ?_⟩
    have hget : JuliaLean.base.tuple.getfield index i.val =
        .ok index[(i.val - 1).toNat] := by
      simp only [JuliaLean.base.tuple.getfield, hbounds.1, ↓reduceIte,
        List.getElem?_eq_getElem hb]
    change (JuliaLean.base.tuple.getfield index i.val).mapError adaptTupleError = _
    rw [hget]
    rfl
  · rintro ⟨value, h⟩
    have hout := coordinatesCorrect_proven index (.integer .i64 i) hfit
    rw [h] at hout
    rcases hout with ⟨k, hk, hv⟩
    have hb : k < index.length := by
      by_cases hbound : k < index.length
      · exact hbound
      · have hnone : index[k]? = none := List.getElem?_eq_none (by omega)
        rw [hnone] at hv
        cases hv
    change (k : Int) + 1 = i.val at hk
    omega

private theorem flattenMixed_tuple (xs : List MixedArg) :
    flattenMixed xs = .ok (xs.flatMap argumentTuple) := by
  induction xs with
  | nil => rw [flattenMixed]; rfl
  | cons x xs ih =>
    cases xs with
    | nil => rw [flattenMixed]; simp [flattenSingle]
    | cons y ys =>
      rw [flattenMixed]
      simp [flattenCons, ih, Bind.bind, Except.bind]

private theorem input_flattenMixed (xs : List MixedArg) :
    InputValues (xs.flatMap argumentTuple) = xs.flatMap MixedValues := by
  unfold InputValues
  rw [List.map_flatMap]
  congr 1
  funext x
  cases x <;> simp [argumentTuple, MixedValues, MathematicalCoords, cartesianToTuple,
    List.map_map, Function.comp_def, JuliaLean.base.tuple.Index.value]

theorem mixedConstructorsCorrect_proven : MixedConstructorsCorrect := by
  intro xs _
  have h := multidimA_construct (xs.flatMap argumentTuple)
  rw [input_flattenMixed] at h
  have result : constructMixed xs = constructIntegers (xs.flatMap argumentTuple) := by
    simp [constructMixed, cartesianMixed, flattenMixed_tuple, constructTuple,
      cartesianTuple, Bind.bind, Except.bind]
  rw [show constructMixedTuple xs = constructMixed xs from rfl, result]
  exact ⟨h, h⟩

private theorem castTupleLength {α : Type} (xs : List α) (fits : TupleFits xs) :
    (int (xs.length : Int)).val = (xs.length : Int) := by
  change wrapInt .i64 (xs.length : Int) = (xs.length : Int)
  apply wrapInt_of_inRange
  exact ⟨by simp [IntTy.min, IntTy.signed, IntTy.bits], fits⟩

private theorem paddingDispatch (rank : I64) (xs : List JuliaLean.base.tuple.Index)
    (value : JuliaLean.base.tuple.Index) (fits : TupleFits xs) :
    fillTupleDispatch xs value rank =
      if (xs.length : Int) > rank.val then
        .error (.argumentError ("input tuple of length " ++ toString (xs.length : Int) ++
          ", requested " ++ toString rank.val))
      else .ok (xs ++ List.replicate (rank.val - (xs.length : Int)).toNat value) := by
  have generic : fillIntegerTuple xs value rank =
      if (xs.length : Int) > rank.val then
        .error (.argumentError ("input tuple of length " ++ toString (xs.length : Int) ++
          ", requested " ++ toString rank.val))
      else .ok (xs ++ List.replicate (rank.val - (xs.length : Int)).toNat value) := by
    unfold fillIntegerTuple
    dsimp only
    rw [castTupleLength xs fits]
    by_cases over : (xs.length : Int) > rank.val
    · rw [if_pos over, if_pos over]
      rfl
    · have hcount : (JuliaLean.base.int.sub rank (int (xs.length : Int))).val =
          rank.val - (xs.length : Int) := by
        rw [JuliaLean.base.int.sub, JuliaLean.Proofs.base.int.sub_int_val]
        rw [castTupleLength xs fits]
        apply wrapInt_of_inRange
        have lower : IntTy.min .i64 ≤ 0 := by decide
        have upper := rank.property.2
        exact ⟨by omega, by omega⟩
      simp [over, hcount, Pure.pure, Except.pure]
  unfold fillTupleDispatch
  by_cases same : rank.val = (xs.length : Int)
  · simp [same, JuliaLean.base.tuple.fillToLengthSame]
  · rw [if_neg same]
    cases xs with
    | nil =>
      by_cases one : rank.val = 1
      · simp [one, JuliaLean.base.tuple.fillToLengthEmptyOne]
      · by_cases two : rank.val = 2
        · simp [one, two, JuliaLean.base.tuple.fillToLengthEmptyTwo]
        · simpa only [if_neg one, if_neg two] using generic
    | cons x xs =>
      cases xs with
      | nil =>
        by_cases two : rank.val = 2
        · simp [two, JuliaLean.base.tuple.fillToLengthOneTwo]
        · simpa only [if_neg two] using generic
      | cons y ys => exact generic

theorem paddedConstructorsCorrect_proven : PaddedConstructorsCorrect := by
  intro rank xs hrank fits
  have result : PaddingOutcome rank.val (InputValues xs) (constructPadded rank xs) := by
    unfold constructPadded PaddingOutcome
    rw [paddingDispatch rank xs _ fits]
    have hlen : (InputValues xs).length = xs.length := List.length_map _
    rw [hlen]
    split
    next over => simp [over, Bind.bind, Except.bind]
    next over =>
      simp only [if_neg over, Bind.bind, Except.bind]
      let pad := List.replicate (rank.val - (xs.length : Int)).toNat
          (JuliaLean.base.tuple.Index.integer .i64 (int 1))
      change (match constructIntegers (xs ++ pad) with
        | .ok index => _
        | .error (.inexactError _) => _
        | .error _ => _)
      have hinput : InputValues (xs ++ pad) =
          InputValues xs ++ List.replicate (rank.val - (xs.length : Int)).toNat 1 := by
        simp [InputValues, pad, JuliaLean.base.tuple.Index.value, show (int 1).val = 1 from rfl]
      have h := multidimA_construct (xs ++ pad)
      rw [hinput] at h
      cases hr : constructIntegers (xs ++ pad) with
      | error error =>
        cases error <;> simp only [hr, ConstructorOutcome] at h <;> try contradiction
        obtain ⟨z, hz, hn⟩ := h
        rcases List.mem_append.mp hz with hz | hz
        · exact ⟨z, hz, hn⟩
        · have hz' : z = 1 := (List.mem_replicate.mp hz).2
          subst z
          exact False.elim (hn (show IntFits 1 from (int 1).property))
      | ok index =>
        rw [hr] at h
        change MathematicalCoords index = _ at h
        have hi := congrArg List.length h
        simp only [MathematicalCoords, List.length_map, List.length_append,
          List.length_replicate, hlen] at hi
        refine ⟨by omega, ?_, ?_⟩
        · intro k z hz
          have hk : k < (InputValues xs).length := by
            by_cases hk : k < (InputValues xs).length
            · exact hk
            · rw [List.getElem?_eq_none (by omega)] at hz
              contradiction
          rw [h, List.getElem?_append_left hk, hz]
        · intro k hk hi'
          rw [h, List.getElem?_append_right (show (InputValues xs).length ≤ k by omega),
            List.getElem?_replicate_of_lt]
          omega
  exact ⟨result, result⟩

theorem defaultConstructorCorrect_proven : DefaultConstructorCorrect := by
  intro rank hnonneg
  have h := (paddedConstructorsCorrect_proven rank [] hnonneg (by
    unfold TupleFits
    decide)).1
  change PaddingOutcome rank.val [] (constructDefault rank) at h
  have notOver : ¬ (([] : List Int).length : Int) > rank.val := by simpa using hnonneg
  simp only [PaddingOutcome, if_neg notOver] at h
  cases hc : constructDefault rank with
  | error error => rw [hc] at h; cases error <;> simp at h
  | ok index =>
    rw [hc] at h
    refine ⟨h.1, ?_⟩
    intro x hx
    obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hx
    have hv := h.2.2 k (Nat.zero_le _) hk
    rw [MathematicalCoords, List.getElem?_map, List.getElem?_eq_getElem hk, he] at hv
    exact Option.some.inj hv

private theorem set_to_splice {A : Type} (xs : List A) (v : A) (i : Nat) :
    xs.set i v = xs.take i ++ [v] ++ xs.drop (i + 1) ∨ xs.length ≤ i := by
  induction xs generalizing i with
  | nil => exact Or.inr (Nat.zero_le _)
  | cons x xs ih =>
    cases i with
    | zero => exact Or.inl rfl
    | succ i =>
      rcases ih i with h | h
      · exact Or.inl (by simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons,
          List.cons_append, h])
      · exact Or.inr (by simp only [List.length_cons]; omega)

private theorem replacementTuple {A : Type} (xs : List A) (v : A)
    (j : JuliaLean.base.tuple.Index) (hj : 1 ≤ j.value)
    (hb : j.value ≤ (xs.length : Int)) :
    JuliaLean.base.tuple.setindexTuple
      (fun f n => (List.range n).map fun k => f (k + 1))
      (fun yes a b => if yes then a else b) xs v j =
        .ok (xs.take (j.value - 1).toNat ++ [v] ++ xs.drop j.value.toNat) := by
  have inside : 1 ≤ j.value ∧ j.value ≤ (xs.length : Int) := ⟨hj, hb⟩
  simp only [JuliaLean.base.tuple.setindexTuple, if_pos inside, JuliaLean.base.tuple.setindexVarargs]
  let i := (j.value - 1).toNat
  have hi : i < xs.length := by dsimp [i]; omega
  have hnext : i + 1 = j.value.toNat := by dsimp [i]; omega
  have hmap : ((List.range xs.length).map fun k =>
      if ((k + 1 : Nat) : Int) = j.value then v else xs.getD (k + 1 - 1) v) =
      xs.set i v := by
    apply List.ext_getElem?
    intro k
    rw [List.getElem?_map, List.getElem?_set]
    by_cases hk : k < xs.length
    · rw [List.getElem?_range hk]
      by_cases he : i = k
      · subst k
        have hv : ((i + 1 : Nat) : Int) = j.value := by dsimp [i]; omega
        simp only [Int.natCast_add, Int.natCast_one] at hv
        simp [hv, hi]
      · have hv : ((k + 1 : Nat) : Int) ≠ j.value := by dsimp [i] at he; omega
        simp only [Int.natCast_add, Int.natCast_one] at hv
        simp [he, hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    · have ne : i ≠ k := by omega
      have hRange : (List.range xs.length)[k]? = none := List.getElem?_eq_none (by simp; omega)
      have hList : xs[k]? = none := List.getElem?_eq_none (by omega)
      rw [hRange, hList, if_neg ne]
      rfl
  have hsplice := (set_to_splice xs v i).resolve_right (by omega)
  simp only [decide_eq_true_eq]
  rw [hmap, hsplice, hnext]

theorem replacementCoordinatesCorrect_proven : ReplacementCoordinatesCorrect := by
  intro index replacement j _ _ valid fits _
  let scalar := fun x : I64 => MixedArg.scalar (.integer .i64 x)
  have hrep := replacementTuple (index.map scalar) replacement j valid (by
    rw [List.length_map]
    exact fits)
  let replaced := (index.map scalar).take (j.value - 1).toNat ++ [replacement] ++
    (index.map scalar).drop j.value.toNat
  have hcall : setCoordinate index replacement j = constructMixedTuple replaced := by
    unfold setCoordinate
    change (do
      let updated ← (JuliaLean.base.tuple.setindexTuple
        (fun f n => (List.range n).map fun k => f (k + 1))
        (fun condition yes no => if condition then yes else no)
        (index.map scalar) replacement j).mapError adaptTupleError
      constructMixedTuple updated) = _
    rw [hrep]
    rfl
  have h := multidimA_construct (replaced.flatMap argumentTuple)
  rw [input_flattenMixed] at h
  have hm : replaced.flatMap MixedValues = ReplacementValues index replacement j.value := by
    have hf : (fun x : I64 => MixedValues (scalar x)) = fun x => [x.val] := rfl
    simp only [replaced, ReplacementValues, MathematicalCoords, List.flatMap_append,
      ← List.map_take, ← List.map_drop, List.flatMap_map, Function.comp_def, hf,
      List.flatMap_singleton, List.append_assoc]
    have flat (xs : CI) : xs.flatMap (fun x => [x.val]) = xs.map (fun x => x.val) := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp only [List.flatMap_cons, List.singleton_append, List.map_cons, ih]
    rw [flat, flat]
  rw [hm] at h
  rw [hcall]
  have result : constructMixedTuple replaced = constructIntegers (replaced.flatMap argumentTuple) := by
    simp [constructMixedTuple, cartesianMixedTuple, constructMixed, cartesianMixed, flattenMixed_tuple,
      constructTuple, cartesianTuple, Bind.bind, Except.bind]
  rw [result]
  exact h

end JuliaLean.Proofs.base.multidimensional
