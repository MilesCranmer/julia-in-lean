import JuliaLean.Proofs.base.multidimensional.cartesian_contracts_native
import JuliaLean.Proofs.base.int

namespace JuliaLean.Proofs.base.multidimensional.Models1Group5
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.Proofs.base.int

private theorem convertInt64 (x : I64) :
    (JuliaLean.base.int.convert .i64 x).mapError fromCoreError = .ok x := by
  have hw := wrapInt_val x
  have he : JInt.wrap .i64 x.val = x := Subtype.ext hw
  simp [JuliaLean.base.int.convert, JInt.convert, x.property, he, Except.mapError]

private def boolProduct (b : Bool) (x : I64) : I64 :=
  if b then x else int 0

private theorem boolProduct_val (b : Bool) (x : I64) :
    (boolProduct b x).val = (if b then 1 else 0) * x.val := by
  cases b <;> simp [boolProduct, show (int 0).val = 0 from rfl]

private theorem boolMultiply (b : Bool) (x : I64) :
    multiplyBoolInt64 b x = .ok (boolProduct b x) := by
  unfold multiplyBoolInt64
  rw [convertInt64]
  change Except.ok (JuliaLean.base.int.mulSame (JuliaLean.base.int.ofBool .i64 b) x) =
    Except.ok (boolProduct b x)
  congr 1
  apply Subtype.ext
  rw [mulSame_val, boolProduct_val]
  cases b
  · change wrapInt .i64 (0 * x.val) = 0 * x.val
    rw [Int.zero_mul]
    rfl
  · change wrapInt .i64 (1 * x.val) = 1 * x.val
    rw [Int.one_mul, wrapInt_val]

theorem booleanScalingCorrect_proven : BooleanScalingCorrect := by
  intro index b _
  have hl : scaleBoolLeft b index = .ok (index.map (boolProduct b)) := by
    have hm : multiplyBoolInt64 b = fun x => (.ok (boolProduct b x) : Result I64) :=
      funext (boolMultiply b)
    unfold scaleBoolLeft cartesianScaleLeft cartesianInner
    rw [hm]
    change (do
      let scaled ← index.mapM (fun x => pure (boolProduct b x))
      scaled.mapM ((fun x : I64 => (JuliaLean.base.int.convert .i64 x).mapError fromCoreError))) = _
    have hc : (fun x : I64 => (JuliaLean.base.int.convert .i64 x).mapError fromCoreError) =
        (fun x => pure x) := funext convertInt64
    rw [hc, List.mapM_pure, pure_bind]
    have hid := List.mapM_pure (m := Except Error) (l := index.map (boolProduct b)) (f := fun x => x)
    change _ = pure ((index.map (boolProduct b)).map id) at hid
    rw [List.map_id_fun] at hid
    exact hid
  refine ⟨index.map (boolProduct b), hl, hl, List.length_map _, ?_⟩
  intro k x hx
  exact ⟨boolProduct b x, by simp only [List.getElem?_map, hx, Option.map_some], boolProduct_val b x⟩

private def bitsProduct {t : IntTy} (a : JInt t) (x : I64) : JInt (t.promote .i64) :=
  JuliaLean.base.int.binop JuliaLean.base.int.mulSame a x

private theorem bitsProductGeometry {t : IntTy} (a : JInt t) (x : I64) :
    PromotedProduct t a.val x (bitsProduct a x).val := by
  have hp : (bitsProduct a x).val = wrapInt (t.promote .i64) (a.val * x.val) := by
    rw [bitsProduct, binop_eq, mulSame_val, remT_val, remT_val,
      wrapInt_mul_left, wrapInt_mul_right]
  refine ⟨(bitsProduct a x).property.1, (bitsProduct a x).property.2, ?_⟩
  rw [hp]
  have h := wrapInt_emod_self (t.promote .i64) (a.val * x.val)
  rw [Int.natCast_pow] at h
  change _ % ((2 : Int) ^ (t.promote .i64).bits) =
    _ % ((2 : Int) ^ (t.promote .i64).bits) at h
  rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod]

private def storeProduct {t : IntTy} (value : JInt t) : Result I64 :=
  (JuliaLean.base.tuple.convertIndex (.integer t value)).mapError adaptTupleError

private theorem storeProductOutcome {t : IntTy} (value : JInt t) :
    match storeProduct value with
    | .ok result => result.val = value.val
    | .error (.inexactError _) => ¬ IntFits value.val
    | .error _ => False := by
  cases t <;> first
    | rfl
    | (by_cases fits : IntTy.min .i64 ≤ value.val ∧ value.val ≤ IntTy.max .i64 <;>
        simp [storeProduct, JuliaLean.base.tuple.convertIndex,
          JuliaLean.base.int.convert, JInt.convert, JuliaLean.base.tuple.liftJ,
          Except.mapError, adaptTupleError,
          fromCoreError, fits, IntFits])

private theorem scaleProducts {t : IntTy} (a : JInt t) (index : CI) :
    ScalingOutcome a index (index.mapM fun x => storeProduct (bitsProduct a x)) := by
  induction index with
  | nil => simp [ScalingOutcome, Pure.pure, Except.pure]
  | cons x xs ih =>
    rw [List.mapM_cons]
    have head := storeProductOutcome (bitsProduct a x)
    have geo := bitsProductGeometry a x
    cases h : storeProduct (bitsProduct a x) with
    | error e =>
      rw [h] at head
      cases e <;> simp only at head <;> try contradiction
      exact ⟨x, List.mem_cons_self, _, geo, head⟩
    | ok y =>
      rw [h] at head
      cases ht : xs.mapM (fun z => storeProduct (bitsProduct a z)) with
      | error e =>
        rw [ht] at ih
        cases e <;> simp only [ScalingOutcome] at ih <;> try contradiction
        obtain ⟨z, hz, p, hp, hn⟩ := ih
        exact ⟨z, List.mem_cons_of_mem _ hz, p, hp, hn⟩
      | ok ys =>
        rw [ht] at ih
        change ys.length = xs.length ∧ _ at ih
        refine ⟨by simp [ih.1], ?_⟩
        intro k coordinate hk
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst coordinate
          exact ⟨y, rfl, head ▸ geo⟩
        | succ k => exact ih.2 k coordinate hk

theorem bitIntegerScalingCorrect_proven : BitIntegerScalingCorrect := by
  intro t scalar index _
  have h : scaleBitsLeft scalar index = index.mapM (fun x => storeProduct (bitsProduct scalar x)) := by
    unfold scaleBitsLeft cartesianScaleLeft constructIntegers cartesianInner
    change (do
      let scaled ← index.mapM (fun x => pure (bitsProduct scalar x))
      (scaled.map (JuliaLean.base.tuple.Index.integer (t.promote .i64))).mapM
        (fun x => (JuliaLean.base.tuple.convertIndex x).mapError adaptTupleError)) = _
    rw [List.mapM_pure, pure_bind, List.mapM_map, List.mapM_map]
    rfl
  have outcome : ScalingOutcome scalar index (scaleBitsLeft scalar index) := by
    rw [h]
    exact scaleProducts scalar index
  exact ⟨outcome, outcome⟩

end JuliaLean.Proofs.base.multidimensional.Models1Group5
