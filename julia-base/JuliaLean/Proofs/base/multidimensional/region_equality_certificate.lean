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

private def earlyReasonableRange : OrdinalRange64 → Prop
  | .oneTo range => ReasonableJInt range.stop
  | .unit range => ReasonableJInt range.start ∧ ReasonableJInt range.stop
  | .stepped range =>
      ReasonableJInt range.start ∧ ReasonableJInt range.step ∧ ReasonableJInt range.stop

private def earlyReasonableRanges (xs : List OrdinalRange64) : Prop :=
  earlyReasonableLength xs ∧ ∀ range ∈ xs, earlyReasonableRange range

private theorem earlyZipMaps {A B C D : Type} (f : A → C) (g : B → D)
    (left : List A) (right : List B) :
    (left.map f).zip (right.map g) =
      (left.zip right).map (fun pair => (f pair.1, g pair.2)) := by
  induction left generalizing right with
  | nil => cases right <;> rfl
  | cons first rest ih =>
      cases right with
      | nil => rfl
      | cons second tail =>
          simp only [List.map_cons, List.zip_cons_cons, ih]

private theorem earlyZipMember {A B : Type} (a : A) (b : B)
    (left : List A) (right : List B) :
    (a, b) ∈ left.zip right → a ∈ left ∧ b ∈ right := by
  induction left generalizing right with
  | nil => cases right <;> intro present <;> cases present
  | cons first rest ih =>
      cases right with
      | nil => intro present; cases present
      | cons second tail =>
          intro present
          rcases List.mem_cons.mp present with equal | later
          · cases equal
            exact ⟨List.mem_cons_self, List.mem_cons_self⟩
          · have inside := ih tail later
            exact ⟨List.mem_cons_of_mem first inside.1,
              List.mem_cons_of_mem second inside.2⟩

private theorem earlyPurePairMap {m : Type → Type} [Monad m] [LawfulMonad m]
    {A B V : Type} (f : A → B → V) (action : A → B → m V)
    (pureAction : ∀ a b, action a b = pure (f a b)) (pairs : List (A × B)) :
    pairs.mapM (fun pair => action pair.1 pair.2) =
      pure (pairs.map (fun pair => f pair.1 pair.2)) := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih =>
      rw [List.mapM_cons, ih, pureAction]
      simp only [List.map_cons, pure_bind]

private theorem earlyBinaryPure {m : Type → Type} [Monad m] [LawfulMonad m]
    {A B V : Type} (ops : BinaryTupleMapOps m A B V Empty) (f : A → B → V)
    (pureAction : ∀ a b, ops.element a b = pure (f a b))
    (unselected : ∀ fn left right, ops.selected fn left right = none)
    (left : List A) (right : List B) (rank : left.length = right.length) :
    binaryTupleMapDispatch ops left right =
      pure (.inl ((left.zip right).map (fun pair => f pair.1 pair.2))) := by
  induction left generalizing right with
  | nil =>
      cases right with
      | nil => rw [binaryTupleMapDispatch.eq_def]; rfl
      | cons _ _ => simp at rank
  | cons a rest ih =>
      cases right with
      | nil => simp at rank
      | cons b tail =>
          have tailRank : rest.length = tail.length := Nat.succ.inj rank
          rw [binaryTupleMapDispatch.eq_def]
          simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, unselected]
          split
          · rw [earlyPurePairMap f ops.element pureAction]
            simp only [pure_bind]
          · cases rest with
            | nil =>
                cases tail with
                | nil => simp [pureAction, pure_bind]
                | cons _ _ => simp at tailRank
            | cons a' rest' =>
                cases tail with
                | nil => simp at tailRank
                | cons b' tail' =>
                    cases rest' with
                    | nil =>
                        cases tail' with
                        | nil => simp [pureAction, pure_bind]
                        | cons _ _ => simp at tailRank
                    | cons a'' rest'' =>
                        cases tail' with
                        | nil => simp at tailRank
                        | cons b'' tail'' =>
                            dsimp only
                            rw [pureAction, ih _ tailRank]
                            simp only [pure_bind, List.zip_cons_cons, List.map_cons]

section
attribute [local instance] regionPredicateError regionPredicateRangeError

private theorem earlyBoolFieldsNoOther (fields : List Bool) :
    regionTruthHasOther (fields.map (Models1Group6.MaskTruth.bool (Other := Empty))) = false := by
  induction fields with
  | nil => rfl
  | cons value rest ih => exact ih

private theorem earlyBoolFieldsTuple (fields : List Bool) :
    regionAllIsNTuple nativeRegionAllOps
      (fields.map (Models1Group6.MaskTruth.bool (Other := Empty))) = true := by
  cases fields <;> simp [regionAllIsNTuple, List.all_map]

private theorem earlyBoolFold (fields : List Bool) (start : Bool) :
    fields.foldl JuliaLean.base.bool.andBool start = (start && fields.all id) := by
  induction fields generalizing start with
  | nil => cases start <;> rfl
  | cons value rest ih =>
      rw [List.foldl_cons, ih]
      cases start <;> cases value <;> rfl

private theorem earlyBoolAll (fields : List Bool) :
    regionAllResult nativeRegionAllOps
      (.inl (fields.map (Models1Group6.MaskTruth.bool (Other := Empty)))) =
      pure (.bool (fields.all id)) := by
  simp only [regionAllResult, earlyBoolFieldsNoOther, Bool.false_eq_true,
    ↓reduceIte, regionAllTupleTwo, earlyBoolFieldsTuple, Bool.true_or,
    regionAllTupleLoop]
  conv =>
    lhs
    pattern List.mapM _ _
    tactic =>
      change _ = some fields
      induction fields with
      | nil => rfl
      | cons head tail ih => simp [List.mapM_cons, ih]
  dsimp only
  rw [regionAllBoolTuple, earlyBoolFold]
  rfl

private theorem earlyAxisSequence (left right : OrdinalRange64) :
    RegionNativeSequenceEqual left right ↔
      JuliaLean.Proofs.base.multidimensional.Models1Group5.ConversionContracts.SameAxisValues left right := by
  constructor
  · intro sequence k
    unfold JuliaLean.Proofs.base.multidimensional.Models1Group5.ConversionContracts.AxisValueAt
    rw [← sequence.1]
    by_cases inside : k < rangeCardinality left
    · simp only [inside, ↓reduceIte]
      apply congrArg some
      apply sequence.2 k inside
    · simp only [inside, ↓reduceIte]
  · intro values
    have cardinality := Models1Group5.Topic9.ctor7_values_card values
    refine ⟨cardinality, ?_⟩
    intro k inside
    have equal := values k
    have insideRight : k < rangeCardinality right := by rw [← cardinality]; exact inside
    simp only [JuliaLean.Proofs.base.multidimensional.Models1Group5.ConversionContracts.AxisValueAt,
      inside, insideRight, ↓reduceIte] at equal
    exact Option.some.inj equal

private theorem earlyGenericAxisComplete (left right : OrdinalRange64)
    (leftValid : RangeConstructible left) (rightValid : RangeConstructible right)
    (same : JuliaLean.Proofs.base.multidimensional.Models1Group5.ConversionContracts.SameAxisValues left right) :
    Models1Group5.Topic9.ctor7_genericBool left right = true := by
  by_cases nonempty : 0 < rangeCardinality left
  · apply Models1Group5.Topic9.ctor7_generic_complete leftValid rightValid nonempty same
  · have leftZero : rangeCardinality left = 0 := by omega
    have rightZero : rangeCardinality right = 0 := by
      rw [← Models1Group5.Topic9.ctor7_values_card same]
      exact leftZero
    have emptyLeft := (Models1Group5.Topic9.ctor7_empty_iff left).mpr leftZero
    have emptyRight := (Models1Group5.Topic9.ctor7_empty_iff right).mpr rightZero
    simp [Models1Group5.Topic9.ctor7_genericBool, emptyLeft, emptyRight]

private theorem earlyUnitAxisComplete (left right : OrdinalRange64)
    (leftValid : RangeConstructible left) (rightValid : RangeConstructible right)
    (same : JuliaLean.Proofs.base.multidimensional.Models1Group5.ConversionContracts.SameAxisValues left right) :
    Models1Group5.Topic9.ctor7_unitBool left right = true := by
  by_cases nonempty : 0 < rangeCardinality left
  · apply Models1Group5.Topic9.ctor7_unit_complete leftValid rightValid nonempty same
  · have leftZero : rangeCardinality left = 0 := by omega
    have rightZero : rangeCardinality right = 0 := by
      rw [← Models1Group5.Topic9.ctor7_values_card same]
      exact leftZero
    have emptyLeft := (Models1Group5.Topic9.ctor7_empty_iff left).mpr leftZero
    have emptyRight := (Models1Group5.Topic9.ctor7_empty_iff right).mpr rightZero
    simp [Models1Group5.Topic9.ctor7_unitBool, emptyLeft, emptyRight]

private theorem earlyAxisBoolPromise (left right : OrdinalRange64)
    (leftValid : RangeConstructible left) (rightValid : RangeConstructible right) :
    Models1Group5.Topic9.ctor7_axisBool left right = true ↔
      RegionNativeEqualPromise left right := by
  cases left <;> cases right
  all_goals simp only [Models1Group5.Topic9.ctor7_axisBool, RegionNativeEqualPromise]
  all_goals first
    | exact decide_eq_true_iff
    | apply Iff.intro
      · intro equal
        apply (earlyAxisSequence _ _).mpr
        apply Models1Group5.Topic9.ctor7_axis_sound leftValid rightValid equal
      · intro same
        have values := (earlyAxisSequence _ _).mp same
        first
        | apply earlyUnitAxisComplete _ _ leftValid rightValid values
        | apply earlyGenericAxisComplete _ _ leftValid rightValid values

private theorem earlyNativeEqualityRun (left right : List OrdinalRange64)
    (rank : left.length = right.length) :
    JuliaLean.base.multidimensional.Models2Group3.regionEqual nativeRegionEqualityOps
      (left.map Sum.inl) (right.map Sum.inl) =
      pure (.bool ((left.zip right).all
        (fun pair => Models1Group5.Topic9.ctor7_axisBool pair.1 pair.2))) := by
  unfold JuliaLean.base.multidimensional.Models2Group3.regionEqual
  let mapping : BinaryTupleMapOps (RegionPredicateM Empty Unit)
      (RegionConversionField Empty) (RegionConversionField Empty) (RegionTruth Empty) Empty := {
    element := regionEqualField nativeRegionEqualityOps
    selected := fun f a b =>
      if regionConversionHasCustom a || regionConversionHasCustom b then
        nativeRegionEqualityOps.selectedMap f a b else none
    applyIterateOther := nativeRegionEqualityOps.applyIterateOther }
  let compare : RegionConversionField Empty → RegionConversionField Empty → RegionTruth Empty :=
    fun a b => match a, b with
      | .inl x, .inl y => .bool (Models1Group5.Topic9.ctor7_axisBool x y)
      | .inr impossible, _ => nomatch impossible
      | _, .inr impossible => nomatch impossible
  have pureFields : ∀ a b, mapping.element a b = pure (compare a b) := by
    intro a b
    cases a with
    | inr impossible => exact Empty.elim impossible
    | inl x =>
        cases b with
        | inr impossible => exact Empty.elim impossible
        | inl y =>
            simp [mapping, compare, regionEqualField,
              Models1Group5.Topic9.ctor7_rangeEqual_eq, regionConversionLift]
  have noSelected : ∀ fn a b, mapping.selected fn a b = none := by
    intro fn a b
    simp [mapping, nativeRegionEqualityOps]
  change (do
    let comparisons ← binaryTupleMapDispatch mapping (left.map Sum.inl) (right.map Sum.inl)
    regionAllResult nativeRegionAllOps comparisons) = _
  rw [earlyBinaryPure mapping compare pureFields noSelected _ _ (by simpa using rank)]
  simp only [pure_bind, earlyZipMaps, List.map_map, Function.comp_def, compare]
  simpa only [List.map_map, Function.comp_def, List.all_map, id_eq] using
    earlyBoolAll ((left.zip right).map (fun pair =>
      Models1Group5.Topic9.ctor7_axisBool pair.1 pair.2))

private theorem earlyNativeEquality (left right : List OrdinalRange64)
    (rank : left.length = right.length)
    (leftValid : ∀ range ∈ left, RangeConstructible range)
    (rightValid : ∀ range ∈ right, RangeConstructible range) :
    match (JuliaLean.base.multidimensional.Models2Group3.regionEqual nativeRegionEqualityOps
        (left.map Sum.inl) (right.map Sum.inl)).run () with
    | some (.ok (.bool answer), ()) =>
        answer = true ↔ RegionForall2 RegionNativeEqualPromise left right
    | _ => False := by
  rw [earlyNativeEqualityRun left right rank]
  change (left.zip right).all (fun pair => Models1Group5.Topic9.ctor7_axisBool pair.1 pair.2) = true ↔ _
  rw [List.all_eq_true]
  constructor
  · intro all
    refine ⟨rank, ?_⟩
    intro pair present
    apply (earlyAxisBoolPromise _ _
      (leftValid _ (earlyZipMember pair.1 pair.2 left right present).1)
      (rightValid _ (earlyZipMember pair.1 pair.2 left right present).2)).mp
    apply all pair present
  · intro all pair present
    apply (earlyAxisBoolPromise _ _
      (leftValid _ (earlyZipMember pair.1 pair.2 left right present).1)
      (rightValid _ (earlyZipMember pair.1 pair.2 left right present).2)).mpr
    apply all.2 pair present

end

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Reasonable

theorem RegionEqualityNativeCorrectReasonable_proven :
    RegionEqualityNativeCorrectReasonable := by
  intro left right _ _ rank _ leftValid rightValid
  apply earlyNativeEquality left right rank leftValid rightValid

theorem RegionEqualityNativeCorrect_proven : RegionEqualityNativeCorrect := by
  intro left right rank _ leftValid rightValid
  exact earlyNativeEquality left right rank leftValid rightValid

end JuliaLean.Proofs.base.multidimensional.Models2Group3
