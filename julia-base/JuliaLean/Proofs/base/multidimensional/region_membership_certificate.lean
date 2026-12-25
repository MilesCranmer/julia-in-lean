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

private def earlyReasonableCI (xs : CI) : Prop :=
  earlyReasonableLength xs ∧ ∀ value ∈ xs, ReasonableJInt value

private def earlyReasonableRange : OrdinalRange64 → Prop
  | .oneTo range => ReasonableJInt range.stop
  | .unit range => ReasonableJInt range.start ∧ ReasonableJInt range.stop
  | .stepped range =>
      ReasonableJInt range.start ∧ ReasonableJInt range.step ∧ ReasonableJInt range.stop

private def earlyReasonableRanges (xs : List OrdinalRange64) : Prop :=
  earlyReasonableLength xs ∧ ∀ range ∈ xs, earlyReasonableRange range

private theorem earlyIntZeroValue : (int 0).val = 0 := by
  exact wrapInt_of_inRange .i64 0 (by decide)

private theorem earlyIntOneValue : (int 1).val = 1 := by
  exact wrapInt_of_inRange .i64 1 (by decide)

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

end

private theorem membership_native_fmod (a b : JuliaLean.base.multidimensional.I64)
    (hb : b.val ≠ 0) :
    JuliaLean.base.int.mod_BitSigned JuliaLean.base.multidimensional.intFld a b =
      .ok (JuliaLean.base.multidimensional.int (a.val.fmod b.val)) := by
  have hmone : (JuliaLean.base.int.lit .i64 (-1)).val = -1 :=
    wrapInt_of_inRange .i64 (-1) (by decide)
  have heq : JuliaLean.base.int.eq b (JuliaLean.base.int.lit .i64 (-1)) =
      decide (b.val = -1) := by
    rw [JuliaLean.Proofs.base.int.eq_eq, hmone]
  by_cases hminus : b.val = -1
  · have hbounds := JuliaLean.Proofs.base.int.fmod_bounds a.val b.val hb
    have hmod : a.val.fmod b.val = 0 := by
      have hneg := hbounds.2 (by omega)
      omega
    unfold JuliaLean.base.int.mod_BitSigned
    rw [heq, if_pos (by simp [hminus]), hmod]
    rfl
  · have hn : ¬ JuliaLean.base.int.eq b (JuliaLean.base.int.lit .i64 (-1)) = true := by
      rw [heq]
      simp [hminus]
    unfold JuliaLean.base.int.mod_BitSigned JuliaLean.base.multidimensional.intFld
    rw [if_neg hn, if_neg hb]
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    apply congrArg Except.ok
    apply Subtype.ext
    change (JuliaLean.base.int.sub_int a
      (JuliaLean.base.int.mul_int (JInt.lit .i64 (a.val.fdiv b.val)) b)).val = _
    rw [JuliaLean.Proofs.base.int.sub_int_val, JuliaLean.Proofs.base.int.mul_int_val]
    change JuliaLean.wrapInt .i64
        (a.val - JuliaLean.wrapInt .i64 (JuliaLean.wrapInt .i64 (a.val.fdiv b.val) * b.val)) =
      JuliaLean.wrapInt .i64 (a.val.fmod b.val)
    rw [JuliaLean.Proofs.base.int.wrapInt_mul_left,
      JuliaLean.Proofs.base.int.wrapInt_sub_right]
    have h := Int.fmod_add_fdiv_mul a.val b.val
    rw [show a.val - a.val.fdiv b.val * b.val = a.val.fmod b.val by omega]

private theorem earlyFmodCongruent (left right modulus : Int) (nonzero : modulus ≠ 0)
    (congruent : modulus ∣ left - right) : left.fmod modulus = right.fmod modulus := by
  have bounds := JuliaLean.Proofs.base.int.fmod_bounds right modulus nonzero
  apply JuliaLean.Proofs.base.int.fmod_char left modulus _ nonzero
  · have difference : left - right.fmod modulus = (left - right) + modulus * right.fdiv modulus := by
      rw [Int.fmod_def]
      omega
    rw [difference]
    exact Int.dvd_add congruent (Int.dvd_mul_right _ _)
  · exact bounds

private theorem earlyFmodEqualIff (left right modulus : Int) (nonzero : modulus ≠ 0) :
    left.fmod modulus = right.fmod modulus ↔ modulus ∣ left - right := by
  constructor
  · intro same
    have first := Int.fmod_add_fdiv_mul left modulus
    have second := Int.fmod_add_fdiv_mul right modulus
    rw [same] at first
    refine ⟨left.fdiv modulus - right.fdiv modulus, ?_⟩
    rw [Int.mul_sub, Int.mul_comm modulus (left.fdiv modulus),
      Int.mul_comm modulus (right.fdiv modulus)]
    omega
  · exact earlyFmodCongruent left right modulus nonzero

private theorem earlyFmodFits (value modulus : I64) (nonzero : modulus.val ≠ 0) :
    AccessIntFits (value.val.fmod modulus.val) := by
  have bounds := JuliaLean.Proofs.base.int.fmod_bounds value.val modulus.val nonzero
  have represented := modulus.property
  change -9223372036854775808 ≤ modulus.val ∧ modulus.val ≤ 9223372036854775807 at represented
  change -9223372036854775808 ≤ value.val.fmod modulus.val ∧
    value.val.fmod modulus.val ≤ 9223372036854775807
  by_cases positive : 0 < modulus.val
  · have interval := bounds.1 positive
    omega
  · have interval := bounds.2 (by omega)
    omega

private theorem earlyFmodDifferenceFits (left right modulus : I64) (nonzero : modulus.val ≠ 0) :
    AccessIntFits (left.val.fmod modulus.val - right.val.fmod modulus.val) := by
  have first := JuliaLean.Proofs.base.int.fmod_bounds left.val modulus.val nonzero
  have second := JuliaLean.Proofs.base.int.fmod_bounds right.val modulus.val nonzero
  have represented := modulus.property
  change -9223372036854775808 ≤ modulus.val ∧ modulus.val ≤ 9223372036854775807 at represented
  change -9223372036854775808 ≤ left.val.fmod modulus.val - right.val.fmod modulus.val ∧
    left.val.fmod modulus.val - right.val.fmod modulus.val ≤ 9223372036854775807
  by_cases positive : 0 < modulus.val
  · have a := first.1 positive
    have b := second.1 positive
    omega
  · have a := first.2 (by omega)
    have b := second.2 (by omega)
    omega

private def earlyPointInterval (point first stride last : Int) : Prop :=
  (0 < stride ∧ first ≤ point ∧ point ≤ last) ∨
    (stride < 0 ∧ last ≤ point ∧ point ≤ first)

private theorem earlyPositiveCoefficient (stride coefficient bound : Int) (positive : 0 < stride)
    (lower : 0 ≤ coefficient * stride) (upper : coefficient * stride ≤ bound * stride) :
    0 ≤ coefficient ∧ coefficient ≤ bound := by
  constructor
  · apply Classical.byContradiction
    intro bad
    have negative : coefficient < 0 := by omega
    have product := Int.mul_lt_mul_of_pos_right negative positive
    simp only [Int.zero_mul] at product
    omega
  · apply Classical.byContradiction
    intro bad
    have greater : bound < coefficient := by omega
    have product := Int.mul_lt_mul_of_pos_right greater positive
    omega

private theorem earlyProgressionGeometry (point first stride last : Int) (count : Nat)
    (positiveCount : 0 < count) (nonzero : stride ≠ 0)
    (endpoint : last = first + ((count - 1 : Nat) : Int) * stride) :
    (∃ k : Nat, k < count ∧ point = first + (k : Int) * stride) ↔
      earlyPointInterval point first stride last ∧ stride ∣ point - first := by
  constructor
  · rintro ⟨position, inside, value⟩
    have nonnegative : (0 : Int) ≤ position := Int.natCast_nonneg _
    have below : (position : Int) ≤ ((count - 1 : Nat) : Int) := by omega
    refine ⟨?_, ?_⟩
    · by_cases positive : 0 < stride
      · have low := Int.mul_nonneg nonnegative (Int.le_of_lt positive)
        have high := Int.mul_le_mul_of_nonneg_right below (Int.le_of_lt positive)
        exact Or.inl ⟨positive, by omega, by omega⟩
      · have negative : stride < 0 := by omega
        have low := Int.mul_nonneg nonnegative (show 0 ≤ -stride by omega)
        have high := Int.mul_le_mul_of_nonneg_right below (show 0 ≤ -stride by omega)
        simp only [Int.mul_neg] at low high
        exact Or.inr ⟨negative, by omega, by omega⟩
    · refine ⟨(position : Int), ?_⟩
      rw [Int.mul_comm]
      omega
  · rintro ⟨interval, divisible⟩
    obtain ⟨coefficient, product⟩ := divisible
    have value : point = first + coefficient * stride := by
      rw [Int.mul_comm] at product
      omega
    have bounded : 0 ≤ coefficient ∧ coefficient ≤ ((count - 1 : Nat) : Int) := by
      rcases interval with ⟨positive, lower, upper⟩ | ⟨negative, lower, upper⟩
      · exact earlyPositiveCoefficient stride coefficient _ positive (by omega) (by omega)
      · apply earlyPositiveCoefficient (-stride) coefficient _ (by omega)
        · rw [Int.mul_neg]
          omega
        · simp only [Int.mul_neg]
          omega
    refine ⟨coefficient.toNat, ?_, ?_⟩
    · omega
    · rw [Int.toNat_of_nonneg bounded.1]
      exact value

private theorem earlyNativePointGeometry (coordinate : I64) (range : RegionPredicateNative)
    (valid : RangeConstructible range) :
    RegionNativePointMember coordinate range ↔
      earlyPointInterval coordinate.val (rangeFirst range).val (rangeStep range).val (rangeLast range).val ∧
        (rangeStep range).val ∣ coordinate.val - (rangeFirst range).val := by
  have nonzero := Models1Group5.Topic9.ctor7_stride_ne range valid
  by_cases positive : 0 < rangeCardinality range
  · have last := Models1Group5.Topic9.ctor7_nonempty_last range valid positive
    exact earlyProgressionGeometry coordinate.val (rangeFirst range).val (rangeStep range).val
      (rangeLast range).val (rangeCardinality range) positive nonzero last
  · have zero : rangeCardinality range = 0 := by omega
    have empty := (Models1Group5.Topic9.ctor7_empty_iff range).mpr zero
    rw [Models1Group5.Topic9.ctor7_empty_fields range valid] at empty
    have direction := of_decide_eq_true empty
    constructor
    · rintro ⟨position, inside, _⟩
      omega
    · rintro ⟨interval, _⟩
      rcases direction with ⟨positive, reversed⟩ | ⟨negative, reversed⟩ <;>
        rcases interval with ⟨positive', lower, upper⟩ | ⟨negative', lower, upper⟩ <;> omega

private theorem earlyNativeInterval (coordinate : I64) (range : RegionPredicateNative)
    (valid : RangeConstructible range) :
    (rangeIsEmpty range = false ∧
      min (rangeFirst range).val (rangeLast range).val ≤ coordinate.val ∧
      coordinate.val ≤ max (rangeFirst range).val (rangeLast range).val) ↔
      earlyPointInterval coordinate.val (rangeFirst range).val (rangeStep range).val (rangeLast range).val := by
  have nonzero := Models1Group5.Topic9.ctor7_stride_ne range valid
  rw [Models1Group5.Topic9.ctor7_empty_fields range valid]
  simp only [decide_eq_false_iff_not]
  unfold earlyPointInterval
  by_cases direction : (rangeFirst range).val ≤ (rangeLast range).val
  · rw [Int.min_eq_left direction, Int.max_eq_right direction]
    omega
  · have reversed : (rangeLast range).val ≤ (rangeFirst range).val := by omega
    rw [Int.min_eq_right reversed, Int.max_eq_left reversed]
    omega

private theorem earlyNativeResidues (left right modulus : I64) (nonzero : modulus.val ≠ 0) :
    JuliaLean.base.int.eqSame
      (JuliaLean.base.int.sub
        (int (left.val.fmod modulus.val)) (int (right.val.fmod modulus.val))) (int 0) =
      decide (modulus.val ∣ left.val - right.val) := by
  have leftValue : (int (left.val.fmod modulus.val)).val = left.val.fmod modulus.val :=
    wrapInt_of_inRange .i64 _ (earlyFmodFits left modulus nonzero)
  have rightValue : (int (right.val.fmod modulus.val)).val = right.val.fmod modulus.val :=
    wrapInt_of_inRange .i64 _ (earlyFmodFits right modulus nonzero)
  rw [Models1Group5.Topic9.scalar7_eqSame, JuliaLean.base.int.sub,
    JuliaLean.Proofs.base.int.sub_int_val, leftValue, rightValue,
    wrapInt_of_inRange .i64 _ (earlyFmodDifferenceFits left right modulus nonzero), earlyIntZeroValue]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Int.sub_eq_zero]
  exact earlyFmodEqualIff left.val right.val modulus.val nonzero

private theorem earlyRangeMembershipUnit (coordinate : I64) (range : RegionPredicateNative)
    (unit : (rangeStep range).val = 1)
    (actual : rangeMembership coordinate range =
      .ok (decide ((rangeFirst range).val ≤ coordinate.val ∧ coordinate.val ≤ (rangeLast range).val)))
    (valid : RangeConstructible range) :
    ∃ answer : Bool, rangeMembership coordinate range = .ok answer ∧
      (answer = true ↔ RegionNativePointMember coordinate range) := by
  refine ⟨_, actual, ?_⟩
  rw [earlyNativePointGeometry coordinate range valid, unit]
  simp [earlyPointInterval]

private theorem earlyRangeMembershipStepped (coordinate : I64)
    (range : JuliaLean.base.range.StepRange I64 I64) (valid : RangeConstructible (.stepped range)) :
    ∃ answer : Bool, rangeMembership coordinate (.stepped range) = .ok answer ∧
      (answer = true ↔ RegionNativePointMember coordinate (.stepped range)) := by
  have nonzero : range.step.val ≠ 0 := valid.1
  let condition : Prop := rangeIsEmpty (.stepped range) = false ∧
    min range.start.val range.stop.val ≤ coordinate.val ∧
    coordinate.val ≤ max range.start.val range.stop.val ∧
    range.step.val ∣ coordinate.val - range.start.val
  have test : condition ↔ RegionNativePointMember coordinate (.stepped range) := by
    rw [earlyNativePointGeometry coordinate (.stepped range) valid]
    have interval := earlyNativeInterval coordinate (.stepped range) valid
    change (rangeIsEmpty (.stepped range) = false ∧
      min range.start.val range.stop.val ≤ coordinate.val ∧
      coordinate.val ≤ max range.start.val range.stop.val) ↔
      earlyPointInterval coordinate.val range.start.val range.step.val range.stop.val at interval
    change (rangeIsEmpty (.stepped range) = false ∧
      min range.start.val range.stop.val ≤ coordinate.val ∧
      coordinate.val ≤ max range.start.val range.stop.val ∧
      range.step.val ∣ coordinate.val - range.start.val) ↔ _
    constructor
    · rintro ⟨notEmpty, lower, upper, divides⟩
      exact ⟨interval.mp ⟨notEmpty, lower, upper⟩, divides⟩
    · rintro ⟨inside, divides⟩
      obtain ⟨notEmpty, lower, upper⟩ := interval.mpr inside
      exact ⟨notEmpty, lower, upper, divides⟩
  refine ⟨decide condition, ?_, by simpa only [decide_eq_true_eq] using test⟩
  have firstMod := membership_native_fmod coordinate range.step nonzero
  have lastMod := membership_native_fmod range.start range.step nonzero
  have residues := earlyNativeResidues coordinate range.start range.step nonzero
  have subValue (a b : I64) : a - b = JuliaLean.base.int.sub a b := by
    apply Subtype.ext
    exact (Models1Group6.Topic9Group19.bit_sub_val a b).symm
  have rangeZero : JuliaLean.base.range.jint 0 = int 0 := rfl
  have residueTest :
      JuliaLean.base.int.eqSame
        ((int (coordinate.val.fmod range.step.val)) - (int (range.start.val.fmod range.step.val)))
        (JuliaLean.base.range.jint 0) = decide (range.step.val ∣ coordinate.val - range.start.val) := by
    rw [subValue, rangeZero, residues]
  have zeroStep : JuliaLean.base.int.eqSame range.step (int 0) = false := by
    rw [Models1Group5.Topic9.scalar7_eqSame, earlyIntZeroValue]
    simp [nonzero]
  by_cases empty : rangeIsEmpty (.stepped range) = true
  ·
      dsimp only [rangeMembership, JuliaLean.base.range.in_Real_AbstractRange_Integer,
        JuliaLean.base.range.JIsempty.isempty, JuliaLean.base.range.JIsinteger.isinteger]
      simp [rangeMembership, JuliaLean.base.range.in_Real_AbstractRange_Integer,
        condition, empty, Bind.bind, Except.bind, Pure.pure, Except.pure]
  ·
      have emptyFalse := Bool.eq_false_iff.mpr empty
      dsimp only [rangeMembership, JuliaLean.base.range.in_Real_AbstractRange_Integer,
        JuliaLean.base.range.JIsempty.isempty, JuliaLean.base.range.JIsinteger.isinteger,
        JuliaLean.base.range.JStep.step, JuliaLean.base.range.JIszero.iszero,
        JuliaLean.base.range.JFirst.first, JuliaLean.base.range.JLast.last,
        JuliaLean.base.range.JLe.le, JuliaLean.base.range.JEq.eq,
        JuliaLean.base.range.JMinimum.minimum, JuliaLean.base.range.JMaximum.maximum,
        JuliaLean.base.range.JConvert.convert, JuliaLean.base.range.JMod.mod,
        JuliaLean.base.range.minimum_AbstractRange, JuliaLean.base.range.maximum_AbstractRange,
        JuliaLean.base.range.JMin.min, JuliaLean.base.range.JMax.max]
      by_cases direction : range.start.val ≤ range.stop.val
      · have firstAfter : ¬range.stop.val < range.start.val := by omega
        have firstBefore : range.start.val < range.stop.val ∨ range.start.val = range.stop.val := by omega
        rcases firstBefore with firstBefore | equal
        · by_cases lower : range.start.val ≤ coordinate.val <;>
            by_cases upper : coordinate.val ≤ range.stop.val <;>
            by_cases divides : range.step.val ∣ coordinate.val - range.start.val <;>
            simp [rangeMembership, JuliaLean.base.range.in_Real_AbstractRange_Integer,
              JuliaLean.base.range.minimum_AbstractRange, JuliaLean.base.range.maximum_AbstractRange,
              rangeFirst, rangeLast, rangeStep, JuliaLean.base.range.step_StepRange,
              emptyFalse, zeroStep, firstMod, lastMod, residueTest,
              Models1Group5.Topic9.scalar7_ltSame, Models1Group5.Topic9.scalar7_leSame,
              condition, Int.min_eq_left direction, Int.max_eq_right direction, firstAfter, firstBefore,
              lower, upper, divides,
              liftCore, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
        · have equalResidues := residueTest
          rw [equal] at equalResidues
          by_cases lower : range.stop.val ≤ coordinate.val <;>
            by_cases upper : coordinate.val ≤ range.stop.val <;>
            by_cases divides : range.step.val ∣ coordinate.val - range.stop.val <;>
            simp [rangeMembership, JuliaLean.base.range.in_Real_AbstractRange_Integer,
              JuliaLean.base.range.minimum_AbstractRange, JuliaLean.base.range.maximum_AbstractRange,
              rangeFirst, rangeLast, rangeStep, JuliaLean.base.range.step_StepRange,
              emptyFalse, zeroStep, firstMod, lastMod, equalResidues,
              Models1Group5.Topic9.scalar7_ltSame, Models1Group5.Topic9.scalar7_leSame,
              condition, Int.min_eq_left direction, Int.max_eq_right direction, equal,
              lower, upper, divides,
              liftCore, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
      · have reversed : range.stop.val ≤ range.start.val := by omega
        have firstAfter : range.stop.val < range.start.val := by omega
        have firstBefore : ¬range.start.val < range.stop.val := by omega
        by_cases lower : range.stop.val ≤ coordinate.val <;>
          by_cases upper : coordinate.val ≤ range.start.val <;>
          by_cases divides : range.step.val ∣ coordinate.val - range.start.val <;>
          simp [rangeMembership, JuliaLean.base.range.in_Real_AbstractRange_Integer,
            JuliaLean.base.range.minimum_AbstractRange, JuliaLean.base.range.maximum_AbstractRange,
            rangeFirst, rangeLast, rangeStep, JuliaLean.base.range.step_StepRange,
            emptyFalse, zeroStep, firstMod, lastMod, residueTest,
            Models1Group5.Topic9.scalar7_ltSame, Models1Group5.Topic9.scalar7_leSame,
            condition, Int.min_eq_right reversed, Int.max_eq_left reversed, firstAfter, firstBefore,
            lower, upper, divides,
            liftCore, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem earlyRangeMembershipNumeric (coordinate : I64) (range : RegionPredicateNative)
    (valid : RangeConstructible range) :
    ∃ answer : Bool, rangeMembership coordinate range = .ok answer ∧
      (answer = true ↔ RegionNativePointMember coordinate range) := by
  cases range with
  | oneTo range =>
      apply earlyRangeMembershipUnit coordinate (.oneTo range) _ _ valid
      · exact earlyIntOneValue
      · change Except.ok (JuliaLean.base.int.leSame (rangeFirst (.oneTo range)) coordinate &&
          JuliaLean.base.int.leSame coordinate (rangeLast (.oneTo range))) = _
        simp only [JuliaLean.Proofs.base.int.leSame_eq, Bool.decide_and]
  | unit range =>
      apply earlyRangeMembershipUnit coordinate (.unit range) _ _ valid
      · exact earlyIntOneValue
      · change Except.ok (JuliaLean.base.int.leSame (rangeFirst (.unit range)) coordinate &&
          JuliaLean.base.int.leSame coordinate (rangeLast (.unit range))) = _
        simp only [JuliaLean.Proofs.base.int.leSame_eq, Bool.decide_and]
  | stepped range => exact earlyRangeMembershipStepped coordinate range valid

private theorem earlyPurePairMapOn {m : Type → Type} [Monad m] [LawfulMonad m]
    {A B V : Type} (f : A → B → V) (action : A → B → m V) (pairs : List (A × B))
    (pureAction : ∀ pair ∈ pairs, action pair.1 pair.2 = pure (f pair.1 pair.2)) :
    pairs.mapM (fun pair => action pair.1 pair.2) =
      pure (pairs.map (fun pair => f pair.1 pair.2)) := by
  induction pairs with
  | nil => rfl
  | cons pair rest ih =>
      have first := pureAction pair (List.mem_cons_self ..)
      have later := ih (fun next present => pureAction next (List.mem_cons_of_mem _ present))
      simp only [List.mapM_cons, List.map_cons, first, later, pure_bind]

private theorem earlyBinaryPureOn {m : Type → Type} [Monad m] [LawfulMonad m]
    {A B V : Type} (ops : BinaryTupleMapOps m A B V Empty) (f : A → B → V)
    (unselected : ∀ fn left right, ops.selected fn left right = none)
    (left : List A) (right : List B) (rank : left.length = right.length)
    (pureAction : ∀ a ∈ left, ∀ b ∈ right, ops.element a b = pure (f a b)) :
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
          have headPure := pureAction a (List.mem_cons_self ..) b (List.mem_cons_self ..)
          have tailPure : ∀ x ∈ rest, ∀ y ∈ tail, ops.element x y = pure (f x y) := by
            intro x hx y hy
            exact pureAction x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
          rw [binaryTupleMapDispatch.eq_def]
          simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, unselected]
          split
          · rw [earlyPurePairMapOn f ops.element _ (fun pair present =>
              pureAction pair.1 (earlyZipMember pair.1 pair.2 _ _ present).1
                pair.2 (earlyZipMember pair.1 pair.2 _ _ present).2)]
            simp only [pure_bind]
          · cases rest with
            | nil =>
                cases tail with
                | nil => simp [headPure, pure_bind]
                | cons _ _ => simp at tailRank
            | cons a' rest' =>
                cases tail with
                | nil => simp at tailRank
                | cons b' tail' =>
                    have secondPure := tailPure a' (List.mem_cons_self ..) b' (List.mem_cons_self ..)
                    cases rest' with
                    | nil =>
                        cases tail' with
                        | nil => simp [headPure, secondPure, pure_bind]
                        | cons _ _ => simp at tailRank
                    | cons a'' rest'' =>
                        cases tail' with
                        | nil => simp at tailRank
                        | cons b'' tail'' =>
                            dsimp only
                            rw [headPure, ih _ tailRank tailPure]
                            simp only [pure_bind, List.zip_cons_cons, List.map_cons]

private def earlyMembershipAnswer (coordinate : I64) (range : RegionPredicateNative) : Bool :=
  match rangeMembership coordinate range with
  | .ok answer => answer
  | .error _ => false

private theorem earlyMembershipAnswerRun (coordinate : I64) (range : RegionPredicateNative)
    (valid : RangeConstructible range) :
    rangeMembership coordinate range = .ok (earlyMembershipAnswer coordinate range) ∧
      (earlyMembershipAnswer coordinate range = true ↔ RegionNativePointMember coordinate range) := by
  obtain ⟨answer, actual, correct⟩ := earlyRangeMembershipNumeric coordinate range valid
  simp only [earlyMembershipAnswer, actual]
  exact ⟨trivial, correct⟩

section
attribute [local instance] regionPredicateError regionPredicateRangeError

private theorem earlyNativeMembershipRun (index : CI) (ranges : List RegionPredicateNative)
    (rank : index.length = ranges.length) (valid : ∀ range ∈ ranges, RangeConstructible range) :
    JuliaLean.base.multidimensional.Models2Group3.regionContains nativeRegionMembershipOps
        index (ranges.map Sum.inl) =
      pure (.bool ((index.zip ranges).all (fun pair => earlyMembershipAnswer pair.1 pair.2))) := by
  let mapping : BinaryTupleMapOps (RegionPredicateM Empty Unit) I64
      (RegionConversionField Empty) (RegionTruth Empty) Empty := {
    element := regionContainsField nativeRegionMembershipOps
    selected := fun f coordinates fields =>
      if regionConversionHasCustom fields then nativeRegionMembershipOps.selectedMap f coordinates fields
      else none
    applyIterateOther := nativeRegionMembershipOps.applyIterateOther }
  let contains : I64 → RegionConversionField Empty → RegionTruth Empty :=
    fun coordinate field => match field with
      | .inl range => .bool (earlyMembershipAnswer coordinate range)
      | .inr impossible => nomatch impossible
  have pureFields : ∀ coordinate ∈ index, ∀ field ∈ ranges.map Sum.inl,
      mapping.element coordinate field = pure (contains coordinate field) := by
    intro coordinate _ field present
    rcases List.mem_map.mp present with ⟨range, member, equal⟩
    subst field
    have actual := (earlyMembershipAnswerRun coordinate range (valid range member)).1
    simp [mapping, contains, regionContainsField, actual, regionConversionLift]
  have noSelected : ∀ fn coordinates fields, mapping.selected fn coordinates fields = none := by
    intro fn coordinates fields
    simp [mapping, nativeRegionMembershipOps]
  change (do
    let comparisons ← binaryTupleMapDispatch mapping index (ranges.map Sum.inl)
    regionAllResult nativeRegionAllOps comparisons) = _
  rw [earlyBinaryPureOn mapping contains noSelected _ _ (by simpa using rank) pureFields]
  simp only [pure_bind]
  have zipped : index.zip (ranges.map (Sum.inl : RegionPredicateNative → RegionConversionField Empty)) =
      (index.zip ranges).map (fun pair => (pair.1, Sum.inl pair.2)) := by
    simpa only [List.map_id, id_eq] using
      earlyZipMaps (id : I64 → I64) (Sum.inl : RegionPredicateNative → RegionConversionField Empty) index ranges
  rw [zipped]
  simpa only [List.map_map, Function.comp_def, List.all_map, id_eq, contains] using
    earlyBoolAll ((index.zip ranges).map (fun pair => earlyMembershipAnswer pair.1 pair.2))

private theorem earlyNativeMembershipFull : RegionMembershipNativeCorrect := by
  intro index ranges rank _ valid
  rw [earlyNativeMembershipRun index ranges rank valid]
  change (index.zip ranges).all (fun pair => earlyMembershipAnswer pair.1 pair.2) = true ↔ _
  rw [List.all_eq_true]
  constructor
  · intro all
    refine ⟨rank, ?_⟩
    intro pair present
    apply (earlyMembershipAnswerRun pair.1 pair.2
      (valid pair.2 (earlyZipMember pair.1 pair.2 index ranges present).2)).2.mp
    exact all pair present
  · intro all pair present
    apply (earlyMembershipAnswerRun pair.1 pair.2
      (valid pair.2 (earlyZipMember pair.1 pair.2 index ranges present).2)).2.mpr
    exact all.2 pair present

end

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Reasonable

theorem RegionMembershipNativeCorrectReasonable_proven : RegionMembershipNativeCorrectReasonable := by
  intro index fields _ _ rank arity valid
  exact earlyNativeMembershipFull index fields rank arity valid

theorem RegionMembershipNativeCorrect_proven : RegionMembershipNativeCorrect :=
  earlyNativeMembershipFull

end JuliaLean.Proofs.base.multidimensional.Models2Group3
