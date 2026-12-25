import JuliaLean.Proofs.base.multidimensional.construction_contracts

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Reasonable

private def earlyReasonableRange : OrdinalRange64 → Prop
  | .oneTo range => ReasonableJInt range.stop
  | .unit range => ReasonableJInt range.start ∧ ReasonableJInt range.stop
  | .stepped range =>
      ReasonableJInt range.start ∧ ReasonableJInt range.step ∧ ReasonableJInt range.stop

private theorem earlyIntZeroValue : (int 0).val = 0 := by
  exact wrapInt_of_inRange .i64 0 (by decide)

private theorem earlyIntOneValue : (int 1).val = 1 := by
  exact wrapInt_of_inRange .i64 1 (by decide)

private theorem earlyIntegerNormalization (size : I64) :
    match normalizeIntegerDimension nativeIntegerDimensionOps size with
    | .ok (.oneTo range) => range.stop.val = max 0 size.val
    | _ => False := by
  change (if JuliaLean.base.int.ltSame (int 0) size then size else int 0).val = max 0 size.val
  rw [Models1Group5.Topic9.scalar7_ltSame, earlyIntZeroValue]
  by_cases positive : 0 < size.val
  · simp only [positive, decide_true, ↓reduceIte]
    omega
  · simp only [positive, decide_false, Bool.false_eq_true, ↓reduceIte, earlyIntZeroValue]
    omega

private theorem earlyUnitNormalization (start stop : I64) :
    match rangeUnit start stop with
    | .ok (.unit range) => range.start = start ∧
        ∀ point : Int, (range.start.val ≤ point ∧ point ≤ range.stop.val) ↔
          (start.val ≤ point ∧ point ≤ stop.val)
    | _ => False := by
  by_cases ordered : start.val ≤ stop.val
  · rw [Models1Group5.Topic9.mix7_rangeUnit_normalized
      (⟨start, stop⟩ : JuliaLean.base.range.UnitRange I64) (Or.inl ordered)]
    exact ⟨rfl, fun _ => Iff.rfl⟩
  · let last := JuliaLean.base.int.sub start (int 1)
    have lastValue : last.val = start.val - 1 := by
      change (JuliaLean.base.int.sub start (int 1)).val = _
      rw [Models1Group6.Topic9Group19.bit_sub_val, earlyIntOneValue]
      apply wrapInt_of_inRange
      have startBound := Models1Group5.Topic9.scalar7_i64_bounds start
      have stopBound := Models1Group5.Topic9.scalar7_i64_bounds stop
      change -9223372036854775808 ≤ start.val - 1 ∧ start.val - 1 ≤ 9223372036854775807
      omega
    have lastRun : unitStop start stop = .ok last := by
      change (if JuliaLean.base.int.leSame start stop then Except.ok stop
        else Except.ok (JuliaLean.base.int.sub_int start (int 1))) = _
      rw [Models1Group5.Topic9.scalar7_leSame]
      simp only [ordered, decide_false, Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [Models1Group5.Topic9.mix7_rangeUnit_run start stop last lastRun]
    refine ⟨rfl, ?_⟩
    intro point
    change (start.val ≤ point ∧ point ≤ last.val) ↔ (start.val ≤ point ∧ point ≤ stop.val)
    rw [lastValue]
    omega

private theorem earlyUnitDimensionNative (input : NativeUnitInput) :
    let original := nativeUnitRange input
    match normalizeUnitDimension nativeUnitDimensionOps input with
    | .ok (.unit range) => range.start = rangeFirst original ∧
        ∀ point : Int, (range.start.val ≤ point ∧ point ≤ range.stop.val) ↔
          ((rangeFirst original).val ≤ point ∧ point ≤ (rangeLast original).val)
    | _ => False := by
  cases input with
  | inl range => exact earlyUnitNormalization (int 1) range.stop
  | inr range => exact earlyUnitNormalization range.start range.stop

private theorem earlyStepOneConstructible (start stop : I64)
    (valid : start.val ≤ stop.val ∨ stop.val = start.val - 1) :
    RangeConstructible (.stepped ⟨start, int 1, stop⟩) := by
  refine ⟨by change (int 1).val ≠ 0; decide, ?_⟩
  change (if ((!JuliaLean.base.int.eqSame start stop) &&
    (JuliaLean.base.int.ltSame (int 0) (int 1) != JuliaLean.base.int.ltSame start stop)) then
      stop.val = start.val - (if 0 < (int 1).val then 1 else -1)
    else (stop.val - start.val) % (int 1).val = 0)
  rw [Models1Group5.Topic9.scalar7_eqSame,
    Models1Group5.Topic9.scalar7_ltSame, Models1Group5.Topic9.scalar7_ltSame,
    earlyIntZeroValue, earlyIntOneValue]
  by_cases equal : start.val = stop.val
  · simp [equal]
  · by_cases increasing : start.val < stop.val
    · simp [equal, increasing]
    · have endpoint : stop.val = start.val - 1 := by rcases valid with h | h <;> omega
      simp [equal, increasing, endpoint]

private theorem earlyStepOneNegative (stop : I64) (negative : stop.val < 1) :
    rangeStepped (int 1) (int 1) stop = .ok (.stepped ⟨int 1, int 1, int 0⟩) := by
  have zeroTest : JuliaLean.base.int.eqSame (int 1) (int 0) = false := rfl
  have equalTest : JuliaLean.base.int.eqSame stop (int 1) = false := by
    rw [Models1Group5.Topic9.scalar7_eqSame, earlyIntOneValue]
    apply decide_eq_false
    omega
  have direction :
      (JuliaLean.base.int.ltSame (int 0) (int 1) != JuliaLean.base.int.ltSame (int 1) stop) = true := by
    rw [Models1Group5.Topic9.scalar7_ltSame, Models1Group5.Topic9.scalar7_ltSame,
      earlyIntZeroValue, earlyIntOneValue]
    have notIncreasing : ¬ (1 : Int) < stop.val := by omega
    simp [notIncreasing]
  have emptyResult : emptyStepStop (int 1) (int 1) stop = .ok (int 0) := rfl
  have normalized : stepStop (int 1) (int 1) stop = .ok (int 0) := by
    unfold stepStop JuliaLean.base.range.steprange_last
    dsimp only [JuliaLean.base.range.JType.isAbstractFloat,
      JuliaLean.base.range.JType.isInteger, JuliaLean.base.range.JType.isSigned,
      JuliaLean.base.range.JIsinteger.isinteger, JuliaLean.base.range.JZero.zero,
      JuliaLean.base.range.JEq.eq, JuliaLean.base.range.JLt.lt,
      JuliaLean.base.range.JSteprangeLastEmpty.steprangeLastEmpty,
      JuliaLean.base.range.JRangeWrappingSub.rangeWrappingSub, JuliaLean.base.range.JNeg.neg,
      JuliaLean.base.range.JConvert.convert, JuliaLean.base.range.JRem.rem]
    simp only [Bool.false_or, Bool.not_true, Bool.true_and, Bool.false_eq_true, ite_false]
    simp only [zeroTest, equalTest, direction, emptyResult, Bool.false_eq_true, ↓reduceIte] <;> rfl
  have constructed : makeStep (int 1) (int 1) stop = .ok ⟨int 1, int 1, int 0⟩ := by
    change (do let last ← stepStop (int 1) (int 1) stop
               pure (JuliaLean.base.range.StepRange.mk (int 1) (int 1) last)) = _
    rw [normalized]
    rfl
  unfold rangeStepped
  rw [constructed]
  rfl

private theorem earlyOrdinalDimensionNative (original : OrdinalRange64)
    (valid : RangeConstructible original) :
    match normalizeOrdinalDimension nativeOrdinalDimensionOps original with
    | .ok (.stepped range) =>
        range.start = rangeFirst original ∧ range.step = rangeStep original ∧
        ∀ point : Int,
          NativeRangeLattice range.start.val range.step.val range.stop.val point ↔
            NativeRangeLattice (rangeFirst original).val (rangeStep original).val
              (rangeLast original).val point
    | _ => False := by
  cases original with
  | stepped range =>
      change (match rangeStepped range.start range.step range.stop with
        | .ok (.stepped result) => result.start = range.start ∧ result.step = range.step ∧
            ∀ point : Int, NativeRangeLattice result.start.val result.step.val result.stop.val point ↔
              NativeRangeLattice range.start.val range.step.val range.stop.val point
        | _ => False)
      rw [Models1Group5.Topic9.step7_rangeStepped_normalized range valid]
      exact ⟨rfl, rfl, fun _ => Iff.rfl⟩
  | unit range =>
      have run := Models1Group5.Topic9.step7_rangeStepped_normalized
        (⟨range.start, int 1, range.stop⟩ : JuliaLean.base.range.StepRange I64 I64)
        (earlyStepOneConstructible range.start range.stop valid)
      change (match rangeStepped range.start (int 1) range.stop with
        | .ok (.stepped result) => result.start = range.start ∧ result.step = int 1 ∧
            ∀ point : Int, NativeRangeLattice result.start.val result.step.val result.stop.val point ↔
              NativeRangeLattice range.start.val (int 1).val range.stop.val point
        | _ => False)
      rw [run]
      exact ⟨rfl, rfl, fun _ => Iff.rfl⟩
  | oneTo range =>
      change (match rangeStepped (int 1) (int 1) range.stop with
        | .ok (.stepped result) => result.start = int 1 ∧ result.step = int 1 ∧
            ∀ point : Int, NativeRangeLattice result.start.val result.step.val result.stop.val point ↔
              NativeRangeLattice (int 1).val (int 1).val range.stop.val point
        | _ => False)
      by_cases nonempty : 1 ≤ range.stop.val
      · have validStep := earlyStepOneConstructible (int 1) range.stop (Or.inl nonempty)
        rw [Models1Group5.Topic9.step7_rangeStepped_normalized
          (⟨int 1, int 1, range.stop⟩ : JuliaLean.base.range.StepRange I64 I64) validStep]
        exact ⟨rfl, rfl, fun _ => Iff.rfl⟩
      · rw [earlyStepOneNegative range.stop (by omega)]
        refine ⟨rfl, rfl, ?_⟩
        intro point
        simp only [NativeRangeLattice, earlyIntZeroValue, earlyIntOneValue,
          Int.mul_one, show (0 : Int) < 1 from by decide,
          show ¬ (1 : Int) < 0 from by decide, true_and, false_and, or_false]
        constructor <;> rintro ⟨k, position, bound⟩ <;> omega

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Reasonable

theorem NativeDimensionNormalizationCorrectReasonable_proven :
    NativeDimensionNormalizationCorrectReasonable := by
  apply And.intro
  · intro size _
    apply earlyIntegerNormalization size
  · apply And.intro
    · intro input _
      apply earlyUnitDimensionNative input
    · intro original _ valid
      apply earlyOrdinalDimensionNative original valid

theorem NativeDimensionNormalizationCorrect_proven :
    NativeDimensionNormalizationCorrect := by
  exact ⟨earlyIntegerNormalization, earlyUnitDimensionNative, earlyOrdinalDimensionNative⟩

end JuliaLean.Proofs.base.multidimensional.Models2Group3
