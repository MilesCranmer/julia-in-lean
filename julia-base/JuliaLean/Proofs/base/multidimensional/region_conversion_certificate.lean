import JuliaLean.Proofs.base.multidimensional.predicate_contracts

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.Reasonable

private def middleReasonableRange : RegionConversionNative → Prop
  | .oneTo range => ReasonableJInt range.stop
  | .unit range => ReasonableJInt range.start ∧ ReasonableJInt range.stop
  | .stepped range =>
      ReasonableJInt range.start ∧ ReasonableJInt range.step ∧ ReasonableJInt range.stop

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9

private theorem middle_tupleMap_plain {m : Type → Type} [Monad m] [LawfulMonad m]
    {A B N : Type} (ops : TupleMapOps m A B N)
    (selected : ∀ f values, ops.selected f values = none) (values : List A) :
    tupleMapDispatch ops values = (do
      let fields ← values.mapM ops.element
      pure (.inl fields)) := by
  induction values with
  | nil => rw [tupleMapDispatch.eq_def]; simp
  | cons head tail ih =>
      rw [tupleMapDispatch.eq_def]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, selected]
      by_cases long : 32 ≤ (head :: tail).length
      · simp only [long, ↓reduceIte]
      · simp only [long, ↓reduceIte]
        cases tail with
        | nil => simp [List.mapM_cons]
        | cons second tail =>
            cases tail with
            | nil => simp [List.mapM_cons]
            | cons third tail =>
                cases tail with
                | nil => simp [List.mapM_cons]
                | cons fourth tail => simp [ih, List.mapM_cons, bind_assoc]

private theorem middle_step_one_stop (start stop : I64) :
    stepStop start (int 1) stop =
      .ok (if start.val ≤ stop.val then stop else JuliaLean.base.int.sub start (int 1)) := by
  by_cases same : start.val = stop.val
  · have equal : start = stop := Subtype.ext same
    subst start
    simp only [Int.le_refl, ↓reduceIte]
    exact step7_stop_same stop (int 1) (by decide)
  · by_cases forward : start.val < stop.val
    · have le : start.val ≤ stop.val := by omega
      simp only [le, ↓reduceIte]
      apply step7_stop_up (⟨start, int 1, stop⟩ : JuliaLean.base.range.StepRange I64 I64)
      · change (int 1).val ≠ 0
        decide
      · exact Ne.symm same
      · rw [scalar7_ltSame, scalar7_ltSame]
        change (decide (0 < 1) != decide (start.val < stop.val)) = false
        simp [forward]
      · rw [scalar7_ltSame]
        exact decide_eq_true forward
      · change (1 : Int) ∣ stop.val - start.val
        simp
    · have reverse : ¬ start.val ≤ stop.val := by omega
      have hz : JuliaLean.base.int.eqSame (int 1) (int 0) = false := by decide
      have hs : JuliaLean.base.int.eqSame stop start = false := by
        rw [scalar7_eqSame]
        exact decide_eq_false (by omega)
      have hg : (JuliaLean.base.int.ltSame (int 0) (int 1) !=
          JuliaLean.base.int.ltSame start stop) = true := by
        rw [scalar7_ltSame, scalar7_ltSame]
        change (decide (0 < 1) != decide (start.val < stop.val)) = true
        simp [forward]
      simp only [reverse, ↓reduceIte]
      unfold stepStop JuliaLean.base.range.steprange_last
      dsimp only [JuliaLean.base.range.JType.isAbstractFloat,
        JuliaLean.base.range.JType.isInteger, JuliaLean.base.range.JType.isSigned,
        JuliaLean.base.range.JIsinteger.isinteger, JuliaLean.base.range.JZero.zero,
        JuliaLean.base.range.JEq.eq, JuliaLean.base.range.JLt.lt,
        JuliaLean.base.range.JSteprangeLastEmpty.steprangeLastEmpty,
        JuliaLean.base.range.JRangeWrappingSub.rangeWrappingSub, JuliaLean.base.range.JNeg.neg,
        JuliaLean.base.range.JConvert.convert, JuliaLean.base.range.JRem.rem]
      simp only [Bool.false_or, Bool.not_true, Bool.true_and, Bool.false_eq_true, ite_false]
      simp only [hz, hs, hg, Bool.false_eq_true, ↓reduceIte]
      rfl

private theorem middle_normalized_unit_value (start stop : I64) :
    (if start.val ≤ stop.val then stop else JuliaLean.base.int.sub start (int 1)).val =
      max stop.val (start.val - 1) := by
  by_cases forward : start.val ≤ stop.val
  · simp only [forward, ↓reduceIte]
    omega
  · simp only [forward, ↓reduceIte]
    rw [JuliaLean.Proofs.base.multidimensional.Models1Group6.Topic9Group19.bit_sub_val]
    have hs := start.property
    have ht := stop.property
    have within : IntTy.min .i64 ≤ start.val - 1 ∧ start.val - 1 ≤ IntTy.max .i64 := by
      omega
    change wrapInt .i64 (start.val - 1) = max stop.val (start.val - 1)
    rw [wrapInt_of_inRange .i64 (start.val - 1) within]
    omega

private theorem middle_range_step_unit (range : JuliaLean.base.range.UnitRange I64) :
    Models1Group5.rangeAsStep64 (.unit range) = .ok (.stepped
      ⟨range.start, int 1,
        if range.start.val ≤ range.stop.val then range.stop
        else JuliaLean.base.int.sub range.start (int 1)⟩) := by
  unfold Models1Group5.rangeAsStep64 JuliaLean.base.range.StepRange_TS_AbstractRange
  dsimp only [JuliaLean.base.range.JFirst.first, JuliaLean.base.range.JStep.step,
    JuliaLean.base.range.JLast.last, JuliaLean.base.range.JConvert.convert, rangeFirst, rangeStep,
    rangeLast, JuliaLean.base.range.JStepRangeTS.stepRangeTS, Bind.bind, Except.bind,
    makeStep, JuliaLean.base.range.StepRange_TS_new, JuliaLean.base.range.JSteprangeLast.steprangeLast]
  have stepOne : JuliaLean.base.int.sub (int 1) (int 0) = int 1 := by decide
  rw [stepOne]
  rw [middle_step_one_stop]
  rfl

private theorem middle_range_step_oneTo (range : JuliaLean.base.range.OneTo I64) :
    Models1Group5.rangeAsStep64 (.oneTo range) = .ok (.stepped
      ⟨int 1, int 1,
        if (int 1).val ≤ range.stop.val then range.stop
        else JuliaLean.base.int.sub (int 1) (int 1)⟩) := by
  unfold Models1Group5.rangeAsStep64 JuliaLean.base.range.StepRange_TS_AbstractRange
  dsimp only [JuliaLean.base.range.JFirst.first, JuliaLean.base.range.JStep.step,
    JuliaLean.base.range.JLast.last, JuliaLean.base.range.JConvert.convert, rangeFirst, rangeStep,
    rangeLast, JuliaLean.base.range.JStepRangeTS.stepRangeTS, Bind.bind, Except.bind,
    makeStep, JuliaLean.base.range.StepRange_TS_new, JuliaLean.base.range.JSteprangeLast.steprangeLast]
  have stepOne : JuliaLean.base.int.sub (int 1) (int 0) = int 1 := by decide
  rw [stepOne]
  change (OrdinalRange64.stepped <$> (do
    let stop ← stepStop (int 1) (int 1) range.stop
    pure (⟨int 1, int 1, stop⟩ : JuliaLean.base.range.StepRange I64 I64))) = _
  rw [middle_step_one_stop]
  rfl

private theorem middle_conversion_field (target : RegionConversionKind)
    (field : RegionConversionNative) :
    match regionConvertField nativeRegionConversionOps target (.inl field) with
    | .ok value => RegionNativeConverted target field value
    | .error error => target = .abstractUnit ∧
        error = .jl (.methodError "AbstractUnitRange{Int64}") ∧
        ∃ stepped, field = .stepped stepped := by
  cases target with
  | ordinal => rfl
  | abstractUnit =>
      cases field with
      | oneTo range => rfl
      | unit range => rfl
      | stepped range => exact ⟨rfl, rfl, range, rfl⟩
  | stepped =>
      cases field with
      | stepped range => exact ⟨range, rfl, rfl⟩
      | unit range =>
          simp only [regionConvertField, regionConvertNative]
          rw [middle_range_step_unit]
          refine ⟨_, rfl, rfl, ?_, ?_⟩
          · change (int 1).val = 1
            decide
          · exact middle_normalized_unit_value range.start range.stop
      | oneTo range =>
          simp only [regionConvertField, regionConvertNative]
          rw [middle_range_step_oneTo]
          refine ⟨_, rfl, ?_, ?_, ?_⟩
          · change (int 1).val = 1
            decide
          · change (int 1).val = 1
            decide
          · exact (middle_normalized_unit_value (int 1) range.stop).trans
              (Int.max_comm range.stop.val 0)

private theorem middle_conversion_list (target : RegionConversionKind)
    (fields : List RegionConversionNative) :
    match (fields.map Sum.inl).mapM (regionConvertField nativeRegionConversionOps target) with
    | .ok output => RegionForall2 (RegionNativeConverted target) fields output
    | .error error => target = .abstractUnit ∧
        error = .jl (.methodError "AbstractUnitRange{Int64}") ∧
        ∃ stepped, (.stepped stepped : RegionConversionNative) ∈ fields := by
  induction fields with
  | nil => exact ⟨rfl, by intro pair present; cases present⟩
  | cons head tail ih =>
      rw [List.map_cons, List.mapM_cons]
      have first := middle_conversion_field target head
      cases hhead : regionConvertField nativeRegionConversionOps target (.inl head) with
      | error error =>
          rw [hhead] at first
          rcases first with ⟨htarget, herror, stepped, hstep⟩
          exact ⟨htarget, herror, stepped, by simp only [List.mem_cons]; exact Or.inl hstep.symm⟩
      | ok value =>
          rw [hhead] at first
          cases htail : (tail.map Sum.inl).mapM (regionConvertField nativeRegionConversionOps target) with
          | error error =>
              rw [htail] at ih
              rcases ih with ⟨htarget, herror, stepped, present⟩
              exact ⟨htarget, herror, stepped, List.mem_cons_of_mem head present⟩
          | ok values =>
              rw [htail] at ih
              refine ⟨by simpa only [List.length_cons] using congrArg Nat.succ ih.1, ?_⟩
              intro pair present
              simp only [List.zip_cons_cons, List.mem_cons] at present
              rcases present with rfl | present
              · exact first
              · exact ih.2 pair present

private theorem middle_conversion_generated (entry : RegionConversionEntry)
    (fields : List RegionConversionNative) :
    runRegionConversion entry nativeRegionConversionOps (fields.map Sum.inl) =
      (do let output ← (fields.map Sum.inl).mapM
            (regionConvertField nativeRegionConversionOps (regionConversionEntryKind entry))
          pure (.inl output)) := by
  cases entry <;>
    simp only [runRegionConversion, regionConversionEntryKind,
      JuliaLean.base.multidimensional.Models2Group3.regionConvertAbstractUnit,
      JuliaLean.base.multidimensional.Models2Group3.regionConvertVarargAbstractUnitInt,
      JuliaLean.base.multidimensional.Models2Group3.regionConvertVarargAbstractUnit,
      regionConvertFixedCall, nativeRegionConversionOps, ite_self,
      regionConvertGenerated] <;>
    apply middle_tupleMap_plain <;>
    intro f values <;> simp

private theorem middle_conversion_native : RegionConversionNativeCorrect := by
  intro entry fields _
  rw [middle_conversion_generated]
  have claim := middle_conversion_list (regionConversionEntryKind entry) fields
  cases result : (fields.map Sum.inl).mapM
      (regionConvertField nativeRegionConversionOps (regionConversionEntryKind entry)) with
  | error error => simpa only [result, Bind.bind, Except.bind] using claim
  | ok values => simpa only [result, Bind.bind, Except.bind, Pure.pure, Except.pure] using claim

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

theorem RegionConversionNativeCorrectReasonable_proven : RegionConversionNativeCorrectReasonable :=
  RegionConversionNativeCorrectReasonable_weaken middle_conversion_native

theorem RegionConversionNativeCorrect_proven : RegionConversionNativeCorrect :=
  middle_conversion_native

end JuliaLean.Proofs.base.multidimensional.Models2Group3
