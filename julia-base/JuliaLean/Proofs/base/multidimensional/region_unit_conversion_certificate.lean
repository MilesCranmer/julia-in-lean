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

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Proofs.base.multidimensional.Models1Group5.Topic9

private theorem middle_unit_stop (start stop : I64) :
    unitStop start stop =
      .ok (if start.val ≤ stop.val then stop else JuliaLean.base.int.sub start (int 1)) := by
  change (if JuliaLean.base.int.leSame start stop then Except.ok stop
    else Except.ok (JuliaLean.base.int.sub_int start (int 1))) = _
  rw [scalar7_leSame]
  by_cases forward : start.val ≤ stop.val <;> simp only [forward, decide_true,
    decide_false, ↓reduceIte] <;> rfl

private theorem middle_range_unit (range : JuliaLean.base.range.UnitRange I64) :
    Models1Group5.rangeAsUnit64 (.unit range) = .ok (.unit
      ⟨range.start,
        if range.start.val ≤ range.stop.val then range.stop
        else JuliaLean.base.int.sub range.start (int 1)⟩) := by
  unfold Models1Group5.rangeAsUnit64 JuliaLean.base.range.UnitRange_AbstractUnitRange
  dsimp only [JuliaLean.base.range.JFirst.first, JuliaLean.base.range.JLast.last, rangeFirst,
    rangeLast, JuliaLean.base.range.JUnitRange2.unitRange, Bind.bind, Except.bind]
  exact mix7_rangeUnit_run _ _ _ (middle_unit_stop range.start range.stop)

private theorem middle_range_unit_oneTo (range : JuliaLean.base.range.OneTo I64) :
    Models1Group5.rangeAsUnit64 (.oneTo range) = .ok (.unit
      ⟨int 1, if (int 1).val ≤ range.stop.val then range.stop
        else JuliaLean.base.int.sub (int 1) (int 1)⟩) := by
  unfold Models1Group5.rangeAsUnit64 JuliaLean.base.range.UnitRange_AbstractUnitRange
  dsimp only [JuliaLean.base.range.JFirst.first, JuliaLean.base.range.JLast.last, rangeFirst,
    rangeLast, JuliaLean.base.range.JUnitRange2.unitRange, Bind.bind, Except.bind]
  exact mix7_rangeUnit_run _ _ _ (middle_unit_stop (int 1) range.stop)

private def middle_unit_action (target : RegionUnitTarget) (field : RegionConversionNative) :
    JuliaLean.base.range.JlX (RegionConvertedValue Empty Empty) := do
  let result ← regionConversionLift (match target, field with
    | .int, field => Models1Group5.rangeAsUnitInt64 field
    | .unparameterized, field => Models1Group5.rangeAsUnit64 field)
  pure (.inl (.inl result))

private theorem middle_unit_field (target : RegionUnitTarget) (field : RegionConversionNative)
    (unit : ∀ stepped, field ≠ .stepped stepped) :
    ∃ result, middle_unit_action target field = .ok result ∧
      RegionNativeUnitConverted target field result := by
  cases field with
  | stepped range => exact False.elim (unit range rfl)
  | unit range =>
      cases target with
      | int => exact ⟨.inl (.inl (.unit range)), rfl, range, rfl, rfl⟩
      | unparameterized =>
          unfold middle_unit_action
          dsimp only
          rw [middle_range_unit]
          refine ⟨_, rfl, _, rfl, rfl, ?_⟩
          exact middle_normalized_unit_value range.start range.stop
  | oneTo range =>
      have original : Models1Group5.rangeAsUnitInt64 (.oneTo range) =
          Models1Group5.rangeAsUnit64 (.oneTo range) := by
        unfold Models1Group5.rangeAsUnitInt64 Models1Group5.rangeAsUnit64
          JuliaLean.base.range.UnitRange_T_AbstractUnitRange JuliaLean.base.range.UnitRange_AbstractUnitRange
        dsimp only [JuliaLean.base.range.JFirst.first, JuliaLean.base.range.JLast.last,
          JuliaLean.base.range.JUnitRangeT.unitRangeT, JuliaLean.base.range.JUnitRange2.unitRange]
        unfold makeUnit
        dsimp only [Bind.bind, Except.bind, JuliaLean.base.range.UnitRange_T_new,
          JuliaLean.base.range.JUnitrangeLast.unitrangeLast, unitStop,
          JuliaLean.base.range.unitrange_last_Integer, JuliaLean.base.range.JLe.le,
          JuliaLean.base.range.JOneunit.oneunit, JuliaLean.base.range.JConvert.convert,
          JuliaLean.base.range.JRangeWrappingSub.rangeWrappingSub,
          JuliaLean.base.range._range_wrapping_sub_BitInteger, JuliaLean.base.range.JWrappingSub.wrappingSub,
          JuliaLean.base.int.subWrap]
        simp only [JuliaLean.Proofs.base.int.le_eq, scalar7_leSame]
        have convert (x : I64) : JuliaLean.base.int.convert .i64 x = .ok x := by
          unfold JuliaLean.base.int.convert JInt.convert
          rw [dif_pos x.property]
        simp only [convert, JuliaLean.base.range.liftJl]
        rfl
      cases target <;>
        unfold middle_unit_action <;> dsimp only <;>
        simp only [original, middle_range_unit_oneTo] <;>
        refine ⟨_, rfl, _, rfl, ?_, ?_⟩
      all_goals first
        | change (int 1).val = 1; decide
        | exact (middle_normalized_unit_value (int 1) range.stop).trans
            (Int.max_comm range.stop.val 0)

private theorem middle_unit_fields (target : RegionUnitTarget)
    (fields : List RegionConversionNative)
    (unit : ∀ field ∈ fields, ∀ stepped, field ≠ .stepped stepped) :
    ∃ output, fields.mapM (middle_unit_action target) = .ok output ∧
      RegionForall2 (RegionNativeUnitConverted target) fields output := by
  induction fields with
  | nil => exact ⟨[], rfl, rfl, by intro pair present; cases present⟩
  | cons head tail ih =>
      obtain ⟨headOut, hhead, headMeaning⟩ :=
        middle_unit_field target head (unit head List.mem_cons_self)
      obtain ⟨tailOut, htail, tailMeaning⟩ :=
        ih (fun field present => unit field (List.mem_cons_of_mem head present))
      refine ⟨headOut :: tailOut, ?_, ?_, ?_⟩
      · simp only [List.mapM_cons, hhead, htail]
        rfl
      · simpa only [List.length_cons] using congrArg Nat.succ tailMeaning.1
      · intro pair present
        simp only [List.zip_cons_cons, List.mem_cons] at present
        rcases present with rfl | present
        · exact headMeaning
        · exact tailMeaning.2 pair present

private theorem middle_abstract_unit_map (fields : List RegionConversionNative) :
    match (fields.map Sum.inl).mapM (regionConvertField nativeRegionConversionOps .abstractUnit) with
    | .ok output =>
        output = fields.map (fun field => .inl (.inl field)) ∧
        (∀ field ∈ fields, ∀ stepped, field ≠ .stepped stepped)
    | .error error => error = .jl (.methodError "AbstractUnitRange{Int64}") ∧
        ∃ stepped, (.stepped stepped : RegionConversionNative) ∈ fields := by
  induction fields with
  | nil => exact ⟨rfl, by intro field present; cases present⟩
  | cons head tail ih =>
      cases head with
      | stepped range => exact ⟨rfl, range, List.mem_cons_self⟩
      | oneTo range =>
          rw [List.map_cons, List.mapM_cons]
          change (match (do
            let output ← (tail.map Sum.inl).mapM
              (regionConvertField nativeRegionConversionOps .abstractUnit)
            pure ((.inl (.inl (.oneTo range)) : RegionConvertedValue Empty Empty) :: output)) with
            | .ok output => output = _ ∧ _
            | .error error => error = _ ∧ _) 
          cases h : (tail.map Sum.inl).mapM
              (regionConvertField nativeRegionConversionOps .abstractUnit) with
          | error error =>
              rw [h] at ih
              rcases ih with ⟨errorIs, stepped, present⟩
              exact ⟨errorIs, stepped, List.mem_cons_of_mem _ present⟩
          | ok output =>
              rw [h] at ih
              refine ⟨by simp only [List.map_cons, ih.1], ?_⟩
              intro field present stepped equal
              simp only [List.mem_cons] at present
              rcases present with rfl | present
              · cases equal
              · exact ih.2 field present stepped equal
      | unit range =>
          rw [List.map_cons, List.mapM_cons]
          change (match (do
            let output ← (tail.map Sum.inl).mapM
              (regionConvertField nativeRegionConversionOps .abstractUnit)
            pure ((.inl (.inl (.unit range)) : RegionConvertedValue Empty Empty) :: output)) with
            | .ok output => output = _ ∧ _
            | .error error => error = _ ∧ _)
          cases h : (tail.map Sum.inl).mapM
              (regionConvertField nativeRegionConversionOps .abstractUnit) with
          | error error =>
              rw [h] at ih
              rcases ih with ⟨errorIs, stepped, present⟩
              exact ⟨errorIs, stepped, List.mem_cons_of_mem _ present⟩
          | ok output =>
              rw [h] at ih
              refine ⟨by simp only [List.map_cons, ih.1], ?_⟩
              intro field present stepped equal
              simp only [List.mem_cons] at present
              rcases present with rfl | present
              · cases equal
              · exact ih.2 field present stepped equal

private theorem middle_converted_native (fields : List RegionConversionNative) :
    regionConvertedNative
      (.inl (fields.map (fun field => .inl (.inl field))) : RegionConvertedTuple Empty Empty Empty) =
      some fields := by
  induction fields with
  | nil => rfl
  | cons head tail ih =>
      simp only [regionConvertedNative] at ih
      simp [regionConvertedNative, List.mapM_cons, ih]

private theorem middle_unit_generated (entry : RegionUnitEntry)
    (fields : List RegionConversionNative) :
    runRegionUnitConversion entry nativeRegionUnitOps (fields.map Sum.inl) = (do
      let output ← (fields.map Sum.inl).mapM
        (regionConvertField nativeRegionConversionOps .abstractUnit)
      let broadcasted ← regionUnitBroadcasted nativeRegionUnitOps
        (regionUnitEntryTarget entry) (.inl output)
      regionUnitMaterialize nativeRegionUnitOps broadcasted) := by
  cases entry <;>
    simp only [runRegionUnitConversion, regionUnitEntryTarget,
      JuliaLean.base.multidimensional.Models2Group3.regionConvertVarargUnitInt,
      JuliaLean.base.multidimensional.Models2Group3.regionConvertVarargUnit,
      regionConvertUnitIntCall,
      JuliaLean.base.multidimensional.Models2Group3.regionConvertUnitInt,
      JuliaLean.base.multidimensional.Models2Group3.regionConvertUnit,
      regionConvertAbstractUnitCall,
      JuliaLean.base.multidimensional.Models2Group3.regionConvertAbstractUnit,
      regionConvertFixedCall, nativeRegionUnitOps, nativeRegionConversionOps,
      ite_self, regionConvertGenerated] <;>
    rw [middle_tupleMap_plain _ (by intro f values; simp)] <;>
    simp only [bind_assoc, pure_bind]

private theorem middle_unit_conversion_native : RegionUnitConversionNativeCorrect := by
  intro entry fields _
  rw [middle_unit_generated]
  have meaning := middle_abstract_unit_map fields
  cases observed : (fields.map Sum.inl).mapM
      (regionConvertField nativeRegionConversionOps .abstractUnit) with
  | error error =>
      rw [observed] at meaning
      exact meaning
  | ok output =>
      rw [observed] at meaning
      rcases meaning with ⟨rfl, unit⟩
      obtain ⟨values, evaluated, conserved⟩ := middle_unit_fields (regionUnitEntryTarget entry) fields unit
      simp only [regionUnitBroadcasted, Bind.bind, Except.bind, middle_converted_native,
        Pure.pure, Except.pure]
      simp only [regionUnitMaterialize]
      change (match (do
        let result ← fields.mapM (middle_unit_action (regionUnitEntryTarget entry))
        pure (.inl result : RegionConvertedTuple Empty Empty Empty)) with
        | .ok (.inl result) => RegionForall2 (RegionNativeUnitConverted (regionUnitEntryTarget entry)) fields result
        | .ok (.inr impossible) => nomatch impossible
        | .error error => error = .jl (.methodError "AbstractUnitRange{Int64}") ∧
            ∃ stepped, (.stepped stepped : RegionConversionNative) ∈ fields)
      rw [evaluated]
      exact conserved

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

theorem RegionUnitConversionNativeCorrectReasonable_proven : RegionUnitConversionNativeCorrectReasonable :=
  RegionUnitConversionNativeCorrectReasonable_weaken middle_unit_conversion_native

theorem RegionUnitConversionNativeCorrect_proven : RegionUnitConversionNativeCorrect :=
  middle_unit_conversion_native

end JuliaLean.Proofs.base.multidimensional.Models2Group3
