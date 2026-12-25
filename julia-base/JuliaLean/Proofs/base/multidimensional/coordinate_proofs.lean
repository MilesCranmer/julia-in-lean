import JuliaLean.Proofs.base.multidimensional.access_contracts
import JuliaLean.Proofs.base.multidimensional.construction_contracts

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

private def earlyReasonableInteger {B C : Type} : MixedInteger B C → Prop
  | .bits _ value => ReasonableJInt value
  | .bool _ | .big _ | .custom _ => True

private theorem earlyReasonableIntFits (value : Int) (reasonable : ReasonableInt value) :
    AccessIntFits value := by
  cases value with
  | ofNat n =>
      change n ≤ 2147483648 at reasonable
      change -9223372036854775808 ≤ (n : Int) ∧ (n : Int) ≤ 9223372036854775807
      omega
  | negSucc n =>
      change n + 1 ≤ 2147483648 at reasonable
      change -9223372036854775808 ≤ -((n : Int) + 1) ∧
        -((n : Int) + 1) ≤ 9223372036854775807
      omega

private def earlyPrimitiveTupleIndex : IntegerArgument Empty Empty → JuliaLean.base.tuple.Index
  | .bits ty value => .integer ty value
  | .bool value => .bool value
  | .big impossible => nomatch impossible
  | .custom impossible => nomatch impossible

private theorem earlyPrimitiveFits (index : IntegerArgument Empty Empty)
    (reasonable : earlyReasonableInteger index) : AccessIntFits (primitiveSubscriptValue index) := by
  cases index with
  | bits ty value => apply earlyReasonableIntFits value.val reasonable
  | bool value =>
      cases value <;>
        change IntTy.i64.min ≤ _ ∧ _ ≤ IntTy.i64.max <;>
        decide
  | big impossible => exact Empty.elim impossible
  | custom impossible => exact Empty.elim impossible

private theorem earlyPrimitiveTupleConvert (index : IntegerArgument Empty Empty)
    (fits : AccessIntFits (primitiveSubscriptValue index)) :
    (JuliaLean.base.tuple.convertIndex (earlyPrimitiveTupleIndex index)).mapError
        Models1Group5.adaptTupleError =
      .ok (⟨primitiveSubscriptValue index, fits⟩ : I64) := by
  cases index with
  | bits ty value =>
      change IntTy.i64.min ≤ value.val ∧ value.val ≤ IntTy.i64.max at fits
      cases ty <;>
        simp [earlyPrimitiveTupleIndex, primitiveSubscriptValue,
          JuliaLean.base.tuple.convertIndex, JuliaLean.base.tuple.liftJ,
          JuliaLean.base.int.convert, JInt.convert, Except.mapError, fits]
  | bool value => cases value <;> rfl
  | big impossible => exact Empty.elim impossible
  | custom impossible => exact Empty.elim impossible

private theorem earlyNativeCoordinateOutcome (fields : CI) (index : I64) :
    NumericalCoordinateOutcome (E := Empty) (Other := Empty) fields index.val
      ((((JuliaLean.base.tuple.getindexInt fields index).mapError
        Models1Group5.adaptTupleError).map Sum.inl).mapError Sum.inl) := by
  by_cases positive : 1 ≤ index.val
  · have gtzero : 0 < index.val := by omega
    cases lookup : fields[index.val.toNat - 1]? with
    | none =>
        have noPosition : fields.length ≤ index.val.toNat - 1 := by
          exact List.getElem?_eq_none_iff.mp lookup
        have after : (fields.length : Int) < index.val := by omega
        have notWithin : ¬ index.val ≤ (fields.length : Int) := by omega
        simp [JuliaLean.base.tuple.getindexInt, JuliaLean.base.tuple.getfield,
          positive, gtzero, lookup, notWithin, after, NumericalCoordinateOutcome,
          JuliaLean.base.tuple.bounds, Except.map, Except.mapError,
          Models1Group5.adaptTupleError, fromCoreError, AccessIntFits, index.property]
    | some value =>
        have inside : index.val.toNat - 1 < fields.length :=
          (List.getElem?_eq_some_iff.mp lookup).1
        have within : index.val ≤ (fields.length : Int) := by omega
        have position : ((index.val.toNat - 1 : Nat) : Int) + 1 = index.val := by omega
        have result : JuliaLean.base.tuple.getindexInt fields index = .ok value := by
          simp [JuliaLean.base.tuple.getindexInt, JuliaLean.base.tuple.getfield,
            positive, gtzero, lookup, within]
        rw [result]
        exact ⟨index.val.toNat - 1, position, lookup⟩
  · have nonpositive : ¬ (0 : Int) < index.val := by omega
    have below : index.val < 1 := by omega
    simp [JuliaLean.base.tuple.getindexInt, JuliaLean.base.tuple.getfield,
      positive, nonpositive, below, NumericalCoordinateOutcome,
      JuliaLean.base.tuple.bounds, Except.map, Except.mapError,
      Models1Group5.adaptTupleError, fromCoreError, AccessIntFits, index.property]

private theorem earlyExceptMapErrorBind {E F A B : Type} (action : Except E A)
    (next : A → Except E B) (adapt : E → F) :
    (action >>= next).mapError adapt =
      (action.mapError adapt >>= fun value => (next value).mapError adapt) := by
  cases action <;> rfl

private theorem earlyPrimitiveGetindexInteger (fields : CI) (index : IntegerArgument Empty Empty)
    (fits : AccessIntFits (primitiveSubscriptValue index)) :
    (JuliaLean.base.tuple.getindexInteger fields (earlyPrimitiveTupleIndex index)).mapError
        Models1Group5.adaptTupleError =
      (JuliaLean.base.tuple.getindexInt fields
        (⟨primitiveSubscriptValue index, fits⟩ : I64)).mapError Models1Group5.adaptTupleError := by
  have converted := earlyPrimitiveTupleConvert index fits
  change ((JuliaLean.base.tuple.convertIndex (earlyPrimitiveTupleIndex index) >>=
    fun value => JuliaLean.base.tuple.getfield fields value.val).mapError
      Models1Group5.adaptTupleError) = _
  rw [earlyExceptMapErrorBind, converted]
  rfl

private theorem earlyPrimitiveCoordinateRun (fields : CI) (index : IntegerArgument Empty Empty)
    (fits : AccessIntFits (primitiveSubscriptValue index)) :
    coordinateGet primitiveAccessOps fields index =
      ((JuliaLean.base.tuple.getindexInt fields
        (⟨primitiveSubscriptValue index, fits⟩ : I64)).mapError
          Models1Group5.adaptTupleError).map Sum.inl := by
  have conversion := earlyPrimitiveGetindexInteger fields index fits
  cases index with
  | bits ty value =>
      cases ty <;>
        simp only [coordinateGet, primitiveSubscriptValue, earlyPrimitiveTupleIndex] at conversion ⊢
      all_goals first
        | cases (JuliaLean.base.tuple.getindexInt fields value) <;> rfl
        | rw [conversion]
          cases (JuliaLean.base.tuple.getindexInt fields
            (⟨value.val, fits⟩ : I64)).mapError Models1Group5.adaptTupleError <;> rfl
  | bool value =>
      simp only [coordinateGet, primitiveSubscriptValue, earlyPrimitiveTupleIndex] at conversion ⊢
      rw [conversion]
      cases (JuliaLean.base.tuple.getindexInt fields
        (⟨if value then 1 else 0, fits⟩ : I64)).mapError Models1Group5.adaptTupleError <;> rfl
  | big impossible => exact Empty.elim impossible
  | custom impossible => exact Empty.elim impossible

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Reasonable

theorem PrimitiveCoordinateAccessCorrectReasonable_proven :
    PrimitiveCoordinateAccessCorrectReasonable := by
  intro fields index _ reasonable _
  have fits := earlyPrimitiveFits index reasonable
  rw [earlyPrimitiveCoordinateRun fields index fits]
  exact earlyNativeCoordinateOutcome fields (⟨primitiveSubscriptValue index, fits⟩ : I64)

private theorem earlyPrimitiveNativeValue (index : MixedInteger Empty Empty)
    (reasonable : earlyReasonableInteger index) :
    (int (primitiveIntegerValue index)).val = primitiveIntegerValue index := by
  change wrapInt .i64 (primitiveIntegerValue index) = primitiveIntegerValue index
  apply wrapInt_of_inRange
  exact earlyPrimitiveFits index reasonable

private theorem earlyPrimitiveCoordinateConversion (index : MixedInteger Empty Empty)
    (reasonable : earlyReasonableInteger index) :
    convertCoordinate primitiveConstructorOps index =
      .ok (.inl (int (primitiveIntegerValue index))) := by
  have fits := earlyPrimitiveFits index reasonable
  have converted := earlyPrimitiveTupleConvert index fits
  have native : (⟨primitiveSubscriptValue index, fits⟩ : I64) =
      int (primitiveIntegerValue index) := by
    apply Subtype.ext
    exact (earlyPrimitiveNativeValue index reasonable).symm
  rw [native] at converted
  cases index with
  | bits ty value =>
      cases ty <;>
        simp only [convertCoordinate, earlyPrimitiveTupleIndex, primitiveIntegerValue] at converted ⊢
      all_goals first
        | apply congrArg (fun coordinate : I64 => (Except.ok (Sum.inl coordinate) : Result (Sum I64 Empty)))
          apply Subtype.ext
          exact (earlyPrimitiveNativeValue (.bits .i64 value) reasonable).symm
        | rw [converted]
          rfl
  | bool value =>
      simp only [convertCoordinate, earlyPrimitiveTupleIndex] at converted ⊢
      rw [converted]
      rfl
  | big impossible => exact Empty.elim impossible
  | custom impossible => exact Empty.elim impossible

private theorem earlyNativeFieldsMap (fields : CI) :
    nativeFields (fields.map (Sum.inl : I64 → Sum I64 Empty)) = some fields := by
  induction fields with
  | nil => rfl
  | cons first rest ih => simp [nativeFields, ih]

private theorem earlyPrimitiveInnerRun (indices : List (MixedInteger Empty Empty))
    (reasonable : ∀ index ∈ indices, earlyReasonableInteger index) :
    constructorInner primitiveConstructorOps indices =
      .ok (indices.map fun index => int (primitiveIntegerValue index)) := by
  have converted := Models1Group5.Topic9.ctor7_mapM_ok
    (convertCoordinate primitiveConstructorOps)
    (fun index => (Sum.inl (int (primitiveIntegerValue index)) : Sum I64 Empty))
    indices (fun index present => earlyPrimitiveCoordinateConversion index (reasonable index present))
  unfold constructorInner
  rw [converted]
  dsimp only [Bind.bind, Except.bind]
  simp only [primitiveConstructorOps, ite_self, List.length_map, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte]
  have projected : nativeFields (indices.map fun index =>
      (Sum.inl (int (primitiveIntegerValue index)) : Sum I64 Empty)) =
      some (indices.map fun index => int (primitiveIntegerValue index)) := by
    simpa only [List.map_map, Function.comp_def] using
      earlyNativeFieldsMap (indices.map fun index => int (primitiveIntegerValue index))
  rw [projected]
  rfl

private theorem earlyPrimitiveInnerValues (indices : List (MixedInteger Empty Empty))
    (reasonable : ∀ index ∈ indices, earlyReasonableInteger index) :
    (indices.map fun index => int (primitiveIntegerValue index)).map (fun value => value.val) =
      indices.map primitiveIntegerValue := by
  rw [List.map_map]
  apply List.map_congr_left
  intro index present
  exact earlyPrimitiveNativeValue index (reasonable index present)

private theorem earlyPrimitiveConstructorsReasonable (indices : List (MixedInteger Empty Empty))
    (reasonable : ∀ index ∈ indices, earlyReasonableInteger index) :
    let values := indices.map primitiveIntegerValue
    PrimitiveConstructorOutcome values
      ((constructorInner primitiveConstructorOps indices).map
        (fun index : CI => (Sum.inl index : Sum CI Empty))) ∧
    PrimitiveConstructorOutcome values (constructorTuple primitiveConstructorOps indices) ∧
    PrimitiveConstructorOutcome values (constructorVarargs primitiveConstructorOps indices) ∧
    PrimitiveConstructorOutcome values (constructorSizedVarargs primitiveConstructorOps indices) := by
  have inner := earlyPrimitiveInnerRun indices reasonable
  have values := earlyPrimitiveInnerValues indices reasonable
  simp only [constructorTuple, constructorVarargs, constructorSizedVarargs, ite_self]
  rw [inner]
  simpa [primitiveConstructorOps, Except.map, Bind.bind, Except.bind, Pure.pure,
    Except.pure, PrimitiveConstructorOutcome] using
    And.intro values (And.intro values (And.intro values values))

theorem PrimitiveIntegerConstructorsCorrectReasonable_proven :
    PrimitiveIntegerConstructorsCorrectReasonable := by
  intro indices reasonable _
  exact earlyPrimitiveConstructorsReasonable indices reasonable.2

private theorem primitiveCoordinateFitsValue (index : MixedInteger Empty Empty) :
    primitiveSubscriptValue index = primitiveIntegerValue index := by
  cases index with
  | bits _ _ | bool _ => rfl
  | big impossible | custom impossible => exact Empty.elim impossible

private theorem primitiveCoordinateOutOfRange (index : MixedInteger Empty Empty)
    (outside : ¬ NativeCoordinateFits (primitiveIntegerValue index)) :
    ∃ tag, convertCoordinate primitiveConstructorOps index = .error (.inexactError tag) := by
  cases index with
  | bits ty value =>
      change ¬ (IntTy.i64.min ≤ value.val ∧ value.val ≤ IntTy.i64.max) at outside
      refine ⟨if IntTy.i64.bits = ty.bits then "convert" else "trunc", ?_⟩
      cases ty <;> first
      | exact False.elim (outside value.property)
      | simp [convertCoordinate, JuliaLean.base.tuple.convertIndex,
          JuliaLean.base.int.convert, JuliaLean.base.tuple.liftJ, JInt.convert, outside,
          Models1Group5.adaptTupleError, liftResult, Except.mapError, fromCoreError,
          Bind.bind, Except.bind, Pure.pure, Except.pure]; rfl
  | bool value =>
      exact False.elim (outside (by cases value <;>
        change IntTy.i64.min ≤ _ ∧ _ ≤ IntTy.i64.max <;> decide))
  | big impossible | custom impossible => exact Empty.elim impossible

private theorem primitiveCoordinateInRange (index : MixedInteger Empty Empty)
    (fits : NativeCoordinateFits (primitiveIntegerValue index)) :
    convertCoordinate primitiveConstructorOps index = .ok (.inl (int (primitiveIntegerValue index))) := by
  have accessFits : AccessIntFits (primitiveSubscriptValue index) := by
    rw [primitiveCoordinateFitsValue]
    exact fits
  have converted := earlyPrimitiveTupleConvert index accessFits
  have native : (⟨primitiveSubscriptValue index, accessFits⟩ : I64) =
      int (primitiveIntegerValue index) := by
    apply Subtype.ext
    change primitiveSubscriptValue index = wrapInt .i64 (primitiveIntegerValue index)
    exact (primitiveCoordinateFitsValue index).trans (wrapInt_of_inRange .i64 _ fits).symm
  rw [native] at converted
  cases index with
  | bits ty value =>
      cases ty <;>
        simp only [convertCoordinate, earlyPrimitiveTupleIndex, primitiveIntegerValue] at converted ⊢
      all_goals first
        | apply congrArg (fun coordinate : I64 => (Except.ok (Sum.inl coordinate) : Result (Sum I64 Empty)))
          apply Subtype.ext
          exact (wrapInt_of_inRange .i64 _ fits).symm
        | rw [converted]
          rfl
  | bool value =>
      simp only [convertCoordinate, earlyPrimitiveTupleIndex] at converted ⊢
      rw [converted]
      rfl
  | big impossible | custom impossible => exact Empty.elim impossible

private theorem primitiveConstructorFields (indices : List (MixedInteger Empty Empty)) :
    (∃ fields : CI, indices.mapM (convertCoordinate primitiveConstructorOps) =
        .ok (fields.map (Sum.inl : I64 → Sum I64 Empty)) ∧
        fields.length = indices.length ∧ fields.map Subtype.val = indices.map primitiveIntegerValue) ∨
    (∃ tag, indices.mapM (convertCoordinate primitiveConstructorOps) = .error (.inexactError tag) ∧
      ∃ value ∈ indices.map primitiveIntegerValue, ¬ NativeCoordinateFits value) := by
  induction indices with
  | nil => exact Or.inl ⟨[], rfl, rfl, rfl⟩
  | cons index rest ih =>
    by_cases fits : NativeCoordinateFits (primitiveIntegerValue index)
    · have head := primitiveCoordinateInRange index fits
      rcases ih with ⟨fields, hfields, hlen, hvalue⟩ | ⟨tag, hrest, hv⟩
      · refine Or.inl ⟨int (primitiveIntegerValue index) :: fields, ?_, ?_, ?_⟩
        · rw [List.mapM_cons, head, hfields]
          rfl
        · simp only [List.length_cons, hlen]
        · simp only [List.map_cons, hvalue, show (int (primitiveIntegerValue index)).val =
            primitiveIntegerValue index from wrapInt_of_inRange .i64 _ fits]
      · refine Or.inr ⟨tag, ?_, ?_⟩
        · rw [List.mapM_cons, head, hrest]
          rfl
        · obtain ⟨value, present, outside⟩ := hv
          exact ⟨value, List.mem_cons_of_mem _ present, outside⟩
    · obtain ⟨tag, converted⟩ := primitiveCoordinateOutOfRange index fits
      refine Or.inr ⟨tag, ?_, primitiveIntegerValue index, by simp, fits⟩
      rw [List.mapM_cons, converted]
      rfl

theorem PrimitiveIntegerConstructorsCorrect_proven : PrimitiveIntegerConstructorsCorrect := by
  intro indices _
  have finish : PrimitiveConstructorOutcome (indices.map primitiveIntegerValue)
      ((constructorInner primitiveConstructorOps indices).map
        (fun index : CI => (Sum.inl index : Sum CI Empty))) := by
    have selected :
        (if hasCustomInteger indices then primitiveConstructorOps.tupleConvert indices else none) =
          none := by simp [primitiveConstructorOps]
    unfold constructorInner
    rw [selected]
    rcases primitiveConstructorFields indices with
      ⟨fields, converted, length, values⟩ | ⟨tag, converted, witness⟩
    · rw [converted]
      simpa [Bind.bind, Except.bind, Except.map, Pure.pure, Except.pure,
        PrimitiveConstructorOutcome, List.length_map, length, earlyNativeFieldsMap] using values
    · rw [converted]
      exact witness
  simp only [constructorTuple, constructorVarargs, constructorSizedVarargs]
  cases actual : constructorInner primitiveConstructorOps indices <;>
    simp_all [primitiveConstructorOps, Bind.bind, Except.bind, Except.map, Pure.pure, Except.pure]

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Reasonable

private def earlyReasonableBigCell (cell : CoordinateBigCell) : Prop :=
  ReasonableJInt cell.size ∧ earlyReasonableLength cell.limbs ∧
  (∀ limb ∈ cell.limbs, ReasonableJInt limb) ∧ ReasonableInt cell.value

private theorem earlyIntZeroValue : (int 0).val = 0 := by
  exact wrapInt_of_inRange .i64 0 (by decide)

private theorem earlyIntOneValue : (int 1).val = 1 := by
  exact wrapInt_of_inRange .i64 1 (by decide)

private theorem earlyReasonableBounds (value : Int) (reasonable : ReasonableInt value) :
    -2147483648 ≤ value ∧ value ≤ 2147483648 := by
  cases value with
  | ofNat n =>
      change n ≤ 2147483648 at reasonable
      change -2147483648 ≤ (n : Int) ∧ (n : Int) ≤ 2147483648
      omega
  | negSucc n =>
      change n + 1 ≤ 2147483648 at reasonable
      omega

private theorem earlyMagnitudePositive (limbs : List (JInt .u64)) (nonempty : limbs ≠ [])
    (normalized : ∀ limb, limbs.getLast? = some limb → 0 < limb.val) :
    0 < coordinateMagnitude limbs := by
  induction limbs with
  | nil => exact False.elim (nonempty rfl)
  | cons limb rest ih =>
      cases rest with
      | nil =>
          have positive := normalized limb rfl
          simpa [coordinateMagnitude] using positive
      | cons next tail =>
          have positive := ih (List.cons_ne_nil _ _) (fun last present => normalized last present)
          have nonnegative : 0 ≤ limb.val := limb.property.1
          change 0 < limb.val + 18446744073709551616 * coordinateMagnitude (next :: tail)
          omega

private theorem earlyReasonableBigLength (cell : CoordinateBigCell)
    (reasonable : earlyReasonableBigCell cell) (valid : cell.Valid) :
    cell.limbs = [] ∨ ∃ limb, cell.limbs = [limb] := by
  have bounds := earlyReasonableBounds cell.value reasonable.2.2.2
  have magnitude : coordinateMagnitude cell.limbs ≤ 2147483648 := by
    by_cases negative : cell.size.val < 0
    · simp [CoordinateBigCell.value, negative] at bounds
      omega
    · simp [CoordinateBigCell.value, negative] at bounds
      omega
  cases limbs : cell.limbs with
  | nil => exact Or.inl rfl
  | cons limb rest =>
      cases rest with
      | nil => exact Or.inr ⟨limb, rfl⟩
      | cons next tail =>
          have positive : 0 < coordinateMagnitude (next :: tail) := by
            apply earlyMagnitudePositive _ (List.cons_ne_nil _ _)
            intro last present
            apply valid.2.2 last
            rw [limbs]
            exact present
          have nonnegative : 0 ≤ limb.val := limb.property.1
          rw [limbs] at magnitude
          change limb.val + 18446744073709551616 * coordinateMagnitude (next :: tail) ≤
            2147483648 at magnitude
          omega

private theorem earlyFlipSignI32 (value : I64) (sign : JInt .i32) :
    (JuliaLean.base.int.flipsign value sign).val =
      if sign.val < 0 then wrapInt .i64 (-value.val) else value.val := by
  rw [JuliaLean.Proofs.base.int.flipsign_val rfl rfl]
  split
  · rfl
  · exact wrapInt_of_inRange .i64 value.val value.property

private theorem earlyI32ZeroValue : (JInt.wrap .i32 0).val = 0 :=
  wrapInt_of_inRange .i32 0 (by decide)

private theorem earlyI32OneValue : (JInt.wrap .i32 1).val = 1 :=
  wrapInt_of_inRange .i32 1 (by decide)

private theorem earlyI32NegativeOneValue : (JInt.wrap .i32 (-1)).val = -1 :=
  wrapInt_of_inRange .i32 (-1) (by decide)

private theorem earlyI32AbsZero : JuliaLean.base.int.abs (JInt.wrap .i32 0) =
    JInt.wrap .i32 0 := by
  apply Subtype.ext
  rw [JuliaLean.Proofs.base.int.abs_val, earlyI32ZeroValue]
  simp [IntTy.min, IntTy.signed, IntTy.bits, earlyI32ZeroValue]

private theorem earlyI32AbsOne : JuliaLean.base.int.abs (JInt.wrap .i32 1) =
    JInt.wrap .i32 1 := by
  apply Subtype.ext
  rw [JuliaLean.Proofs.base.int.abs_val]
  simp [earlyI32OneValue, earlyI32NegativeOneValue, IntTy.min, IntTy.signed, IntTy.bits]

private theorem earlyI32AbsNegativeOne : JuliaLean.base.int.abs (JInt.wrap .i32 (-1)) =
    JInt.wrap .i32 1 := by
  apply Subtype.ext
  rw [JuliaLean.Proofs.base.int.abs_val]
  simp [earlyI32OneValue, earlyI32NegativeOneValue, IntTy.min, IntTy.signed, IntTy.bits]

private theorem earlyBigZeroRun (cell : CoordinateBigCell) (limbs : cell.limbs = [])
    (valid : cell.Valid) :
    bigIntegerToInt64 concreteBigAccessOps.bigReads cell = .ok (int cell.value) := by
  have sizeValue : cell.size.val = 0 := by
    have count := valid.1
    rw [limbs] at count
    simp only [List.length_nil] at count
    exact Int.natAbs_eq_zero.mp count
  have size : cell.size = JInt.wrap .i32 0 := by
    apply Subtype.ext
    rw [sizeValue, earlyI32ZeroValue]
  have value : cell.value = 0 := by simp [CoordinateBigCell.value, limbs, coordinateMagnitude]
  simp [bigIntegerToInt64, bigIntegerRemainder64, bigIntegerIsZero, bigIntegerIsPositive,
    concreteBigAccessOps, size, value, earlyI32AbsZero, JuliaLean.Proofs.base.int.le_eq,
    JuliaLean.Proofs.base.int.eq_eq, JuliaLean.Proofs.base.int.lt_eq,
    earlyI32ZeroValue, earlyIntZeroValue, earlyIntOneValue,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem earlyBigSingletonRun (cell : CoordinateBigCell) (limb : JInt .u64)
    (limbs : cell.limbs = [limb]) (reasonable : earlyReasonableBigCell cell) (valid : cell.Valid) :
    bigIntegerToInt64 concreteBigAccessOps.bigReads cell = .ok (int cell.value) := by
  have positive : 0 < limb.val := valid.2.2 limb (by simpa [limbs])
  have limbReasonable : ReasonableJInt limb := reasonable.2.2.1 limb (by simp [limbs])
  have limbBounds := earlyReasonableBounds limb.val limbReasonable
  have limbFits : IntTy.min .i64 ≤ limb.val ∧ limb.val ≤ IntTy.max .i64 :=
    earlyReasonableIntFits limb.val limbReasonable
  have negativeFits : IntTy.min .i64 ≤ -limb.val ∧ -limb.val ≤ IntTy.max .i64 := by
    change -9223372036854775808 ≤ -limb.val ∧ -limb.val ≤ 9223372036854775807
    omega
  have remainder : (JuliaLean.base.int.remT .i64 limb).val = limb.val := by
    rw [Models1Group5.Topic9.scalar7_rem_unsigned_val, wrapInt_of_inRange .i64 _ limbFits]
  have sizeCases : cell.size.val = 1 ∨ cell.size.val = -1 := by
    have count := valid.1
    rw [limbs] at count
    simp only [List.length_singleton] at count
    cases sign : cell.size.val with
    | ofNat n =>
        simp only [sign] at count
        change n = 1 at count
        exact Or.inl (congrArg Int.ofNat count)
    | negSucc n =>
        simp only [sign] at count
        change n + 1 = 1 at count
        exact Or.inr (by omega)
  rcases sizeCases with positiveSize | negativeSize
  · have size : cell.size = JInt.wrap .i32 1 := by
      apply Subtype.ext
      rw [positiveSize, earlyI32OneValue]
    have value : cell.value = limb.val := by
      simp [CoordinateBigCell.value, positiveSize, limbs, coordinateMagnitude]
    have flipped : JuliaLean.base.int.flipsign (JuliaLean.base.int.remT .i64 limb) cell.size =
        int cell.value := by
      apply Subtype.ext
      rw [earlyFlipSignI32, positiveSize, remainder]
      simp only [show ¬(1 : Int) < 0 by omega, ↓reduceIte]
      rw [value]
      exact (wrapInt_of_inRange .i64 _ limbFits).symm
    have nativeValue : (int cell.value).val = limb.val := by
      rw [value]
      exact wrapInt_of_inRange .i64 _ limbFits
    have flippedLiteral := flipped
    rw [size] at flippedLiteral
    simp [bigIntegerToInt64, bigIntegerRemainder64, bigIntegerIsZero, bigIntegerIsPositive,
      concreteBigAccessOps, limbs, size, earlyI32AbsOne, JuliaLean.Proofs.base.int.le_eq,
      JuliaLean.Proofs.base.int.eq_eq, JuliaLean.Proofs.base.int.lt_eq,
      earlyI32OneValue, earlyIntZeroValue, earlyIntOneValue,
      flippedLiteral, nativeValue, positive,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  · have size : cell.size = JInt.wrap .i32 (-1) := by
      apply Subtype.ext
      rw [negativeSize, earlyI32NegativeOneValue]
    have value : cell.value = -limb.val := by
      simp [CoordinateBigCell.value, negativeSize, limbs, coordinateMagnitude]
    have flipped : JuliaLean.base.int.flipsign (JuliaLean.base.int.remT .i64 limb) cell.size =
        int cell.value := by
      apply Subtype.ext
      rw [earlyFlipSignI32, negativeSize, remainder]
      simp only [show (-1 : Int) < 0 by omega, ↓reduceIte]
      rw [value]
      rfl
    have nativeValue : (int cell.value).val = -limb.val := by
      rw [value]
      exact wrapInt_of_inRange .i64 _ negativeFits
    have notPositive : ¬0 < -limb.val := by omega
    have flippedLiteral := flipped
    rw [size] at flippedLiteral
    simp [bigIntegerToInt64, bigIntegerRemainder64, bigIntegerIsZero, bigIntegerIsPositive,
      concreteBigAccessOps, limbs, size, earlyI32AbsNegativeOne, JuliaLean.Proofs.base.int.le_eq,
      JuliaLean.Proofs.base.int.eq_eq, JuliaLean.Proofs.base.int.lt_eq,
      earlyI32OneValue, earlyI32NegativeOneValue, earlyIntZeroValue, earlyIntOneValue,
      flippedLiteral, nativeValue, notPositive,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
    omega

private theorem earlyReasonableBigRun (cell : CoordinateBigCell)
    (reasonable : earlyReasonableBigCell cell) (valid : cell.Valid) :
    bigIntegerToInt64 concreteBigAccessOps.bigReads cell = .ok (int cell.value) := by
  rcases earlyReasonableBigLength cell reasonable valid with empty | singleton
  · exact earlyBigZeroRun cell empty valid
  · obtain ⟨limb, limbs⟩ := singleton
    exact earlyBigSingletonRun cell limb limbs reasonable valid

private theorem earlyBigCoordinateRun (fields : CI) (cell : CoordinateBigCell)
    (conversion : bigIntegerToInt64 concreteBigAccessOps.bigReads cell = .ok (int cell.value)) :
    coordinateGet concreteBigAccessOps fields (.big cell) =
      ((JuliaLean.base.tuple.getindexInt fields (int cell.value)).mapError
        Models1Group5.adaptTupleError).map Sum.inl := by
  unfold coordinateGet tupleGetBigInteger
  dsimp only
  rw [conversion]
  change (liftResult ((JuliaLean.base.tuple.getindexInt fields (int cell.value)).mapError
      Models1Group5.adaptTupleError) >>= fun value => pure (Sum.inl value)) = _
  cases (JuliaLean.base.tuple.getindexInt fields (int cell.value)).mapError
    Models1Group5.adaptTupleError <;> rfl

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Reasonable

theorem BigIntegerCoordinateAccessCorrectReasonable_proven :
    BigIntegerCoordinateAccessCorrectReasonable := by
  intro fields cell _ reasonable _ valid
  rw [earlyBigCoordinateRun fields cell (earlyReasonableBigRun cell reasonable valid)]
  have native := earlyNativeCoordinateOutcome fields (int cell.value)
  have value : (int cell.value).val = cell.value :=
    wrapInt_of_inRange .i64 cell.value (earlyReasonableIntFits cell.value reasonable.2.2.2)
  rw [value] at native
  exact native

private theorem earlyWrapUnsigned64 (limb : JInt .u64) :
    wrapInt .i64 limb.val =
      if limb.val ≤ 9223372036854775807 then limb.val
      else limb.val - 18446744073709551616 := by
  have source := limb.property
  have target := (int limb.val).property
  have congruent := Models1Group5.Topic9.scalar7_wrap_mod limb.val
  change 0 ≤ limb.val ∧ limb.val ≤ 18446744073709551615 at source
  change -9223372036854775808 ≤ wrapInt .i64 limb.val ∧
    wrapInt .i64 limb.val ≤ 9223372036854775807 at target
  change wrapInt .i64 limb.val % 18446744073709551616 =
    limb.val % 18446744073709551616 at congruent
  split <;> omega

private theorem earlyWrapNegativeUnsigned64 (limb : JInt .u64) :
    wrapInt .i64 (-limb.val) =
      if limb.val ≤ 9223372036854775808 then -limb.val
      else 18446744073709551616 - limb.val := by
  have source := limb.property
  have target := (int (-limb.val)).property
  have congruent := Models1Group5.Topic9.scalar7_wrap_mod (-limb.val)
  change 0 ≤ limb.val ∧ limb.val ≤ 18446744073709551615 at source
  change -9223372036854775808 ≤ wrapInt .i64 (-limb.val) ∧
    wrapInt .i64 (-limb.val) ≤ 9223372036854775807 at target
  change wrapInt .i64 (-limb.val) % 18446744073709551616 =
    (-limb.val) % 18446744073709551616 at congruent
  split <;> omega

private theorem earlyBigValidSize (cell : CoordinateBigCell) (valid : cell.Valid) :
    (JuliaLean.base.int.abs cell.size).val = (cell.limbs.length : Int) := by
  have notMinimum : cell.size.val ≠ IntTy.min .i32 := by
    intro equal
    have count := valid.1
    rw [equal] at count
    have capacity := valid.2.1
    change 2147483648 = cell.limbs.length at count
    change (cell.limbs.length : Int) ≤ 2147483647 at capacity
    omega
  rw [JuliaLean.Proofs.base.int.abs_val]
  rw [if_neg (fun impossible => notMinimum impossible.2)]
  exact congrArg (fun count : Nat => (count : Int)) valid.1

private theorem earlyBigSingletonSigns (cell : CoordinateBigCell) (limb : JInt .u64)
    (limbs : cell.limbs = [limb]) (valid : cell.Valid) :
    cell.size.val = 1 ∨ cell.size.val = -1 := by
  have count := valid.1
  rw [limbs] at count
  simp only [List.length_singleton] at count
  cases sign : cell.size.val with
  | ofNat n =>
      simp only [sign] at count
      change n = 1 at count
      exact Or.inl (congrArg Int.ofNat count)
  | negSucc n =>
      simp only [sign] at count
      change n + 1 = 1 at count
      exact Or.inr (by omega)

private theorem earlyBigSingletonRemainder (cell : CoordinateBigCell) (limb : JInt .u64)
    (limbs : cell.limbs = [limb]) (valid : cell.Valid) :
    bigIntegerRemainder64 concreteBigAccessOps.bigReads cell = .ok (int cell.value) := by
  have remainder : (JuliaLean.base.int.remT .i64 limb).val = wrapInt .i64 limb.val :=
    Models1Group5.Topic9.scalar7_rem_unsigned_val limb
  have flipped : JuliaLean.base.int.flipsign (JuliaLean.base.int.remT .i64 limb) cell.size =
      int cell.value := by
    apply Subtype.ext
    rw [earlyFlipSignI32, remainder]
    by_cases negative : cell.size.val < 0
    · simp only [negative, ↓reduceIte, JuliaLean.Proofs.base.int.wrapInt_neg]
      simp [CoordinateBigCell.value, negative, limbs, coordinateMagnitude]
      rfl
    · simp [CoordinateBigCell.value, negative, limbs, coordinateMagnitude]
      rfl
  have nonzero : cell.size.val ≠ 0 := by
    rcases earlyBigSingletonSigns cell limb limbs valid with positive | negative <;> omega
  simp [bigIntegerRemainder64, bigIntegerIsZero, concreteBigAccessOps, limbs,
    JuliaLean.Proofs.base.int.eq_eq, earlyI32ZeroValue, earlyIntZeroValue,
    nonzero, flipped, Bind.bind, Except.bind, Pure.pure, Except.pure]

local instance (value : Int) : Decidable (AccessIntFits value) :=
  inferInstanceAs (Decidable (IntTy.i64.min ≤ value ∧ value ≤ IntTy.i64.max))

private theorem earlyBigSingletonConversion (cell : CoordinateBigCell) (limb : JInt .u64)
    (limbs : cell.limbs = [limb]) (valid : cell.Valid) :
    bigIntegerToInt64 concreteBigAccessOps.bigReads cell =
      if AccessIntFits cell.value then .ok (int cell.value)
      else .error (.inexactError "Int64") := by
  have count := earlyBigValidSize cell valid
  rw [limbs] at count
  simp only [List.length_singleton, Int.natCast_one] at count
  have magnitudePositive : 0 < limb.val := valid.2.2 limb (by simpa [limbs])
  have limbBounds := limb.property
  change 0 ≤ limb.val ∧ limb.val ≤ 18446744073709551615 at limbBounds
  have remainder := earlyBigSingletonRemainder cell limb limbs valid
  have initial : bigIntegerToInt64 concreteBigAccessOps.bigReads cell = (do
      let value ← bigIntegerRemainder64 concreteBigAccessOps.bigReads cell
      let positive ← bigIntegerIsPositive concreteBigAccessOps.bigReads cell
      if positive != JuliaLean.base.int.lt (int 0) value then
        throw (.inexactError "Int64")
      pure value) := by
    unfold bigIntegerToInt64
    simp [concreteBigAccessOps, JuliaLean.Proofs.base.int.le_eq, count,
      earlyIntZeroValue, earlyIntOneValue, Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [initial, remainder]
  rcases earlyBigSingletonSigns cell limb limbs valid with positiveSize | negativeSize
  · have value : cell.value = limb.val := by
      simp [CoordinateBigCell.value, positiveSize, limbs, coordinateMagnitude]
    have represented : (int cell.value).val =
        if limb.val ≤ 9223372036854775807 then limb.val
        else limb.val - 18446744073709551616 := by
      rw [value]
      exact earlyWrapUnsigned64 limb
    by_cases fits : limb.val ≤ 9223372036854775807
    · have wholeFits : AccessIntFits cell.value := by
        rw [value]
        change -9223372036854775808 ≤ limb.val ∧ limb.val ≤ 9223372036854775807
        omega
      have nativePositive : 0 < (int cell.value).val := by rw [represented, if_pos fits]; omega
      simp [bigIntegerIsPositive, concreteBigAccessOps, JuliaLean.Proofs.base.int.lt_eq,
        positiveSize, earlyIntZeroValue, nativePositive, wholeFits,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
    · have wholeFails : ¬AccessIntFits cell.value := by
        rw [value]
        change ¬(-9223372036854775808 ≤ limb.val ∧ limb.val ≤ 9223372036854775807)
        omega
      have nativeNonpositive : ¬0 < (int cell.value).val := by
        rw [represented, if_neg fits]
        omega
      simp [bigIntegerIsPositive, concreteBigAccessOps, JuliaLean.Proofs.base.int.lt_eq,
        positiveSize, earlyIntZeroValue, nativeNonpositive, wholeFails,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
      rfl
  · have value : cell.value = -limb.val := by
      simp [CoordinateBigCell.value, negativeSize, limbs, coordinateMagnitude]
    have represented : (int cell.value).val =
        if limb.val ≤ 9223372036854775808 then -limb.val
        else 18446744073709551616 - limb.val := by
      rw [value]
      exact earlyWrapNegativeUnsigned64 limb
    by_cases fits : limb.val ≤ 9223372036854775808
    · have wholeFits : AccessIntFits cell.value := by
        rw [value]
        change -9223372036854775808 ≤ -limb.val ∧ -limb.val ≤ 9223372036854775807
        omega
      have nativeNonpositive : ¬0 < (int cell.value).val := by
        rw [represented, if_pos fits]
        omega
      simp [bigIntegerIsPositive, concreteBigAccessOps, JuliaLean.Proofs.base.int.lt_eq,
        negativeSize, earlyIntZeroValue, nativeNonpositive, wholeFits,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
    · have wholeFails : ¬AccessIntFits cell.value := by
        rw [value]
        change ¬(-9223372036854775808 ≤ -limb.val ∧ -limb.val ≤ 9223372036854775807)
        omega
      have nativePositive : 0 < (int cell.value).val := by
        rw [represented, if_neg fits]
        omega
      simp [bigIntegerIsPositive, concreteBigAccessOps, JuliaLean.Proofs.base.int.lt_eq,
        negativeSize, earlyIntZeroValue, nativePositive, wholeFails,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
      rfl

private theorem earlyBigMultipleConversion (cell : CoordinateBigCell) (limb next : JInt .u64)
    (tail : List (JInt .u64)) (limbs : cell.limbs = limb :: next :: tail) (valid : cell.Valid) :
    bigIntegerToInt64 concreteBigAccessOps.bigReads cell = .error (.inexactError "Int64") ∧
      ¬AccessIntFits cell.value := by
  have count := earlyBigValidSize cell valid
  have atLeastTwo : 2 ≤ cell.limbs.length := by simp [limbs]
  constructor
  · have fails : ¬(JuliaLean.base.int.abs cell.size).val ≤ 1 := by rw [count]; omega
    simp [bigIntegerToInt64, concreteBigAccessOps, JuliaLean.Proofs.base.int.le_eq,
      earlyIntZeroValue, earlyIntOneValue, fails,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
    rfl
  · have higherPositive : 0 < coordinateMagnitude (next :: tail) := by
      apply earlyMagnitudePositive _ (List.cons_ne_nil _ _)
      intro last present
      apply valid.2.2 last
      rw [limbs]
      exact present
    have lowNonnegative : 0 ≤ limb.val := limb.property.1
    have magnitude : 18446744073709551616 ≤ coordinateMagnitude cell.limbs := by
      rw [limbs]
      change 18446744073709551616 ≤ limb.val +
        18446744073709551616 * coordinateMagnitude (next :: tail)
      omega
    unfold CoordinateBigCell.value AccessIntFits
    split <;> change ¬(-9223372036854775808 ≤ _ ∧ _ ≤ 9223372036854775807) <;> omega

private theorem earlyBigConversionCases (cell : CoordinateBigCell) (valid : cell.Valid) :
    (AccessIntFits cell.value ∧
      bigIntegerToInt64 concreteBigAccessOps.bigReads cell = .ok (int cell.value)) ∨
    (¬AccessIntFits cell.value ∧
      bigIntegerToInt64 concreteBigAccessOps.bigReads cell = .error (.inexactError "Int64")) := by
  cases limbs : cell.limbs with
  | nil =>
      have value : cell.value = 0 := by simp [CoordinateBigCell.value, limbs, coordinateMagnitude]
      apply Or.inl
      refine ⟨?_, earlyBigZeroRun cell limbs valid⟩
      rw [value]
      change -9223372036854775808 ≤ (0 : Int) ∧ (0 : Int) ≤ 9223372036854775807
      omega
  | cons limb rest =>
      cases rest with
      | nil =>
          have actual := earlyBigSingletonConversion cell limb limbs valid
          by_cases fits : AccessIntFits cell.value
          · exact Or.inl ⟨fits, by simpa only [if_pos fits] using actual⟩
          · exact Or.inr ⟨fits, by simpa only [if_neg fits] using actual⟩
      | cons next tail =>
          have actual := earlyBigMultipleConversion cell limb next tail limbs valid
          exact Or.inr ⟨actual.2, actual.1⟩

theorem BigIntegerCoordinateAccessCorrect_proven : BigIntegerCoordinateAccessCorrect := by
  intro fields cell _ valid
  rcases earlyBigConversionCases cell valid with success | failure
  · rcases success with ⟨fits, conversion⟩
    rw [earlyBigCoordinateRun fields cell conversion]
    have native := earlyNativeCoordinateOutcome fields (int cell.value)
    have value : (int cell.value).val = cell.value := wrapInt_of_inRange .i64 cell.value fits
    rw [value] at native
    exact native
  · rcases failure with ⟨fails, conversion⟩
    unfold coordinateGet tupleGetBigInteger
    dsimp only
    rw [conversion]
    exact ⟨rfl, fails⟩

private theorem novemberForallGet_cons {A : Type} (head : A) (tail : List A)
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

private theorem novemberForallGetPair_cons {A B : Type} (head : A) (tail : List A)
    (property : Nat → A → B → Prop) :
    (∀ k value other, (head :: tail)[k]? = some value → property k value other) ↔
      (∀ other, property 0 head other) ∧
      (∀ k value other, tail[k]? = some value → property (k + 1) value other) := by
  constructor
  · intro all
    refine ⟨?_, ?_⟩
    · intro other
      exact all 0 head other rfl
    · intro k value other present
      exact all (k + 1) value other present
  · rintro ⟨first, remaining⟩ k value other present
    cases k with
    | zero =>
        have same : head = value := Option.some.inj present
        subst value
        exact first other
    | succ k => exact remaining k value other present

private theorem novemberAccessBindRun {E S Event A B : Type}
    (action : AccessEffects S E A) (event : AccessResult E A → Event)
    (next : A → AccessEffects (S × List (S × S × Event)) E B)
    (state : S) (records : List (S × S × Event)) :
    accessRun (Bind.bind (observeAccessAction action event) next) (state, records) =
      match accessRun action state with
      | none => none
      | some (.error error, final) =>
          some (.error error, (final, records ++ [(state, final, event (.error error))]))
      | some (.ok value, final) =>
          accessRun (next value) (final, records ++ [(state, final, event (.ok value))]) := by
  simp only [accessRun, observeAccessAction, ExceptT.run, ExceptT.mk, Bind.bind,
    ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind]
  cases action state with
  | none => rfl
  | some pair =>
      rcases pair with ⟨reply, final⟩
      cases reply with
      | error error => rfl
      | ok reply => cases reply <;> rfl

private theorem novemberAccessLiftNativeRun {S E O : Type} (value : Result I64) (state : S) :
    accessRun (do return (Sum.inl (← liftResult value) : Sum I64 O) : AccessEffects S E (Sum I64 O)) state =
      some ((value.map (Sum.inl : I64 → Sum I64 O)).mapError Sum.inl, state) := by
  cases value <;> rfl

private theorem novemberNativeNumerical {E O : Type} (fields : CI) (index : I64) :
    NumericalCoordinateOutcome (E := E) (Other := O) fields index.val
      ((((JuliaLean.base.tuple.getindexInt fields index).mapError
        Models1Group5.adaptTupleError).map Sum.inl).mapError Sum.inl) := by
  by_cases positive : 1 ≤ index.val
  · have gtzero : 0 < index.val := by omega
    cases lookup : fields[index.val.toNat - 1]? with
    | none =>
        have noPosition : fields.length ≤ index.val.toNat - 1 := by
          exact List.getElem?_eq_none_iff.mp lookup
        have after : (fields.length : Int) < index.val := by omega
        have notWithin : ¬ index.val ≤ (fields.length : Int) := by omega
        simp [JuliaLean.base.tuple.getindexInt, JuliaLean.base.tuple.getfield,
          positive, gtzero, lookup, notWithin, after, NumericalCoordinateOutcome,
          JuliaLean.base.tuple.bounds, Except.map, Except.mapError,
          Models1Group5.adaptTupleError, fromCoreError, AccessIntFits, index.property]
    | some value =>
        have inside : index.val.toNat - 1 < fields.length :=
          (List.getElem?_eq_some_iff.mp lookup).1
        have within : index.val ≤ (fields.length : Int) := by omega
        have position : ((index.val.toNat - 1 : Nat) : Int) + 1 = index.val := by omega
        have result : JuliaLean.base.tuple.getindexInt fields index = .ok value := by
          simp [JuliaLean.base.tuple.getindexInt, JuliaLean.base.tuple.getfield,
            positive, gtzero, lookup, within]
        rw [result]
        exact ⟨index.val.toNat - 1, position, lookup⟩
  · have nonpositive : ¬ (0 : Int) < index.val := by omega
    have below : index.val < 1 := by omega
    simp [JuliaLean.base.tuple.getindexInt, JuliaLean.base.tuple.getfield,
      positive, nonpositive, below, NumericalCoordinateOutcome,
      JuliaLean.base.tuple.bounds, Except.map, Except.mapError,
      Models1Group5.adaptTupleError, fromCoreError, AccessIntFits, index.property]

private theorem novemberCoordinateBitsFits {m : Type → Type} [Monad m] [MonadExceptOf Error m]
    {B P C O : Type} (ops : AccessOps m B P C O) (fields : CI)
    (ty : IntTy) (value : JInt ty) (fits : AccessIntFits value.val) :
    coordinateGet ops fields (.bits ty value) =
      (do return .inl (← liftResult ((JuliaLean.base.tuple.getindexInt fields
        (⟨value.val, fits⟩ : I64)).mapError Models1Group5.adaptTupleError))) := by
  have converted := earlyPrimitiveGetindexInteger fields
    (MixedInteger.bits ty value : IntegerArgument Empty Empty) fits
  cases ty <;>
    simp only [coordinateGet, earlyPrimitiveTupleIndex, primitiveSubscriptValue] at converted ⊢
  all_goals first
    | rfl
    | rw [converted]

private theorem novemberCoordinateBoolFits {m : Type → Type} [Monad m] [MonadExceptOf Error m]
    {B P C O : Type} (ops : AccessOps m B P C O) (fields : CI) (value : Bool)
    (fits : AccessIntFits (if value then 1 else 0)) :
    coordinateGet ops fields (.bool value) =
      (do return .inl (← liftResult ((JuliaLean.base.tuple.getindexInt fields
        (⟨if value then 1 else 0, fits⟩ : I64)).mapError Models1Group5.adaptTupleError))) := by
  have converted := earlyPrimitiveGetindexInteger fields
    (MixedInteger.bool value : IntegerArgument Empty Empty) fits
  simp only [coordinateGet, earlyPrimitiveTupleIndex, primitiveSubscriptValue] at converted ⊢
  rw [converted]

private theorem novemberNativeCoordinateShape (fields : CI) (index : I64) :
    match (JuliaLean.base.tuple.getindexInt fields index).mapError Models1Group5.adaptTupleError with
    | .ok value => value ∈ fields
    | .error .boundsError => True
    | .error _ => False := by
  have outcome := earlyNativeCoordinateOutcome fields index
  cases result : (JuliaLean.base.tuple.getindexInt fields index).mapError
      Models1Group5.adaptTupleError with
  | ok value =>
      rw [result] at outcome
      obtain ⟨position, _, present⟩ := outcome
      exact List.mem_of_getElem? present
  | error error =>
      rw [result] at outcome
      cases error <;> simp_all [NumericalCoordinateOutcome, Except.map, Except.mapError, AccessIntFits, index.property]

private def novemberBigCoordinateTerminal {E B P C O : Type} (fields : CI)
    (events : List (CoordinateEvent E B P C O)) (answer : AccessResult E (Sum I64 O)) : Prop :=
  match answer with
  | .ok (.inl value) => value ∈ fields
  | .ok (.inr _) => False
  | .error (.inl .boundsError) => True
  | .error (.inl (.inexactError name)) =>
      name = "Int64" ∨ ∃ event ∈ events,
        coordinateEventError event = some (.inl (.inexactError name))
  | .error error => ∃ event ∈ events, coordinateEventError event = some error

private theorem novemberBigReadFailure {E B P C O : Type} (fields : CI)
    (events : List (CoordinateEvent E B P C O)) (error : Sum Error E)
    (recorded : ∃ event ∈ events, coordinateEventError event = some error) :
    novemberBigCoordinateTerminal fields events (.error error) := by
  cases error with
  | inr error => exact recorded
  | inl error =>
      cases error <;> first
        | trivial
        | exact Or.inr recorded
        | exact recorded

private theorem coordinateThreadCons {S Event : Type}
    (initial middle final : S) (event : Event) (records : List (S × S × Event))
    (thread : AccessStateThread middle final records) :
    AccessStateThread initial final ((initial, middle, event) :: records) := by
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
private def novemberBigCoordinateTrace {S E B P C O : Type} (reference : B) (fields : CI)
    (initial final : S) (records : List (S × S × CoordinateEvent E B P C O))
    (answer : AccessResult E (Sum I64 O)) : Prop :=
  let events := records.map (fun record => record.2.2)
  AccessStateThread initial final records ∧
  (∀ k event, events[k]? = some event → ∀ error,
    coordinateEventError event = some error → k + 1 = events.length ∧ answer = .error error) ∧
  BigCoordinateObservation reference fields events answer

private theorem novemberBigCoordinateRun {S E B P C O : Type}
    (ops : AccessOps (AccessEffects S E) B P C O) (fields : CI) (reference : B) (initial : S) :
    match accessRun (coordinateGet (observeAccessOps ops) fields (.big reference)) (initial, []) with
    | none => True
    | some (answer, (final, records)) =>
        novemberBigCoordinateTrace reference fields initial final records answer := by
  unfold coordinateGet tupleGetBigInteger bigIntegerToInt64 bigIntegerRemainder64
    bigIntegerIsZero bigIntegerIsPositive observeAccessOps
  simp only [bind_assoc, pure_bind]
  rw [novemberAccessBindRun]
  cases accessRun (ops.bigReads.readSize reference) initial with
  | none => trivial
  | some pair =>
      rcases pair with ⟨reply, afterSize⟩
      cases reply with
      | error error =>
          change novemberBigCoordinateTrace reference fields initial afterSize [(initial, afterSize, .size reference (.error error))] (.error error)
          refine ⟨?_, ?_, ?_⟩
          · repeat apply coordinateThreadCons
            simp [AccessStateThread]
          · simp [AccessStateThread, novemberForallGet_cons, novemberForallGetPair_cons, coordinateEventError]
          · refine ⟨by simp, ?_, ?_⟩
            · simp [novemberForallGet_cons]
            · apply novemberBigReadFailure
              exact ⟨.size reference (.error error), by simp, rfl⟩
      | ok size =>
          dsimp only
          cases allowed : (JuliaLean.base.int.le (int 0) (JuliaLean.base.int.abs size) &&
            JuliaLean.base.int.le (JuliaLean.base.int.abs size) (int 1)) with
          | false =>
              simp only [allowed, Bool.not_false, ↓reduceIte]
              change novemberBigCoordinateTrace reference fields initial afterSize [(initial, afterSize, .size reference (.ok size))] (.error (.inl (.inexactError "Int64")))
              refine ⟨?_, ?_, ?_⟩
              · repeat apply coordinateThreadCons
                simp [AccessStateThread]
              · simp [AccessStateThread, novemberForallGet_cons, novemberForallGetPair_cons, coordinateEventError]
              · refine ⟨by simp, ?_, ?_⟩
                · simp [novemberForallGet_cons]
                · exact Or.inl rfl
          | true =>
              simp only [allowed, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
              rw [novemberAccessBindRun]
              cases accessRun (ops.bigReads.readSize reference) afterSize with
              | none => trivial
              | some pair =>
                  rcases pair with ⟨reply, afterZero⟩
                  cases reply with
                  | error error =>
                      change novemberBigCoordinateTrace reference fields initial afterZero [(initial, afterSize, .size reference (.ok size)), (afterSize, afterZero, .size reference (.error error))] (.error error)
                      refine ⟨?_, ?_, ?_⟩
                      · repeat apply coordinateThreadCons
                        simp [AccessStateThread]
                      · simp [AccessStateThread, novemberForallGet_cons, novemberForallGetPair_cons, coordinateEventError]
                      · refine ⟨by simp, ?_, ?_⟩
                        · simp [novemberForallGet_cons]
                        · apply novemberBigReadFailure
                          exact ⟨.size reference (.error error), by simp, rfl⟩
                  | ok zeroSize =>
                      dsimp only
                      cases zero : JuliaLean.base.int.eq zeroSize (int 0) with
                      | true =>
                          simp only [zero, ↓reduceIte, pure_bind]
                          rw [novemberAccessBindRun]
                          cases accessRun (ops.bigReads.readSize reference) afterZero with
                          | none => trivial
                          | some pair =>
                              rcases pair with ⟨reply, afterPositive⟩
                              cases reply with
                              | error error =>
                                  change novemberBigCoordinateTrace reference fields initial afterPositive [(initial, afterSize, .size reference (.ok size)), (afterSize, afterZero, .size reference (.ok zeroSize)), (afterZero, afterPositive, .size reference (.error error))] (.error error)
                                  refine ⟨?_, ?_, ?_⟩
                                  · repeat apply coordinateThreadCons
                                    simp [AccessStateThread]
                                  · simp [AccessStateThread, novemberForallGet_cons, novemberForallGetPair_cons, coordinateEventError]
                                  · refine ⟨by simp, ?_, ?_⟩
                                    · simp [novemberForallGet_cons]
                                    · apply novemberBigReadFailure
                                      exact ⟨.size reference (.error error), by simp, rfl⟩
                              | ok positiveSize =>
                                  dsimp only
                                  cases mismatch : (JuliaLean.base.int.lt (int 0) positiveSize != JuliaLean.base.int.lt (int 0) (int 0)) with
                                  | true =>
                                      simp only [mismatch, ↓reduceIte]
                                      change novemberBigCoordinateTrace reference fields initial afterPositive [(initial, afterSize, .size reference (.ok size)), (afterSize, afterZero, .size reference (.ok zeroSize)), (afterZero, afterPositive, .size reference (.ok positiveSize))] (.error (.inl (.inexactError "Int64")))
                                      refine ⟨?_, ?_, ?_⟩
                                      · repeat apply coordinateThreadCons
                                        simp [AccessStateThread]
                                      · simp [AccessStateThread, novemberForallGet_cons, novemberForallGetPair_cons, coordinateEventError]
                                      · refine ⟨by simp, ?_, ?_⟩
                                        · simp [novemberForallGet_cons]
                                        · exact Or.inl rfl
                                  | false =>
                                      simp only [mismatch, Bool.false_eq_true, ↓reduceIte, pure_bind]
                                      have terminal := novemberNativeCoordinateShape fields (int 0)
                                      cases tupleResult : (JuliaLean.base.tuple.getindexInt fields (int 0)).mapError Models1Group5.adaptTupleError with
                                      | ok value =>
                                          rw [tupleResult] at terminal
                                          simp only [tupleResult, liftResult, pure_bind]
                                          change novemberBigCoordinateTrace reference fields initial afterPositive [(initial, afterSize, .size reference (.ok size)), (afterSize, afterZero, .size reference (.ok zeroSize)), (afterZero, afterPositive, .size reference (.ok positiveSize))] (.ok (.inl value))
                                          refine ⟨?_, ?_, ?_⟩
                                          · repeat apply coordinateThreadCons
                                            simp [AccessStateThread]
                                          · simp [AccessStateThread, novemberForallGet_cons, novemberForallGetPair_cons, coordinateEventError]
                                          · refine ⟨by simp, ?_, ?_⟩
                                            · simp [novemberForallGet_cons]
                                            · exact terminal
                                      | error error =>
                                          rw [tupleResult] at terminal
                                          cases error <;> simp only at terminal
                                          all_goals first
                                            | exact False.elim terminal
                                            | simp only [tupleResult, liftResult]
                                              change novemberBigCoordinateTrace reference fields initial afterPositive [(initial, afterSize, .size reference (.ok size)), (afterSize, afterZero, .size reference (.ok zeroSize)), (afterZero, afterPositive, .size reference (.ok positiveSize))] (.error (.inl .boundsError))
                                              simp [novemberBigCoordinateTrace, BigCoordinateObservation, novemberForallGet_cons, novemberForallGetPair_cons, coordinateEventError]
                                              repeat apply coordinateThreadCons
                                              simp [AccessStateThread]
                      | false =>
                          simp only [zero, Bool.false_eq_true, ↓reduceIte, bind_assoc]
                          rw [novemberAccessBindRun]
                          cases accessRun (ops.bigReads.readData reference) afterZero with
                          | none => trivial
                          | some pair =>
                              rcases pair with ⟨reply, afterPointer⟩
                              cases reply with
                              | error error =>
                                  change novemberBigCoordinateTrace reference fields initial afterPointer [(initial, afterSize, .size reference (.ok size)), (afterSize, afterZero, .size reference (.ok zeroSize)), (afterZero, afterPointer, .data reference (.error error))] (.error error)
                                  refine ⟨?_, ?_, ?_⟩
                                  · repeat apply coordinateThreadCons
                                    simp [AccessStateThread]
                                  · simp [AccessStateThread, novemberForallGet_cons, novemberForallGetPair_cons, coordinateEventError]
                                  · refine ⟨by simp, ?_, ?_⟩
                                    · simp [novemberForallGet_cons]
                                    · apply novemberBigReadFailure
                                      exact ⟨.data reference (.error error), by simp, rfl⟩
                              | ok pointer =>
                                  dsimp only
                                  rw [novemberAccessBindRun]
                                  cases accessRun (ops.bigReads.loadLimb pointer) afterPointer with
                                  | none => trivial
                                  | some pair =>
                                      rcases pair with ⟨reply, afterLimb⟩
                                      cases reply with
                                      | error error =>
                                          change novemberBigCoordinateTrace reference fields initial afterLimb [(initial, afterSize, .size reference (.ok size)), (afterSize, afterZero, .size reference (.ok zeroSize)), (afterZero, afterPointer, .data reference (.ok pointer)), (afterPointer, afterLimb, .limb pointer (.error error))] (.error error)
                                          refine ⟨?_, ?_, ?_⟩
                                          · repeat apply coordinateThreadCons
                                            simp [AccessStateThread]
                                          · simp [AccessStateThread, novemberForallGet_cons, novemberForallGetPair_cons, coordinateEventError]
                                          · refine ⟨by simp, ?_, ?_⟩
                                            · simp [novemberForallGet_cons]
                                            · apply novemberBigReadFailure
                                              exact ⟨.limb pointer (.error error), by simp, rfl⟩
                                      | ok limb =>
                                          dsimp only
                                          rw [novemberAccessBindRun]
                                          cases accessRun (ops.bigReads.readSize reference) afterLimb with
                                          | none => trivial
                                          | some pair =>
                                              rcases pair with ⟨reply, afterSign⟩
                                              cases reply with
                                              | error error =>
                                                  change novemberBigCoordinateTrace reference fields initial afterSign [(initial, afterSize, .size reference (.ok size)), (afterSize, afterZero, .size reference (.ok zeroSize)), (afterZero, afterPointer, .data reference (.ok pointer)), (afterPointer, afterLimb, .limb pointer (.ok limb)), (afterLimb, afterSign, .size reference (.error error))] (.error error)
                                                  refine ⟨?_, ?_, ?_⟩
                                                  · repeat apply coordinateThreadCons
                                                    simp [AccessStateThread]
                                                  · simp [AccessStateThread, novemberForallGet_cons, novemberForallGetPair_cons, coordinateEventError]
                                                  · refine ⟨by simp, ?_, ?_⟩
                                                    · simp [novemberForallGet_cons]
                                                    · apply novemberBigReadFailure
                                                      exact ⟨.size reference (.error error), by simp, rfl⟩
                                              | ok sign =>
                                                  dsimp only
                                                  simp only [pure_bind]
                                                  rw [novemberAccessBindRun]
                                                  cases accessRun (ops.bigReads.readSize reference) afterSign with
                                                  | none => trivial
                                                  | some pair =>
                                                      rcases pair with ⟨reply, afterPositive⟩
                                                      cases reply with
                                                      | error error =>
                                                          change novemberBigCoordinateTrace reference fields initial afterPositive [(initial, afterSize, .size reference (.ok size)), (afterSize, afterZero, .size reference (.ok zeroSize)), (afterZero, afterPointer, .data reference (.ok pointer)), (afterPointer, afterLimb, .limb pointer (.ok limb)), (afterLimb, afterSign, .size reference (.ok sign)), (afterSign, afterPositive, .size reference (.error error))] (.error error)
                                                          refine ⟨?_, ?_, ?_⟩
                                                          · repeat apply coordinateThreadCons
                                                            simp [AccessStateThread]
                                                          · simp [AccessStateThread, novemberForallGet_cons, novemberForallGetPair_cons, coordinateEventError]
                                                          · refine ⟨by simp, ?_, ?_⟩
                                                            · simp [novemberForallGet_cons]
                                                            · apply novemberBigReadFailure
                                                              exact ⟨.size reference (.error error), by simp, rfl⟩
                                                      | ok positiveSize =>
                                                          dsimp only
                                                          cases mismatch : (JuliaLean.base.int.lt (int 0) positiveSize != JuliaLean.base.int.lt (int 0) (JuliaLean.base.int.flipsign (JuliaLean.base.int.remT .i64 limb) sign)) with
                                                          | true =>
                                                              simp only [mismatch, ↓reduceIte]
                                                              change novemberBigCoordinateTrace reference fields initial afterPositive [(initial, afterSize, .size reference (.ok size)), (afterSize, afterZero, .size reference (.ok zeroSize)), (afterZero, afterPointer, .data reference (.ok pointer)), (afterPointer, afterLimb, .limb pointer (.ok limb)), (afterLimb, afterSign, .size reference (.ok sign)), (afterSign, afterPositive, .size reference (.ok positiveSize))] (.error (.inl (.inexactError "Int64")))
                                                              refine ⟨?_, ?_, ?_⟩
                                                              · repeat apply coordinateThreadCons
                                                                simp [AccessStateThread]
                                                              · simp [AccessStateThread, novemberForallGet_cons, novemberForallGetPair_cons, coordinateEventError]
                                                              · refine ⟨by simp, ?_, ?_⟩
                                                                · simp [novemberForallGet_cons]
                                                                · exact Or.inl rfl
                                                          | false =>
                                                              simp only [mismatch, Bool.false_eq_true, ↓reduceIte, pure_bind]
                                                              have terminal := novemberNativeCoordinateShape fields (JuliaLean.base.int.flipsign (JuliaLean.base.int.remT .i64 limb) sign)
                                                              cases tupleResult : (JuliaLean.base.tuple.getindexInt fields (JuliaLean.base.int.flipsign (JuliaLean.base.int.remT .i64 limb) sign)).mapError Models1Group5.adaptTupleError with
                                                              | ok value =>
                                                                  rw [tupleResult] at terminal
                                                                  simp only [tupleResult, liftResult, pure_bind]
                                                                  change novemberBigCoordinateTrace reference fields initial afterPositive [(initial, afterSize, .size reference (.ok size)), (afterSize, afterZero, .size reference (.ok zeroSize)), (afterZero, afterPointer, .data reference (.ok pointer)), (afterPointer, afterLimb, .limb pointer (.ok limb)), (afterLimb, afterSign, .size reference (.ok sign)), (afterSign, afterPositive, .size reference (.ok positiveSize))] (.ok (.inl value))
                                                                  refine ⟨?_, ?_, ?_⟩
                                                                  · repeat apply coordinateThreadCons
                                                                    simp [AccessStateThread]
                                                                  · simp [AccessStateThread, novemberForallGet_cons, novemberForallGetPair_cons, coordinateEventError]
                                                                  · refine ⟨by simp, ?_, ?_⟩
                                                                    · simp [novemberForallGet_cons]
                                                                    · exact terminal
                                                              | error error =>
                                                                  rw [tupleResult] at terminal
                                                                  cases error <;> simp only at terminal
                                                                  all_goals first
                                                                    | exact False.elim terminal
                                                                    | simp only [tupleResult, liftResult]
                                                                      change novemberBigCoordinateTrace reference fields initial afterPositive [(initial, afterSize, .size reference (.ok size)), (afterSize, afterZero, .size reference (.ok zeroSize)), (afterZero, afterPointer, .data reference (.ok pointer)), (afterPointer, afterLimb, .limb pointer (.ok limb)), (afterLimb, afterSign, .size reference (.ok sign)), (afterSign, afterPositive, .size reference (.ok positiveSize))] (.error (.inl .boundsError))
                                                                      simp [novemberBigCoordinateTrace, BigCoordinateObservation, novemberForallGet_cons, novemberForallGetPair_cons, coordinateEventError]
                                                                      repeat apply coordinateThreadCons
                                                                      simp [AccessStateThread]

private theorem novemberCoordinateReasonable : CoordinateAccessObservationsReasonable := by
  intro S E B P C O ops fields index initial _ reasonable _
  cases index with
  | bits ty value =>
      have fits := earlyReasonableIntFits value.val reasonable
      rw [novemberCoordinateBitsFits _ fields ty value fits, novemberAccessLiftNativeRun]
      refine ⟨?_, ?_, rfl, novemberNativeNumerical fields (⟨value.val, fits⟩ : I64)⟩
      · simp [AccessStateThread]
      · simp
  | bool value =>
      have fits : AccessIntFits (if value then 1 else 0) := by
        cases value <;> unfold AccessIntFits <;> decide
      rw [novemberCoordinateBoolFits _ fields value fits, novemberAccessLiftNativeRun]
      refine ⟨?_, ?_, rfl,
        novemberNativeNumerical fields (⟨if value then 1 else 0, fits⟩ : I64)⟩
      · simp [AccessStateThread]
      · simp
  | big reference => exact novemberBigCoordinateRun ops fields reference initial
  | custom value =>
      unfold coordinateGet observeAccessOps observeAccessAction accessRun
      simp only [ExceptT.run_mk, List.nil_append]
      cases (ops.customGetindex fields value).run.run initial with
      | none => trivial
      | some pair =>
          rcases pair with ⟨reply, final⟩
          cases reply with
          | error error =>
              simp [accessResult, AccessStateThread, novemberForallGet_cons,
                novemberForallGetPair_cons, coordinateEventError]
          | ok reply =>
              cases reply <;>
                simp [accessResult, AccessStateThread, novemberForallGet_cons,
                  novemberForallGetPair_cons, coordinateEventError]

theorem CoordinateAccessObservationsReasonable_proven : CoordinateAccessObservationsReasonable := by
  exact novemberCoordinateReasonable

end JuliaLean.Proofs.base.multidimensional.Models2Group3
