import JuliaLean.Proofs.base.multidimensional.access_and_display
import JuliaLean.Proofs.base.multidimensional.recovered_wrappers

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

private def earlyReasonableIntegers {B C : Type} (xs : List (MixedInteger B C)) : Prop :=
  earlyReasonableLength xs ∧ ∀ value ∈ xs, earlyReasonableInteger value

private def earlyReasonableRange : OrdinalRange64 → Prop
  | .oneTo range => ReasonableJInt range.stop
  | .unit range => ReasonableJInt range.start ∧ ReasonableJInt range.stop
  | .stepped range =>
      ReasonableJInt range.start ∧ ReasonableJInt range.step ∧ ReasonableJInt range.stop

private def earlyReasonableTarget : TupleTarget64 → Prop
  | .tuple => True
  | .fixed fields => earlyReasonableLength fields

section
attribute [local instance] constructorObservationError

def IntegerConstructorObservationsReasonable : Prop :=
  ∀ (Extra S B P C O : Type)
    (ops : ConstructorOps (ConstructorObservationM Extra S) B P C O)
    (xs : List (MixedInteger B C)) (state : S), earlyReasonableIntegers xs → TupleArity xs →
    let observed := observeConstructorOps ops
    let inner : ConstructorObservationM Extra
        (S × List (ConstructorRecord Extra S B P C O)) (Sum CI O) := do
      return .inl (← constructorInner observed xs)
    ConstructorObservation xs state (inner.run (state, [])) ∧
    ConstructorObservation xs state ((constructorTuple observed xs).run (state, [])) ∧
    ConstructorObservation xs state ((constructorVarargs observed xs).run (state, [])) ∧
    ConstructorObservation xs state ((constructorSizedVarargs observed xs).run (state, []))

end

section

def PrimitiveIntegerConstructorsCorrectReasonable : Prop :=
  ∀ xs : List (MixedInteger Empty Empty), earlyReasonableIntegers xs → TupleArity xs →
    let values := xs.map primitiveIntegerValue
    PrimitiveConstructorOutcome values
      ((constructorInner primitiveConstructorOps xs).map
        (fun index : CI => (Sum.inl index : Sum CI Empty))) ∧
    PrimitiveConstructorOutcome values (constructorTuple primitiveConstructorOps xs) ∧
    PrimitiveConstructorOutcome values (constructorVarargs primitiveConstructorOps xs) ∧
    PrimitiveConstructorOutcome values (constructorSizedVarargs primitiveConstructorOps xs)

end

section

def CartesianPrimitiveNumberConversionCorrectReasonable : Prop :=
  ∀ (target : PrimitiveNumberTarget) (coordinate : I64), ReasonableJInt coordinate →
    PrimitiveNumberOutcome target coordinate
      (convertCartesianNumber primitiveNumberConversionOps target coordinate)

end

section

def CartesianPrimitiveTupleConversionCorrectReasonable : Prop :=
  ∀ (target : TupleTarget64) (index : CI),
    earlyReasonableTarget target → earlyReasonableCI index →
    PrimitiveTupleTargetArity target → TupleArity index →
    PrimitiveTupleOutcome target index
      (convertCartesianTuple primitiveTupleConversionOps target index)

end

section
attribute [local instance] constructorObservationError

def OrdinalRegionObservationsReasonable : Prop :=
  ∀ (Extra S R Native Other : Type)
    (ops : OrdinalRegionOps (ConstructorObservationM Extra S) R Native Other)
    (ranges : List R) (state : S), earlyReasonableLength ranges → TupleArity ranges →
    RegionObservation ranges state
      ((regionFromOrdinalRanges (observeOrdinalRegionOps ops) ranges).run (state, []))

end

section

def DimensionNormalizationObservationsReasonable : Prop :=
  DimensionNormalizationObservations

end

section

def NativeDimensionNormalizationCorrectReasonable : Prop :=
  (∀ size : I64, ReasonableJInt size →
    match normalizeIntegerDimension nativeIntegerDimensionOps size with
    | .ok (.oneTo range) => range.stop.val = max 0 size.val
    | _ => False) ∧
  (∀ input : NativeUnitInput, earlyReasonableRange (nativeUnitRange input) →
    let original := nativeUnitRange input
    match normalizeUnitDimension nativeUnitDimensionOps input with
    | .ok (.unit range) =>
        range.start = rangeFirst original ∧
        ∀ point : Int,
          (range.start.val ≤ point ∧ point ≤ range.stop.val) ↔
            ((rangeFirst original).val ≤ point ∧ point ≤ (rangeLast original).val)
    | _ => False) ∧
  (∀ original : OrdinalRange64, earlyReasonableRange original → RangeConstructible original →
    match normalizeOrdinalDimension nativeOrdinalDimensionOps original with
    | .ok (.stepped range) =>
        range.start = rangeFirst original ∧ range.step = rangeStep original ∧
        ∀ point : Int,
          NativeRangeLattice range.start.val range.step.val range.stop.val point ↔
            NativeRangeLattice (rangeFirst original).val (rangeStep original).val
              (rangeLast original).val point
    | _ => False)

end

section
attribute [local instance] constructorObservationError

def RegionSizeObservationsReasonable : Prop :=
  ∀ (Extra S R V Other : Type)
    (ops : TupleMapOps (ConstructorObservationM Extra S) R V Other)
    (ranges : List R) (state : S), earlyReasonableLength ranges → TupleArity ranges →
    RegionSizeObservation ranges state
      ((regionSizeOpen (observeRegionSizeOps ops) ranges).run (state, []))

end

section
attribute [local instance] constructorObservationError

def MappedConstructorObservationsReasonable : Prop :=
  (∀ (Extra S R Field Other Value : Type)
    (ops : MappedConstructorOps (ConstructorObservationM Extra S)
      R Field Other (Sum CIs Value)) (ranges : List R) (state : S), earlyReasonableLength ranges → TupleArity ranges →
    MapConstructionObservation ranges (.inl cartesianIndicesEmpty) state
      ((regionFromMixedGeneric (observeMappedConstructorOps ops) ranges).run (state, []))) ∧
  (∀ (Extra S R Field Other Value : Type)
    (ops : MappedConstructorOps (ConstructorObservationM Extra S)
      R Field Other (Sum CI Value)) (ranges : List R) (state : S), earlyReasonableLength ranges → TupleArity ranges →
    let observed := observeMappedConstructorOps ops
    MapConstructionObservation ranges (.inl []) state
      ((regionStepGeneric observed ranges).run (state, [])) ∧
    MapConstructionObservation ranges (.inl []) state
      ((regionFirstGeneric observed ranges).run (state, [])) ∧
    MapConstructionObservation ranges (.inl []) state
      ((regionLastGeneric observed ranges).run (state, [])))

end

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.Reasonable

private def middleReasonableCI (xs : CI) : Prop :=
  ReasonableInt (xs.length : Int) ∧ ∀ x ∈ xs, ReasonableJInt x

private def middleReasonableMixed {I : Type} : MixedConstructorArgument I → Prop
  | .integer _ => True
  | .cartesian coordinates => middleReasonableCI coordinates

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.Collection
open JuliaLean.Reasonable


-- multidimensional-index-rank-protocol: reasonable-input tier.
def NativeSizedIntegerForwardCorrectReasonable : Prop :=
  ∀ (rank : I64) (input : List JuliaLean.base.tuple.Index),
    (ReasonableJInt rank ∧ ReasonableInt (input.length : Int) ∧
      (∀ value ∈ input, ReasonableInt value.value)) → 0 ≤ rank.val → TupleArity input →
    match constructSizedIntegerOpen nativeSizedForwardOps rank input with
    | .ok fields =>
        (fields.length : Int) = rank.val ∧ (input.length : Int) ≤ rank.val ∧
        ∀ (position : Nat) (value : I64), fields[position]? = some value →
          (match input[position]? with
           | some original => value.val = original.value
           | none => value.val = 1)
    | .error (.argumentError _) => rank.val < (input.length : Int)
    | .error (.inexactError _) =>
        (input.length : Int) ≤ rank.val ∧ ∃ value ∈ input,
          value.value < IntTy.min .i64 ∨ IntTy.max .i64 < value.value
    | .error _ => False

def MixedConstructorObservationsReasonable : Prop :=
  ∀ (W E I V O : Type) (ops : MixedConstructionOps (AccessEffects W E) I V O)
    (input : List (MixedConstructorArgument I)) (world : W),
    (ReasonableInt (input.length : Int) ∧
      (∀ value ∈ input, middleReasonableMixed value)) → EarlyMixedInputBounded input →
    match accessRun (constructMixedOpen (observeEarlyMixedOps ops) input) (world, []) with
    | none => True
    | some (reply, (final, records)) => EarlyMixedTerminal ops input world final reply records

def MixedTupleConstructorObservationsReasonable : Prop :=
  ∀ (W E I V O : Type) (ops : MixedConstructionOps (AccessEffects W E) I V O)
    (input : List (MixedConstructorArgument I)) (world : W),
    (ReasonableInt (input.length : Int) ∧
      (∀ value ∈ input, middleReasonableMixed value)) → EarlyMixedInputBounded input →
    match accessRun (constructMixedTupleOpen (observeEarlyMixedOps ops) input) (world, []) with
    | none => True
    | some (reply, (final, records)) =>
        let values : List (MixedConstructorValue I V) := input.map mixedConstructorInputValue
        match (if mixedConstructorHasOpen values then ops.selectedVarargs input else none) with
        | some _ => records = [(world, final, .varargs input reply)]
        | none =>
            if input.any (fun value => match value with | .cartesian _ => true | _ => false) then
              EarlyMixedTerminal ops input world final reply records
            else if input.isEmpty then records = [] ∧ final = world ∧ reply = .ok (.inl [])
            else records = [(world, final, .construct (.tuple values) reply)]

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Reasonable
attribute [local instance] constructorObservationError

theorem IntegerConstructorObservationsReasonable_weaken :
    IntegerConstructorObservations → IntegerConstructorObservationsReasonable := by
  intro full Extra S B P C O ops xs state _ arity
  apply full Extra S B P C O ops xs state arity

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Reasonable

theorem PrimitiveIntegerConstructorsCorrectReasonable_weaken :
    PrimitiveIntegerConstructorsCorrect → PrimitiveIntegerConstructorsCorrectReasonable := by
  intro full xs _ arity
  apply full xs arity

theorem CartesianPrimitiveNumberConversionCorrectReasonable_weaken :
    CartesianPrimitiveNumberConversionCorrect → CartesianPrimitiveNumberConversionCorrectReasonable := by
  intro full target coordinate _
  apply full target coordinate

theorem CartesianPrimitiveTupleConversionCorrectReasonable_weaken :
    CartesianPrimitiveTupleConversionCorrect → CartesianPrimitiveTupleConversionCorrectReasonable := by
  intro full target index _ _ targetArity arity
  apply full target index targetArity arity

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Reasonable
attribute [local instance] constructorObservationError

theorem OrdinalRegionObservationsReasonable_weaken :
    OrdinalRegionObservations → OrdinalRegionObservationsReasonable := by
  intro full Extra S R Native Other ops ranges state _ arity
  apply full Extra S R Native Other ops ranges state arity

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Reasonable

theorem DimensionNormalizationObservationsReasonable_weaken :
    DimensionNormalizationObservations → DimensionNormalizationObservationsReasonable := by
  intro full
  apply full

theorem NativeDimensionNormalizationCorrectReasonable_weaken :
    NativeDimensionNormalizationCorrect → NativeDimensionNormalizationCorrectReasonable := by
  intro full
  apply And.intro
  · intro size _
    apply full.1 size
  · apply And.intro
    · intro input _
      apply full.2.1 input
    · intro original _ valid
      apply full.2.2 original valid

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Reasonable
attribute [local instance] constructorObservationError

theorem RegionSizeObservationsReasonable_weaken :
    RegionSizeObservations → RegionSizeObservationsReasonable := by
  intro full Extra S R V Other ops ranges state _ arity
  apply full Extra S R V Other ops ranges state arity

theorem MappedConstructorObservationsReasonable_weaken :
    MappedConstructorObservations → MappedConstructorObservationsReasonable := by
  intro full
  apply And.intro
  · intro Extra S R Field Other Value ops ranges state _ arity
    apply full.1 Extra S R Field Other Value ops ranges state arity
  · intro Extra S R Field Other Value ops ranges state _ arity
    apply full.2 Extra S R Field Other Value ops ranges state arity

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.Collection
open JuliaLean.Reasonable

theorem NativeSizedIntegerForwardCorrectReasonable_weaken : NativeSizedIntegerForwardCorrect → NativeSizedIntegerForwardCorrectReasonable := by
  intro full rank input _
  apply full rank input

-- multidimensional-mixed-constructor-observations: reasonable-input tier.

theorem MixedConstructorObservationsReasonable_weaken : MixedConstructorObservations → MixedConstructorObservationsReasonable := by
  intro full W E I V O ops input world _
  apply full W E I V O ops input world

-- multidimensional-mixed-tuple-forward-observations: reasonable-input tier.

theorem MixedTupleConstructorObservationsReasonable_weaken : MixedTupleConstructorObservations → MixedTupleConstructorObservationsReasonable := by
  intro full W E I V O ops input world _
  apply full W E I V O ops input world

-- multidimensional-cartesian-scale-left-observations: reasonable-input tier.

end JuliaLean.Proofs.base.multidimensional.Models2Group3
