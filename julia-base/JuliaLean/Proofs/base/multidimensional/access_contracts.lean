import JuliaLean.Proofs.base.multidimensional.access_and_display
import JuliaLean.Proofs.base.multidimensional.atomic_observations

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

private def earlyReasonableShowRanges {R : Type} (xs : RegionShowArguments R) : Prop :=
  earlyReasonableLength xs.values ∧ ∀ field ∈ xs.values,
    match field with | .stored range => earlyReasonableRange range | .other _ => True

private def earlyReasonableBigCell (cell : CoordinateBigCell) : Prop :=
  ReasonableJInt cell.size ∧ earlyReasonableLength cell.limbs ∧
  (∀ limb ∈ cell.limbs, ReasonableJInt limb) ∧ ReasonableInt cell.value

private def earlyReasonableAtomic {B C : Type} : AtomicWrapperEntry B C → Prop
  | .cartesian coordinates => earlyReasonableCI coordinates
  | .integers indices => earlyReasonableIntegers indices
  | .mixed indices => earlyReasonableLength indices ∧ ∀ index ∈ indices,
      match index with
      | .integer value => earlyReasonableInteger value
      | .cartesian coordinates => earlyReasonableCI coordinates

section

def FlattenRecursiveRuntimeReasonable : Prop :=
  ∀ (World Value : Type) (ops : FlattenOps (FlattenPrimitive World Value) Value)
    (input : FlattenArguments Value) (world : World),
    earlyReasonableLength input.values →
    match (flattenTuple (flattenObserveOps ops) input).run
      ({ world := world } : FlattenAudit World Value) with
    | none => True
    | some (result, audit) =>
        FlattenTerminalObservation ops input.values world result audit

end

section

def CartesianShowObservationsCorrectReasonable : Prop :=
  ∀ (E S IORef V : Type)
    (ops : ShowOps (ShowObservationM E S) IORef V)
    (io : IORef) (index : CI) (state : S), earlyReasonableCI index → ShowTupleArity index →
    let expected := expectedShowCalls (ops.selectedJoin io index ", ").isSome io index
    let observed := observeShowOps ops
    ShowObservation expected io state ((showCartesianClosed observed io index).run (state, []))

end

section

def CoordinateAccessObservationsReasonable : Prop :=
  ∀ (S E B P C O : Type) (ops : AccessOps (AccessEffects S E) B P C O)
    (fields : CI) (index : IntegerArgument B C) (initial : S),
    earlyReasonableCI fields → earlyReasonableInteger index →
    AccessTupleArity fields →
    match accessRun (coordinateGet (observeAccessOps ops) fields index) (initial, []) with
    | none => True
    | some (answer, (final, records)) =>
        let events := records.map (fun record => record.2.2)
        AccessStateThread initial final records ∧
        (∀ (k : Nat) (event : CoordinateEvent E B P C O), events[k]? = some event →
          ∀ error : Sum Error E, coordinateEventError event = some error →
            k + 1 = events.length ∧ answer = .error error) ∧
        (match index with
         | .bits _ value => records = [] ∧ NumericalCoordinateOutcome fields value.val answer
         | .bool value => records = [] ∧
             NumericalCoordinateOutcome fields (if value then 1 else 0) answer
         | .big reference => BigCoordinateObservation reference fields events answer
         | .custom value => events = [.custom fields value answer])

end

section

def PrimitiveCoordinateAccessCorrectReasonable : Prop :=
  ∀ (fields : CI) (index : IntegerArgument Empty Empty),
    earlyReasonableCI fields → earlyReasonableInteger index → AccessTupleArity fields →
    NumericalCoordinateOutcome (E := Empty) fields (primitiveSubscriptValue index)
      ((coordinateGet primitiveAccessOps fields index).mapError Sum.inl)

end

section

def BigIntegerCoordinateAccessCorrectReasonable : Prop :=
  ∀ (fields : CI) (index : CoordinateBigCell),
    earlyReasonableCI fields → earlyReasonableBigCell index → AccessTupleArity fields → index.Valid →
    NumericalCoordinateOutcome (E := Empty) fields index.value
      ((coordinateGet concreteBigAccessOps fields (.big index)).mapError Sum.inl)

end

section

def RegionShowRuntimeReasonable : Prop :=
  ∀ (World IO R V N Return Error : Type)
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (ranges : RegionShowArguments R) (world : World),
    earlyReasonableShowRanges ranges →
    match (showRegion (regionShowObserveOps ops) io ranges).run
      ({ world := world } : RegionShowAudit World IO R V N Return Error) with
    | none => True
    | some (result, audit) => RegionShowTerminal ops io ranges.values world result audit

end

section

def RegionPlainShowRuntimeReasonable : Prop :=
  ∀ (World IO R V N Return Error : Type)
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (ranges : RegionShowArguments R) (world : World),
    earlyReasonableShowRanges ranges →
    match (showRegionPlain (regionShowObserveOps ops) io ranges).run
      ({ world := world } : RegionShowAudit World IO R V N Return Error) with
    | none => True
    | some (result, audit) =>
        match ops.showSelected io ranges.values with
        | none => RegionShowTerminal ops io ranges.values world result audit
        | some _ =>
            audit.events = [.direct io ranges.values result] ∧
            audit.lastWorld = some audit.world

end

section
attribute [local instance] atomicObservationError

def AtomicWrapperObservationsReasonable : Prop :=
  ∀ (E S M P El V Ex Op Out B BP C O : Type)
    (entry : AtomicWrapperEntry B C)
    (ops : AtomicWrapperOps (AtomicObservationM E S) M P El V Ex Op Out B BP C O)
    (memoryType : JuliaLean.base.genericmemory.GenericMemoryType) (bounds : Bool) (memory : M)
    (request : Models1Group6.AtomicRequest V Ex Op) (initial : S),
    earlyReasonableAtomic entry →
    AtomicWrapperConstructible entry →
    let observed := (runAtomicWrapper entry (observeAtomicOps ops) memoryType bounds memory request).run (initial, [])
    (observed.map fun (result, (state, _)) => (result, state)) =
      (runAtomicWrapper entry ops memoryType bounds memory request).run initial ∧
    match observed with
    | none => True
    | some (result, (final, records)) =>
        let events := records.map fun record => record.2.2
        RegionConversionStateThread initial final records ∧
        (atomicWrapperReferences events).length ≤ 1 ∧
        (atomicWrapperConversions events).length ≤ 1 ∧
        (∀ value, result = .ok value → ∃ event ∈ events, atomicWrapperReturn event = some (.ok value)) ∧
        (∀ i event, events[i]? = some event →
          (∀ error, atomicWrapperEventError event = some error → i + 1 = events.length ∧ result = .error error) ∧
          (∀ reply, atomicWrapperReturn event = some reply → i + 1 = events.length ∧ result = reply) ∧
          match event with
          | .length actual _ | .reference actual _ _ => actual = memory
          | .convert value _ =>
              atomicRequestedConversion request = some value ∧ ops.scalar.castElement value = none ∧
              ∃ index reference j, j < i ∧ events[j]? = some (.reference memory index (.ok reference))
          | .primitive args _ => AtomicPrimitiveCoherent ops.scalar.castElement events bounds memory request args
          | .mixed actual indices _ => actual = memory ∧ entry = .mixed indices ∧ i = 0 ∧
              ∃ custom, Models1Group6.MixedIndex.integer (.custom custom) ∈ indices
          | .integers actual indices _ => actual = memory ∧ entry = .integers indices ∧ i = 0 ∧
              ∃ custom, Models1Group6.MixedInteger.custom custom ∈ indices
          | .construct argument _ =>
              ∃ indices, events[i - 1]? = some (.mixed memory indices (.ok (.inr argument)))
          | .linearize actual argument _ => actual = memory ∧
              ∃ indices, events[i - 1]? = some (.integers memory indices (.ok (.inr argument)))
          | .other check actual selected argument _ =>
              check = bounds ∧ actual = memory ∧ selected = request ∧
              (∃ prior, .construct prior (.ok (.other argument)) ∈ events) ∨
              (check = bounds ∧ actual = memory ∧ selected = request ∧
                ∃ prior, .linearize memory prior (.ok (.other argument)) ∈ events)
          | .bigSize _ _ | .bigData _ _ | .bigLimb _ _ => True)

end

section
attribute [local instance] atomicObservationError

def AtomicCartesianLinearizationCorrectReasonable : Prop :=
  ∀ (E S M P El V Ex Op Out B BP C O : Type)
    (ops : AtomicWrapperOps (AtomicObservationM E S) M P El V Ex Op Out B BP C O)
    (memoryType : JuliaLean.base.genericmemory.GenericMemoryType) (bounds : Bool) (memory : M)
    (request : Models1Group6.AtomicRequest V Ex Op) (coordinates : CI) (initial : S),
    earlyReasonableCI coordinates →
    (coordinates.length : Int) ≤ IntTy.max .i64 →
    match (atomicCartesian (observeAtomicOps ops).scalar memoryType bounds memory request coordinates).run (initial, []) with
    | none => True
    | some (_, (_, records)) =>
        let events := records.map fun record => record.2.2
        (∀ actual index reply, .reference actual index reply ∈ events →
          actual = memory ∧ index.val = (match coordinates with | [] => 1 | first :: _ => first.val)) ∧
        (∀ (i : Nat) (event : AtomicWrapperEvent E M P El V Ex Op Out B BP C O), events[i]? = some event → match event with
          | .length actual _ => coordinates = [] ∧ actual = memory ∧ i = 0
          | .reference _ _ _ =>
              (coordinates = [] → ∃ length, events[0]? = some (.length memory (.ok length)))
          | .convert _ _ | .primitive _ _ => True
          | _ => False)

end

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Reasonable

theorem FlattenRecursiveRuntimeReasonable_weaken :
    FlattenRecursiveRuntime → FlattenRecursiveRuntimeReasonable := by
  intro full World Value ops input world _
  apply full World Value ops input world

theorem CartesianShowObservationsCorrectReasonable_weaken :
    CartesianShowObservationsCorrect → CartesianShowObservationsCorrectReasonable := by
  intro full E S IORef V ops io index state _ arity
  apply full E S IORef V ops io index state arity

theorem CoordinateAccessObservationsReasonable_weaken :
    CoordinateAccessObservations → CoordinateAccessObservationsReasonable := by
  intro full S E B P C O ops fields index initial _ _ arity
  apply full S E B P C O ops fields index initial arity

theorem PrimitiveCoordinateAccessCorrectReasonable_weaken :
    PrimitiveCoordinateAccessCorrect → PrimitiveCoordinateAccessCorrectReasonable := by
  intro full fields index _ _ arity
  apply full fields index arity

theorem BigIntegerCoordinateAccessCorrectReasonable_weaken :
    BigIntegerCoordinateAccessCorrect → BigIntegerCoordinateAccessCorrectReasonable := by
  intro full fields index _ _ arity valid
  apply full fields index arity valid

theorem RegionShowRuntimeReasonable_weaken :
    RegionShowRuntime → RegionShowRuntimeReasonable := by
  intro full World IO R V N Return Error ops io ranges world _
  apply full World IO R V N Return Error ops io ranges world

theorem RegionPlainShowRuntimeReasonable_weaken :
    RegionPlainShowRuntime → RegionPlainShowRuntimeReasonable := by
  intro full World IO R V N Return Error ops io ranges world _
  apply full World IO R V N Return Error ops io ranges world

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Reasonable
attribute [local instance] atomicObservationError

theorem AtomicWrapperObservationsReasonable_weaken :
    AtomicWrapperObservations → AtomicWrapperObservationsReasonable := by
  intro full E S M P El V Ex Op Out B BP C O entry ops memoryType bounds memory request initial _ valid
  apply full E S M P El V Ex Op Out B BP C O entry ops memoryType bounds memory request initial valid

theorem AtomicCartesianLinearizationCorrectReasonable_weaken :
    AtomicCartesianLinearizationCorrect → AtomicCartesianLinearizationCorrectReasonable := by
  intro full E S M P El V Ex Op Out B BP C O ops memoryType bounds memory request coordinates initial _ arity
  apply full E S M P El V Ex Op Out B BP C O ops memoryType bounds memory request coordinates initial arity

end JuliaLean.Proofs.base.multidimensional.Models2Group3
