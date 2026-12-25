import JuliaLean.base.reducedim
import JuliaLean.Registry.Types
import JuliaLean.Proofs.base.reducedim.IntegerSums
import JuliaLean.Proofs.base.reducedim.Matrix
import JuliaLean.Proofs.base.reducedim.Refutations
import JuliaLean.Proofs.base.reducedim.dimensions
import JuliaLean.Reasonable
import JuliaLean.Reasonable.Array

/-!
# Specifications of `base/reducedim.jl`

Array, index, iterator, comparison, and scalar-reduction operations are the typed
interfaces used by the source mirror. The slice and reduction statements quantify
over those interfaces and over the model's actual methods.
-/

namespace JuliaLean.Proofs.base.reducedim

open JuliaLean JuliaLean.base.reducedim JuliaLean.Registry

def AxesShapeExact (ops : Operations) (region : ops.Region) :
    List ops.Axis → List ops.Axis → Nat → Prop
  | [], [], _ => True
  | input :: inputs, output :: outputs, dimension =>
      (ops.inRegion region (int (Int.ofNat dimension + 1)) = .ok true →
        ops.axisLength output = int 1) ∧
      (ops.inRegion region (int (Int.ofNat dimension + 1)) = .ok false →
        ops.axisEqual input output = true) ∧
      AxesShapeExact ops region inputs outputs (dimension + 1)
  | _, _, _ => False

def ReducedIndicesShape (ops : Operations) : Prop :=
  ∀ {α : Type} (A : ops.Input α) region inputAxes outputAxes,
    check_valid_region ops region = .ok () →
    ops.axesInput A = .ok inputAxes →
    reduced_indices_input ops A region = .ok outputAxes →
    AxesShapeExact ops region inputAxes outputAxes 0

def reductionSliceAxes (ops : Operations) (region : ops.Region) :
    List ops.Axis → List ops.Index → Nat → Result (List ops.Axis)
  | [], [], _ => .ok []
  | axis :: axes, coordinate :: coordinates, dimension => do
      let selected ← ops.inRegion region (int (Int.ofNat dimension + 1))
      let sliceAxis ← if selected then pure axis else ops.unitRange coordinate coordinate
      let rest ← reductionSliceAxes ops region axes coordinates (dimension + 1)
      pure (sliceAxis :: rest)
  | _, _, _ => ops.iteratorError

def reductionSlice {α : Type} (ops : Operations) (A : ops.Input α)
    (region : ops.Region) (coordinate : List ops.Index) : Result (ops.Input α) := do
  let axes ← ops.axesInput A
  let selectedAxes ← reductionSliceAxes ops region axes coordinate 0
  ops.view A selectedAxes

def reductionSliceValue {α β γ : Type} (ops : Operations) (f : ops.Function)
    (op : ops.Operator) (init : InitArg β) (A : ops.Input α)
    (region : ops.Region) (coordinate : List ops.Index) : Result β := do
  let slice ← reductionSlice ops A region coordinate
  match init with
  | .implicit => _mapreduce_dim_colon_implicit ops f op slice
  | .explicit value => _mapreduce_dim_colon_init (γ := γ) ops f op value slice

def MapreduceDimsShape (ops : Operations) : Prop :=
  ∀ {α β γ : Type} (f : ops.Function) (op : ops.Operator) (A : ops.Input α)
    (dims : ops.Region) (init : InitArg β) (R : ops.Array β) inputAxes outputAxes,
    ops.isColon dims = false →
    check_valid_region ops dims = .ok () →
    mapreduce (γ := γ) ops f op A dims init = .ok (.array R) →
    ops.axesInput A = .ok inputAxes →
    ops.axesArray R = .ok outputAxes →
    AxesShapeExact ops dims inputAxes outputAxes 0

def MapreduceDimsSliceValues (ops : Operations) : Prop :=
  ∀ {α β γ : Type} (f : ops.Function) (op : ops.Operator) (A : ops.Input α)
    (dims : ops.Region) (init : InitArg β) (R : ops.Array β)
    (coordinate : List ops.Index) (value : β),
    ops.isColon dims = false →
    mapreduce (γ := γ) ops f op A dims init = .ok (.array R) →
    ops.getArray R coordinate = .ok value →
    reductionSliceValue (γ := γ) ops f op init A dims coordinate = .ok value

def MapreduceDimsExact (ops : Operations) : Prop :=
  MapreduceDimsShape ops ∧ MapreduceDimsSliceValues ops

def ReductionOutputAxesExact (ops : Operations) {α β : Type}
    (A : ops.Input α) (dims : ops.Region) (R : ops.Array β) : Prop :=
  ops.isColon dims = false →
  check_valid_region ops dims = .ok () →
  ∀ inputAxes outputAxes,
    ops.axesInput A = .ok inputAxes →
    ops.axesArray R = .ok outputAxes →
    AxesShapeExact ops dims inputAxes outputAxes 0

def ReductionArraySliceValues (ops : Operations) {α β γ : Type}
    (f : ops.Function) (op : ops.Operator) (A : ops.Input α)
    (dims : ops.Region) (init : InitArg β) (R : ops.Array β) : Prop :=
  ∀ coordinate value,
    ops.getArray R coordinate = .ok value →
    reductionSliceValue (γ := γ) ops f op init A dims coordinate = .ok value

def widenedSumTypeTag : TypeTag → Option TypeTag
  | .named "Bool" | .named "Int8" | .named "Int16" | .named "Int32" =>
      some (.named "Int64")
  | .named "UInt8" | .named "UInt16" | .named "UInt32" =>
      some (.named "UInt64")
  | .named "Int64" => some (.named "Int64")
  | .named "UInt64" => some (.named "UInt64")
  | .named "Int128" => some (.named "Int128")
  | .named "UInt128" => some (.named "UInt128")
  | _ => none

def SumWidenedTypeExact (ops : Operations) {α β : Type}
    (A : ops.Input α) (init : InitArg β) (R : ops.Array β) : Prop :=
  match init with
  | .explicit _ => True
  | .implicit =>
      match widenedSumTypeTag (ops.elementType A) with
      | none => True
      | some resultType =>
          ∀ coordinate value, ops.getArray R coordinate = .ok value →
            ops.valueType value = resultType

def SumDimsExact (ops : Operations) : Prop :=
  ∀ {α β : Type} (A : ops.Input α) (dims : ops.Region) (init : InitArg β)
    (R : ops.Array β),
    sum ops A dims init = .ok (.array R) →
    ReductionOutputAxesExact ops A dims R →
    ReductionArraySliceValues (γ := α) ops ops.identity ops.addSum A dims init R ∧
    SumWidenedTypeExact ops A init R

def ProdDimsExact (ops : Operations) : Prop :=
  ∀ {α β : Type} (A : ops.Input α) (dims : ops.Region) (init : InitArg β)
    (R : ops.Array β),
    prod ops A dims init = .ok (.array R) →
    ReductionOutputAxesExact ops A dims R →
    ReductionArraySliceValues (γ := α) ops ops.identity ops.mulProd A dims init R

def MaxMinDimsExact (ops : Operations) : Prop :=
  (∀ {α β : Type} (A : ops.Input α) (dims : ops.Region) (init : InitArg β)
      (R : ops.Array β),
    maximum ops A dims init = .ok (.array R) →
    ReductionOutputAxesExact ops A dims R →
    ReductionArraySliceValues (γ := α) ops ops.identity ops.maximum A dims init R) ∧
  (∀ {α β : Type} (A : ops.Input α) (dims : ops.Region) (init : InitArg β)
      (R : ops.Array β),
    minimum ops A dims init = .ok (.array R) →
    ReductionOutputAxesExact ops A dims R →
    ReductionArraySliceValues (γ := α) ops ops.identity ops.minimum A dims init R)

def AnyAllDimsExact (ops : Operations) : Prop :=
  (∀ {α β : Type} (A : ops.Input α) (dims : ops.Region) (init : InitArg β)
      (R : ops.Array β),
    any ops A dims init = .ok (.array R) →
    ReductionOutputAxesExact ops A dims R →
    ReductionArraySliceValues (γ := α) ops ops.identity
      ops.orAny A dims init R) ∧
  (∀ {α β : Type} (A : ops.Input α) (dims : ops.Region) (init : InitArg β)
      (R : ops.Array β),
    all ops A dims init = .ok (.array R) →
    ReductionOutputAxesExact ops A dims R →
    ReductionArraySliceValues (γ := α) ops ops.identity
      ops.andAll A dims init R)
def MapreducedimInPlaceContract (ops : Operations) : Prop :=
  ∀ {α β γ : Type} (f : ops.Function) (op : ops.Operator)
    (R : ops.Array β) (A : ops.Input α) error,
    check_reducedims ops R A = .error error →
      _mapreducedim! (γ := γ) ops f op R A = .error error

def MapreducedimInPlaceSliceValues (ops : Operations) : Prop :=
  ∀ {α β γ : Type} (f : ops.Function) (op : ops.Operator)
    (R : ops.Array β) (A : ops.Input α) (region : ops.Region)
    (result : ops.Array β) (coordinate : List ops.Index)
    (initial value : β) (outputAxes reducedAxes : List ops.Axis),
    ops.axesArray R = .ok outputAxes →
    reduced_indices_input ops A region = .ok reducedAxes →
    ops.axesEqual outputAxes reducedAxes = true →
    mapreducedim! (γ := γ) ops f op R A = .ok result →
    ops.getArray R coordinate = .ok initial →
    ops.getArray result coordinate = .ok value →
    reductionSliceValue (γ := γ) ops f op (.explicit initial) A region coordinate =
      .ok value

def MapreducedimInPlaceExact (ops : Operations) : Prop :=
  MapreducedimInPlaceContract ops ∧ MapreducedimInPlaceSliceValues ops

def MapfirstExact (ops : Operations) : Prop :=
  ∀ {α β : Type} (f : ops.Function) (R : ops.Array β) (A : ops.Input α)
    (result : ops.Array β) (resultAxes inputAxes sliceAxes : List ops.Axis)
    (sourceSlice : ops.Input α),
    mapfirst! ops f R A = .ok result →
    ops.axesArray R = .ok resultAxes →
    ops.axesInput A = .ok inputAxes →
    firstReducedSlice ops resultAxes inputAxes = .ok sliceAxes →
    ops.view A sliceAxes = .ok sourceSlice →
    ops.mapInto f R sourceSlice = .ok result

def MapreducedimKernelExact (ops : Operations) : Prop :=
  MapfirstExact ops ∧ MapreducedimInPlaceExact ops

def MinMaxEmptySliceError (ops : Operations) : Prop :=
  ∀ {α β : Type} (f : ops.Function) (A : ops.Input α) (region : ops.Region),
    hasEmptyRegionAxis ops A (ops.regionItems region) = .ok true →
    reducedimInitMinMax (β := β) ops true f A region =
      ops.emptyReduce (α := ops.Array β)

def MaximumNaNSeed (ops : Operations) : Prop :=
  ∀ {α β : Type} (f : ops.Function) (A : ops.Input α) (region : ops.Region)
    (axes : List ops.Axis) (slice : ops.Input α) (initial seed : β)
    (R : ops.Array β) (coordinate : List ops.Index) value,
    reduced_indices_input ops A region = .ok axes →
    ops.view A axes = .ok slice →
    mapreduceNoInit ops f ops.minimum slice = .ok initial →
    ops.isNumber initial = true →
    ops.isNaN initial = true →
    ops.infinity initial false = .ok seed →
    reducedimInitMinMax ops true f A region = .ok R →
    ops.getArray R coordinate = .ok value →
    value = seed
def MinMaxInitializationExact (ops : Operations) : Prop :=
  MinMaxEmptySliceError ops ∧ MaximumNaNSeed ops

def PromoteUnionExact (ops : Operations) : Prop :=
  ∀ left right promoted leftResult rightResult,
    promote_union ops (.union left right) = .ok promoted →
    promote_union ops left = .ok leftResult →
    promote_union ops right = .ok rightResult →
    ops.promoteType leftResult rightResult = .ok promoted


def countTrueLoop {α β : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (one : β) : List ops.Index → β → Result β
  | [], accumulator => .ok accumulator
  | key :: keys, accumulator => do
      let value ← ops.getInputLinear A key
      let predicate ← ops.applyFunction (F := ops.Function) (α := α) (β := Bool)
        (ops.boolFunction f) value
      let truth ← ops.toBool predicate
      if truth then
        let next ← ops.applyOperator (O := ops.Operator) (A := β) (B := β)
          ops.addSum accumulator one
        countTrueLoop ops f A one keys next
      else
        countTrueLoop ops f A one keys accumulator

def countExpected {α β : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (initial : β) : Result β := do
  let one ← ops.oneType (ops.valueTypeOf initial)
  let keys ← ops.eachIndexInput A
  countTrueLoop ops f A one keys initial

def CountColonExact (ops : Operations) : Prop :=
  ∀ {α β : Type} (f : ops.Function) (A : ops.Input α) (initial expected : β),
    countExpected ops f A initial = .ok expected →
    count_function ops f A ops.colonRegion initial = .ok (.scalar expected)

def CountDimsExact (ops : Operations) : Prop :=
  ∀ {α β : Type} (f : ops.Function) (A : ops.Input α) (dims : ops.Region)
    (initial : β) (R : ops.Array β) (coordinate : List ops.Index) (value : β),
    ops.isColon dims = false →
    count_function ops f A dims initial = .ok (.array R) →
    ops.getArray R coordinate = .ok value →
    reductionSliceValue (γ := Bool) ops (ops.boolFunction f) ops.addSum
      (.explicit initial) A dims coordinate = .ok value

def CountExact (ops : Operations) : Prop := CountColonExact ops ∧ CountDimsExact ops

def FindIndexMatchesSlice (ops : Operations) (isMax : Bool)
    {α γ : Type} (f : ops.Function) (A : ops.Input α) (dims : ops.Region)
    (R : FindResult ops.Array ops.Index γ) (coordinate : List ops.Index) : Prop :=
  ∀ value key slice sliceKeys input,
    reductionSlice ops A dims coordinate = .ok slice →
    ops.getArray R.values coordinate = .ok value →
    ops.getArray R.indices coordinate = .ok key →
    ops.getInputLinear A key = .ok input →
    ops.applyFunction (F := ops.Function) (α := α) (β := γ) f input = .ok value →
    ops.eachIndexInput slice = .ok sliceKeys →
    ∀ otherKey candidate mapped, otherKey ∈ sliceKeys →
      ops.getInputLinear slice otherKey = .ok candidate →
      ops.applyFunction (F := ops.Function) (α := α) (β := γ) f candidate = .ok mapped →
      (isMax = true → ops.applyPredicate ops.less value mapped = .ok false) ∧
      (isMax = false → ops.applyPredicate ops.greater value mapped = .ok false)

def FindDimsExact (ops : Operations) : Prop :=
  ∀ {α γ : Type} (f : ops.Function) (A : ops.Input α) (dims : ops.Region)
    (minimum maximum : FindResult ops.Array ops.Index γ),
    findmax_function ops f A dims = .ok maximum →
    findmin_function ops f A dims = .ok minimum →
    ∀ coordinate,
      FindIndexMatchesSlice ops true f A dims maximum coordinate ∧
      FindIndexMatchesSlice ops false f A dims minimum coordinate

def FindIdentityDimsExact (ops : Operations) : Prop :=
  ∀ {α : Type} (A : ops.Input α) (dims : ops.Region)
    (minimum maximum : FindResult ops.Array ops.Index α),
    findmax ops A dims = .ok maximum →
    findmin ops A dims = .ok minimum →
    ∀ coordinate,
      FindIndexMatchesSlice ops true ops.identity A dims maximum coordinate ∧
      FindIndexMatchesSlice ops false ops.identity A dims minimum coordinate

def FindDimsShapeExact (ops : Operations) : Prop :=
  ∀ {α : Type} (A : ops.Input α) (dims : ops.Region)
    (minimum maximum : FindResult ops.Array ops.Index α) axes,
    reduced_indices_input ops A dims = .ok axes →
    findmax ops A dims = .ok maximum →
    findmin ops A dims = .ok minimum →
    ∀ outputAxes,
      ops.axesArray maximum.values = .ok outputAxes →
      ops.axesEqual axes outputAxes = true
      ∧ ops.axesArray maximum.indices = .ok outputAxes
      ∧ ops.axesArray minimum.values = .ok outputAxes
      ∧ ops.axesArray minimum.indices = .ok outputAxes
      ∧ (∀ indices,
        argmax ops A dims = .ok indices →
        ops.axesArray indices = .ok outputAxes)
      ∧ (∀ indices,
        argmin ops A dims = .ok indices →
        ops.axesArray indices = .ok outputAxes)

def ArgFindDimsExact (ops : Operations) : Prop :=
  (∀ {α : Type} (A : ops.Input α) (dims : ops.Region)
      (result : FindResult ops.Array ops.Index α) indices,
    findmax ops A dims = .ok result →
    argmax ops A dims = .ok indices →
    indices = result.indices) ∧
  (∀ {α : Type} (A : ops.Input α) (dims : ops.Region)
      (result : FindResult ops.Array ops.Index α) indices,
    findmin ops A dims = .ok result →
    argmin ops A dims = .ok indices →
    indices = result.indices)
def EmptyReductionIdentities (ops : Operations) : Prop :=
  (∀ {α β : Type} (A : ops.Input α) (dims : ops.Region) (R : ops.Array β)
      (coordinate : List ops.Index),
    ops.isColon dims = false →
    hasEmptyRegionAxis ops A (ops.regionItems dims) = .ok true →
    sum ops A dims (.implicit : InitArg β) = .ok (.array R) →
    ∀ value, ops.getArray R coordinate = .ok value →
      ops.zeroArray R = .ok value) ∧
  (∀ {α β : Type} (A : ops.Input α) (dims : ops.Region) (R : ops.Array β)
      (coordinate : List ops.Index),
    ops.isColon dims = false →
    hasEmptyRegionAxis ops A (ops.regionItems dims) = .ok true →
    prod ops A dims (.implicit : InitArg β) = .ok (.array R) →
    ∀ value, ops.getArray R coordinate = .ok value →
      ops.oneArray R = .ok value) ∧
  (∀ {α : Type} (A : ops.Input α) (dims : ops.Region) (R : ops.Array Bool)
      (coordinate : List ops.Index),
    ops.isColon dims = false →
    hasEmptyRegionAxis ops A (ops.regionItems dims) = .ok true →
    any (β := Bool) ops A dims .implicit = .ok (.array R) →
    ∀ value, ops.getArray R coordinate = .ok value →
      value = ops.falseArrayValue) ∧
  (∀ {α : Type} (A : ops.Input α) (dims : ops.Region) (R : ops.Array Bool)
      (coordinate : List ops.Index),
    ops.isColon dims = false →
    hasEmptyRegionAxis ops A (ops.regionItems dims) = .ok true →
    all (β := Bool) ops A dims .implicit = .ok (.array R) →
    ∀ value, ops.getArray R coordinate = .ok value →
      value = ops.trueArrayValue) ∧
  (∀ {α : Type} (A : ops.Input α) (dims : ops.Region) (R : ops.Array I64)
      (coordinate : List ops.Index),
    ops.isColon dims = false →
    hasEmptyRegionAxis ops A (ops.regionItems dims) = .ok true →
    count ops A dims (int 0) = .ok (.array R) →
    ops.getArray R coordinate = .ok (int 0))

def MaxMinEmptySlicesError (ops : Operations) : Prop :=
  ∀ {α β : Type} (A : ops.Input α) (dims : ops.Region),
    ops.isColon dims = false →
    check_valid_region ops dims = .ok () →
    hasEmptyRegionAxis ops A (ops.regionItems dims) = .ok true →
    (∃ error, maximum (β := β) ops A dims .implicit = .error error) ∧
    (∃ error, minimum (β := β) ops A dims .implicit = .error error) ∧
    (∃ error, extrema (β := β) ops A dims .implicit = .error error)

/-- `ops.Array` is a value, so "updates and returns its output array" means the returned
array keeps the output's axes; slice values are `MapreducedimInPlaceSliceValues`. -/
def InPlaceReductionOutputs (ops : Operations) : Prop :=
  ∀ {α β γ : Type} (f : ops.Function) (R : ops.Array β)
    (A : ops.Input α) (init : Bool) result,
    (sumInPlace (γ := γ) ops f R A init = .ok result → ops.axesArray result = ops.axesArray R) ∧
    (prodInPlace (γ := γ) ops f R A init = .ok result → ops.axesArray result = ops.axesArray R) ∧
    (maximumInPlace (γ := γ) ops f R A init = .ok result → ops.axesArray result = ops.axesArray R) ∧
    (minimumInPlace (γ := γ) ops f R A init = .ok result → ops.axesArray result = ops.axesArray R) ∧
    (extremaInPlace (γ := γ) ops f R A init = .ok result → ops.axesArray result = ops.axesArray R) ∧
    (allInPlace (γ := γ) ops f R A init = .ok result → ops.axesArray result = ops.axesArray R) ∧
    (anyInPlace (γ := γ) ops f R A init = .ok result → ops.axesArray result = ops.axesArray R) ∧
    (countInPlace (γ := γ) ops f R A init = .ok result → ops.axesArray result = ops.axesArray R)

def InPlaceSizeMismatchError (ops : Operations) : Prop :=
  ∀ {α β γ : Type} (f : ops.Function) (R : ops.Array β)
    (A : ops.Input α) (init : Bool) mismatch,
    check_reducedims ops R A = .error mismatch →
    (∃ failure, sumInPlace (γ := γ) ops f R A init = .error failure) ∧
    (∃ failure, prodInPlace (γ := γ) ops f R A init = .error failure) ∧
    (∃ failure, maximumInPlace (γ := γ) ops f R A init = .error failure) ∧
    (∃ failure, minimumInPlace (γ := γ) ops f R A init = .error failure) ∧
    (∃ failure, extremaInPlace (γ := γ) ops f R A init = .error failure) ∧
    (∃ failure, allInPlace (γ := γ) ops f R A init = .error failure) ∧
    (∃ failure, anyInPlace (γ := γ) ops f R A init = .error failure) ∧
    (∃ failure, countInPlace (γ := γ) ops f R A init = .error failure)

def SliceHasNaN (ops : Operations) {α : Type} (slice : ops.Input α) : Prop :=
  ∃ keys key value,
    ops.eachIndexInput slice = .ok keys ∧
    key ∈ keys ∧
    ops.getInputLinear slice key = .ok value ∧
    ops.isNaN value = true

def MaxMinNaNPropagation (ops : Operations) : Prop :=
  (∀ {α β : Type} (A : ops.Input α) (dims : ops.Region) (R : ops.Array β)
      (coordinate : List ops.Index) (slice : ops.Input α) value,
    ops.containsMissing (ops.elementType A) = false →
    maximum ops A dims .implicit = .ok (.array R) →
    reductionSlice ops A dims coordinate = .ok slice →
    SliceHasNaN ops slice →
    ops.getArray R coordinate = .ok value →
    ops.isNaN value = true) ∧
  (∀ {α β : Type} (A : ops.Input α) (dims : ops.Region) (R : ops.Array β)
      (coordinate : List ops.Index) (slice : ops.Input α) value,
    ops.containsMissing (ops.elementType A) = false →
    minimum ops A dims .implicit = .ok (.array R) →
    reductionSlice ops A dims coordinate = .ok slice →
    SliceHasNaN ops slice →
    ops.getArray R coordinate = .ok value →
    ops.isNaN value = true)

def SumFunctionDimsExact (ops : Operations) : Prop :=
  ∀ {α β γ : Type} (f : ops.Function) (A : ops.Input α)
    (dims : ops.Region) (init : InitArg β) (R : ops.Array β),
    sum_function (γ := γ) ops f A dims init = .ok (.array R) →
    ReductionOutputAxesExact ops A dims R →
    ReductionArraySliceValues (γ := γ) ops f ops.addSum A dims init R

def ProdFunctionDimsExact (ops : Operations) : Prop :=
  ∀ {α β γ : Type} (f : ops.Function) (A : ops.Input α)
    (dims : ops.Region) (init : InitArg β) (R : ops.Array β),
    prod_function (γ := γ) ops f A dims init = .ok (.array R) →
    ReductionOutputAxesExact ops A dims R →
    ReductionArraySliceValues (γ := γ) ops f ops.mulProd A dims init R

def MaxMinFunctionDimsExact (ops : Operations) : Prop :=
  (∀ {α β γ : Type} (f : ops.Function) (A : ops.Input α)
      (dims : ops.Region) (init : InitArg β) (R : ops.Array β),
    maximum_function (γ := γ) ops f A dims init = .ok (.array R) →
    ReductionOutputAxesExact ops A dims R →
    ReductionArraySliceValues (γ := γ) ops f ops.maximum A dims init R) ∧
  (∀ {α β γ : Type} (f : ops.Function) (A : ops.Input α)
      (dims : ops.Region) (init : InitArg β) (R : ops.Array β),
    minimum_function (γ := γ) ops f A dims init = .ok (.array R) →
    ReductionOutputAxesExact ops A dims R →
    ReductionArraySliceValues (γ := γ) ops f ops.minimum A dims init R)

def ExtremaFunctionDimsExact (ops : Operations) : Prop :=
  ∀ {α β γ : Type} (f : ops.Function) (A : ops.Input α)
    (dims : ops.Region) (init : InitArg β) (R : ops.Array β),
    extrema_function (γ := γ) ops f A dims init = .ok (.array R) →
    ReductionOutputAxesExact ops A dims R →
    ReductionArraySliceValues (γ := γ × γ) ops (ops.makeExtremaMap f)
      ops.extremaRF A dims init R

def AnyAllFunctionDimsExact (ops : Operations) : Prop :=
  (∀ {α β γ : Type} (f : ops.Function) (A : ops.Input α)
      (dims : ops.Region) (init : InitArg β) (R : ops.Array β),
    any_function (γ := γ) ops f A dims init = .ok (.array R) →
    ReductionOutputAxesExact ops A dims R →
    ReductionArraySliceValues (γ := γ) ops f
      ops.orAny A dims init R) ∧
  (∀ {α β γ : Type} (f : ops.Function) (A : ops.Input α)
      (dims : ops.Region) (init : InitArg β) (R : ops.Array β),
    all_function (γ := γ) ops f A dims init = .ok (.array R) →
    ReductionOutputAxesExact ops A dims R →
    ReductionArraySliceValues (γ := γ) ops f
      ops.andAll A dims init R)

def GeneratedReductionFunctionsExact (ops : Operations) : Prop :=
  SumFunctionDimsExact ops ∧ ProdFunctionDimsExact ops ∧
  MaxMinFunctionDimsExact ops ∧ ExtremaFunctionDimsExact ops ∧
  AnyAllFunctionDimsExact ops

def GeneratedReductionContract (ops : Operations) : Prop :=
  MapreduceDimsExact ops ∧ SumDimsExact ops ∧ ProdDimsExact ops ∧
  MaxMinDimsExact ops ∧ AnyAllDimsExact ops ∧
  GeneratedReductionFunctionsExact ops ∧
  EmptyReductionIdentities ops ∧ MaxMinEmptySlicesError ops ∧
  MaxMinNaNPropagation ops ∧ InPlaceReductionOutputs ops ∧
  InPlaceSizeMismatchError ops

def MaxMinUnionSuccess (ops : Operations) : Prop :=
  ∀ {α : Type} (A : ops.Input α) (dims : ops.Region),
    ops.isEmptyInput A = .ok false →
    ops.isColon dims = false →
    check_valid_region ops dims = .ok () →
    (ops.elementType A = .named "Int" ∨
      ops.elementType A = .named "Int64" ∨
      ops.elementType A = .named "Float64" ∨
      ops.elementType A = .union (.named "Int") (.named "Float64") ∨
      ops.elementType A = .union (.named "Float64") (.named "Int") ∨
      ops.elementType A = .union (.named "Int64") (.named "Float64") ∨
      ops.elementType A = .union (.named "Float64") (.named "Int64")) →
    ∃ (β : Type) (R : ops.Array β),
      maximum (β := β) ops A dims .implicit = .ok (.array R)

def MaxMinUnionDimsExact (ops : Operations) : Prop :=
  MaxMinUnionSuccess ops ∧ MaxMinDimsExact ops

def AllInputMissing (ops : Operations) {α : Type} (A : ops.Input α) : Prop :=
  ∀ key value, ops.getInputLinear A key = .ok value →
    ops.isInstance value ops.missingType = true

def MaxMinAllMissingValues (ops : Operations) : Prop :=
  ∀ {α : Type} (A : ops.Input α) (dims : ops.Region),
    ops.isEmptyInput A = .ok false →
    ops.isColon dims = false →
    AllInputMissing ops A →
    ∃ (βmax : Type) (Rmax : ops.Array βmax) (βmin : Type)
      (Rmin : ops.Array βmin),
      maximum (β := βmax) ops A dims .implicit = .ok (.array Rmax) ∧
      minimum (β := βmin) ops A dims .implicit = .ok (.array Rmin) ∧
      (∀ coordinate value, ops.getArray Rmax coordinate = .ok value →
        ops.isInstance value ops.missingType = true) ∧
      (∀ coordinate value, ops.getArray Rmin coordinate = .ok value →
        ops.isInstance value ops.missingType = true)

def InPlaceMaxMinEmptySliceErrorClaim (ops : Operations) : Prop :=
  ∀ {α β γ : Type} (f : ops.Function) (R : ops.Array β) (A : ops.Input α)
    outputAxes region reducedAxes,
    ops.axesArray R = .ok outputAxes →
    reduced_indices_input ops A region = .ok reducedAxes →
    ops.axesEqual outputAxes reducedAxes = true →
    hasEmptyRegionAxis ops A (ops.regionItems region) = .ok true →
    (∃ error, maximumInPlace (γ := γ) ops f R A true = .error error) ∧
    (∃ error, minimumInPlace (γ := γ) ops f R A true = .error error) ∧
    (∃ error, extremaInPlace (γ := γ) ops f R A true = .error error)

def FindInPlaceReturnsArrays (ops : Operations) : Prop :=
  (∀ {α : Type} (Rval : ops.Array α) (Rind : ops.Array ops.Index)
      (A : ops.Input α) (init : Bool) values indices,
    findminInPlace ops Rval Rind A init = .ok (values, indices) →
    values = Rval ∧ indices = Rind) ∧
  (∀ {α : Type} (Rval : ops.Array α) (Rind : ops.Array ops.Index)
      (A : ops.Input α) (init : Bool) values indices,
    findmaxInPlace ops Rval Rind A init = .ok (values, indices) →
    values = Rval ∧ indices = Rind)


def RegionValuesPositive (ops : Operations) (region : ops.Region) : Prop :=
  ∀ dimensions, ops.regionItems region = dimensions →
    ∀ dimension, dimension ∈ dimensions →
      ops.isInteger dimension = true →
      ∃ value, ops.toInt dimension = .ok value ∧ value.val ≥ 1


def ValidRegionExact (ops : Operations) : Prop :=
  ∀ region, check_valid_region ops region = .ok () → RegionValuesPositive ops region

def UnsupportedUnitRangeExact (ops : Operations) : Prop :=
  ∀ axis message,
    reduced_index_unitRange ops axis = .error
      (.julia (.argumentError message)) →
    message = "\nNo method is implemented for reducing index range of type " ++
      ops.typeName axis ++ ". Please implement\nreduced_index for this index type or report this as an issue.\n"

def ReducedInitTypeExact (ops : Operations) : Prop :=
  ∀ {α β γ : Type} (f : ops.Function) (op : ops.Operator)
    (A : ops.Input α) (region : ops.Region) (R : ops.Array β)
    (expectedAxes outputAxes : List ops.Axis),
    reducedim_init_dispatch (γ := γ) ops f op A region = .ok R →
    reduced_indices_input ops A region = .ok expectedAxes →
    ops.axesArray R = .ok outputAxes →
    ops.axesEqual expectedAxes outputAxes = true

def FindInPlaceReturnsAxes (ops : Operations) : Prop :=
  ∀ {α : Type} (Rval : ops.Array α) (Rind : ops.Array ops.Index)
    (A : ops.Input α) (init : Bool) values indices axes,
    ops.isEmptyArray Rval = .ok false →
    ops.isEmptyInput A = .ok false →
    findminInPlace ops Rval Rind A init = .ok (values, indices) →
    ops.axesArray values = .ok axes →
    ops.axesArray indices = .ok axes
def FindInPlaceInitFalsePreservesExtremum (ops : Operations) : Prop :=
  (∀ {α : Type} (Rval : ops.Array α) (Rind : ops.Array ops.Index)
      (A : ops.Input α) values indices coordinate initial result,
    findminInPlace ops Rval Rind A false = .ok (values, indices) →
    ops.getArray Rval coordinate = .ok initial →
    ops.getArray values coordinate = .ok result →
    ops.applyPredicate ops.greater result initial = .ok false) ∧
  (∀ {α : Type} (Rval : ops.Array α) (Rind : ops.Array ops.Index)
      (A : ops.Input α) values indices coordinate initial result,
    findmaxInPlace ops Rval Rind A false = .ok (values, indices) →
    ops.getArray Rval coordinate = .ok initial →
    ops.getArray values coordinate = .ok result →
    ops.applyPredicate ops.less result initial = .ok false)

def FindInPlaceContract (ops : Operations) : Prop :=
  FindInPlaceReturnsAxes ops ∧ FindInPlaceReturnsArrays ops ∧
  FindInPlaceInitFalsePreservesExtremum ops

def CountReductionContract (ops : Operations) : Prop :=
  CountExact ops ∧ InPlaceReductionOutputs ops

def FindReductionContract (ops : Operations) : Prop :=
  FindDimsExact ops ∧ FindIdentityDimsExact ops ∧ FindDimsShapeExact ops ∧
  ArgFindDimsExact ops ∧ FindInPlaceContract ops

def FindIdentityContract (ops : Operations) : Prop :=
  FindIdentityDimsExact ops ∧ FindDimsShapeExact ops ∧
  ArgFindDimsExact ops ∧ FindInPlaceContract ops

def ReducedInitializationExact (ops : Operations) : Prop :=
  ReducedInitTypeExact ops ∧ PromoteUnionExact ops ∧
  MinMaxInitializationExact ops ∧ EmptyReductionIdentities ops ∧
  InPlaceReductionOutputs ops


/-! ## Nothing to promise

`copyfirst!@239`: copies the first slice through `mapfirst!`; its independent
observable behavior is covered by the reduction-kernel slice statement.
`reducedim!@298`: fixes `identity` before calling `mapreducedim!`.
`_mapreduce_dim@345-358`: dispatches the already specified scalar and dimensional
reduction methods, including the `ReshapedArray` parent path.
`_findmin@1117` and `_findmax@1190`: fix `identity` before the mapped find method.
`argmin@1263` and `argmax@1288`: return the index component of `findmin` and
`findmax`; the find-index statement covers their behavior.
-/

end JuliaLean.Proofs.base.reducedim


namespace JuliaLean.Derived.Topic4.Group20

open JuliaLean
open JuliaLean.base.reducedim
open JuliaLean.Proofs.base.reducedim

/-- The argument-reduction wrappers return precisely the find-result indices. -/
theorem reducedim_argFindDimsExact (ops : Operations) : ArgFindDimsExact ops := by
  constructor
  · intro α A dims result indices hfind harg
    simp only [argmax, hfind, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at harg
    exact harg.symm
  · intro α A dims result indices hfind harg
    simp only [argmin, hfind, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at harg
    exact harg.symm

/-- Bounds/shape failures are propagated before the kernel accesses array data. -/
theorem reducedim_kernel_check_error (ops : Operations)
    {α β γ : Type} (f : ops.Function) (op : ops.Operator)
    (R : ops.Array β) (A : ops.Input α) error
    (h : check_reducedims ops R A = .error error) :
    _mapreducedim! (γ := γ) ops f op R A = .error error := by
  simp only [_mapreducedim!, h, bind, Except.bind]

/-- The error-propagation component of the kernel contract. -/
theorem reducedim_mapreducedimInPlaceContract (ops : Operations) :
    MapreducedimInPlaceContract ops := by
  intro α β γ f op R A error
  exact reducedim_kernel_check_error (γ := γ) ops f op R A error

/-- The first-slice wrapper really invokes the specified map operation. -/
theorem reducedim_mapfirstExact (ops : Operations) : MapfirstExact ops := by
  intro α β f R A result resultAxes inputAxes sliceAxes sourceSlice
    hmap hresultAxes hinputAxes hslice hview
  cases hcheck : check_reducedims ops R A with
  | error error =>
      simp only [mapfirst!, hcheck, bind, Except.bind,
        reduceCtorEq] at hmap
  | ok length =>
      simpa only [mapfirst!, hcheck, hresultAxes, hinputAxes, hslice,
        hview, bind, Except.bind] using hmap

/-- No initialization is needed for an empty scalar reduction with explicit init. -/
theorem reducedim_empty_scalar_explicit (ops : Operations)
    {α β γ : Type} (f : ops.Function) (op : ops.Operator)
    (initial : β) (A : ops.Input α)
    (hempty : ops.iterate A = .ok none) :
    _mapreduce_dim_colon_init (γ := γ) ops f op initial A = .ok initial := by
  simp only [_mapreduce_dim_colon_init, hempty, bind, Except.bind, pure,
    Except.pure]

/-- The kernel's empty-input branch preserves the output array. -/
theorem reducedim_empty_kernel (ops : Operations)
    {α β γ : Type} (f : ops.Function) (op : ops.Operator)
    (R : ops.Array β) (A : ops.Input α) length
    (hcheck : check_reducedims ops R A = .ok length)
    (hempty : ops.isEmptyInput A = .ok true) :
    _mapreducedim! (γ := γ) ops f op R A = .ok R := by
  simp only [_mapreducedim!, hcheck, hempty, bind, Except.bind,
    Bool.true_eq, ite_true, pure, Except.pure]

/-- Successful mapped extrema imply the corresponding identity-map property. -/
theorem reducedim_findIdentity_of_findDims (ops : Operations)
    (h : FindDimsExact ops) : FindIdentityDimsExact ops := by
  intro α A dims minimum maximum hmax hmin coordinate
  exact h ops.identity A dims minimum maximum hmax hmin coordinate

/-- The array-index component of the full find contract needs no interface laws. -/
theorem reducedim_findIdentityContract_of_components (ops : Operations)
    (hvalues : FindIdentityDimsExact ops) (hshape : FindDimsShapeExact ops)
    (hinplace : FindInPlaceContract ops) : FindIdentityContract ops := by
  exact ⟨hvalues, hshape, reducedim_argFindDimsExact ops, hinplace⟩

/-- The full mapped find contract follows from its genuinely semantic components. -/
theorem reducedim_findReductionContract_of_components (ops : Operations)
    (hvalues : FindDimsExact ops) (hshape : FindDimsShapeExact ops)
    (hinplace : FindInPlaceContract ops) : FindReductionContract ops := by
  exact ⟨hvalues, reducedim_findIdentity_of_findDims ops hvalues,
    hshape, reducedim_argFindDimsExact ops, hinplace⟩

end JuliaLean.Derived.Topic4.Group20

namespace JuliaLean.Proofs.base.reducedim
open JuliaLean JuliaLean.base.reducedim JuliaLean.Registry

def ReshapedDefaultErrors : Prop :=
  ∀ (ops : Operations) (α β : Type) (A : ops.Reshaped α)
    (failure : JuliaLean.base.abstractarray.ArrayError),
    ops.isColon ops.colonRegion = true →
    (ops.mapreduceNoInit (F := ops.Function) (O := ops.Operator)
      (α := α) (β := β) (γ := β) ops.identity ops.addSum (ops.parent A) = .error failure →
      _sum_reshaped_colon (β := β) ops A = .error failure) ∧
    (ops.mapreduceNoInit (F := ops.Function) (O := ops.Operator)
      (α := α) (β := β) (γ := β) ops.identity ops.mulProd (ops.parent A) = .error failure →
      _prod_reshaped_colon (β := β) ops A = .error failure) ∧
    (ops.mapreduceNoInit (F := ops.Function) (O := ops.Operator)
      (α := α) (β := β) (γ := β) ops.identity ops.maximum (ops.parent A) = .error failure →
      _maximum_reshaped_colon (β := β) ops A = .error failure) ∧
    (ops.mapreduceNoInit (F := ops.Function) (O := ops.Operator)
      (α := α) (β := β) (γ := β) ops.identity ops.minimum (ops.parent A) = .error failure →
      _minimum_reshaped_colon (β := β) ops A = .error failure) ∧
    (ops.mapreduceNoInit (F := ops.Function) (O := ops.Operator)
      (α := α) (β := β) (γ := β) (ops.makeExtremaMap ops.identity) ops.extremaRF
        (ops.parent A) = .error failure →
      _extrema_reshaped_colon (β := β) ops A = .error failure)

theorem reshapedDefaultErrors_proven : ReshapedDefaultErrors := by
  intro ops α β A failure hcolon
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals intro h
  · simp [_sum_reshaped_colon, JuliaLean.base.reducedim.sum, _sum, _sum_function,
      mapreduce, _mapreduce_dim_colon_implicit, mapreduceNoInit, hcolon, h,
      bind, Except.bind]
  · simp [_prod_reshaped_colon, JuliaLean.base.reducedim.prod, _prod, _prod_function,
      mapreduce, _mapreduce_dim_colon_implicit, mapreduceNoInit, hcolon, h,
      bind, Except.bind]
  · simp [_maximum_reshaped_colon, JuliaLean.base.reducedim.maximum, _maximum, _maximum_function,
      mapreduce, _mapreduce_dim_colon_implicit, mapreduceNoInit, hcolon, h,
      bind, Except.bind]
  · simp [_minimum_reshaped_colon, JuliaLean.base.reducedim.minimum, _minimum, _minimum_function,
      mapreduce, _mapreduce_dim_colon_implicit, mapreduceNoInit, hcolon, h,
      bind, Except.bind]
  · simp [_extrema_reshaped_colon, JuliaLean.base.reducedim.extrema, _extrema, _extrema_function,
      mapreduce, _mapreduce_dim_colon_implicit, mapreduceNoInit, hcolon, h,
      bind, Except.bind]

theorem reducedIndicesLoop_rank (ops : Operations) (region : ops.Region)
    (axes : List ops.Axis) (dim : Nat) (out : List ops.Axis)
    (h : reducedIndicesLoop ops region dim axes = .ok out) : out.length = axes.length := by
  induction axes generalizing dim out with
  | nil =>
      simpa [reducedIndicesLoop, pure, Except.pure] using congrArg List.length (Except.ok.inj h).symm
  | cons axis axes ih =>
      cases hs : ops.inRegion region (int (Int.ofNat (dim + 1))) with
      | error failure =>
          simp only [reducedIndicesLoop, hs, bind, Except.bind, reduceCtorEq] at h
      | ok selected =>
          cases ht : reducedIndicesLoop ops region (dim + 1) axes with
          | error failure =>
              cases selected <;> cases hr : reducedIndex ops axis <;>
                simp only [reducedIndicesLoop, hs, hr, ht, bind, Except.bind,
                  pure, Except.pure, Bool.false_eq_true, ite_true, ite_false, reduceCtorEq] at h
          | ok rest =>
              cases selected <;> cases hr : reducedIndex ops axis <;>
                simp only [reducedIndicesLoop, hs, hr, ht, bind, Except.bind,
                  pure, Except.pure, Bool.false_eq_true, ite_true, ite_false, reduceCtorEq] at h
              all_goals
                have heq := Except.ok.inj h
                subst out
                exact congrArg Nat.succ (ih (dim + 1) rest ht)

theorem reducedIndicesLoop0_rank (ops : Operations) (region : ops.Region)
    (axes : List ops.Axis) (dim : Nat) (out : List ops.Axis)
    (h : reducedIndicesLoop0 ops region dim axes = .ok out) : out.length = axes.length := by
  induction axes generalizing dim out with
  | nil =>
      simpa [reducedIndicesLoop0, pure, Except.pure] using congrArg List.length (Except.ok.inj h).symm
  | cons axis axes ih =>
      cases hs : ops.inRegion region (int (Int.ofNat (dim + 1))) with
      | error failure =>
          simp only [reducedIndicesLoop0, hs, bind, Except.bind, reduceCtorEq] at h
      | ok selected =>
          cases ht : reducedIndicesLoop0 ops region (dim + 1) axes with
          | error failure =>
              cases selected <;> cases he : ops.axisEmpty axis <;>
                cases hr : reducedIndex ops axis <;>
                simp only [reducedIndicesLoop0, hs, he, hr, ht, bind, Except.bind,
                  pure, Except.pure, Bool.not_true, Bool.not_false, Bool.true_and,
                  Bool.false_and, Bool.false_eq_true, ite_true, ite_false, reduceCtorEq] at h
          | ok rest =>
              cases selected <;> cases he : ops.axisEmpty axis <;>
                cases hr : reducedIndex ops axis <;>
                simp only [reducedIndicesLoop0, hs, he, hr, ht, bind, Except.bind,
                  pure, Except.pure, Bool.not_true, Bool.not_false, Bool.true_and,
                  Bool.false_and, Bool.false_eq_true, ite_true, ite_false, reduceCtorEq] at h
              all_goals
                have heq := Except.ok.inj h
                subst out
                exact congrArg Nat.succ (ih (dim + 1) rest ht)

def ReducedAxesRank : Prop :=
  ∀ (ops : Operations) (axes : List ops.Axis) (region : ops.Region) (out : List ops.Axis),
    (reduced_indices_axes ops axes region = .ok out → out.length = axes.length) ∧
    (reduced_indices0_axes ops axes region = .ok out → out.length = axes.length)

theorem reducedAxesRank_proven : ReducedAxesRank := by
  intro ops axes region out
  constructor
  · intro h
    cases hv : check_valid_region ops region with
    | error failure => simp [reduced_indices_axes, hv, bind, Except.bind] at h
    | ok unit =>
        apply reducedIndicesLoop_rank ops region axes 0 out
        simpa [reduced_indices_axes, hv, bind, Except.bind] using h
  · intro h
    cases hv : check_valid_region ops region with
    | error failure => simp [reduced_indices0_axes, hv, bind, Except.bind] at h
    | ok unit =>
        apply reducedIndicesLoop0_rank ops region axes 0 out
        simpa [reduced_indices0_axes, hv, bind, Except.bind] using h

end JuliaLean.Proofs.base.reducedim

namespace JuliaLean.Derived.Topic8.Group11

open JuliaLean
open JuliaLean.base.reducedim
open JuliaLean.Proofs.base.reducedim

/-- The wrapper is the kernel. -/
theorem reducedim_wrapper_success_iff (ops : Operations)
    {α β γ : Type} (f : ops.Function) (op : ops.Operator)
    (R : ops.Array β) (A : ops.Input α) (result : ops.Array β) :
    mapreducedim! (γ := γ) ops f op R A = .ok result ↔
      _mapreducedim! (γ := γ) ops f op R A = .ok result :=
  Iff.rfl

/-- Exact successful-path decomposition of explicit dimensional initialization. -/
theorem reducedim_explicit_success_iff (ops : Operations)
    {α β γ : Type} (f : ops.Function) (op : ops.Operator)
    (initialValue : β) (A : ops.Input α) (dims : ops.Region)
    (result : ops.Array β) :
    _mapreduce_dim_dims_init (γ := γ) ops f op initialValue A dims = .ok result ↔
      ∃ initial,
        reducedim_initarray ops A dims initialValue = .ok initial ∧
        _mapreducedim! (γ := γ) ops f op initial A = .ok result := by
  constructor
  · intro h
    cases hinit : reducedim_initarray ops A dims initialValue with
    | error error =>
        simp only [_mapreduce_dim_dims_init, hinit, bind, Except.bind,
          reduceCtorEq] at h
    | ok initial =>
        exact ⟨initial, rfl, by
          simpa only [_mapreduce_dim_dims_init, hinit, bind, Except.bind,
            mapreducedim!] using h⟩
  · rintro ⟨initial, hinit, hupdated⟩
    simp only [_mapreduce_dim_dims_init, hinit, bind, Except.bind,
      mapreducedim!, hupdated]

/-- Exact successful-path decomposition of implicit dimensional initialization. -/
theorem reducedim_implicit_success_iff (ops : Operations)
    {α β γ : Type} (f : ops.Function) (op : ops.Operator)
    (A : ops.Input α) (dims : ops.Region) (result : ops.Array β) :
    _mapreduce_dim_dims_implicit (γ := γ) ops f op A dims = .ok result ↔
      ∃ initial,
        reducedim_init_dispatch (γ := γ) ops f op A dims = .ok initial ∧
        _mapreducedim! (γ := γ) ops f op initial A = .ok result := by
  constructor
  · intro h
    cases hinit : reducedim_init_dispatch (β := β) (γ := γ) ops f op A dims with
    | error error =>
        simp only [_mapreduce_dim_dims_implicit, hinit, bind, Except.bind,
          reduceCtorEq] at h
    | ok initial =>
        exact ⟨initial, rfl, by
          simpa only [_mapreduce_dim_dims_implicit, hinit, bind, Except.bind,
            mapreducedim!] using h⟩
  · rintro ⟨initial, hinit, hupdated⟩
    simp only [_mapreduce_dim_dims_implicit, hinit, bind, Except.bind,
      mapreducedim!, hupdated]

/-- The two axis reducers agree when every source axis is nonempty.
This isolates the extra condition needed to transfer ordinary reduced-shape
lemmas to the find-reduction allocation path. -/
theorem reducedim_nonempty_axes_loops_agree (ops : Operations)
    (region : ops.Region) (axes : List ops.Axis) (dim : Nat)
    (hne : ∀ axis, axis ∈ axes → ops.axisEmpty axis = false) :
    reducedIndicesLoop0 ops region dim axes =
      reducedIndicesLoop ops region dim axes := by
  induction axes generalizing dim with
  | nil => rfl
  | cons axis axes ih =>
      have ha : ops.axisEmpty axis = false := hne axis (by simp only [List.mem_cons_self])
      have ht : ∀ item, item ∈ axes → ops.axisEmpty item = false := by
        intro item hitem
        exact hne item (List.mem_cons_of_mem axis hitem)
      simp only [reducedIndicesLoop0, reducedIndicesLoop, ha,
        Bool.not_false, Bool.and_true, ih (dim + 1) ht]

/-- Input-level consequence of nonempty-axis agreement. -/
theorem reducedim_nonempty_input_axes_agree (ops : Operations)
    {α : Type} (A : ops.Input α) (region : ops.Region) (axes : List ops.Axis)
    (haxes : ops.axesInput A = .ok axes)
    (hne : ∀ axis, axis ∈ axes → ops.axisEmpty axis = false) :
    reduced_indices0_input ops A region = reduced_indices_input ops A region := by
  simp only [reduced_indices0_input, reduced_indices_input, haxes,
    bind, Except.bind, reduced_indices0_axes, reduced_indices_axes,
    reducedim_nonempty_axes_loops_agree ops region axes 0 hne]

end JuliaLean.Derived.Topic8.Group11


namespace JuliaLean.Derived.Topic8.Group12

open JuliaLean JuliaLean.base.reducedim JuliaLean.Proofs.base.reducedim

/-- Invalid dimensions fail before the axis-reduction loop. -/
theorem reducedim_invalidRegionAxes (ops : Operations) (axes : List ops.Axis)
    (region : ops.Region) (failure : JuliaLean.base.abstractarray.ArrayError)
    (h : check_valid_region ops region = .error failure) :
    reduced_indices_axes ops axes region = .error failure := by
  simp only [reduced_indices_axes, h, bind, Except.bind]

/-- The input wrapper preserves the dimension-validation error after reading axes. -/
theorem reducedim_invalidRegionInput (ops : Operations) {α : Type}
    (A : ops.Input α) (region : ops.Region) (axes : List ops.Axis)
    (failure : JuliaLean.base.abstractarray.ArrayError)
    (ha : ops.axesInput A = .ok axes)
    (hv : check_valid_region ops region = .error failure) :
    reduced_indices_input ops A region = .error failure := by
  simp only [reduced_indices_input, ha, bind, Except.bind,
    reduced_indices_axes, hv]

/-- A failed reduced-axis computation precedes every min/max seed operation. -/
theorem reducedim_minMaxIndicesFailure (ops : Operations) {α β : Type}
    (isMax : Bool) (f : ops.Function) (A : ops.Input α) (region : ops.Region)
    (failure : JuliaLean.base.abstractarray.ArrayError)
    (h : reduced_indices_input ops A region = .error failure) :
    reducedimInitMinMax (β := β) ops isMax f A region = .error failure := by
  simp only [reducedimInitMinMax, h, bind, Except.bind]

/-- A selected empty slice fails when the empty-reduction callback raises an error. -/
theorem reducedim_minMaxEmptyFailure (ops : Operations) {α β : Type}
    (isMax : Bool) (f : ops.Function) (A : ops.Input α) (region : ops.Region)
    (axes : List ops.Axis) (failure : JuliaLean.base.abstractarray.ArrayError)
    (ha : reduced_indices_input ops A region = .ok axes)
    (he : hasEmptyRegionAxis ops A (ops.regionItems region) = .ok true)
    (hf : ops.emptyReduce (α := Unit) = .error failure) :
    reducedimInitMinMax (β := β) ops isMax f A region = .error failure := by
  simp only [reducedimInitMinMax, ha, he, hf, bind, Except.bind,
    ite_true]

/-- A nonnumeric unordered first-slice seed is retained if the slice is all unordered. -/
theorem reducedim_allUnorderedSeed (ops : Operations) {α β : Type}
    (isMax : Bool) (f : ops.Function) (A slice : ops.Input α)
    (region : ops.Region) (axes : List ops.Axis) (seed : β) (promoted : TypeTag)
    (ha : reduced_indices_input ops A region = .ok axes)
    (he : hasEmptyRegionAxis ops A (ops.regionItems region) = .ok false)
    (hv : ops.view A axes = .ok slice)
    (hn : ops.isEmptyInput slice = .ok false)
    (hs : mapreduceNoInit ops f (if isMax then ops.minimum else ops.maximum) slice =
      .ok seed)
    (hp : promote_union ops (ops.elementType A) = .ok promoted)
    (hnum : ops.isNumber seed = false)
    (hu : ops.isUnordered seed = true)
    (hm : ops.machineNumericType (ops.nonmissingType
      (if ops.isInstance seed (realtype ops f promoted) then realtype ops f promoted
       else ops.valueTypeOf seed)) = false)
    (hall : ops.allUnordered slice = .ok true) :
    reducedimInitMinMax ops isMax f A region =
      reducedim_initarray_type ops A region seed
        (if ops.isInstance seed (realtype ops f promoted) then realtype ops f promoted
         else ops.valueTypeOf seed) := by
  simp only [reducedimInitMinMax, ha, he, hv, hn, hs, hp, hnum, hu, hm, hall,
    bind, Except.bind, pure, Except.pure, Bool.false_and, Bool.false_eq_true,
    ite_false, ite_true]

/-- A min/max first-slice view failure propagates through initialization. -/
theorem reducedim_mapfirstViewFailure (ops : Operations) {α β : Type}
    (f : ops.Function) (R : ops.Array β) (A : ops.Input α)
    (outputAxes inputAxes sliceAxes : List ops.Axis) (length : I64)
    (failure : JuliaLean.base.abstractarray.ArrayError)
    (hc : check_reducedims ops R A = .ok length)
    (hr : ops.axesArray R = .ok outputAxes)
    (ha : ops.axesInput A = .ok inputAxes)
    (hs : firstReducedSlice ops outputAxes inputAxes = .ok sliceAxes)
    (hv : ops.view A sliceAxes = .error failure) :
    mapfirst! ops f R A = .error failure := by
  simp only [mapfirst!, hc, hr, ha, hs, hv, bind, Except.bind]

/-- The min/max initializer exposes exactly the first-slice error. -/
theorem reducedim_initMinMaxFailure (ops : Operations) {α β : Type}
    (f : ops.Function) (R : ops.Array β) (A : ops.Input α)
    (failure : JuliaLean.base.abstractarray.ArrayError)
    (h : mapfirst! ops f R A = .error failure) :
    initarray_minmax (F := ops.Function) ops R f A true = .error failure := by
  simp only [initarray_minmax, ite_true, h]

/-- Successful validation supplies both integer typing and a positive converted dimension. -/
theorem reducedim_validRegionLoopMember (ops : Operations)
    (dimensions : List ops.Dimension)
    (h : checkValidRegionLoop ops dimensions = .ok ()) :
    ∀ dimension ∈ dimensions, ops.isInteger dimension = true ∧
      ∃ value, ops.toInt dimension = .ok value ∧ value.val ≥ 1 := by
  induction dimensions with
  | nil =>
      intro dimension hmem
      cases hmem
  | cons d ds ih =>
      cases hint : ops.isInteger d with
      | false =>
          simp only [checkValidRegionLoop, hint, Bool.not_false,             ite_true, bind, Except.bind, reduceCtorEq] at h
      | true =>
          cases hval : ops.toInt d with
          | error failure =>
              simp only [checkValidRegionLoop, hint, Bool.not_true,
                Bool.false_eq_true, ite_false, hval, bind, Except.bind,
                reduceCtorEq] at h
          | ok value =>
              by_cases hbad : value.val < 1
              · simp only [checkValidRegionLoop, hint, Bool.not_true,
                  Bool.false_eq_true, ite_false, hval, bind, Except.bind,
                  hbad, ite_true, reduceCtorEq] at h
              · have htail : checkValidRegionLoop ops ds = .ok () := by
                  simpa only [checkValidRegionLoop, hint, Bool.not_true,
                    Bool.false_eq_true, ite_false, hval, bind, Except.bind,
                    hbad] using h
                intro dimension hmem
                rcases List.mem_cons.mp hmem with hd | ht
                · subst dimension
                  exact ⟨hint, value, hval, by omega⟩
                · exact ih htail dimension ht

/-- The positive-dimension consequence holds for every operation interface. -/
theorem reducedim_validRegionApplied (ops : Operations) : ValidRegionExact ops := by
  intro region h dimensions hdim dimension hmem _
  subst dimensions
  exact (reducedim_validRegionLoopMember ops (ops.regionItems region) h dimension hmem).2

/-- The maximum wrapper propagates a first-slice initialization failure. -/
theorem reducedim_maximumFirstSliceFailure (ops : Operations) {α β γ : Type}
    (f : ops.Function) (R : ops.Array β) (A : ops.Input α)
    (failure : JuliaLean.base.abstractarray.ArrayError)
    (hk : ops.operatorKind ops.maximum = "max")
    (hf : mapfirst! ops f R A = .error failure) :
    maximumInPlace (γ := γ) ops f R A true = .error failure := by
  simp only [maximumInPlace, initarray!, hk, initarray_minmax,     ite_true, hf, bind, Except.bind]

/-- The minimum wrapper propagates a first-slice initialization failure. -/
theorem reducedim_minimumFirstSliceFailure (ops : Operations) {α β γ : Type}
    (f : ops.Function) (R : ops.Array β) (A : ops.Input α)
    (failure : JuliaLean.base.abstractarray.ArrayError)
    (hk : ops.operatorKind ops.minimum = "min")
    (hf : mapfirst! ops f R A = .error failure) :
    minimumInPlace (γ := γ) ops f R A true = .error failure := by
  simp only [minimumInPlace, initarray!, hk, initarray_minmax,     ite_true, hf, bind, Except.bind]

/-- The extrema wrapper propagates a failure for its mapped first-slice initializer. -/
theorem reducedim_extremaFirstSliceFailure (ops : Operations) {α β γ : Type}
    (f : ops.Function) (R : ops.Array β) (A : ops.Input α)
    (failure : JuliaLean.base.abstractarray.ArrayError)
    (hk : ops.operatorKind ops.extremaRF = "extrema")
    (hf : mapfirst! ops (ops.makeExtremaMap f) R A = .error failure) :
    extremaInPlace (γ := γ) ops f R A true = .error failure := by
  simp only [extremaInPlace, initarray!, hk, initarray_minmax,     ite_true, hf, bind, Except.bind]

/-- This explicit shape/view law is a sufficient source-dependent obligation
for the in-place selected-empty-slice claim. -/
def EmptySliceFirstMapFails (ops : Operations) : Prop :=
  ∀ {α β : Type} (f : ops.Function) (R : ops.Array β) (A : ops.Input α)
      outputAxes region reducedAxes,
    ops.axesArray R = .ok outputAxes →
    reduced_indices_input ops A region = .ok reducedAxes →
    ops.axesEqual outputAxes reducedAxes = true →
    hasEmptyRegionAxis ops A (ops.regionItems region) = .ok true →
    ∃ failure, mapfirst! ops f R A = .error failure

/-- The full applied empty-slice error claim follows from the first-slice law
and faithful operator dispatch, with no change to the property. -/
theorem reducedim_inPlaceEmptyClaim_of_firstMap (ops : Operations)
    (hkmax : ops.operatorKind ops.maximum = "max")
    (hkmin : ops.operatorKind ops.minimum = "min")
    (hkextrema : ops.operatorKind ops.extremaRF = "extrema")
    (hfirst : EmptySliceFirstMapFails ops) :
    InPlaceMaxMinEmptySliceErrorClaim ops := by
  intro α β γ f R A outputAxes region reducedAxes hr ha heq hempty
  obtain ⟨failure, hf⟩ := hfirst f R A outputAxes region reducedAxes hr ha heq hempty
  obtain ⟨mappedFailure, hmapped⟩ := hfirst (ops.makeExtremaMap f)
    R A outputAxes region reducedAxes hr ha heq hempty
  exact ⟨⟨failure, reducedim_maximumFirstSliceFailure (γ := γ) ops f R A
      failure hkmax hf⟩,
    ⟨failure, reducedim_minimumFirstSliceFailure (γ := γ) ops f R A
      failure hkmin hf⟩,
    ⟨mappedFailure, reducedim_extremaFirstSliceFailure (γ := γ) ops f R A
      mappedFailure hkextrema hmapped⟩⟩

/-- A failed extremal replacement of an unordered seed propagates from the
initializer. This is the branch exercised by the all-Missing Julia example. -/
theorem reducedim_unorderedExtremeFailure (ops : Operations) {α β : Type}
    (isMax : Bool) (f : ops.Function) (A slice : ops.Input α)
    (region : ops.Region) (axes : List ops.Axis) (seed : β) (promoted : TypeTag)
    (failure : JuliaLean.base.abstractarray.ArrayError)
    (ha : reduced_indices_input ops A region = .ok axes)
    (he : hasEmptyRegionAxis ops A (ops.regionItems region) = .ok false)
    (hv : ops.view A axes = .ok slice)
    (hn : ops.isEmptyInput slice = .ok false)
    (hs : mapreduceNoInit ops f (if isMax then ops.minimum else ops.maximum) slice =
      .ok seed)
    (hp : promote_union ops (ops.elementType A) = .ok promoted)
    (hnum : ops.isNumber seed = false)
    (hu : ops.isUnordered seed = true)
    (hm : ops.machineNumericType (ops.nonmissingType
      (if ops.isInstance seed (realtype ops f promoted) then realtype ops f promoted
       else ops.valueTypeOf seed)) = true)
    (hf : ops.typeExtreme (α := β) (ops.nonmissingType
      (if ops.isInstance seed (realtype ops f promoted) then realtype ops f promoted
       else ops.valueTypeOf seed)) (!isMax) = .error failure) :
    reducedimInitMinMax (β := β) ops isMax f A region = .error failure := by
  simp only [reducedimInitMinMax, ha, he, hv, hn, hs, hp, hnum, hu, hm, hf,
    bind, Except.bind, pure, Except.pure, Bool.false_and, Bool.false_eq_true,
    ite_false, ite_true]

/-- A constructible witness still needs failure for every permitted result type
before it can negate the applied all-missing family. -/
theorem reducedim_allMissing_obstruction (ops : Operations) {α : Type}
    (A : ops.Input α) (dims : ops.Region)
    (hn : ops.isEmptyInput A = .ok false)
    (hd : ops.isColon dims = false)
    (hm : AllInputMissing ops A)
    (hf : ∀ (β : Type), ∃ failure,
      maximum (β := β) ops A dims .implicit = .error failure) :
    ¬ MaxMinAllMissingValues ops := by
  intro h
  obtain ⟨βmax, Rmax, βmin, Rmin, hmax, _⟩ := h A dims hn hd hm
  obtain ⟨failure, hfail⟩ := hf βmax
  rw [hfail] at hmax
  cases hmax

end JuliaLean.Derived.Topic8.Group12

namespace JuliaLean.Derived.Topic8.Group12

open JuliaLean JuliaLean.base.reducedim JuliaLean.Proofs.base.reducedim

/-- Disabling value initialization still initializes the index buffer. -/
theorem findmin_false_dispatch (ops : Operations) {α : Type}
    (Rval : ops.Array α) (Rind zeroed : ops.Array ops.Index) (A : ops.Input α)
    (empty : Bool) (zeroIndex : ops.Index)
    (hempty : ops.isEmptyInput A = .ok empty)
    (hzero : ops.indexZero A = .ok zeroIndex)
    (hfill : ops.fill Rind zeroIndex = .ok zeroed) :
    findminInPlace ops Rval Rind A false =
      findminmax! ops ops.identity ops.greater Rval zeroed A := by
  simp only [findminInPlace, hempty, hzero, hfill, bind, Except.bind,
    pure, Except.pure, Bool.false_and, Bool.false_eq_true, ite_false]

/-- The maximum wrapper also resets its index buffer when value init is false. -/
theorem findmax_false_dispatch (ops : Operations) {α : Type}
    (Rval : ops.Array α) (Rind zeroed : ops.Array ops.Index) (A : ops.Input α)
    (empty : Bool) (zeroIndex : ops.Index)
    (hempty : ops.isEmptyInput A = .ok empty)
    (hzero : ops.indexZero A = .ok zeroIndex)
    (hfill : ops.fill Rind zeroIndex = .ok zeroed) :
    findmaxInPlace ops Rval Rind A false =
      findminmax! ops ops.identity ops.less Rval zeroed A := by
  simp only [findmaxInPlace, hempty, hzero, hfill, bind, Except.bind,
    pure, Except.pure, Bool.false_and, Bool.false_eq_true, ite_false]

/-- A zero index causes the first-axis kernel to replace the old value,
regardless of the successful comparison's Boolean answer. -/
theorem find_axis_first_zero_replaces (ops : Operations) {α β : Type}
    (f : ops.Function) (op : ops.Operator) (zeroIndex index key i : ops.Index)
    (A : ops.Input α) (outer remaining rest : List ops.Index)
    (initial mapped : β) (input : α) (comparison : Bool)
    (hget : ops.getInput A (i :: outer) = .ok input)
    (hmap : ops.applyFunction (F := ops.Function) (α := α) (β := β) f input =
      .ok mapped)
    (hindex : ops.indexEqual index zeroIndex = true)
    (hcompare : ops.applyPredicate (O := ops.Operator) (A := β) (B := β)
      op initial mapped = .ok comparison) :
    findMinMaxAxisFirst ops f op zeroIndex A outer (key :: remaining) (i :: rest)
      initial index =
    findMinMaxAxisFirst ops f op zeroIndex A outer remaining rest mapped key := by
  rw [findMinMaxAxisFirst]
  simp only [hget, hmap, hindex, hcompare, bind, Except.bind,
    Bool.true_or, ite_true]

/-- A singleton slice with a reset index returns its mapped input, not an old bound. -/
theorem find_axis_first_singleton_zero (ops : Operations) {α β : Type}
    (f : ops.Function) (op : ops.Operator) (zeroIndex index key i : ops.Index)
    (A : ops.Input α) (outer remaining : List ops.Index)
    (initial mapped : β) (input : α) (comparison : Bool)
    (hget : ops.getInput A (i :: outer) = .ok input)
    (hmap : ops.applyFunction (F := ops.Function) (α := α) (β := β) f input =
      .ok mapped)
    (hindex : ops.indexEqual index zeroIndex = true)
    (hcompare : ops.applyPredicate (O := ops.Operator) (A := β) (B := β)
      op initial mapped = .ok comparison) :
    findMinMaxAxisFirst ops f op zeroIndex A outer (key :: remaining) [i]
      initial index = .ok (mapped, key, remaining) := by
  rw [find_axis_first_zero_replaces ops f op zeroIndex index key i A outer
    remaining [] initial mapped input comparison hget hmap hindex hcompare]
  simp only [findMinMaxAxisFirst, pure, Except.pure]

/-- Returning the same pure array forces the before/after reads to agree. -/
theorem find_same_array_same_read (ops : Operations) {α : Type}
    (before after : ops.Array α) (coordinate : List ops.Index) (initial result : α)
    (harray : after = before)
    (hbefore : ops.getArray before coordinate = .ok initial)
    (hafter : ops.getArray after coordinate = .ok result) : result = initial := by
  rw [harray, hbefore] at hafter
  exact (Except.ok.inj hafter).symm

/-- The bound clause follows formally from array-value equality and irreflexive
comparisons; this exposes the additional laws absent from the family. -/
theorem find_init_false_bound_of_return_identity (ops : Operations)
    (hreturns : FindInPlaceReturnsArrays ops)
    (hgreater : ∀ {α : Type} (x : α),
      ops.applyPredicate (O := ops.Operator) (A := α) (B := α)
        ops.greater x x = .ok false)
    (hless : ∀ {α : Type} (x : α),
      ops.applyPredicate (O := ops.Operator) (A := α) (B := α)
        ops.less x x = .ok false) :
    FindInPlaceInitFalsePreservesExtremum ops := by
  constructor
  · intro α Rval Rind A values indices coordinate initial result hfind hbefore hafter
    have harray := (hreturns.1 Rval Rind A false values indices hfind).1
    have hread := find_same_array_same_read ops Rval values coordinate initial result
      harray hbefore hafter
    rw [hread]
    exact hgreater initial
  · intro α Rval Rind A values indices coordinate initial result hfind hbefore hafter
    have harray := (hreturns.2 Rval Rind A false values indices hfind).1
    have hread := find_same_array_same_read ops Rval values coordinate initial result
      harray hbefore hafter
    rw [hread]
    exact hless initial

/-- Every applied full contract already includes the identity-map contract. -/
theorem find_identity_contract_of_full (ops : Operations)
    (h : FindReductionContract ops) : FindIdentityContract ops := by
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- A successful first-axis pass preserves any value/index invariant that holds
initially and for the mapped inputs paired with the traversed keys. -/
theorem find_axis_first_invariant (ops : Operations) {α β : Type}
    (f : ops.Function) (op : ops.Operator) (zeroIndex : ops.Index)
    (A : ops.Input α) (outer : List ops.Index) (P : β → ops.Index → Prop)
    (axis keys : List ops.Index) (initial : β) (initialIndex : ops.Index)
    (value : β) (index : ops.Index) (remaining : List ops.Index)
    (hlen : axis.length ≤ keys.length)
    (hinitial : P initial initialIndex)
    (hmapped : ∀ i key input mapped,
      (i, key) ∈ axis.zip keys →
      ops.getInput A (i :: outer) = .ok input →
      ops.applyFunction (F := ops.Function) (α := α) (β := β) f input = .ok mapped →
      P mapped key)
    (hresult : findMinMaxAxisFirst ops f op zeroIndex A outer keys axis
      initial initialIndex = .ok (value, index, remaining)) : P value index := by
  induction axis generalizing keys initial initialIndex with
  | nil =>
      simp only [findMinMaxAxisFirst, pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at hresult
      rcases hresult with ⟨hvalue, hindex, hkeys⟩
      rw [← hvalue, ← hindex]
      exact hinitial
  | cons i rest ih =>
      cases keys with
      | nil =>
          simp only [List.length_cons, List.length_nil] at hlen
          omega
      | cons key tail =>
          have htail : rest.length ≤ tail.length := by
            simp only [List.length_cons] at hlen
            omega
          have htailMapped : ∀ j k input mapped,
              (j, k) ∈ rest.zip tail →
              ops.getInput A (j :: outer) = .ok input →
              ops.applyFunction (F := ops.Function) (α := α) (β := β) f input =
                .ok mapped → P mapped k := by
            intro j k input mapped hmem hget hmap
            exact hmapped j k input mapped (List.mem_cons_of_mem (i, key) hmem)
              hget hmap
          rw [findMinMaxAxisFirst] at hresult
          cases hget : ops.getInput A (i :: outer) with
          | error failure =>
              simp only [hget, bind, Except.bind,
                reduceCtorEq] at hresult
          | ok input =>
              cases hmap : ops.applyFunction (F := ops.Function) (α := α)
                  (β := β) f input with
              | error failure =>
                  simp only [hget, hmap, bind, Except.bind,
                    reduceCtorEq] at hresult
              | ok mapped =>
                  cases hcompare : ops.applyPredicate (O := ops.Operator)
                      (A := β) (B := β) op initial mapped with
                  | error failure =>
                      simp only [hget, hmap, hcompare,
                        bind, Except.bind, reduceCtorEq] at hresult
                  | ok comparison =>
                      by_cases hreplace :
                          (ops.indexEqual initialIndex zeroIndex || comparison) = true
                      · have hnew : P mapped key :=
                          hmapped i key input mapped
                            List.mem_cons_self hget hmap
                        have hrec : findMinMaxAxisFirst ops f op zeroIndex A outer
                            tail rest mapped key = .ok (value, index, remaining) := by
                          simpa only [hget, hmap, hcompare,
                            bind, Except.bind, hreplace, ite_true] using hresult
                        exact ih tail mapped key htail hnew htailMapped hrec
                      · have hrec : findMinMaxAxisFirst ops f op zeroIndex A outer
                            tail rest initial initialIndex =
                              .ok (value, index, remaining) := by
                          simpa only [hget, hmap, hcompare,
                            bind, Except.bind, hreplace, Bool.false_eq_true, ite_false] using hresult
                        exact ih tail initial initialIndex htail hinitial htailMapped hrec

/-- Once the first zero-index entry is initialized, a successful nonempty
first-axis pass returns a value and key taken together from a traversed input. -/
theorem find_axis_first_has_source (ops : Operations) {α β : Type}
    (f : ops.Function) (op : ops.Operator) (zeroIndex initialIndex firstKey firstAxis : ops.Index)
    (A : ops.Input α) (outer tail axisTail : List ops.Index)
    (initial firstMapped value : β) (firstInput : α) (comparison : Bool)
    (index : ops.Index) (remaining : List ops.Index)
    (hlen : axisTail.length ≤ tail.length)
    (hget : ops.getInput A (firstAxis :: outer) = .ok firstInput)
    (hmap : ops.applyFunction (F := ops.Function) (α := α) (β := β) f firstInput =
      .ok firstMapped)
    (hindex : ops.indexEqual initialIndex zeroIndex = true)
    (hcompare : ops.applyPredicate (O := ops.Operator) (A := β) (B := β)
      op initial firstMapped = .ok comparison)
    (hresult : findMinMaxAxisFirst ops f op zeroIndex A outer
      (firstKey :: tail) (firstAxis :: axisTail) initial initialIndex =
        .ok (value, index, remaining)) :
    ∃ i input,
      (i, index) ∈ (firstAxis :: axisTail).zip (firstKey :: tail) ∧
      ops.getInput A (i :: outer) = .ok input ∧
      ops.applyFunction (F := ops.Function) (α := α) (β := β) f input = .ok value := by
  let P : β → ops.Index → Prop := fun result key =>
    ∃ i input,
      (i, key) ∈ (firstAxis :: axisTail).zip (firstKey :: tail) ∧
      ops.getInput A (i :: outer) = .ok input ∧
      ops.applyFunction (F := ops.Function) (α := α) (β := β) f input = .ok result
  have hstart : P firstMapped firstKey :=
    ⟨firstAxis, firstInput,
      List.mem_cons_self, hget, hmap⟩
  have hnext : findMinMaxAxisFirst ops f op zeroIndex A outer tail axisTail
      firstMapped firstKey = .ok (value, index, remaining) := by
    rw [find_axis_first_zero_replaces ops f op zeroIndex initialIndex firstKey firstAxis
      A outer tail axisTail initial firstMapped firstInput comparison
      hget hmap hindex hcompare] at hresult
    exact hresult
  exact find_axis_first_invariant ops f op zeroIndex A outer P axisTail tail
    firstMapped firstKey value index remaining hlen hstart
    (by
      intro i key input mapped hmem hread hfun
      exact ⟨i, input, List.mem_cons_of_mem (firstAxis, firstKey) hmem, hread, hfun⟩)
    hnext

/-- The two reduced-axis loops agree when every input axis is nonempty. -/
theorem find_reduced_axis_loops_nonempty (ops : Operations)
    (region : ops.Region) (dim : Nat) (axes : List ops.Axis)
    (hnonempty : ∀ axis, axis ∈ axes → ops.axisEmpty axis = false) :
    reducedIndicesLoop0 ops region dim axes = reducedIndicesLoop ops region dim axes := by
  induction axes generalizing dim with
  | nil => rfl
  | cons axis rest ih =>
      have hhead : ops.axisEmpty axis = false :=
        hnonempty axis List.mem_cons_self
      have hrest : ∀ a, a ∈ rest → ops.axisEmpty a = false :=
        fun a ha => hnonempty a (List.mem_cons_of_mem axis ha)
      simp only [reducedIndicesLoop0, reducedIndicesLoop, hhead,
        Bool.not_false, Bool.and_true, ih (dim + 1) hrest]

/-- On nonempty input axes, the find allocation shape equals the ordinary
reduction shape, including any shared region-validation failure. -/
theorem find_reduced_axes_nonempty (ops : Operations)
    (region : ops.Region) (axes : List ops.Axis)
    (hnonempty : ∀ axis, axis ∈ axes → ops.axisEmpty axis = false) :
    reduced_indices0_axes ops axes region = reduced_indices_axes ops axes region := by
  simp only [reduced_indices0_axes, reduced_indices_axes,
    find_reduced_axis_loops_nonempty ops region 0 axes hnonempty]

end JuliaLean.Derived.Topic8.Group12

namespace JuliaLean.Derived.Topic8.Group12

open JuliaLean JuliaLean.base.reducedim JuliaLean.Proofs.base.reducedim

/-- With a recognized colon, counting dispatches to its scalar callback. -/
theorem countColon_dispatch (ops : Operations) {α β : Type}
    (f : ops.Function) (A : ops.Input α) (initial : β)
    (hcolon : ops.isColon ops.colonRegion = true) :
    count_function ops f A ops.colonRegion initial =
      (ops.simpleCount f A initial).map ReducedResult.scalar := by
  cases hcount : ops.simpleCount f A initial with
  | error e =>
      simp only [count_function, _count, hcolon, Bool.true_eq, ite_true,
        _count_colon, hcount, bind, Except.bind, Except.map]
  | ok value =>
      simp only [count_function, _count, hcolon, Bool.true_eq, ite_true,
        _count_colon, hcount, bind, Except.bind, pure, Except.pure, Except.map]

/-- The scalar contract is exactly the missing success law for `simpleCount`. -/
theorem countColonExact_iff_callback (ops : Operations)
    (hcolon : ops.isColon ops.colonRegion = true) :
    CountColonExact ops ↔
      (∀ {α β : Type} (f : ops.Function) (A : ops.Input α)
        (initial expected : β),
        countExpected ops f A initial = .ok expected →
        ops.simpleCount f A initial = .ok expected) := by
  constructor
  · intro h α β f A initial expected hexpected
    have hresult := h f A initial expected hexpected
    rw [countColon_dispatch ops f A initial hcolon] at hresult
    cases hcount : ops.simpleCount f A initial with
    | error e =>
        simp only [hcount, Except.map, reduceCtorEq] at hresult
    | ok value =>
        simp only [hcount, Except.map, Except.ok.injEq,
          ReducedResult.scalar.injEq] at hresult
        cases hresult
        rfl
  · intro h α β f A initial expected hexpected
    rw [countColon_dispatch ops f A initial hcolon,
      h f A initial expected hexpected]
    rfl

/-- On dimensional input, count uses the Boolean-map reduction without alteration. -/
theorem countDims_dispatch (ops : Operations) {α β : Type}
    (f : ops.Function) (A : ops.Input α) (dims : ops.Region) (initial : β)
    (hcolon : ops.isColon dims = false) :
    count_function ops f A dims initial =
      mapreduce (γ := Bool) ops (ops.boolFunction f) ops.addSum A dims
        (.explicit initial) := by
  cases hresult : _mapreduce_dim_dims_init (γ := Bool) ops
      (ops.boolFunction f) ops.addSum initial A dims with
  | error e =>
      simp only [count_function, _count, hcolon, Bool.false_eq_true, ite_false,
        _count_dims, mapreduce, hresult, bind, Except.bind]
  | ok R =>
      simp only [count_function, _count, hcolon, Bool.false_eq_true, ite_false,
        _count_dims, mapreduce, hresult, bind, Except.bind, pure, Except.pure]

/-- The dimensional count claim follows from the Boolean-map slice law. -/
theorem countDimsExact_of_slices (ops : Operations)
    (hslices : MapreduceDimsSliceValues ops) : CountDimsExact ops := by
  intro α β f A dims initial R coordinate value hcolon hcount hvalue
  rw [countDims_dispatch ops f A dims initial hcolon] at hcount
  exact hslices (γ := Bool) (ops.boolFunction f) ops.addSum A dims
    (.explicit initial) R coordinate value hcolon hcount hvalue

/-- Counting a concatenated key list factors through the intermediate accumulator. -/
theorem countTrueLoop_append_keys (ops : Operations) {α β : Type}
    (f : ops.Function) (A : ops.Input α) (one : β)
    (first rest : List ops.Index) (initial : β) :
    countTrueLoop ops f A one (first ++ rest) initial =
      (countTrueLoop ops f A one first initial >>= fun middle =>
        countTrueLoop ops f A one rest middle) := by
  induction first generalizing initial with
  | nil => rfl
  | cons key keys ih =>
      simp only [List.cons_append, countTrueLoop]
      cases hget : ops.getInputLinear A key with
      | error e => simp only [hget, bind, Except.bind]
      | ok value =>
          simp only [hget, bind, Except.bind]
          cases hpred : ops.applyFunction (F := ops.Function) (α := α) (β := Bool)
              (ops.boolFunction f) value with
          | error e => simp only [hpred, bind, Except.bind]
          | ok predicate =>
              simp only [hpred, bind, Except.bind]
              cases htruth : ops.toBool predicate with
              | error e => simp only [htruth, bind, Except.bind]
              | ok truth =>
                  cases truth with
                  | false =>
                      simp only [htruth, bind, Except.bind, Bool.false_eq_true, ite_false]
                      exact ih initial
                  | true =>
                      simp only [htruth, bind, Except.bind, Bool.true_eq, ite_true]
                      cases hadd : ops.applyOperator (O := ops.Operator) (A := β) (B := β)
                          ops.addSum initial one with
                      | error e => simp only [hadd, bind, Except.bind]
                      | ok next =>
                          simp only [hadd, bind, Except.bind]
                          exact ih next

/-- Empty index enumeration returns the initial scalar after obtaining its unit. -/
theorem countExpected_empty_keys (ops : Operations) {α β : Type}
    (f : ops.Function) (A : ops.Input α) (initial one : β)
    (hone : ops.oneType (ops.valueTypeOf initial) = .ok one)
    (hkeys : ops.eachIndexInput A = .ok []) :
    countExpected ops f A initial = .ok initial := by
  simp only [countExpected, hone, hkeys, bind, Except.bind, countTrueLoop]

/-- The applied contract follows from the scalar callback, slice and in-place output laws. -/
theorem countReductionContract_of_laws (ops : Operations)
    (hcolon : ops.isColon ops.colonRegion = true)
    (hcallback : ∀ {α β : Type} (f : ops.Function) (A : ops.Input α)
      (initial expected : β),
      countExpected ops f A initial = .ok expected →
      ops.simpleCount f A initial = .ok expected)
    (hslices : MapreduceDimsSliceValues ops)
    (hinplace : InPlaceReductionOutputs ops) : CountReductionContract ops := by
  exact ⟨⟨(countColonExact_iff_callback ops hcolon).mpr hcallback,
      countDimsExact_of_slices ops hslices⟩, hinplace⟩

end JuliaLean.Derived.Topic8.Group12

namespace JuliaLean.Derived.Topic8.Group12

open JuliaLean JuliaLean.base.reducedim JuliaLean.Proofs.base.reducedim

/-- The comparison error propagates at every incumbent index, including a zero
index. This identifies the extra callback in the current model. -/
theorem find_axis_first_comparison_failure (ops : Operations) {α β : Type}
    (f : ops.Function) (op : ops.Operator) (zeroIndex index key i : ops.Index)
    (A : ops.Input α) (outer remaining rest : List ops.Index)
    (initial mapped : β) (input : α)
    (failure : JuliaLean.base.abstractarray.ArrayError)
    (hget : ops.getInput A (i :: outer) = .ok input)
    (hmap : ops.applyFunction (F := ops.Function) (α := α) (β := β) f input =
      .ok mapped)
    (hcompare : ops.applyPredicate (O := ops.Operator) (A := β) (B := β)
      op initial mapped = .error failure) :
    findMinMaxAxisFirst ops f op zeroIndex A outer (key :: remaining) (i :: rest)
      initial index = .error failure := by
  rw [findMinMaxAxisFirst]
  simp only [hget, hmap, hcompare, bind, Except.bind]

/-- Both in-place wrappers evaluate the emptiness callback even with init false. -/
theorem find_inPlace_false_emptiness_failure (ops : Operations) {α : Type}
    (Rval : ops.Array α) (Rind : ops.Array ops.Index) (A : ops.Input α)
    (failure : JuliaLean.base.abstractarray.ArrayError)
    (hempty : ops.isEmptyInput A = .error failure) :
    findminInPlace ops Rval Rind A false = .error failure ∧
      findmaxInPlace ops Rval Rind A false = .error failure := by
  simp only [findminInPlace, findmaxInPlace, hempty, bind, Except.bind,
    and_self]

/-- The allocating model evaluates ordinary reduction axes before its emptiness
test; an error there is propagated even without an empty-input premise. -/
theorem find_allocating_extra_axes_failure (ops : Operations) {α γ : Type}
    (f : ops.Function) (A : ops.Input α) (dims : ops.Region)
    (axes : List ops.Axis) (failure : JuliaLean.base.abstractarray.ArrayError)
    (haxes0 : reduced_indices0_input ops A dims = .ok axes)
    (haxes : reduced_indices_input ops A dims = .error failure) :
    _findmin (γ := γ) ops f A dims = .error failure ∧
      _findmax (γ := γ) ops f A dims = .error failure := by
  simp only [_findmin, _findmax, haxes0, haxes, bind, Except.bind, and_self]

end JuliaLean.Derived.Topic8.Group12

namespace JuliaLean.Derived.Topic8.Group12

open JuliaLean JuliaLean.base.reducedim JuliaLean.Proofs.base.reducedim

/-- With a nonzero incumbent index and nonzero traversal keys, the first-axis
kernel returns an incumbent dominating its initial value and every visited input.
Only local comparison laws and a reflexive, transitive dominance relation are used. -/
theorem find_axis_first_dominates (ops : Operations) {α β : Type}
    (f : ops.Function) (op : ops.Operator) (zeroIndex : ops.Index)
    (A : ops.Input α) (outer : List ops.Index) (dominates : β → β → Prop)
    (hrefl : ∀ x, dominates x x)
    (htrans : ∀ x y z, dominates x y → dominates y z → dominates x z)
    (htrue : ∀ old fresh,
      ops.applyPredicate (O := ops.Operator) (A := β) (B := β) op old fresh = .ok true →
      dominates fresh old)
    (hfalse : ∀ old fresh,
      ops.applyPredicate (O := ops.Operator) (A := β) (B := β) op old fresh = .ok false →
      dominates old fresh)
    (axis keys : List ops.Index) (initial : β) (initialIndex : ops.Index)
    (value : β) (index : ops.Index) (remaining : List ops.Index)
    (hlen : axis.length ≤ keys.length)
    (hindex : ops.indexEqual initialIndex zeroIndex = false)
    (hkeys : ∀ key, key ∈ keys → ops.indexEqual key zeroIndex = false)
    (hresult : findMinMaxAxisFirst ops f op zeroIndex A outer keys axis
      initial initialIndex = .ok (value, index, remaining)) :
    dominates value initial ∧
      ∀ i key input mapped,
        (i, key) ∈ axis.zip keys →
        ops.getInput A (i :: outer) = .ok input →
        ops.applyFunction (F := ops.Function) (α := α) (β := β) f input = .ok mapped →
        dominates value mapped := by
  induction axis generalizing keys initial initialIndex with
  | nil =>
      simp only [findMinMaxAxisFirst, pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at hresult
      rcases hresult with ⟨hvalue, hindexOut, hremaining⟩
      constructor
      · rw [← hvalue]
        exact hrefl initial
      · intro i key input mapped hmem
        cases hmem
  | cons i rest ih =>
      cases keys with
      | nil =>
          simp only [List.length_cons, List.length_nil] at hlen
          omega
      | cons key tail =>
          have htail : rest.length ≤ tail.length := by
            simp only [List.length_cons] at hlen
            omega
          have hkey : ops.indexEqual key zeroIndex = false :=
            hkeys key List.mem_cons_self
          have htailKeys : ∀ k, k ∈ tail → ops.indexEqual k zeroIndex = false :=
            fun k hk => hkeys k (List.mem_cons_of_mem key hk)
          rw [findMinMaxAxisFirst] at hresult
          cases hget : ops.getInput A (i :: outer) with
          | error failure =>
              simp only [hget, bind, Except.bind, reduceCtorEq] at hresult
          | ok input =>
              cases hmap : ops.applyFunction (F := ops.Function) (α := α)
                  (β := β) f input with
              | error failure =>
                  simp only [hget, hmap, bind, Except.bind, reduceCtorEq] at hresult
              | ok mapped =>
                  have hcombine (hfirst : dominates value mapped)
                      (htails : ∀ j k input' candidate,
                        (j, k) ∈ rest.zip tail →
                        ops.getInput A (j :: outer) = .ok input' →
                        ops.applyFunction (F := ops.Function) (α := α) (β := β)
                          f input' = .ok candidate → dominates value candidate) :
                      ∀ j k input' candidate,
                        (j, k) ∈ (i :: rest).zip (key :: tail) →
                        ops.getInput A (j :: outer) = .ok input' →
                        ops.applyFunction (F := ops.Function) (α := α) (β := β)
                          f input' = .ok candidate → dominates value candidate := by
                    intro j k input' candidate hmem hread hfun
                    change (j, k) ∈ (i, key) :: rest.zip tail at hmem
                    rcases List.mem_cons.mp hmem with hpair | htailMem
                    · have hj : j = i := congrArg Prod.fst hpair
                      rw [hj] at hread
                      have hinput : input' = input := Except.ok.inj (hread.symm.trans hget)
                      rw [hinput] at hfun
                      have hcandidate : candidate = mapped :=
                        Except.ok.inj (hfun.symm.trans hmap)
                      rw [hcandidate]
                      exact hfirst
                    · exact htails j k input' candidate htailMem hread hfun
                  cases hcompare : ops.applyPredicate (O := ops.Operator)
                      (A := β) (B := β) op initial mapped with
                  | error failure =>
                      simp only [hget, hmap, hcompare, bind, Except.bind,
                        reduceCtorEq] at hresult
                  | ok comparison =>
                      cases comparison with
                      | false =>
                          have hrec : findMinMaxAxisFirst ops f op zeroIndex A outer
                              tail rest initial initialIndex =
                                .ok (value, index, remaining) := by
                            simpa only [hget, hmap, hcompare, hindex, bind, Except.bind,
                              Bool.false_or, Bool.false_eq_true, ite_false] using hresult
                          have htailResult := ih tail initial initialIndex htail hindex htailKeys hrec
                          constructor
                          · exact htailResult.1
                          · exact hcombine
                              (htrans value initial mapped htailResult.1
                                (hfalse initial mapped hcompare)) htailResult.2
                      | true =>
                          have hrec : findMinMaxAxisFirst ops f op zeroIndex A outer
                              tail rest mapped key = .ok (value, index, remaining) := by
                            simpa only [hget, hmap, hcompare, hindex, bind, Except.bind,
                              Bool.false_or, ite_true] using hresult
                          have htailResult := ih tail mapped key htail hkey htailKeys hrec
                          constructor
                          · exact htrans value mapped initial htailResult.1
                              (htrue initial mapped hcompare)
                          · exact hcombine htailResult.1 htailResult.2

/-- After zero-index initialization of a nonempty first-axis slice, a successful
pass dominates every mapped input in that slice. No bound on the discarded old
value is promised. -/
theorem find_axis_first_zero_dominates (ops : Operations) {α β : Type}
    (f : ops.Function) (op : ops.Operator) (zeroIndex initialIndex firstKey firstAxis : ops.Index)
    (A : ops.Input α) (outer : List ops.Index) (dominates : β → β → Prop)
    (hrefl : ∀ x, dominates x x)
    (htrans : ∀ x y z, dominates x y → dominates y z → dominates x z)
    (htrue : ∀ old fresh,
      ops.applyPredicate (O := ops.Operator) (A := β) (B := β) op old fresh = .ok true →
      dominates fresh old)
    (hfalse : ∀ old fresh,
      ops.applyPredicate (O := ops.Operator) (A := β) (B := β) op old fresh = .ok false →
      dominates old fresh)
    (tail axisTail : List ops.Index) (initial firstMapped value : β)
    (firstInput : α) (comparison : Bool) (index : ops.Index) (remaining : List ops.Index)
    (hlen : axisTail.length ≤ tail.length)
    (hkeys : ∀ key, key ∈ firstKey :: tail → ops.indexEqual key zeroIndex = false)
    (hget : ops.getInput A (firstAxis :: outer) = .ok firstInput)
    (hmap : ops.applyFunction (F := ops.Function) (α := α) (β := β) f firstInput =
      .ok firstMapped)
    (hindex : ops.indexEqual initialIndex zeroIndex = true)
    (hcompare : ops.applyPredicate (O := ops.Operator) (A := β) (B := β)
      op initial firstMapped = .ok comparison)
    (hresult : findMinMaxAxisFirst ops f op zeroIndex A outer
      (firstKey :: tail) (firstAxis :: axisTail) initial initialIndex =
        .ok (value, index, remaining)) :
    ∀ i key input mapped,
      (i, key) ∈ (firstAxis :: axisTail).zip (firstKey :: tail) →
      ops.getInput A (i :: outer) = .ok input →
      ops.applyFunction (F := ops.Function) (α := α) (β := β) f input = .ok mapped →
      dominates value mapped := by
  rw [findMinMaxAxisFirst] at hresult
  have hnext : findMinMaxAxisFirst ops f op zeroIndex A outer tail axisTail
      firstMapped firstKey = .ok (value, index, remaining) := by
    simpa only [hget, hmap, hcompare, hindex, bind, Except.bind,
      Bool.true_or, ite_true] using hresult
  have hfirstKey : ops.indexEqual firstKey zeroIndex = false :=
    hkeys firstKey List.mem_cons_self
  have htailKeys : ∀ key, key ∈ tail → ops.indexEqual key zeroIndex = false :=
    fun key hkey => hkeys key (List.mem_cons_of_mem firstKey hkey)
  have htailResult := find_axis_first_dominates ops f op zeroIndex A outer dominates
    hrefl htrans htrue hfalse axisTail tail firstMapped firstKey value index remaining
    hlen hfirstKey htailKeys hnext
  intro i key input mapped hmem hread hfun
  change (i, key) ∈ (firstAxis, firstKey) :: axisTail.zip tail at hmem
  rcases List.mem_cons.mp hmem with hpair | htailMem
  · have hi : i = firstAxis := congrArg Prod.fst hpair
    rw [hi] at hread
    have hinput : input = firstInput := Except.ok.inj (hread.symm.trans hget)
    rw [hinput] at hfun
    have hmapped : mapped = firstMapped := Except.ok.inj (hfun.symm.trans hmap)
    rw [hmapped]
    exact htailResult.1
  · exact htailResult.2 i key input mapped htailMem hread hfun

end JuliaLean.Derived.Topic8.Group12

namespace JuliaLean.Derived.Topic8.Group12

open JuliaLean JuliaLean.base.reducedim JuliaLean.Proofs.base.reducedim

/-- The count loop adds precisely the number of true predicate outcomes in its
key list. `tally` may encode natural counts in any accumulator type, provided
one successful addition advances that encoding by one. -/
theorem countTrueLoop_tally (ops : Operations) {α β : Type}
    (f : ops.Function) (A : ops.Input α) (one : β)
    (truth : ops.Index → Bool) (tally : Nat → β)
    (hstep : ∀ n : Nat,
      ops.applyOperator (O := ops.Operator) (A := β) (B := β)
        ops.addSum (tally n) one = .ok (tally (n + 1))) :
    ∀ (keys : List ops.Index) (initialCount : Nat),
      (∀ key ∈ keys, ∃ (value : α) (predicate : Bool),
        ops.getInputLinear A key = .ok value ∧
        ops.applyFunction (F := ops.Function) (α := α) (β := Bool)
          (ops.boolFunction f) value = .ok predicate ∧
        ops.toBool predicate = .ok (truth key)) →
      countTrueLoop ops f A one keys (tally initialCount) =
        .ok (tally (initialCount + keys.countP truth)) := by
  intro keys
  induction keys with
  | nil =>
      intro initialCount _
      simp only [countTrueLoop, List.countP_nil, Nat.add_zero]
  | cons key keys ih =>
      intro initialCount hlocal
      obtain ⟨value, predicate, hget, hpredicate, hbool⟩ :=
        hlocal key List.mem_cons_self
      have htail : ∀ next ∈ keys, ∃ (value : α) (predicate : Bool),
          ops.getInputLinear A next = .ok value ∧
          ops.applyFunction (F := ops.Function) (α := α) (β := Bool)
            (ops.boolFunction f) value = .ok predicate ∧
          ops.toBool predicate = .ok (truth next) := by
        intro next hmem
        exact hlocal next (List.mem_cons_of_mem key hmem)
      simp only [countTrueLoop, hget, hpredicate, hbool, bind, Except.bind]
      cases htruth : truth key with
      | false =>
          simpa only [List.countP_cons, htruth, Bool.false_eq_true, ite_false,
            Nat.add_zero] using ih initialCount htail
      | true =>
          have harith : initialCount + 1 + keys.countP truth =
              initialCount + (keys.countP truth + 1) := by omega
          simp only [ite_true, hstep initialCount]
          simpa only [List.countP_cons, htruth, Bool.true_eq, ite_true, harith]
            using ih (initialCount + 1) htail

/-- The scalar expected-count computation returns the encoded initial count
plus the number of true outcomes when unit lookup, index enumeration, and the
per-index operations succeed. -/
theorem countExpected_tally (ops : Operations) {α β : Type}
    (f : ops.Function) (A : ops.Input α) (one : β)
    (truth : ops.Index → Bool) (tally : Nat → β)
    (keys : List ops.Index) (initialCount : Nat)
    (hstep : ∀ n : Nat,
      ops.applyOperator (O := ops.Operator) (A := β) (B := β)
        ops.addSum (tally n) one = .ok (tally (n + 1)))
    (hone : ops.oneType (ops.valueTypeOf (tally initialCount)) = .ok one)
    (hkeys : ops.eachIndexInput A = .ok keys)
    (hlocal : ∀ key ∈ keys, ∃ (value : α) (predicate : Bool),
      ops.getInputLinear A key = .ok value ∧
      ops.applyFunction (F := ops.Function) (α := α) (β := Bool)
        (ops.boolFunction f) value = .ok predicate ∧
      ops.toBool predicate = .ok (truth key)) :
    countExpected ops f A (tally initialCount) =
      .ok (tally (initialCount + keys.countP truth)) := by
  simpa only [countExpected, hone, hkeys, bind, Except.bind]
    using countTrueLoop_tally ops f A one truth tally hstep keys initialCount hlocal

end JuliaLean.Derived.Topic8.Group12

namespace JuliaLean.Proofs.base.reducedim.TopicSectionD

open JuliaLean JuliaLean.base.reducedim JuliaLean.Proofs.base.reducedim

private abbrev I8 := JInt .i8

private def singletonError : JuliaLean.base.abstractarray.ArrayError :=
  .julia (.methodError "unsupported singleton operation")

private noncomputable def singletonCast {α β : Type} (x : α) : Result β := by
  classical
  exact if h : α = β then .ok (cast h x) else .error singletonError

private theorem singletonCast_same {α : Type} (x : α) :
    singletonCast (β := α) x = .ok x := by
  classical
  simp [singletonCast]

private def singletonAbs (x : I8) : I8 :=
  JInt.wrap .i8 (if x.val < 0 then -x.val else x.val)

private noncomputable def singletonApply {F α β : Type} (f : F) (x : α) : Result β := do
  let kind : JuliaLean.base.reduce.MappingIdentity ← singletonCast f
  let value : I8 ← singletonCast x
  let mapped ← match kind with
    | .abs => .ok (singletonAbs value)
    | .abs2 => .ok (JInt.wrap .i8 (value.val * value.val))
    | _ => .ok value
  singletonCast mapped

private noncomputable def singletonOperator {O A B : Type} (op : O)
    (x : A) (y : B) : Result A := do
  let name : String ← singletonCast op
  let left : I8 ← singletonCast x
  let right : I8 ← singletonCast y
  let value ← if name = "max" then
      .ok (if left.val ≤ right.val then right else left)
    else if name = "min" then
      .ok (if left.val ≤ right.val then left else right)
    else .error singletonError
  singletonCast value

private noncomputable def singletonOperatorKind {O : Type} (op : O) : String :=
  match singletonCast (β := String) op with
  | .ok name => name
  | .error _ => "unsupported"

private def singletonCartesian : List Nat → List (List Nat)
  | [] => [[]]
  | length :: rest =>
      (singletonCartesian rest).flatMap fun tail =>
        (List.range length).map fun i => (i + 1) :: tail

private def singletonRead {α : Type} (a : Option α) : Result α :=
  match a with
  | some x => .ok x
  | none => .error singletonError

-- The represented input is an initialized one-element vector. The result is
-- a separately allocated one-element vector, possibly not filled yet.
-- Unsupported operations are not reached by the witness below.
private noncomputable abbrev singletonOps : Operations where
  Input := fun α => α
  Array := Option
  Reshaped := fun α => α
  Axis := Nat
  Dimension := I64
  Region := Option (List I64)
  Index := Nat
  State := Unit
  Function := JuliaLean.base.reduce.MappingIdentity
  Operator := String
  typeName := fun _ => "OneTo{Int64}"
  axisKind := fun _ => .oneTo
  oneForAxis := fun _ => .ok 1
  makeOneTo := fun n => .ok n
  firstIndex := fun _ => .ok 1
  unitRange := fun first last => .ok (last + 1 - first)
  ofType := fun _ axis => .ok axis
  isSlice := fun _ => false
  firstSliceOneTo := fun _ => .ok 1
  sliceIndices := id
  wrapSlice := fun axis => .ok axis
  axisGetRange := fun _ axis => .ok axis
  axesEqual := fun a b => a == b
  renderAxes := fun _ => "(Base.OneTo(1),)"
  axisEqual := fun a b => a == b
  indexEqual := fun a b => a == b
  axisLength := fun n => int (Int.ofNat n)
  axisEmpty := fun n => n == 0
  axisAt := fun axes d => .ok (axes.getD (d.val.toNat - 1) 1)
  axisInputAt := fun _ _ => .ok 1
  axisArrayAt := fun _ _ => .ok 1
  axesInput := fun _ => .ok [1]
  axesArray := fun _ => .ok [1]
  ndimsInput := fun _ => int 1
  ndimsArray := fun _ => int 1
  regionItems := fun region => region.getD []
  isInteger := fun _ => true
  toInt := fun d => .ok d
  showDimension := fun d => toString d.val
  inRegion := fun region d => .ok ((region.getD []).contains d)
  isColon := fun region => region.isNone
  colonRegion := none
  similar := fun _ _ _ => .ok none
  fill := fun _ value => .ok (some value)
  view := fun a _ => .ok a
  mapArray := fun f a => (singletonApply f a).map some
  mapInto := fun f _ a => (singletonApply f a).map some
  isEmptyInput := fun _ => .ok false
  isEmptyArray := fun _ => .ok false
  getInput := fun a _ => .ok a
  getInputLinear := fun a _ => .ok a
  getArray := fun a _ => singletonRead a
  eachIndexInput := fun _ => .ok [1]
  setArray := fun _ value _ => .ok (some value)
  getArrayLinear := fun a _ => singletonRead a
  setArrayLinear := fun _ value _ => .ok (some value)
  axisIndices := fun n => .ok ((List.range n).map fun i => i + 1)
  cartesianIndices := fun axes => .ok (singletonCartesian axes)
  safeTail := List.tail
  shapeIndexer := fun _ => .ok ⟨[], []⟩
  newIndex := fun coordinates _ _ => .ok coordinates
  firstAxis := fun _ => .ok 1
  axes1 := fun _ => .ok 1
  eachIndexArray := fun _ => .ok [1]
  firstLinearIndex := fun _ => .ok 1
  indexZero := fun _ => .ok 0
  indexOne := 1
  indexAdd := fun a b => .ok (a + b)
  indexSub := fun a b => .ok (a - b)
  indexAddLength := fun a b => .ok (a + b.val.toNat)
  hasFastLinearIndex := fun _ => true
  mapreduceImpl := fun _ _ _ _ _ => .error singletonError
  iterate := fun a => .ok (some (a, ()))
  rest := fun _ _ => .ok []
  mapreduceNoInit := fun f _ a => singletonApply f a
  mapMany := fun _ _ _ => .error singletonError
  parent := id
  applyFunction := singletonApply
  applyOperator := singletonOperator
  applyPredicate := fun _ _ _ => .error singletonError
  identity := by constructor
  addSum := "add_sum"
  mulProd := "mul_prod"
  maximum := "max"
  minimum := "min"
  extremaRF := "extrema"
  andAll := "and_all"
  orAny := "or_any"
  bitAnd := "&"
  bitOr := "|"
  sum := fun _ _ => .error singletonError
  makeExtremaMap := id
  less := "isless"
  greater := "isgreater"
  prod := fun _ _ => .error singletonError
  functionKind := id
  operatorKind := singletonOperatorKind
  operatorResultType := fun _ => .named "Int8"
  convertValue := singletonCast
  convertArray := fun a _ =>
    match a with
    | none => .ok none
    | some x => (singletonCast x).map some
  elementType := fun _ => .named "Int8"
  valueType := fun _ => .named "Int8"
  promoteType := fun a b => if a == b then .ok a else .error singletonError
  abstractComplex := fun _ => false
  complexParameter := fun _ => none
  realType := .named "Real"
  applicableZero := fun tag => tag == .named "Int8"
  isAnyType := fun tag => tag == .any
  zeroType := fun _ => singletonCast (JInt.lit .i8 0)
  oneType := fun _ => singletonCast (JInt.lit .i8 1)
  zeroValue := fun _ => singletonCast (JInt.lit .i8 0)
  oneValue := fun _ => singletonCast (JInt.lit .i8 1)
  valueTypeOf := fun _ => .named "Int8"
  isInstance := fun _ tag => tag == .named "Int8"
  isNumber := fun _ => true
  isNaN := fun _ => false
  isUnordered := fun _ => false
  infinity := fun _ _ => .error singletonError
  nonmissingType := id
  machineNumericType := fun tag => tag == .named "Int8"
  typeExtreme := fun _ high => singletonCast (JInt.lit .i8 (if high then 127 else -128))
  allUnordered := fun _ => .ok false
  filterOrdered := fun a => .ok a
  emptyReduce := .error (.julia (.argumentError "reducing over an empty collection"))
  simpleCount := fun _ _ _ => .error singletonError
  anyColon := fun _ _ => .error singletonError
  allColon := fun _ _ => .error singletonError
  boolFunction := id
  iteratorError := .error singletonError
  containsMissing := fun _ => false
  missingType := .named "Missing"
  toBool := fun _ => .error singletonError
  zeroArray := fun _ => singletonCast (JInt.lit .i8 0)
  oneArray := fun _ => singletonCast (JInt.lit .i8 1)
  trueArrayValue := true
  falseArrayValue := false
  promoteOp := fun _ tag => tag
  keysElementType := fun _ => .named "Int64"
  zeroIndexOfType := fun _ => .ok 0
  firstInput := fun a => .ok a
  findInitialType := fun _ _ => .named "Int8"
  isVector := fun _ => true
  indexStyle := fun _ => .linear

private theorem singletonApply_abs (x : I8) :
    singletonApply (β := I8) JuliaLean.base.reduce.MappingIdentity.abs x =
      .ok (singletonAbs x) := by
  simp only [singletonApply, singletonCast_same, bind, Except.bind]

private theorem singletonOperator_max (x y : I8) :
    singletonOperator ("max" : String) x y =
      .ok (if x.val ≤ y.val then y else x) := by
  simp [singletonOperator, singletonCast_same, bind, Except.bind]

private theorem singletonOperatorKind_max :
    singletonOperatorKind ("max" : String) = "max" := by
  simp only [singletonOperatorKind, singletonCast_same]

private theorem singletonAbs_zero : singletonAbs (JInt.lit .i8 0) = JInt.lit .i8 0 := by
  all_goals decide

private theorem singletonAbs_min : singletonAbs (JInt.lit .i8 (-128)) = JInt.lit .i8 (-128) := by
  all_goals decide

private theorem singleton_reducedAxes {α : Type} (a : α) :
    reduced_indices_input singletonOps a (some [int 1]) = .ok [1] := by
  all_goals rfl

private theorem singleton_checkDims {α β : Type} (a : α) (r : Option β) :
    check_reducedims singletonOps r a = .ok (int 1) := by
  change checkReducedimsLoop singletonOps r a 1 1 (int 1) false = _
  rw [checkReducedimsLoop.eq_def]
  change checkReducedimsLoop singletonOps r a 1 2 (int 1) false = _
  rw [checkReducedimsLoop.eq_def] <;> rfl

private theorem singleton_slice {α : Type} (a : α) :
    reductionSlice singletonOps a (some [int 1]) [1] = .ok a := by
  all_goals rfl

private theorem singleton_shape {α β : Type} (a : α) (r : Option β) :
    ReductionOutputAxesExact singletonOps a (some [int 1]) r := by
  intro _ _ inputAxes outputAxes hInput hOutput
  have hInput' : ([1] : List Nat) = inputAxes := Except.ok.inj hInput
  have hOutput' : ([1] : List Nat) = outputAxes := Except.ok.inj hOutput
  subst inputAxes
  subst outputAxes
  exact ⟨fun _ => rfl, fun _ => rfl, True.intro⟩

private theorem singleton_initAbs (a : I8) :
    reducedim_init_absmax (β := I8) singletonOps .abs a (some [int 1]) =
      .ok (some (JInt.lit .i8 0)) := by
  change (do
    let initial ← singletonCast (β := I8) (JInt.lit .i8 0)
    let _ ← singletonApply (β := I8) JuliaLean.base.reduce.MappingIdentity.abs initial
    let seed ← singletonCast (β := I8) (JInt.lit .i8 0)
    reducedim_initarray_type singletonOps a (some [int 1]) seed (.named "Int8")) = _
  simp only [singletonCast_same, singletonApply_abs, singletonAbs_zero, bind, Except.bind]
  simp only [reducedim_initarray_type, singleton_reducedAxes, bind, Except.bind]
  all_goals rfl

private theorem singleton_dispatchAbs (a : I8) :
    reducedim_init_dispatch (γ := I8) (β := I8) singletonOps .abs
      singletonOps.maximum a (some [int 1]) =
        .ok (some (JInt.lit .i8 0)) := by
  have hk : singletonOps.operatorKind singletonOps.maximum = "max" :=
    singletonOperatorKind_max
  unfold reducedim_init_dispatch
  rw [hk]
  change reducedim_init_absmax (β := I8) singletonOps .abs a (some [int 1]) = _
  exact singleton_initAbs a

private theorem singleton_absKernel :
    mapreducedim! (γ := I8) singletonOps .abs singletonOps.maximum
      (some (JInt.lit .i8 0)) (JInt.lit .i8 (-128)) =
        .ok (some (JInt.lit .i8 0)) := by
  unfold mapreducedim! _mapreducedim!
  rw [singleton_checkDims]
  change ([[]] : List (List Nat)).foldlM
      (fun (r : Option I8) (_ : List Nat) => do
        let initial ← singletonRead r
        let value ← ([1] : List Nat).foldlM (fun (current : I8) (_ : Nat) => do
          let mapped ← singletonApply (β := I8)
            JuliaLean.base.reduce.MappingIdentity.abs (JInt.lit .i8 (-128))
          singletonOperator ("max" : String) current mapped) initial
        pure (some value)) (some (JInt.lit .i8 0)) =
      .ok (some (JInt.lit .i8 0))
  simp only [List.foldlM_cons, singletonRead, singletonApply_abs, singletonAbs_min,
    bind, Except.bind, singletonOperator_max] <;> rfl

private theorem singleton_absMaximum :
    maximum_function (β := I8) (γ := I8) singletonOps .abs
      (JInt.lit .i8 (-128)) (some [int 1]) .implicit =
        .ok (.array (some (JInt.lit .i8 0))) := by
  unfold maximum_function _maximum_function mapreduce
  change (do
      let r ← _mapreduce_dim_dims_implicit (γ := I8) (β := I8)
        singletonOps .abs singletonOps.maximum (JInt.lit .i8 (-128)) (some [int 1])
      pure (.array r) : Result (ReducedResult Option I8)) =
      .ok (.array (some (JInt.lit .i8 0)))
  have hr := (JuliaLean.Derived.Topic8.Group11.reducedim_implicit_success_iff
    (γ := I8) singletonOps .abs singletonOps.maximum
    (JInt.lit .i8 (-128)) (some [int 1]) (some (JInt.lit .i8 0))).mpr
    ⟨_, singleton_dispatchAbs _, singleton_absKernel⟩
  rw [hr] <;> rfl

private theorem singleton_absSlice :
    reductionSliceValue (β := I8) (γ := I8) singletonOps .abs
      singletonOps.maximum .implicit (JInt.lit .i8 (-128)) (some [int 1]) [1] =
        .ok (JInt.lit .i8 (-128)) := by
  simp only [reductionSliceValue, singleton_slice, bind, Except.bind,
    _mapreduce_dim_colon_implicit, mapreduceNoInit]
  change singletonApply (β := I8) JuliaLean.base.reduce.MappingIdentity.abs
    (JInt.lit .i8 (-128)) = .ok (JInt.lit .i8 (-128))
  rw [singletonApply_abs, singletonAbs_min]

-- These two values encode the two Float64 zeros, distinguished by sign.
-- Their addition table is closed in this domain under round-to-nearest.
private inductive ReductionZero where
  | positive
  | negative
  deriving DecidableEq

private def reductionZeroAdd : ReductionZero → ReductionZero → ReductionZero
  | .negative, .negative => .negative
  | _, _ => .positive

private noncomputable def reductionZeroOperator {O A B : Type}
    (op : O) (x : A) (y : B) : Result A := do
  let name : String ← singletonCast op
  let left : ReductionZero ← singletonCast x
  let right : ReductionZero ← singletonCast y
  if name = "add_sum" ∨ name = "+" then
    singletonCast (reductionZeroAdd left right)
  else
    .error singletonError

private noncomputable abbrev zeroSingletonOps : Operations :=
  { singletonOps with
    applyFunction := fun _ value => singletonCast value
    applyOperator := reductionZeroOperator
    mapArray := fun _ value => (singletonCast value).map some
    mapInto := fun _ _ value => (singletonCast value).map some
    mapreduceNoInit := fun _ _ value => singletonCast value
    elementType := fun _ => .named "Float64"
    valueType := fun _ => .named "Float64"
    valueTypeOf := fun _ => .named "Float64"
    isInstance := fun _ tag => tag == .named "Float64"
    applicableZero := fun tag => tag == .named "Float64"
    machineNumericType := fun tag => tag == .named "Float64"
    operatorResultType := fun _ => .named "Float64"
    zeroType := fun _ => singletonCast ReductionZero.positive
    zeroValue := fun _ => singletonCast ReductionZero.positive
    zeroArray := fun _ => singletonCast ReductionZero.positive }

private theorem reductionZeroOperator_add (x y : ReductionZero) :
    reductionZeroOperator ("add_sum" : String) x y =
      .ok (reductionZeroAdd x y) := by
  simp [reductionZeroOperator, singletonCast_same, bind, Except.bind]

private theorem zeroSingleton_reducedAxes (a : ReductionZero) :
    reduced_indices_input zeroSingletonOps a (some [int 1]) = .ok [1] := by
  all_goals rfl

private theorem zeroSingleton_checkDims (a : ReductionZero)
    (r : Option ReductionZero) :
    check_reducedims zeroSingletonOps r a = .ok (int 1) := by
  change checkReducedimsLoop zeroSingletonOps r a 1 1 (int 1) false = _
  rw [checkReducedimsLoop.eq_def]
  change checkReducedimsLoop zeroSingletonOps r a 1 2 (int 1) false = _
  rw [checkReducedimsLoop.eq_def] <;> rfl

private theorem zeroSingleton_slice (a : ReductionZero) :
    reductionSlice zeroSingletonOps a (some [int 1]) [1] = .ok a := by
  all_goals rfl

private theorem zeroSingleton_shape (a : ReductionZero)
    (r : Option ReductionZero) :
    ReductionOutputAxesExact zeroSingletonOps a (some [int 1]) r := by
  intro _ _ inputAxes outputAxes hInput hOutput
  have hi : ([1] : List Nat) = inputAxes := Except.ok.inj hInput
  have ho : ([1] : List Nat) = outputAxes := Except.ok.inj hOutput
  subst inputAxes
  subst outputAxes
  exact ⟨fun _ => rfl, fun _ => rfl, True.intro⟩

private theorem zeroSingleton_init (a : ReductionZero) :
    reducedim_init_add_numeric (β := ReductionZero) zeroSingletonOps
      zeroSingletonOps.identity zeroSingletonOps.addSum a (some [int 1]) =
        .ok (some ReductionZero.positive) := by
  change (do
    let initial ← singletonCast (β := ReductionZero) ReductionZero.positive
    let _ ← singletonCast (β := ReductionZero) initial
    let z ← singletonCast (β := ReductionZero) ReductionZero.positive
    let seed ← reductionZeroOperator ("add_sum" : String) z z
    reducedim_initarray zeroSingletonOps a (some [int 1]) seed) = _
  simp only [singletonCast_same, reductionZeroOperator_add, reductionZeroAdd, bind, Except.bind]
  simp only [reducedim_initarray, reducedim_initarray_explicit,
    reducedim_initarray_type, zeroSingleton_reducedAxes, bind, Except.bind]
  all_goals rfl

private theorem zeroSingleton_dispatch (a : ReductionZero) :
    reducedim_init_dispatch (β := ReductionZero) (γ := ReductionZero)
      zeroSingletonOps zeroSingletonOps.identity zeroSingletonOps.addSum a
      (some [int 1]) = .ok (some ReductionZero.positive) := by
  have hk : zeroSingletonOps.operatorKind zeroSingletonOps.addSum = "add_sum" := by
    change singletonOperatorKind ("add_sum" : String) = "add_sum"
    simp only [singletonOperatorKind, singletonCast_same]
  unfold reducedim_init_dispatch
  rw [hk]
  change reducedim_init_add_numeric (β := ReductionZero) zeroSingletonOps
    zeroSingletonOps.identity zeroSingletonOps.addSum a (some [int 1]) = _
  exact zeroSingleton_init a

private theorem zeroSingleton_kernel :
    mapreducedim! (γ := ReductionZero) zeroSingletonOps
      zeroSingletonOps.identity zeroSingletonOps.addSum
      (some ReductionZero.positive) ReductionZero.negative =
        .ok (some ReductionZero.positive) := by
  unfold mapreducedim! _mapreducedim!
  rw [zeroSingleton_checkDims]
  change ([[]] : List (List Nat)).foldlM
      (fun (r : Option ReductionZero) (_ : List Nat) => do
        let initial ← singletonRead r
        let value ← ([1] : List Nat).foldlM
          (fun (current : ReductionZero) (_ : Nat) => do
            let mapped ← singletonCast (β := ReductionZero) ReductionZero.negative
            reductionZeroOperator ("add_sum" : String) current mapped) initial
        pure (some value)) (some ReductionZero.positive) =
      .ok (some ReductionZero.positive)
  simp only [List.foldlM_cons, singletonRead, singletonCast_same, bind, Except.bind,
    reductionZeroOperator_add, reductionZeroAdd] <;> rfl

private theorem zeroSingleton_mapreduce :
    mapreduce (β := ReductionZero) (γ := ReductionZero) zeroSingletonOps
      zeroSingletonOps.identity zeroSingletonOps.addSum ReductionZero.negative
      (some [int 1]) .implicit =
        .ok (.array (some ReductionZero.positive)) := by
  unfold mapreduce
  change (do
      let r ← _mapreduce_dim_dims_implicit (β := ReductionZero)
        (γ := ReductionZero) zeroSingletonOps zeroSingletonOps.identity
        zeroSingletonOps.addSum ReductionZero.negative (some [int 1])
      pure (.array r) : Result (ReducedResult Option ReductionZero)) =
      .ok (.array (some ReductionZero.positive))
  have hr := (JuliaLean.Derived.Topic8.Group11.reducedim_implicit_success_iff
    (γ := ReductionZero) zeroSingletonOps zeroSingletonOps.identity zeroSingletonOps.addSum
    ReductionZero.negative (some [int 1]) (some ReductionZero.positive)).mpr
    ⟨_, zeroSingleton_dispatch _, zeroSingleton_kernel⟩
  rw [hr] <;> rfl

private theorem zeroSingleton_sum :
    sum (β := ReductionZero) zeroSingletonOps ReductionZero.negative
      (some [int 1]) .implicit =
        .ok (.array (some ReductionZero.positive)) := by
  exact zeroSingleton_mapreduce

private theorem zeroSingleton_scalar :
    reductionSliceValue (β := ReductionZero) (γ := ReductionZero)
      zeroSingletonOps zeroSingletonOps.identity zeroSingletonOps.addSum
      .implicit ReductionZero.negative (some [int 1]) [1] =
        .ok ReductionZero.negative := by
  simp only [reductionSliceValue, zeroSingleton_slice, bind, Except.bind,
    _mapreduce_dim_colon_implicit, mapreduceNoInit]
  exact singletonCast_same _

-- The input token is ignored: this instance represents an empty 0-by-0
-- Matrix{Int8}. Every operation reached by the allocating find methods
-- observes that actual shape; no element operation is reached.
private noncomputable abbrev emptyFindOps : Operations :=
  { singletonOps with
    axesInput := fun _ => .ok [0, 0]
    axesArray := fun _ => .ok [0, 0]
    axisInputAt := fun _ d => .ok (if d.val ≤ 2 then 0 else 1)
    axisArrayAt := fun _ d => .ok (if d.val ≤ 2 then 0 else 1)
    ndimsInput := fun _ => int 2
    ndimsArray := fun _ => int 2
    isEmptyInput := fun _ => .ok true
    isEmptyArray := fun _ => .ok true
    similar := fun _ _ _ => .ok none
    fill := fun _ _ => .ok none
    eachIndexInput := fun _ => .ok []
    eachIndexArray := fun _ => .ok []
    iterate := fun _ => .ok none
    rest := fun _ _ => .ok []
    axes1 := fun _ => .ok 0
    keysElementType := fun _ => .named "CartesianIndex{2}"
    isVector := fun _ => false }

private def emptyFindResult : FindResult Option Nat I8 := ⟨none, none⟩

private theorem emptyFind_reduced :
    reduced_indices_input emptyFindOps (JInt.lit .i8 0) (some [int 1]) =
      .ok [1, 0] := by rfl

private theorem emptyFind_reduced0 :
    reduced_indices0_input emptyFindOps (JInt.lit .i8 0) (some [int 1]) =
      .ok [0, 0] := by rfl

private theorem emptyFind_isEmpty :
    emptyFindOps.isEmptyInput (JInt.lit .i8 0) = .ok true := rfl

private theorem emptyFind_product :
    (productAxisLengths emptyFindOps [1, 0]).val = 0 := by decide

private theorem emptyFind_max :
    findmax emptyFindOps (JInt.lit .i8 0) (some [int 1]) =
      .ok emptyFindResult := by
  simp only [findmax, _findmax_identity, _findmax, emptyFind_reduced0, emptyFind_reduced,
    emptyFind_isEmpty, emptyFind_product, bind, Except.bind] <;> rfl

private theorem emptyFind_min :
    findmin emptyFindOps (JInt.lit .i8 0) (some [int 1]) =
      .ok emptyFindResult := by
  simp only [findmin, _findmin_identity, _findmin, emptyFind_reduced0, emptyFind_reduced,
    emptyFind_isEmpty, emptyFind_product, bind, Except.bind] <;> rfl

-- The four values are Int8(1), Int8(2), Int64(1), and Int64(2).
private inductive ExtremeStoredValue where
  | narrowOne
  | narrowTwo
  | wideOne
  | wideTwo
  deriving DecidableEq

private def extremeStoredWide : ExtremeStoredValue → Bool
  | .wideOne | .wideTwo => true
  | _ => false

private def extremeStoredTwo : ExtremeStoredValue → Bool
  | .narrowTwo | .wideTwo => true
  | _ => false

private def extremeStoredMax (x y : ExtremeStoredValue) : ExtremeStoredValue :=
  if extremeStoredWide x || extremeStoredWide y then
    if extremeStoredTwo x || extremeStoredTwo y then .wideTwo else .wideOne
  else
    if extremeStoredTwo x || extremeStoredTwo y then .narrowTwo else .narrowOne

private def extremeStoredNarrow : ExtremeStoredValue → ExtremeStoredValue
  | .narrowOne | .wideOne => .narrowOne
  | .narrowTwo | .wideTwo => .narrowTwo

private noncomputable def extremeStoredType {α : Type} (value : α) : TypeTag :=
  match singletonCast (β := ExtremeStoredValue) value with
  | .ok v => if extremeStoredWide v then .named "Int64" else .named "Int8"
  | .error _ => .named "unsupported"

private noncomputable def extremeStoredOperator {O A B : Type}
    (op : O) (x : A) (y : B) : Result A := do
  let name : String ← singletonCast op
  let left : ExtremeStoredValue ← singletonCast x
  let right : ExtremeStoredValue ← singletonCast y
  if name = "max" then singletonCast (extremeStoredMax left right)
  else .error singletonError

private noncomputable def extremeStoredWrite {α : Type}
    (_a : Option α) (value : α) (_coordinate : List Nat) : Result (Option α) := do
  let value : ExtremeStoredValue ← singletonCast value
  let narrowed : α ← singletonCast (extremeStoredNarrow value)
  pure (some narrowed)

-- The input is a singleton Vector{Int64}; the output is a separately
-- allocated Vector{Int8}, selected by the explicit Int8 initializer.
private noncomputable abbrev extremeStoredOps : Operations :=
  { singletonOps with
    applyFunction := fun _ value => singletonCast value
    applyOperator := extremeStoredOperator
    setArray := extremeStoredWrite
    setArrayLinear := fun a value i => extremeStoredWrite a value [i]
    elementType := fun _ => .named "Int64"
    valueType := extremeStoredType
    valueTypeOf := extremeStoredType }

private theorem extremeStoredOperator_max (x y : ExtremeStoredValue) :
    extremeStoredOperator ("max" : String) x y = .ok (extremeStoredMax x y) := by
  simp [extremeStoredOperator, singletonCast_same, bind, Except.bind]

private theorem extremeStoredWrite_value (a : Option ExtremeStoredValue)
    (value : ExtremeStoredValue) (coordinate : List Nat) :
    extremeStoredWrite a value coordinate = .ok (some (extremeStoredNarrow value)) := by
  simp only [extremeStoredWrite, singletonCast_same, bind, Except.bind]
  all_goals rfl

private theorem extremeStored_initializerType :
    extremeStoredOps.valueTypeOf ExtremeStoredValue.narrowOne = .named "Int8" := by
  change extremeStoredType ExtremeStoredValue.narrowOne = .named "Int8"
  simp only [extremeStoredType, singletonCast_same]
  all_goals rfl

private theorem extremeStored_axes (a : ExtremeStoredValue) :
    reduced_indices_input extremeStoredOps a (some [int 1]) = .ok [1] := by
  all_goals rfl

private theorem extremeStored_checkDims (a : ExtremeStoredValue)
    (r : Option ExtremeStoredValue) :
    check_reducedims extremeStoredOps r a = .ok (int 1) := by
  change checkReducedimsLoop extremeStoredOps r a 1 1 (int 1) false = _
  rw [checkReducedimsLoop.eq_def]
  change checkReducedimsLoop extremeStoredOps r a 1 2 (int 1) false = _
  rw [checkReducedimsLoop.eq_def] <;> rfl

private theorem extremeStored_slice (a : ExtremeStoredValue) :
    reductionSlice extremeStoredOps a (some [int 1]) [1] = .ok a := by
  all_goals rfl

private theorem extremeStored_shape (a : ExtremeStoredValue)
    (r : Option ExtremeStoredValue) :
    ReductionOutputAxesExact extremeStoredOps a (some [int 1]) r := by
  intro _ _ inputAxes outputAxes hi ho
  have hi' : ([1] : List Nat) = inputAxes := Except.ok.inj hi
  have ho' : ([1] : List Nat) = outputAxes := Except.ok.inj ho
  subst inputAxes
  subst outputAxes
  exact ⟨fun _ => rfl, fun _ => rfl, True.intro⟩

private theorem extremeStored_init :
    reducedim_initarray extremeStoredOps ExtremeStoredValue.wideTwo (some [int 1])
      ExtremeStoredValue.narrowOne = .ok (some ExtremeStoredValue.narrowOne) := by
  simp only [reducedim_initarray, extremeStored_initializerType,
    reducedim_initarray_explicit, reducedim_initarray_type, extremeStored_axes,
    bind, Except.bind]
  all_goals rfl

private theorem extremeStored_kernel :
    mapreducedim! (γ := ExtremeStoredValue) extremeStoredOps
      extremeStoredOps.identity extremeStoredOps.maximum
      (some ExtremeStoredValue.narrowOne) ExtremeStoredValue.wideTwo =
        .ok (some ExtremeStoredValue.narrowTwo) := by
  unfold mapreducedim! _mapreducedim!
  rw [extremeStored_checkDims]
  change ([[]] : List (List Nat)).foldlM
      (fun (r : Option ExtremeStoredValue) (_ : List Nat) => do
        let initial ← singletonRead r
        let value ← ([1] : List Nat).foldlM
          (fun (current : ExtremeStoredValue) (_ : Nat) => do
            let mapped ← singletonCast (β := ExtremeStoredValue) ExtremeStoredValue.wideTwo
            extremeStoredOperator ("max" : String) current mapped) initial
        extremeStoredWrite r value [1]) (some ExtremeStoredValue.narrowOne) =
      .ok (some ExtremeStoredValue.narrowTwo)
  simp only [List.foldlM_cons, singletonRead, singletonCast_same, bind, Except.bind,
    extremeStoredOperator_max, extremeStoredWrite_value,
    extremeStoredMax, extremeStoredWide, extremeStoredTwo, extremeStoredNarrow] <;> rfl

private theorem extremeStored_maximum :
    maximum (β := ExtremeStoredValue) extremeStoredOps ExtremeStoredValue.wideTwo
      (some [int 1]) (.explicit ExtremeStoredValue.narrowOne) =
        .ok (.array (some ExtremeStoredValue.narrowTwo)) := by
  unfold maximum _maximum _maximum_function mapreduce
  change (do
      let r ← _mapreduce_dim_dims_init (β := ExtremeStoredValue)
        (γ := ExtremeStoredValue) extremeStoredOps extremeStoredOps.identity
        extremeStoredOps.maximum ExtremeStoredValue.narrowOne
        ExtremeStoredValue.wideTwo (some [int 1])
      pure (.array r) : Result (ReducedResult Option ExtremeStoredValue)) =
      .ok (.array (some ExtremeStoredValue.narrowTwo))
  have hr := (JuliaLean.Derived.Topic8.Group11.reducedim_explicit_success_iff
    (γ := ExtremeStoredValue) extremeStoredOps extremeStoredOps.identity extremeStoredOps.maximum
    ExtremeStoredValue.narrowOne ExtremeStoredValue.wideTwo (some [int 1])
    (some ExtremeStoredValue.narrowTwo)).mpr
    ⟨_, extremeStored_init, extremeStored_kernel⟩
  rw [hr] <;> rfl

private theorem extremeStored_scalar :
    reductionSliceValue (β := ExtremeStoredValue) (γ := ExtremeStoredValue)
      extremeStoredOps extremeStoredOps.identity extremeStoredOps.maximum
      (.explicit ExtremeStoredValue.narrowOne) ExtremeStoredValue.wideTwo
      (some [int 1]) [1] = .ok ExtremeStoredValue.wideTwo := by
  unfold reductionSliceValue
  rw [extremeStored_slice]
  change _mapreduce_dim_colon_init (γ := ExtremeStoredValue) extremeStoredOps
    extremeStoredOps.identity extremeStoredOps.maximum
    ExtremeStoredValue.narrowOne ExtremeStoredValue.wideTwo = _
  unfold _mapreduce_dim_colon_init
  change (do
    let mapped ← singletonCast (β := ExtremeStoredValue) ExtremeStoredValue.wideTwo
    let value ← extremeStoredOperator ("max" : String) ExtremeStoredValue.narrowOne mapped
    foldMappedRest (α := ExtremeStoredValue) (γ := ExtremeStoredValue)
      extremeStoredOps extremeStoredOps.identity extremeStoredOps.maximum value []) = _
  simp only [singletonCast_same, extremeStoredOperator_max, bind, Except.bind,
    extremeStoredMax, extremeStoredWide, extremeStoredTwo, foldMappedRest] <;> rfl

theorem maxMinFunctionDimsExact_refuted : ¬ MaxMinFunctionDimsExact singletonOps := by
  intro claim
  have h := claim.1 (α := I8) (β := I8) (γ := I8) .abs
    (JInt.lit .i8 (-128)) (some [int 1]) .implicit (some (JInt.lit .i8 0))
    singleton_absMaximum (singleton_shape _ _)
  have hs := h [1] (JInt.lit .i8 0) (by rfl)
  rw [singleton_absSlice] at hs
  have he : JInt.lit .i8 (-128) = JInt.lit .i8 0 := Except.ok.inj hs
  have hv := congrArg (fun x : I8 => x.val) he
  change (-128 : Int) = 0 at hv
  omega

theorem generatedReductionContract_refuted : ¬ GeneratedReductionContract singletonOps := by
  intro claim
  rcases claim with ⟨_, _, _, _, _, functions, _⟩
  exact maxMinFunctionDimsExact_refuted functions.2.2.1

theorem sumDimsExact_refuted : ¬ SumDimsExact zeroSingletonOps := by
  intro claim
  have hs := (claim ReductionZero.negative (some [int 1]) .implicit
    (some ReductionZero.positive) zeroSingleton_sum
    (zeroSingleton_shape _ _)).1 [1] ReductionZero.positive (by rfl)
  rw [zeroSingleton_scalar] at hs
  cases hs

theorem mapreduceDimsSliceValues_refuted :
    ¬ MapreduceDimsSliceValues zeroSingletonOps := by
  intro claim
  have hs := claim (α := ReductionZero) (β := ReductionZero)
    (γ := ReductionZero) zeroSingletonOps.identity zeroSingletonOps.addSum
    ReductionZero.negative (some [int 1]) .implicit
    (some ReductionZero.positive) [1] ReductionZero.positive
    rfl zeroSingleton_mapreduce (by rfl)
  rw [zeroSingleton_scalar] at hs
  cases hs

theorem reducedimFindEmptyShape_refuted : ¬ FindDimsShapeExact emptyFindOps := by
  intro h
  have hs := h (JInt.lit .i8 0) (some [int 1]) emptyFindResult emptyFindResult
    [1, 0] emptyFind_reduced emptyFind_max emptyFind_min [0, 0] rfl
  have hf : false = true := hs.1
  cases hf

theorem reducedimFindIdentity_refuted : ¬ FindIdentityContract emptyFindOps := by
  intro h
  exact reducedimFindEmptyShape_refuted h.2.1

theorem reducedimFindReduction_refuted : ¬ FindReductionContract emptyFindOps := by
  intro h
  exact reducedimFindEmptyShape_refuted h.2.2.1

theorem maxMinDimsExact_refuted : ¬ MaxMinDimsExact extremeStoredOps := by
  intro claim
  have hs := claim.1 (α := ExtremeStoredValue) (β := ExtremeStoredValue)
    ExtremeStoredValue.wideTwo (some [int 1]) (.explicit ExtremeStoredValue.narrowOne)
    (some ExtremeStoredValue.narrowTwo) extremeStored_maximum
    (extremeStored_shape _ _) [1] ExtremeStoredValue.narrowTwo (by rfl)
  rw [extremeStored_scalar] at hs
  cases hs

def FindDimsAllShapes : Prop := ∀ ops, FindDimsShapeExact ops

theorem findDimsAllShapes_refuted : ¬ FindDimsAllShapes :=
  fun h => reducedimFindEmptyShape_refuted (h emptyFindOps)

def FindReductions : Prop := ∀ ops, FindReductionContract ops

theorem findReductions_refuted : ¬ FindReductions :=
  fun h => reducedimFindReduction_refuted (h emptyFindOps)

def GeneratedReductionWrappers : Prop := ∀ ops, GeneratedReductionContract ops

theorem generatedReductionWrappers_refuted : ¬ GeneratedReductionWrappers :=
  fun h => generatedReductionContract_refuted (h singletonOps)

private abbrev CountF64 := JuliaLean.base.float.FV .f64

private def countFloatZero : CountF64 := JuliaLean.base.float.zero_float .f64
private def countFloatOne : CountF64 := JuliaLean.base.float.one_float .f64

private def countFloatAdd (x y : CountF64) : CountF64 :=
  JuliaLean.base.reduce.add_sum_real (JuliaLean.base.float.add_float (T := .f64)) x y

-- Bool + AbstractFloat preserves the float operand when the Bool is false.
private def countFloatAddBool (x : CountF64) (b : Bool) : CountF64 :=
  JuliaLean.base.reduce.add_sum_real
    (fun (a : CountF64) (truth : Bool) =>
      if truth then JuliaLean.base.float.add_float (T := .f64) countFloatOne a else a)
    x b

private noncomputable def countFloatSimple {α β : Type}
    (f : JuliaLean.base.reduce.MappingIdentity) (xs : List α) (init : β) : Result β := do
  let elements : List Bool ← singletonCast xs
  let initial : CountF64 ← singletonCast init
  if f = .identity then
    let n ← JuliaLean.base.abstractarray.liftJulia
      (JuliaLean.base.reduce._simple_count_bool_array countFloatAddBool
        (fun x w => countFloatAdd x (JuliaLean.base.float.sitofp .f64 w))
        countFloatAddBool (fun _ => .error (.methodError "rem")) ⟨elements⟩ initial)
    singletonCast n
  else
    .error singletonError

private def countVectorRead {α : Type} (xs : List α) (i : Nat) : Result α :=
  if i = 0 then .error (.julia .boundsError)
  else match xs[i - 1]? with
    | some x => .ok x
    | none => .error (.julia .boundsError)

-- Dense one-based input vectors. The scalar path calls the modeled Bool-array
-- specialization, and the reference tally reads the same elements by index.
private noncomputable abbrev countFloatOps : Operations :=
  { singletonOps with
    Input := List
    axisInputAt := fun xs d => .ok (if d.val = 1 then xs.length else 1)
    axesInput := fun xs => .ok [xs.length]
    ndimsInput := fun _ => int 1
    similar := fun _ _ _ => .ok none
    view := fun _ _ => .error singletonError
    mapArray := fun _ _ => .error singletonError
    mapInto := fun _ _ _ => .error singletonError
    isEmptyInput := fun xs => .ok xs.isEmpty
    getInput := fun xs indices => countVectorRead xs (indices.headD 1)
    getInputLinear := countVectorRead
    eachIndexInput := fun xs => .ok ((List.range xs.length).map fun i => i + 1)
    firstLinearIndex := fun _ => .ok 1
    indexZero := fun _ => .ok 0
    hasFastLinearIndex := fun _ => true
    mapreduceImpl := fun _ _ _ _ _ => .error singletonError
    iterate := fun xs => .ok (xs.head?.map fun x => (x, ()))
    rest := fun xs _ => .ok xs.tail
    mapreduceNoInit := fun _ _ _ => .error singletonError
    mapMany := fun _ _ _ => .error singletonError
    parent := fun x => [x]
    applyFunction := fun f x => do
      let kind : JuliaLean.base.reduce.MappingIdentity ← singletonCast f
      if kind = .other then
        let b : Bool ← singletonCast x
        singletonCast (JuliaLean.base.reduce._bool id b)
      else .error singletonError
    applyOperator := fun op x y => do
      let name : String ← singletonCast op
      let a : CountF64 ← singletonCast x
      let b : CountF64 ← singletonCast y
      if name = "add_sum" then singletonCast (countFloatAdd a b) else .error singletonError
    sum := fun _ _ => .error singletonError
    prod := fun _ _ => .error singletonError
    elementType := fun _ => .named "Bool"
    valueTypeOf := fun _ => .named "Float64"
    oneType := fun tag =>
      if tag = .named "Float64" then singletonCast countFloatOne else .error singletonError
    allUnordered := fun _ => .ok false
    filterOrdered := fun xs => .ok xs
    simpleCount := countFloatSimple
    anyColon := fun _ _ => .error singletonError
    allColon := fun _ _ => .error singletonError
    boolFunction := fun _ => .other
    toBool := singletonCast
    keysElementType := fun _ => .named "Int64"
    firstInput := fun xs => countVectorRead xs 1
    findInitialType := fun _ _ => .named "Bool"
    isVector := fun _ => true
    indexStyle := fun _ => .linear }

private theorem countExpected_true_false (ops : Operations) {β : Type}
    (f : ops.Function) (A : ops.Input Bool) (first second : ops.Index)
    (initial one next : β)
    (hone : ops.oneType (ops.valueTypeOf initial) = .ok one)
    (hkeys : ops.eachIndexInput A = .ok [first, second])
    (hfirst : ops.getInputLinear A first = .ok true)
    (hsecond : ops.getInputLinear A second = .ok false)
    (hmap : ∀ b : Bool, ops.applyFunction (F := ops.Function) (α := Bool) (β := Bool)
      (ops.boolFunction f) b = .ok b)
    (hbool : ∀ b : Bool, ops.toBool b = .ok b)
    (hadd : ops.applyOperator (O := ops.Operator) (A := β) (B := β)
      ops.addSum initial one = .ok next) :
    countExpected ops f A initial = .ok next := by
  simp only [countExpected, hone, hkeys, countTrueLoop, hfirst, hsecond, hmap,
    hbool, hadd, bind, Except.bind, Bool.true_eq, Bool.false_eq_true, ite_true, ite_false]

private theorem countFloat_expected :
    countExpected countFloatOps .identity [true, false] countFloatZero = .ok countFloatOne := by
  have hadd : countFloatAdd countFloatZero countFloatOne = countFloatOne := by decide +kernel
  apply countExpected_true_false countFloatOps .identity [true, false] 1 2
    countFloatZero countFloatOne countFloatOne
  · simp [countFloatOps, singletonCast_same]
  · rfl
  · rfl
  · rfl
  · intro b
    simp [countFloatOps, singletonCast_same, JuliaLean.base.reduce._bool,
      bind, Except.bind] <;> rfl
  · exact singletonCast_same
  · simp [countFloatOps, singletonCast_same, bind, Except.bind, hadd]

private theorem countFloat_actual :
    count_function countFloatOps .identity [true, false] countFloatOps.colonRegion
        countFloatZero = .error (.julia (.methodError "rem")) := by
  rw [JuliaLean.Derived.Topic8.Group12.countColon_dispatch
    countFloatOps .identity [true, false] countFloatZero rfl]
  change (countFloatSimple .identity [true, false] countFloatZero).map ReducedResult.scalar = _
  simp only [countFloatSimple, singletonCast_same, bind, Except.bind, if_pos rfl]
  unfold JuliaLean.base.abstractarray.liftJulia JuliaLean.base.reduce._simple_count_bool_array
    JuliaLean.base.reduce.gcPreserve JuliaLean.base.reduce.lengthBoolArray
    JuliaLean.base.reduce.sizeofUInt
  dsimp only
  rw [JuliaLean.base.reduce.simpleCountChunkLoop, dif_neg (by decide)]
  dsimp only [bind, Except.bind]
  rw [JuliaLean.base.reduce.simpleCountTailLoop, dif_pos (by decide)] <;> rfl

/-- Closed form of the scalar, dimensional, and in-place count contract. -/
def CountReductions : Prop := ∀ ops, CountReductionContract ops

theorem countReductions_refuted : ¬ CountReductions := by
  intro h
  have result := (h countFloatOps).1.1 .identity [true, false] countFloatZero
    countFloatOne countFloat_expected
  rw [countFloat_actual] at result
  cases result

open JuliaLean.Reasonable in
def ReasonableInputAxes (ops : Operations) {α : Type} (A : ops.Input α) : Prop :=
  ∃ axes, ops.axesInput A = .ok axes ∧
    (∀ a ∈ axes, ops.axisKind a = .oneTo) ∧
    ReasonableAxes (axes.map fun a => (1, (ops.axisLength a).val))

open JuliaLean.Reasonable in
def ReasonableArrayAxes (ops : Operations) {α : Type} (R : ops.Array α) : Prop :=
  ∃ axes, ops.axesArray R = .ok axes ∧
    (∀ a ∈ axes, ops.axisKind a = .oneTo) ∧
    ReasonableAxes (axes.map fun a => (1, (ops.axisLength a).val))

open JuliaLean.Reasonable in
def ReasonableRegion (ops : Operations) (region : ops.Region) : Prop :=
  ReasonableInt ((ops.regionItems region).length : Int) ∧
  ∀ d ∈ ops.regionItems region, ops.isInteger d = true →
    ∃ v, ops.toInt d = .ok v ∧ ReasonableJInt v

open JuliaLean.Reasonable in
def ReasonableOpsAxes (ops : Operations) : Prop :=
  (∀ a : ops.Axis, ops.axisKind a = .oneTo) ∧
  (∀ {α : Type} (A : ops.Input α) (axes : List ops.Axis),
    ops.axesInput A = .ok axes →
    ReasonableAxes (axes.map fun a => (1, (ops.axisLength a).val))) ∧
  (∀ {α : Type} (R : ops.Array α) (axes : List ops.Axis),
    ops.axesArray R = .ok axes →
    ReasonableAxes (axes.map fun a => (1, (ops.axisLength a).val)))

private theorem emptyFindOps_reasonable : ReasonableOpsAxes emptyFindOps := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro _ _ axes hax
    have heq : ([0, 0] : List Nat) = axes := Except.ok.inj hax
    subst axes
    change JuliaLean.Reasonable.ReasonableAxes [(1, (int 0).val), (1, (int 0).val)]
    decide
  · intro _ _ axes hax
    have heq : ([0, 0] : List Nat) = axes := Except.ok.inj hax
    subst axes
    change JuliaLean.Reasonable.ReasonableAxes [(1, (int 0).val), (1, (int 0).val)]
    decide

private theorem singletonOps_reasonable : ReasonableOpsAxes singletonOps := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro _ _ axes hax
    have heq : ([1] : List Nat) = axes := Except.ok.inj hax
    subst axes
    change JuliaLean.Reasonable.ReasonableAxes [(1, (int 1).val)]
    decide
  · intro _ _ axes hax
    have heq : ([1] : List Nat) = axes := Except.ok.inj hax
    subst axes
    change JuliaLean.Reasonable.ReasonableAxes [(1, (int 1).val)]
    decide

def FindDimsAllShapesReasonable : Prop :=
  ∀ (ops : Operations) {α : Type} (A : ops.Input α) (dims : ops.Region)
    (minimum maximum : FindResult ops.Array ops.Index α) axes,
    ReasonableInputAxes ops A → ReasonableRegion ops dims →
    reduced_indices_input ops A dims = .ok axes →
    findmax ops A dims = .ok maximum →
    findmin ops A dims = .ok minimum →
    ∀ outputAxes,
      ops.axesArray maximum.values = .ok outputAxes →
      ops.axesEqual axes outputAxes = true
      ∧ ops.axesArray maximum.indices = .ok outputAxes
      ∧ ops.axesArray minimum.values = .ok outputAxes
      ∧ ops.axesArray minimum.indices = .ok outputAxes
      ∧ (∀ indices,
        argmax ops A dims = .ok indices →
        ops.axesArray indices = .ok outputAxes)
      ∧ (∀ indices,
        argmin ops A dims = .ok indices →
        ops.axesArray indices = .ok outputAxes)

theorem findDimsAllShapesReasonable_weaken :
    FindDimsAllShapes → FindDimsAllShapesReasonable := by
  intro h ops α A dims minimum maximum axes _ _ hred hmax hmin outputAxes hout
  exact h ops A dims minimum maximum axes hred hmax hmin outputAxes hout

theorem findDimsAllShapesReasonable_refuted : ¬ FindDimsAllShapesReasonable := by
  intro h
  have hax : ReasonableInputAxes emptyFindOps (JInt.lit .i8 0) :=
    ⟨[0, 0], rfl, fun _ _ => rfl, by
      change JuliaLean.Reasonable.ReasonableAxes [(1, (int 0).val), (1, (int 0).val)]
      decide⟩
  have hreg : ReasonableRegion emptyFindOps (some [int 1]) := by
    refine ⟨by change JuliaLean.Reasonable.ReasonableInt (1 : Int); decide, ?_⟩
    intro d hd _
    change d ∈ ([int 1] : List I64) at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    subst d
    exact ⟨int 1, rfl, by change JuliaLean.Reasonable.ReasonableJInt (int 1); decide⟩
  have hs := h emptyFindOps (JInt.lit .i8 0) (some [int 1]) emptyFindResult emptyFindResult
    [1, 0] hax hreg emptyFind_reduced emptyFind_max emptyFind_min [0, 0] rfl
  have hf : false = true := hs.1
  cases hf

def FindReductionsReasonable : Prop :=
  ∀ ops, ReasonableOpsAxes ops → FindReductionContract ops

theorem findReductionsReasonable_weaken :
    FindReductions → FindReductionsReasonable := by
  intro h ops _
  exact h ops

theorem findReductionsReasonable_refuted : ¬ FindReductionsReasonable :=
  fun h => reducedimFindReduction_refuted (h emptyFindOps emptyFindOps_reasonable)

def CountColonExactReasonable (ops : Operations) : Prop :=
  ∀ {α β : Type} (f : ops.Function) (A : ops.Input α) (initial expected : β),
    ReasonableInputAxes ops A →
    countExpected ops f A initial = .ok expected →
    count_function ops f A ops.colonRegion initial = .ok (.scalar expected)

def CountDimsExactReasonable (ops : Operations) : Prop :=
  ∀ {α β : Type} (f : ops.Function) (A : ops.Input α) (dims : ops.Region)
    (initial : β) (R : ops.Array β) (coordinate : List ops.Index) (value : β),
    ReasonableInputAxes ops A → ReasonableRegion ops dims →
    ops.isColon dims = false →
    count_function ops f A dims initial = .ok (.array R) →
    ops.getArray R coordinate = .ok value →
    reductionSliceValue (γ := Bool) ops (ops.boolFunction f) ops.addSum
      (.explicit initial) A dims coordinate = .ok value

def InPlaceReductionOutputsReasonable (ops : Operations) : Prop :=
  ∀ {α β γ : Type} (f : ops.Function) (R : ops.Array β)
    (A : ops.Input α) (init : Bool) result,
    ReasonableArrayAxes ops R → ReasonableInputAxes ops A →
    (sumInPlace (γ := γ) ops f R A init = .ok result → ops.axesArray result = ops.axesArray R) ∧
    (prodInPlace (γ := γ) ops f R A init = .ok result → ops.axesArray result = ops.axesArray R) ∧
    (maximumInPlace (γ := γ) ops f R A init = .ok result → ops.axesArray result = ops.axesArray R) ∧
    (minimumInPlace (γ := γ) ops f R A init = .ok result → ops.axesArray result = ops.axesArray R) ∧
    (extremaInPlace (γ := γ) ops f R A init = .ok result → ops.axesArray result = ops.axesArray R) ∧
    (allInPlace (γ := γ) ops f R A init = .ok result → ops.axesArray result = ops.axesArray R) ∧
    (anyInPlace (γ := γ) ops f R A init = .ok result → ops.axesArray result = ops.axesArray R) ∧
    (countInPlace (γ := γ) ops f R A init = .ok result → ops.axesArray result = ops.axesArray R)

def CountReductionsReasonable : Prop :=
  ∀ ops, (CountColonExactReasonable ops ∧ CountDimsExactReasonable ops) ∧
    InPlaceReductionOutputsReasonable ops

theorem countReductionsReasonable_weaken :
    CountReductions → CountReductionsReasonable := by
  intro h ops
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro α β f A initial expected _ hexp
    exact (h ops).1.1 f A initial expected hexp
  · intro α β f A dims initial R coordinate value _ _ hcol hcnt hget
    exact (h ops).1.2 f A dims initial R coordinate value hcol hcnt hget
  · intro α β γ f R A init result _ _
    exact (h ops).2 f R A init result

theorem countReductionsReasonable_refuted : ¬ CountReductionsReasonable := by
  intro h
  have hax : ReasonableInputAxes countFloatOps [true, false] :=
    ⟨[2], rfl, fun _ _ => rfl, by
      change JuliaLean.Reasonable.ReasonableAxes [(1, (int 2).val)]
      decide⟩
  have result := (h countFloatOps).1.1 .identity [true, false] countFloatZero
    countFloatOne hax countFloat_expected
  rw [countFloat_actual] at result
  cases result

def GeneratedReductionWrappersReasonable : Prop :=
  ∀ ops, ReasonableOpsAxes ops → GeneratedReductionContract ops

theorem generatedReductionWrappersReasonable_weaken :
    GeneratedReductionWrappers → GeneratedReductionWrappersReasonable := by
  intro h ops _
  exact h ops

theorem generatedReductionWrappersReasonable_refuted : ¬ GeneratedReductionWrappersReasonable :=
  fun h => generatedReductionContract_refuted (h singletonOps singletonOps_reasonable)

end JuliaLean.Proofs.base.reducedim.TopicSectionD

open JuliaLean JuliaLean.Float JuliaLean.Reasonable

namespace JuliaLean.Reduce

private def reductionValueReasonable : Val → Prop
  | .int _ x => ReasonableJInt x
  | .f64 x => ReasonableF64 x
  | .bool _ => True
  | .missing => True

private def reductionMatrixReasonable (A : Mat Val) : Prop :=
  ReasonableInt (Int.ofNat A.m) ∧
  ReasonableInt (Int.ofNat A.n) ∧
  ReasonableInt (Int.ofNat A.data.length) ∧
  ∀ x ∈ A.data, reductionValueReasonable x

private theorem reasonableAbsBounds (x : Int) (h : ReasonableInt x) :
    0 ≤ (if x < 0 then -x else x) ∧
    (if x < 0 then -x else x) ≤ 2147483648 := by
  have hb : -2147483648 ≤ x ∧ x ≤ 2147483648 := by
    cases x with
    | ofNat n =>
        change n ≤ 2147483648 at h
        change -2147483648 ≤ (n : Int) ∧ (n : Int) ≤ 2147483648
        omega
    | negSucc n =>
        change n + 1 ≤ 2147483648 at h
        omega
  by_cases hx : x < 0
  · simp only [if_pos hx]
    omega
  · simp only [if_neg hx]
    omega

private def reasonableMissingMatrix : Mat Val := ⟨1, 1, [.missing]⟩

private def reasonableNarrowMatrix : Mat Val :=
  ⟨2, 1, [.int .i8 (JInt.lit .i8 100), .int .i8 (JInt.lit .i8 100)]⟩

private theorem reasonableMissingMatrix_bound :
    reductionMatrixReasonable reasonableMissingMatrix := by
  simp [reductionMatrixReasonable, reasonableMissingMatrix,
    reductionValueReasonable, ReasonableInt]
  all_goals decide

private theorem reasonableNarrowMatrix_bound :
    reductionMatrixReasonable reasonableNarrowMatrix := by
  simp [reductionMatrixReasonable, reasonableNarrowMatrix,
    reductionValueReasonable]
  all_goals decide

private theorem reasonableMissingAny_error :
    (anyDims id reasonableMissingMatrix 1).toOption = none := by decide

private theorem reasonableMissingMaximum_error :
    (maxminDims (fun x => .ok x) true .missing reasonableMissingMatrix 1).toOption = none := by
  decide

private theorem reasonableNarrowSum_error :
    (mapreduceDimsInit (fun x => .ok x) (fun x y => .ok (Val.addSum x y)) 1024
      (.int .i8 (JInt.lit .i8 0)) reasonableNarrowMatrix 1).toOption = none := by decide

end JuliaLean.Reduce

namespace JuliaLean.Reduce

open JuliaLean JuliaLean.Reasonable

private theorem reductionWrap64_value (x : Int)
    (h : IntTy.i64.min ≤ x ∧ x ≤ IntTy.i64.max) :
    (JInt.wrap .i64 x).val = x := by
  change wrapInt .i64 x = x
  simp [wrapInt, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at h ⊢
  omega

private theorem reductionWrap64_self (x : JInt .i64) :
    JInt.wrap .i64 x.val = x := by
  apply Subtype.ext
  exact reductionWrap64_value x.val x.property

private theorem reductionMax64 (x y : JInt .i64) :
    Val.vmax (.int .i64 x) (.int .i64 y) =
      .int .i64 (if y.val < x.val then x else y) := by
  change Val.int .i64
      (if (JInt.wrap .i64 y.val).val < (JInt.wrap .i64 x.val).val
        then JInt.wrap .i64 x.val else JInt.wrap .i64 y.val) = _
  rw [reductionWrap64_self x, reductionWrap64_self y]

end JuliaLean.Reduce

/-!
Private support for the Int64 maximum block in mapreducedim.
All block outputs remain unrestricted; only their native Int64 type is used.
-/

namespace JuliaLean.Reduce

open JuliaLean

private theorem reductionBlock_mem_take {α : Type} (n : Nat) (xs : List α)
    (a : α) (h : a ∈ xs.take n) : a ∈ xs := by
  induction n generalizing xs with
  | zero => cases h
  | succ n ih =>
      cases xs with
      | nil => cases h
      | cons b xs =>
          simp only [List.take_succ_cons, List.mem_cons] at h
          rcases h with he | ht
          · exact List.mem_cons.mpr (Or.inl he)
          · exact List.mem_cons_of_mem b (ih xs ht)

private theorem reductionBlock_mem_drop {α : Type} (n : Nat) (xs : List α)
    (a : α) (h : a ∈ xs.drop n) : a ∈ xs := by
  induction n generalizing xs with
  | zero => exact h
  | succ n ih =>
      cases xs with
      | nil => cases h
      | cons b xs =>
          exact List.mem_cons_of_mem b (ih xs h)

private theorem reductionBlock_max_left (x y : JInt .i64) :
    ∃ z : JInt .i64,
      Val.vmax (.int .i64 x) (.int .i64 y) = .int .i64 z ∧ x.val ≤ z.val := by
  by_cases h : y.val < x.val
  · refine ⟨x, ?_, Int.le_refl _⟩
    rw [reductionMax64, if_pos h]
  · refine ⟨y, ?_, ?_⟩
    · rw [reductionMax64, if_neg h]
    · omega

private theorem reductionBlock_max_absorb (seed value : JInt .i64)
    (h : seed.val ≤ value.val) :
    Val.vmax (.int .i64 seed) (.int .i64 value) = .int .i64 value := by
  rw [reductionMax64]
  have hn : ¬ value.val < seed.val := by omega
  rw [if_neg hn]

private theorem reductionBlock_fold_lower {α : Type} (f : α → R Val) (xs : List α) :
    ∀ seed : JInt .i64,
      (∀ a ∈ xs, ∃ y : JInt .i64, f a = .ok (.int .i64 y)) →
      ∃ result : JInt .i64,
        xs.foldl (fun acc a =>
          liftOp (fun u v => .ok (Val.vmax u v)) acc (f a))
          (.ok (.int .i64 seed)) = .ok (.int .i64 result) ∧
        seed.val ≤ result.val := by
  induction xs with
  | nil =>
      intro seed _
      exact ⟨seed, rfl, Int.le_refl _⟩
  | cons a xs ih =>
      intro seed hall
      obtain ⟨y, hy⟩ := hall a List.mem_cons_self
      obtain ⟨next, hnext, hseed⟩ := reductionBlock_max_left seed y
      have hstep :
          liftOp (fun u v => .ok (Val.vmax u v)) (.ok (.int .i64 seed)) (f a) =
            .ok (.int .i64 next) := by
        rw [hy]
        change Except.ok (Val.vmax (.int .i64 seed) (.int .i64 y)) = _
        rw [hnext]
      obtain ⟨result, hresult, hle⟩ := ih next
        (fun b hb => hall b (List.mem_cons_of_mem a hb))
      refine ⟨result, ?_, Int.le_trans hseed hle⟩
      rw [List.foldl_cons, hstep]
      exact hresult

private theorem reductionBlock_mrImpl_lower {α : Type} (f : α → R Val) (blk : Nat)
    (a : α) (rest : List α) (firstValue : JInt .i64)
    (hfirst : f a = .ok (.int .i64 firstValue))
    (hall : ∀ b ∈ rest, ∃ y : JInt .i64, f b = .ok (.int .i64 y)) :
    ∃ result : JInt .i64,
      mrImpl f (liftOp (fun u v => .ok (Val.vmax u v))) f blk a rest =
        .ok (.int .i64 result) ∧
      firstValue.val ≤ result.val := by
  cases hrest : rest with
  | nil => exact ⟨firstValue, by rw [mrImpl]; exact hfirst, Int.le_refl _⟩
  | cons b tail =>
      rw [hrest] at hall
      rw [mrImpl]
      by_cases hsmall : tail.length + 1 < blk
      · simp only [hsmall, ite_true]
        obtain ⟨bValue, hb⟩ := hall b List.mem_cons_self
        obtain ⟨seed, hseed, hfirstSeed⟩ := reductionBlock_max_left firstValue bValue
        have hstep :
            liftOp (fun u v => .ok (Val.vmax u v)) (f a) (f b) =
              .ok (.int .i64 seed) := by
          rw [hfirst, hb]
          change Except.ok (Val.vmax (.int .i64 firstValue) (.int .i64 bValue)) = _
          rw [hseed]
        obtain ⟨result, hresult, hle⟩ := reductionBlock_fold_lower f tail seed
          (fun c hc => hall c (List.mem_cons_of_mem b hc))
        refine ⟨result, ?_, Int.le_trans hfirstSeed hle⟩
        rw [hstep]
        exact hresult
      · simp only [hsmall, ite_false]
        cases hdrop : (b :: tail).drop ((tail.length + 1) / 2) with
        | nil => exact ⟨firstValue, hfirst, Int.le_refl _⟩
        | cons c rest2 =>
            have hc : c ∈ b :: tail := by
              apply reductionBlock_mem_drop ((tail.length + 1) / 2) (b :: tail) c
              rw [hdrop]
              exact List.mem_cons_self
            obtain ⟨cValue, hcValue⟩ := hall c hc
            obtain ⟨left, hleft, hfirstLeft⟩ :=
              reductionBlock_mrImpl_lower f blk a
                ((b :: tail).take ((tail.length + 1) / 2)) firstValue hfirst
                (fun z hz => hall z
                  (reductionBlock_mem_take ((tail.length + 1) / 2) (b :: tail) z hz))
            obtain ⟨right, hright, _⟩ :=
              reductionBlock_mrImpl_lower f blk c rest2 cValue hcValue (by
                intro z hz
                apply hall z
                apply reductionBlock_mem_drop ((tail.length + 1) / 2) (b :: tail) z
                rw [hdrop]
                exact List.mem_cons_of_mem c hz)
            obtain ⟨result, hresult, hleftResult⟩ := reductionBlock_max_left left right
            refine ⟨result, ?_, Int.le_trans hfirstLeft hleftResult⟩
            dsimp only
            rw [hleft, hright]
            change Except.ok (Val.vmax (.int .i64 left) (.int .i64 right)) = _
            rw [hresult]
termination_by rest.length
decreasing_by
  · simp only [hrest, List.length_take, List.length_cons]
    omega
  · have hlength := congrArg List.length hdrop
    simp only [List.length_drop, List.length_cons] at hlength
    simp only [hrest, List.length_cons]
    omega

private theorem reductionBlock_seed_absorption {α : Type} (f : α → R Val) (blk : Nat)
    (a : α) (rest : List α) (firstValue seed : JInt .i64)
    (hfirst : f a = .ok (.int .i64 firstValue))
    (hall : ∀ b ∈ rest, ∃ y : JInt .i64, f b = .ok (.int .i64 y))
    (hseed0 : 0 ≤ seed.val) (hseedFirst : seed.val ≤ firstValue.val) :
    (do
      let v ← mrImpl f (liftOp (fun u v => .ok (Val.vmax u v))) f blk a rest
      pure (Val.vmax (.int .i64 (JInt.lit .i64 0)) v) : R Val) =
    (do
      let v ← mrImpl f (liftOp (fun u v => .ok (Val.vmax u v))) f blk a rest
      pure (Val.vmax (.int .i64 seed) v) : R Val) := by
  obtain ⟨result, hresult, hfirstResult⟩ :=
    reductionBlock_mrImpl_lower f blk a rest firstValue hfirst hall
  have hseedResult : seed.val ≤ result.val := Int.le_trans hseedFirst hfirstResult
  have hzeroResult : (JInt.lit .i64 0).val ≤ result.val := by
    change (0 : Int) ≤ result.val
    omega
  rw [hresult]
  change Except.ok (Val.vmax (.int .i64 (JInt.lit .i64 0)) (.int .i64 result)) =
    Except.ok (Val.vmax (.int .i64 seed) (.int .i64 result))
  rw [reductionBlock_max_absorb _ _ hzeroResult,
    reductionBlock_max_absorb _ _ hseedResult]

end JuliaLean.Reduce

namespace JuliaLean.Reduce

/-- Integer minimum, without a promotion-induced change of representation. -/
private theorem reductionMin64 (x y : JInt .i64) :
    Val.vmin (.int .i64 x) (.int .i64 y) =
      .int .i64 (if y.val < x.val then y else x) := by
  change Val.int .i64
      (if (JInt.wrap .i64 y.val).val < (JInt.wrap .i64 x.val).val
        then JInt.wrap .i64 y.val else JInt.wrap .i64 x.val) = _
  rw [reductionWrap64_self x, reductionWrap64_self y]

/-- The native integer minimum stays nonnegative and is a lower bound of
    the seed and every element consumed by the left fold. -/
private theorem reduction_foldMin64 (xs : List Val) :
    ∀ seed : JInt .i64, 0 ≤ seed.val →
      (∀ v ∈ xs, ∃ x : JInt .i64, v = .int .i64 x ∧ 0 ≤ x.val) →
    ∃ result : JInt .i64,
      xs.foldlM (fun (v x : Val) => (.ok (Val.vmin v x) : R Val))
          (.int .i64 seed) = .ok (.int .i64 result) ∧
      0 ≤ result.val ∧ result.val ≤ seed.val ∧
      ∀ v ∈ xs, ∃ x : JInt .i64,
        v = .int .i64 x ∧ result.val ≤ x.val := by
  induction xs with
  | nil =>
      intro seed hseed _
      refine ⟨seed, rfl, hseed, Int.le_refl _, ?_⟩
      intro v hv
      cases hv
  | cons v xs ih =>
      intro seed hseed hxs
      obtain ⟨x, rfl, hx⟩ := hxs v (by simp)
      let middle : JInt .i64 := if x.val < seed.val then x else seed
      have hmiddle : 0 ≤ middle.val := by
        dsimp [middle]
        split <;> assumption
      have hmiddleSeed : middle.val ≤ seed.val := by
        dsimp [middle]
        split <;> omega
      have hmiddleX : middle.val ≤ x.val := by
        dsimp [middle]
        split <;> omega
      have htail : ∀ v ∈ xs, ∃ x : JInt .i64,
          v = .int .i64 x ∧ 0 ≤ x.val := by
        intro v hv
        apply hxs v
        simp only [List.mem_cons]
        exact Or.inr hv
      obtain ⟨result, hresult, hnonneg, hle, hvalues⟩ :=
        ih middle hmiddle htail
      refine ⟨result, ?_, hnonneg, Int.le_trans hle hmiddleSeed, ?_⟩
      · rw [List.foldlM_cons, reductionMin64]
        exact hresult
      · intro v hv
        rcases List.mem_cons.mp hv with hhead | htail
        · subst v
          exact ⟨x, rfl, Int.le_trans hle hmiddleX⟩
        · exact hvalues v htail

private theorem reduction_foldViewMin64 (xs : List Val) (hne : xs ≠ [])
    (hxs : ∀ v ∈ xs, ∃ x : JInt .i64, v = .int .i64 x ∧ 0 ≤ x.val) :
    ∃ seed : JInt .i64,
      foldView (fun v => .ok v) Val.vmin xs = .ok (.int .i64 seed) ∧
      0 ≤ seed.val ∧
      ∀ v ∈ xs, ∃ x : JInt .i64,
        v = .int .i64 x ∧ seed.val ≤ x.val := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons v xs =>
      obtain ⟨x, rfl, hx⟩ := hxs v (by simp)
      have htail : ∀ v ∈ xs, ∃ x : JInt .i64,
          v = .int .i64 x ∧ 0 ≤ x.val := by
        intro v hv
        apply hxs v
        simp only [List.mem_cons]
        exact Or.inr hv
      obtain ⟨seed, hfold, hnonneg, hfirst, hrest⟩ :=
        reduction_foldMin64 xs x hx htail
      refine ⟨seed, ?_, hnonneg, ?_⟩
      · change xs.foldlM
            (fun (v x : Val) => (.ok (Val.vmin v x) : R Val))
            (.int .i64 x) = .ok (.int .i64 seed)
        exact hfold
      · intro v hv
        rcases List.mem_cons.mp hv with hhead | htail
        · subst v
          exact ⟨x, rfl, hfirst⟩
        · exact hrest v htail

/-- The generic native-integer maximum initializer is a nonnegative lower
    bound of every member of its nonempty first slice. -/
private theorem reduction_initMinMax64 (B : Mat Val) (d : Nat)
    (hm : 0 < B.m) (hn : 0 < B.n)
    (hne : firstSlice B d ≠ [])
    (hslice : ∀ v ∈ firstSlice B d,
      ∃ x : JInt .i64, v = .int .i64 x ∧ 0 ≤ x.val) :
    ∃ seed : JInt .i64,
      0 ≤ seed.val ∧
      initMinMax (fun x => .ok x) true (.int .i64) (.int .i64) B d =
        initArray (.int .i64) B.m B.n d (.int .i64 seed) ∧
      ∀ v ∈ firstSlice B d, ∃ x : JInt .i64,
        v = .int .i64 x ∧ seed.val ≤ x.val := by
  obtain ⟨seed, hfold, hnonneg, hvalues⟩ :=
    reduction_foldViewMin64 (firstSlice B d) hne hslice
  refine ⟨seed, hnonneg, ?_, hvalues⟩
  have hbad : ¬ ((d = 1 ∧ B.m = 0) ∨ (d = 2 ∧ B.n = 0)) := by
    omega
  have hisa : (Ty.int .i64).isa (.int .i64 seed) = true := rfl
  have hnan : Val.isnan (.int .i64 seed) = false := rfl
  have horder : Val.isunordered (.int .i64 seed) = false := rfl
  unfold initMinMax
  simp only [hbad, hne, if_false, if_true, hfold, bind, Except.bind, hisa, hnan, horder,
    if_pos (Eq.refl true), if_neg (by decide : false ≠ true), Pure.pure, Except.pure]

end JuliaLean.Reduce

namespace JuliaLean.Reduce

private theorem reductionAbs64_nonnegative (x : JInt .i64)
    (h : ReasonableJInt x) :
    ∃ y : JInt .i64, Val.vabs (.int .i64 x) = .int .i64 y ∧ 0 ≤ y.val := by
  have hb := reasonableAbsBounds x.val h
  have hr : IntTy.i64.min ≤ (if x.val < 0 then -x.val else x.val) ∧
      (if x.val < 0 then -x.val else x.val) ≤ IntTy.i64.max := by
    change -9223372036854775808 ≤ (if x.val < 0 then -x.val else x.val) ∧
      (if x.val < 0 then -x.val else x.val) ≤ 9223372036854775807
    omega
  refine ⟨JInt.wrap .i64 (if x.val < 0 then -x.val else x.val), rfl, ?_⟩
  rw [reductionWrap64_value _ hr]
  exact hb.1

private theorem reduction_foldl_map {α β γ : Type} (g : α → β)
    (step : γ → β → γ) (xs : List α) (seed : γ) :
    (xs.map g).foldl step seed = xs.foldl (fun acc x => step acc (g x)) seed := by
  induction xs generalizing seed with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons, ih]

private theorem reduction_foldlM_map {α β γ ε : Type} (g : α → β)
    (step : γ → β → Except ε γ) (xs : List α) (seed : γ) :
    (xs.map g).foldlM step seed = xs.foldlM (fun acc x => step acc (g x)) seed := by
  induction xs generalizing seed with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.foldlM_cons, ih]

private theorem reduction_take_map {α β : Type} (g : α → β)
    (n : Nat) (xs : List α) :
    (xs.map g).take n = (xs.take n).map g := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
      cases xs with
      | nil => rfl
      | cons x xs =>
          simp only [List.map_cons, List.take_succ_cons, ih]

private theorem reduction_drop_map {α β : Type} (g : α → β)
    (n : Nat) (xs : List α) :
    (xs.map g).drop n = (xs.drop n).map g := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
      cases xs with
      | nil => rfl
      | cons x xs =>
          simp only [List.map_cons, List.drop_succ_cons, ih]

private theorem reduction_getD_map {α β : Type} (g : α → β)
    (xs : List α) (n : Nat) (fallback : α) :
    (xs.map g).getD n (g fallback) = g (xs.getD n fallback) := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih =>
      cases n with
      | zero => rfl
      | succ n => exact ih n

private theorem reduction_mrImpl_map {α β γ : Type} (g : α → β)
    (f first : β → γ) (op : γ → γ → γ) (blk : Nat) (a : α) (rest : List α) :
    mrImpl f op first blk (g a) (rest.map g) =
      mrImpl (fun x => f (g x)) op (fun x => first (g x)) blk a rest := by
  cases hrest : rest with
  | nil => rw [List.map_nil, mrImpl, mrImpl]
  | cons b tail =>
      rw [List.map_cons]
      conv => lhs; rw [mrImpl]
      conv => rhs; rw [mrImpl]
      simp only [List.length_map]
      by_cases hsmall : tail.length + 1 < blk
      · simp only [hsmall, ite_true]
        exact reduction_foldl_map g (fun acc x => op acc (f x)) tail
          (op (f (g a)) (f (g b)))
      · simp only [hsmall, ite_false]
        have hm : (g b :: tail.map g).drop (((tail.map g).length + 1) / 2) =
            ((b :: tail).drop ((tail.length + 1) / 2)).map g := by
          simpa only [List.map_cons, List.length_map] using
            reduction_drop_map g ((tail.length + 1) / 2) (b :: tail)
        rw [hm]
        cases hdrop : (b :: tail).drop ((tail.length + 1) / 2) with
        | nil => rfl
        | cons c rest2 =>
            simp only [List.map_cons]
            have ht : (g b :: tail.map g).take ((tail.length + 1) / 2) =
                ((b :: tail).take ((tail.length + 1) / 2)).map g := by
              simpa only [List.map_cons] using
                reduction_take_map g ((tail.length + 1) / 2) (b :: tail)
            change op (mrImpl f op first blk (g a) _) (mrImpl f op first blk (g c) _) = _
            rw [ht, reduction_mrImpl_map g f first op blk a
                ((b :: tail).take ((tail.length + 1) / 2)),
              reduction_mrImpl_map g f first op blk c rest2]
termination_by rest.length
decreasing_by
  · simp only [hrest, List.length_take, List.length_cons]
    omega
  · have hlength := congrArg List.length hdrop
    simp only [List.length_drop, List.length_cons] at hlength
    simp only [hrest, List.length_cons]
    omega

private def reductionMappedMatrix (g : Val → Val) (A : Mat Val) : Mat Val :=
  ⟨A.m, A.n, A.data.map g⟩

private theorem reductionMappedMatrix_col (g : Val → Val) (A : Mat Val) (j : Nat) :
    (reductionMappedMatrix g A).col j = (A.col j).map g := by
  simp only [reductionMappedMatrix, Mat.col, reduction_drop_map, reduction_take_map]

private theorem reductionMappedMatrix_get (g : Val → Val) (A : Mat Val) (i : Nat)
    (hmissing : g .missing = .missing) :
    (reductionMappedMatrix g A).data.getD i .missing = g (A.data.getD i .missing) := by
  change (A.data.map g).getD i .missing = _
  simpa only [hmissing] using reduction_getD_map g A.data i .missing

private theorem reduction_mapreducedim_map (g : Val → Val) (hmissing : g .missing = .missing)
    (f : Val → R Val) (op : Val → Val → R Val) (blk : Nat)
    (Rr : Arr) (A : Mat Val) (d : Nat) :
    mapreducedim f op blk Rr (reductionMappedMatrix g A) d =
      mapreducedim (fun x => f (g x)) op blk Rr A d := by
  unfold mapreducedim
  simp only [reductionMappedMatrix]
  by_cases hempty : A.m * A.n = 0
  · simp only [hempty, ite_true]
  · simp only [hempty, ite_false]
    by_cases hblock : lsiz A.m A.n d > 16
    · simp only [hblock, ite_true]
      apply congrArg (fun step => (List.range Rr.data.length).foldlM step Rr)
      funext state k
      rw [reduction_drop_map]
      cases hdata : A.data.drop (k * lsiz A.m A.n d) with
      | nil => simp only [List.map_nil, hmissing]
      | cons a rest =>
          simp only [List.map_cons, reduction_take_map]
          rw [reduction_mrImpl_map]
    · simp only [hblock, ite_false]
      by_cases hrow : Rr.m = 1
      · simp only [hrow, ite_true]
        apply congrArg (fun step => (List.range A.n).foldlM step Rr)
        funext state j
        have hc :
            ({ m := A.m, n := A.n, data := A.data.map g } : Mat Val).col j =
              (A.col j).map g := reductionMappedMatrix_col g A j
        rw [hc, reduction_foldlM_map]
      · simp only [hrow, ite_false]
        apply congrArg (fun step => (List.range A.n).foldlM step Rr)
        funext state j
        apply congrArg (fun step => (List.range A.m).foldlM step state)
        funext current i
        have hg : (A.data.map g).getD (i + A.m * j) .missing =
            g (A.data.getD (i + A.m * j) .missing) := by
          simpa only [hmissing] using
            reduction_getD_map g A.data (i + A.m * j) .missing
        rw [hg]

end JuliaLean.Reduce

namespace JuliaLean.Reduce

private theorem reduction_length_set {α : Type} (xs : List α) (k : Nat) (v : α) :
    (xs.set k v).length = xs.length := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
      cases k with
      | zero => rfl
      | succ k =>
          change (xs.set k v).length + 1 = xs.length + 1
          rw [ih k]

private theorem reduction_getD_set_eq {α : Type} (xs : List α) (k : Nat)
    (v fallback : α) (hk : k < xs.length) :
    (xs.set k v).getD k fallback = v := by
  induction xs generalizing k with
  | nil => simp only [List.length_nil] at hk; omega
  | cons x xs ih =>
      cases k with
      | zero => rfl
      | succ k =>
          apply ih k
          simp only [List.length_cons] at hk
          omega

private theorem reduction_getD_set_ne {α : Type} (xs : List α) (k i : Nat)
    (v fallback : α) (h : i ≠ k) :
    (xs.set k v).getD i fallback = xs.getD i fallback := by
  induction xs generalizing k i with
  | nil => cases k <;> cases i <;> rfl
  | cons x xs ih =>
      cases k with
      | zero =>
          cases i with
          | zero => exact False.elim (h rfl)
          | succ i => rfl
      | succ k =>
          cases i with
          | zero => rfl
          | succ i =>
              apply ih k i
              intro hi
              apply h
              rw [hi]

private theorem reduction_getD_out {α : Type} (xs : List α) (k : Nat)
    (fallback : α) (h : xs.length ≤ k) : xs.getD k fallback = fallback := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
      cases k with
      | zero => simp only [List.length_cons] at h; omega
      | succ k =>
          apply ih k
          simp only [List.length_cons] at h
          omega

private theorem reduction_getD_replicate {α : Type} (n k : Nat) (v fallback : α)
    (h : k < n) : (List.replicate n v).getD k fallback = v := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
      rw [List.replicate_succ]
      cases k with
      | zero => rfl
      | succ k =>
          apply ih k
          omega

private theorem reductionList_eq_of_getD {α : Type} (fallback : α)
    (xs ys : List α) (hlen : xs.length = ys.length)
    (h : ∀ k, k < xs.length → xs.getD k fallback = ys.getD k fallback) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys => simp only [List.length_nil, List.length_cons] at hlen; omega
  | cons x xs ih =>
      cases ys with
      | nil => simp only [List.length_nil, List.length_cons] at hlen; omega
      | cons y ys =>
          have hhead : x = y := h 0 (by simp)
          have htail : xs = ys := ih ys (by simp only [List.length_cons] at hlen; omega)
            (by
              intro k hk
              exact h (k + 1) (by simp only [List.length_cons]; omega))
          rw [hhead, htail]

private def reductionListUpdate {α ε : Type} (fallback : α)
    (step : Nat → α → Except ε α) (xs : List α) (k : Nat) : Except ε (List α) := do
  let v ← step k (xs.getD k fallback)
  pure (xs.set k v)

private theorem reductionUpdates_agree {α ε : Type} (fallback leftSeed rightSeed : α)
    (step : Nat → α → Except ε α) (keys : List Nat) :
    ∀ (left right : List α), left.length = right.length →
      (∀ i, i < left.length →
        left.getD i fallback = right.getD i fallback ∨
        (i ∈ keys ∧ left.getD i fallback = leftSeed ∧ right.getD i fallback = rightSeed)) →
      (∀ i ∈ keys, step i leftSeed = step i rightSeed) →
      keys.foldlM (reductionListUpdate fallback step) left =
        keys.foldlM (reductionListUpdate fallback step) right := by
  induction keys with
  | nil =>
      intro left right hlen hcover _
      have heq : left = right := reductionList_eq_of_getD fallback left right hlen (by
        intro i hi
        rcases hcover i hi with he | ⟨hm, _, _⟩
        · exact he
        · cases hm)
      rw [heq]
  | cons k keys ih =>
      intro left right hlen hcover hseed
      have hstep : step k (left.getD k fallback) = step k (right.getD k fallback) := by
        by_cases hk : k < left.length
        · rcases hcover k hk with he | ⟨_, hl, hr⟩
          · rw [he]
          · rw [hl, hr]
            exact hseed k List.mem_cons_self
        · rw [reduction_getD_out left k fallback (by omega),
            reduction_getD_out right k fallback (by omega)]
      simp only [List.foldlM_cons, reductionListUpdate]
      rw [hstep]
      cases hs : step k (right.getD k fallback) with
      | error e => simp only [hs, bind, Except.bind]
      | ok v =>
          simp only [hs, bind, Except.bind]
          apply ih (left.set k v) (right.set k v)
          · simpa only [reduction_length_set] using hlen
          · intro i hi
            have hil : i < left.length := by simpa only [reduction_length_set] using hi
            by_cases hik : i = k
            · subst i
              apply Or.inl
              rw [reduction_getD_set_eq left k v fallback hil,
                reduction_getD_set_eq right k v fallback (by omega)]
            · rw [reduction_getD_set_ne left k i v fallback hik,
                reduction_getD_set_ne right k i v fallback hik]
              rcases hcover i hil with he | ⟨hm, hl, hr⟩
              · exact Or.inl he
              · apply Or.inr
                refine ⟨?_, hl, hr⟩
                rcases List.mem_cons.mp hm with he | ht
                · exact False.elim (hik he)
                · exact ht
          · intro i hi
            exact hseed i (List.mem_cons_of_mem k hi)

private theorem reductionUpdates_replicate {α ε : Type} (fallback leftSeed rightSeed : α)
    (step : Nat → α → Except ε α) (n : Nat)
    (hseed : ∀ i, i < n → step i leftSeed = step i rightSeed) :
    (List.range n).foldlM (reductionListUpdate fallback step) (List.replicate n leftSeed) =
      (List.range n).foldlM (reductionListUpdate fallback step) (List.replicate n rightSeed) := by
  apply reductionUpdates_agree fallback leftSeed rightSeed step (List.range n)
  · simp only [List.length_replicate]
  · intro i hi
    have hin : i < n := by simpa only [List.length_replicate] using hi
    exact Or.inr ⟨List.mem_range.mpr hin,
      reduction_getD_replicate n i leftSeed fallback hin,
      reduction_getD_replicate n i rightSeed fallback hin⟩
  · intro i hi
    exact hseed i (List.mem_range.mp hi)

private theorem reduction_foldlM_lift {α β ι ε : Type} (embed : α → β)
    (step : α → ι → Except ε α) (target : β → ι → Except ε β)
    (keys : List ι) :
    (∀ x i, i ∈ keys → target (embed x) i = (step x i).map embed) →
    ∀ seed, keys.foldlM target (embed seed) = (keys.foldlM step seed).map embed := by
  induction keys with
  | nil => intro _ seed; rfl
  | cons k keys ih =>
      intro h seed
      simp only [List.foldlM_cons]
      rw [h seed k List.mem_cons_self]
      cases hs : step seed k with
      | error e => simp only [hs, Except.map, bind, Except.bind]
      | ok next =>
          simp only [hs, Except.map, bind, Except.bind]
          exact ih (fun x i hi => h x i (List.mem_cons_of_mem k hi)) next

end JuliaLean.Reduce

namespace JuliaLean.Reduce

private def reductionArrayOf (ty : Ty) (m n : Nat) (data : List Val) : Arr :=
  ⟨ty, m, n, data⟩

private def reductionMappedOp (f : Val → R Val) (op : Val → Val → R Val)
    (a seed : Val) : R Val := do
  op seed (← f a)

private def reductionColumnStep (f : Val → R Val) (op : Val → Val → R Val)
    (A : Mat Val) (state : Arr) (j : Nat) : R Arr := do
  let jr := if state.n = 1 then 0 else j
  let v ← (A.col j).foldlM (fun seed a => reductionMappedOp f op a seed) (state.get jr)
  state.store jr v

private def reductionColumnWork (ty : Ty) (f : Val → R Val)
    (op : Val → Val → R Val) (A : Mat Val) (j : Nat) (seed : Val) : R Val := do
  let v ← (A.col j).foldlM (fun seed a => reductionMappedOp f op a seed) seed
  ty.convert v

private theorem reductionColumn_lift (ty : Ty) (f : Val → R Val)
    (op : Val → Val → R Val) (A : Mat Val) (data : List Val) :
    (List.range A.n).foldlM (reductionColumnStep f op A)
      (reductionArrayOf ty 1 A.n data) =
    ((List.range A.n).foldlM
      (reductionListUpdate .missing (reductionColumnWork ty f op A)) data).map
      (reductionArrayOf ty 1 A.n) := by
  apply reduction_foldlM_lift (reductionArrayOf ty 1 A.n)
    (reductionListUpdate .missing (reductionColumnWork ty f op A))
    (reductionColumnStep f op A) (List.range A.n)
  intro xs j hj
  have hbound : j < A.n := List.mem_range.mp hj
  have hindex : (if A.n = 1 then 0 else j) = j := by
    split <;> omega
  unfold reductionColumnStep reductionColumnWork reductionListUpdate Arr.get Arr.store
    reductionArrayOf
  dsimp only
  rw [hindex]
  cases hc : (A.col j).foldlM (fun seed a => reductionMappedOp f op a seed)
      (xs.getD j .missing) with
  | error e => simp only [hc, bind, Except.bind, Except.map]
  | ok v =>
      simp only [hc, bind, Except.bind]
      cases hv : ty.convert v <;> simp only [hv, bind, Except.bind, Except.map] <;> rfl

private theorem reductionColumns_seed_independent (ty : Ty) (f : Val → R Val)
    (op : Val → Val → R Val) (A : Mat Val) (leftSeed rightSeed : Val)
    (hseed : ∀ j, j < A.n →
      (A.col j).foldlM (fun seed a => reductionMappedOp f op a seed) leftSeed =
        (A.col j).foldlM (fun seed a => reductionMappedOp f op a seed) rightSeed) :
    (List.range A.n).foldlM (reductionColumnStep f op A)
      (reductionArrayOf ty 1 A.n (List.replicate A.n leftSeed)) =
    (List.range A.n).foldlM (reductionColumnStep f op A)
      (reductionArrayOf ty 1 A.n (List.replicate A.n rightSeed)) := by
  rw [reductionColumn_lift, reductionColumn_lift]
  apply congrArg (fun result : R (List Val) => result.map (reductionArrayOf ty 1 A.n))
  apply reductionUpdates_replicate .missing leftSeed rightSeed
    (reductionColumnWork ty f op A) A.n
  intro j hj
  unfold reductionColumnWork
  rw [hseed j hj]

private theorem reduction_foldlM_head {α β ε : Type} (step : α → β → Except ε α)
    (a : β) (rest : List β) (leftSeed rightSeed : α)
    (h : step leftSeed a = step rightSeed a) :
    (a :: rest).foldlM step leftSeed = (a :: rest).foldlM step rightSeed := by
  simp only [List.foldlM_cons]
  rw [h]

private def reductionRowStep (f : Val → R Val) (op : Val → Val → R Val)
    (A : Mat Val) (state : Arr) (j : Nat) : R Arr :=
  let jr := if state.n = 1 then 0 else j
  (List.range A.m).foldlM (fun current i => do
    let k := i + current.m * jr
    let a := A.data.getD (i + A.m * j) .missing
    let v ← reductionMappedOp f op a (current.get k)
    current.store k v) state

private def reductionRowFirstWork (ty : Ty) (f : Val → R Val)
    (op : Val → Val → R Val) (A : Mat Val) (i : Nat) (seed : Val) : R Val := do
  let v ← reductionMappedOp f op (A.data.getD i .missing) seed
  ty.convert v

private theorem reductionRowFirst_lift (ty : Ty) (f : Val → R Val)
    (op : Val → Val → R Val) (A : Mat Val) (data : List Val) :
    reductionRowStep f op A (reductionArrayOf ty A.m 1 data) 0 =
    ((List.range A.m).foldlM
      (reductionListUpdate .missing (reductionRowFirstWork ty f op A)) data).map
      (reductionArrayOf ty A.m 1) := by
  unfold reductionRowStep
  change (List.range A.m).foldlM
      (fun current i => do
        let k := i + current.m * 0
        let a := A.data.getD (i + A.m * 0) .missing
        let v ← reductionMappedOp f op a (current.get k)
        current.store k v) (reductionArrayOf ty A.m 1 data) = _
  apply reduction_foldlM_lift (reductionArrayOf ty A.m 1)
    (reductionListUpdate .missing (reductionRowFirstWork ty f op A)) _ (List.range A.m)
  intro xs i _
  simp only [reductionRowFirstWork, reductionListUpdate, Arr.get, Arr.store,
    reductionArrayOf, Nat.mul_zero, Nat.add_zero]
  cases hc : reductionMappedOp f op (A.data.getD i .missing) (xs.getD i .missing) with
  | error e => simp only [hc, bind, Except.bind, Except.map]
  | ok v =>
      simp only [hc, bind, Except.bind]
      cases hv : ty.convert v <;> simp only [hv, bind, Except.bind, Except.map] <;> rfl

private theorem reductionRowFirst_seed_independent (ty : Ty) (f : Val → R Val)
    (op : Val → Val → R Val) (A : Mat Val) (leftSeed rightSeed : Val)
    (hseed : ∀ i, i < A.m →
      reductionMappedOp f op (A.data.getD i .missing) leftSeed =
        reductionMappedOp f op (A.data.getD i .missing) rightSeed) :
    reductionRowStep f op A
      (reductionArrayOf ty A.m 1 (List.replicate A.m leftSeed)) 0 =
    reductionRowStep f op A
      (reductionArrayOf ty A.m 1 (List.replicate A.m rightSeed)) 0 := by
  rw [reductionRowFirst_lift, reductionRowFirst_lift]
  apply congrArg (fun result : R (List Val) => result.map (reductionArrayOf ty A.m 1))
  apply reductionUpdates_replicate .missing leftSeed rightSeed
    (reductionRowFirstWork ty f op A) A.m
  intro i hi
  unfold reductionRowFirstWork
  rw [hseed i hi]

private theorem reduction_range_head (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map Nat.succ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      calc
        List.range ((n + 1) + 1) = List.range (n + 1) ++ [n + 1] := List.range_succ
        _ = (0 :: (List.range n).map Nat.succ) ++ [n + 1] := by rw [ih]
        _ = 0 :: ((List.range n ++ [n]).map Nat.succ) := by
          simp only [List.map_append, List.map_cons, List.map_nil, List.cons_append]
        _ = 0 :: (List.range (n + 1)).map Nat.succ := by rw [List.range_succ]

private theorem reductionRows_seed_independent (ty : Ty) (f : Val → R Val)
    (op : Val → Val → R Val) (A : Mat Val) (leftSeed rightSeed : Val)
    (hn : 0 < A.n)
    (hseed : ∀ i, i < A.m →
      reductionMappedOp f op (A.data.getD i .missing) leftSeed =
        reductionMappedOp f op (A.data.getD i .missing) rightSeed) :
    (List.range A.n).foldlM (reductionRowStep f op A)
      (reductionArrayOf ty A.m 1 (List.replicate A.m leftSeed)) =
    (List.range A.n).foldlM (reductionRowStep f op A)
      (reductionArrayOf ty A.m 1 (List.replicate A.m rightSeed)) := by
  cases hdim : A.n with
  | zero => omega
  | succ n =>
      simp only [reduction_range_head, List.foldlM_cons]
      rw [reductionRowFirst_seed_independent ty f op A leftSeed rightSeed hseed]

private theorem reductionColumnFirst_singleton (ty : Ty) (f : Val → R Val)
    (op : Val → Val → R Val) (A : Mat Val) (leftSeed rightSeed : Val)
    (hseed :
      (A.col 0).foldlM (fun seed a => reductionMappedOp f op a seed) leftSeed =
        (A.col 0).foldlM (fun seed a => reductionMappedOp f op a seed) rightSeed) :
    reductionColumnStep f op A (reductionArrayOf ty 1 1 [leftSeed]) 0 =
      reductionColumnStep f op A (reductionArrayOf ty 1 1 [rightSeed]) 0 := by
  change (do
    let v ← (A.col 0).foldlM (fun seed a => reductionMappedOp f op a seed) leftSeed
    let w ← ty.convert v
    pure (reductionArrayOf ty 1 1 [w])) =
    (do
      let v ← (A.col 0).foldlM (fun seed a => reductionMappedOp f op a seed) rightSeed
      let w ← ty.convert v
      pure (reductionArrayOf ty 1 1 [w]))
  rw [hseed]

private theorem reductionColumns_singleton_seed_independent (ty : Ty) (f : Val → R Val)
    (op : Val → Val → R Val) (A : Mat Val) (leftSeed rightSeed : Val)
    (hn : 0 < A.n)
    (hseed :
      (A.col 0).foldlM (fun seed a => reductionMappedOp f op a seed) leftSeed =
        (A.col 0).foldlM (fun seed a => reductionMappedOp f op a seed) rightSeed) :
    (List.range A.n).foldlM (reductionColumnStep f op A)
      (reductionArrayOf ty 1 1 [leftSeed]) =
    (List.range A.n).foldlM (reductionColumnStep f op A)
      (reductionArrayOf ty 1 1 [rightSeed]) := by
  cases hdim : A.n with
  | zero => omega
  | succ n =>
      simp only [reduction_range_head, List.foldlM_cons]
      rw [reductionColumnFirst_singleton ty f op A leftSeed rightSeed hseed]

end JuliaLean.Reduce

namespace JuliaLean.Reduce

private theorem reductionMappedMatrix_row (g : Val → Val) (hmissing : g .missing = .missing)
    (A : Mat Val) (i : Nat) :
    (reductionMappedMatrix g A).row i = (A.row i).map g := by
  simp only [reductionMappedMatrix, Mat.row, List.map_map]
  apply congrArg (fun f : Nat → Val => (List.range A.n).map f)
  funext j
  change (A.data.map g).getD (i + A.m * j) .missing =
    g (A.data.getD (i + A.m * j) .missing)
  simpa only [hmissing] using reduction_getD_map g A.data (i + A.m * j) .missing

private theorem reductionMappedMatrix_slice (g : Val → Val)
    (hmissing : g .missing = .missing) (A : Mat Val) (d k : Nat) :
    (reductionMappedMatrix g A).slice d k = (A.slice d k).map g := by
  unfold Mat.slice
  by_cases hd : d = 1
  · simp only [hd, ite_true]
    exact reductionMappedMatrix_col g A k
  · simp only [hd, ite_false]
    exact reductionMappedMatrix_row g hmissing A k

private theorem reductionAbs_scalar_map (xs : List Val) (hne : xs ≠ []) :
    Vec.maxAbs (.int .i64) xs = Vec.maximum (xs.map Val.vabs) := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons a xs =>
      cases xs with
      | nil => rfl
      | cons b rest =>
          change (if rest.length + 2 < 16 then
              Except.ok (rest.foldl (fun v x => Val.vmax v (Val.vabs x))
                (Val.vmax (Val.vabs a) (Val.vabs b)))
            else Except.ok (mrImpl Val.vabs Val.vmax Val.vabs 1024 a (b :: rest))) =
            (if (rest.map Val.vabs).length + 2 < 16 then
              Except.ok ((rest.map Val.vabs).foldl Val.vmax
                (Val.vmax (Val.vabs a) (Val.vabs b)))
            else Except.ok (mrImpl id Val.vmax id 1024 (Val.vabs a) ((b :: rest).map Val.vabs)))
          simp only [List.length_map]
          by_cases hsmall : rest.length + 2 < 16
          · simp only [hsmall, ite_true]
            rw [reduction_foldl_map]
          · simp only [hsmall, ite_false]
            rw [reduction_mrImpl_map]
            rfl

end JuliaLean.Reduce


/-!
Private array lift for the leading-block branch of mapreducedim.
-/

namespace JuliaLean.Reduce

private def reductionBlockStep (f : Val → R Val) (op : Val → Val → R Val)
    (blk : Nat) (A : Mat Val) (ls : Nat) (state : Arr) (k : Nat) : R Arr := do
  let blockv ← match A.data.drop (k * ls) with
    | [] => f .missing
    | a :: rest => mrImpl f (liftOp op) f blk a (rest.take (ls - 1))
  let r ← op (state.get k) blockv
  state.store k r

private def reductionBlockRaw (f : Val → R Val) (op : Val → Val → R Val)
    (blk : Nat) (A : Mat Val) (ls k : Nat) (seed : Val) : R Val := do
  let blockv ← match A.data.drop (k * ls) with
    | [] => f .missing
    | a :: rest => mrImpl f (liftOp op) f blk a (rest.take (ls - 1))
  op seed blockv

private def reductionBlockWork (ty : Ty) (f : Val → R Val)
    (op : Val → Val → R Val) (blk : Nat) (A : Mat Val) (ls k : Nat)
    (seed : Val) : R Val := do
  let r ← reductionBlockRaw f op blk A ls k seed
  ty.convert r

private theorem reductionBlocks_lift (ty : Ty) (f : Val → R Val)
    (op : Val → Val → R Val) (blk : Nat) (A : Mat Val) (ls rm rn count : Nat)
    (data : List Val) :
    (List.range count).foldlM (reductionBlockStep f op blk A ls)
      (reductionArrayOf ty rm rn data) =
    ((List.range count).foldlM
      (reductionListUpdate .missing (reductionBlockWork ty f op blk A ls)) data).map
      (reductionArrayOf ty rm rn) := by
  apply reduction_foldlM_lift (reductionArrayOf ty rm rn)
    (reductionListUpdate .missing (reductionBlockWork ty f op blk A ls))
    (reductionBlockStep f op blk A ls) (List.range count)
  intro xs k _
  have update (out : R Val) : (do
      let b ← out
      let value ← op (xs.getD k .missing) b
      (reductionArrayOf ty rm rn xs).store k value) =
      ((do
        let converted ← (do
          let value ← (do
            let b ← out
            op (xs.getD k .missing) b)
          ty.convert value)
        pure (xs.set k converted)) : R (List Val)).map (reductionArrayOf ty rm rn) := by
    cases out with
    | error e => rfl
    | ok b =>
      cases ho : op (xs.getD k .missing) b with
      | error e => simp only [bind, Except.bind, ho, Except.map]
      | ok value =>
        cases hc : ty.convert value <;>
          simp only [bind, Except.bind, ho, hc, Except.map, Arr.store, reductionArrayOf] <;> rfl
  cases hd : A.data.drop (k * ls) with
  | nil =>
    simpa only [reductionBlockStep, reductionListUpdate, reductionBlockWork, reductionBlockRaw,
      Arr.get, reductionArrayOf, hd]
      using update (f .missing)
  | cons a rest =>
    simpa only [reductionBlockStep, reductionListUpdate, reductionBlockWork, reductionBlockRaw,
      Arr.get, reductionArrayOf, hd]
      using update (mrImpl f (liftOp op) f blk a (rest.take (ls - 1)))

private theorem reductionBlocks_seed_independent (ty : Ty) (f : Val → R Val)
    (op : Val → Val → R Val) (blk : Nat) (A : Mat Val) (ls rm rn count : Nat)
    (leftSeed rightSeed : Val)
    (hseed : ∀ k, k < count →
      reductionBlockRaw f op blk A ls k leftSeed =
        reductionBlockRaw f op blk A ls k rightSeed) :
    (List.range count).foldlM (reductionBlockStep f op blk A ls)
      (reductionArrayOf ty rm rn (List.replicate count leftSeed)) =
    (List.range count).foldlM (reductionBlockStep f op blk A ls)
      (reductionArrayOf ty rm rn (List.replicate count rightSeed)) := by
  rw [reductionBlocks_lift, reductionBlocks_lift]
  apply congrArg (fun result : R (List Val) => result.map (reductionArrayOf ty rm rn))
  apply reductionUpdates_replicate .missing leftSeed rightSeed
    (reductionBlockWork ty f op blk A ls) count
  intro k hk
  unfold reductionBlockWork
  rw [hseed k hk]

end JuliaLean.Reduce

namespace JuliaLean.Reduce

private theorem reduction_getD_mem {α : Type} (xs : List α) (i : Nat) (fallback : α)
    (hi : i < xs.length) : xs.getD i fallback ∈ xs := by
  induction xs generalizing i with
  | nil => simp only [List.length_nil] at hi; omega
  | cons x xs ih =>
      cases i with
      | zero => exact List.mem_cons_self
      | succ i =>
          apply List.mem_cons_of_mem x
          apply ih i
          simp only [List.length_cons] at hi
          omega

private theorem reduction_getD_take {α : Type} (xs : List α) (n i : Nat) (fallback : α)
    (hi : i < n) : (xs.take n).getD i fallback = xs.getD i fallback := by
  induction n generalizing xs i with
  | zero => omega
  | succ n ih =>
      cases xs with
      | nil => cases i <;> rfl
      | cons x xs =>
          simp only [List.take_succ_cons]
          cases i with
          | zero => rfl
          | succ i =>
              apply ih xs i
              omega

private theorem reduction_drop_head {α : Type} (xs : List α) (k : Nat)
    (a : α) (rest : List α) (fallback : α) (h : xs.drop k = a :: rest) :
    xs.getD k fallback = a := by
  induction k generalizing xs with
  | zero =>
      change xs = a :: rest at h
      rw [h]
      rfl
  | succ k ih =>
      cases xs with
      | nil => cases h
      | cons x xs =>
          apply ih xs
          exact h

private theorem reduction_drop_nonempty {α : Type} (xs : List α) (k : Nat)
    (hk : k < xs.length) : ∃ a rest, xs.drop k = a :: rest := by
  cases hd : xs.drop k with
  | nil =>
      have hlen := congrArg List.length hd
      simp only [List.length_drop, List.length_nil] at hlen
      omega
  | cons a rest => exact ⟨a, rest, rfl⟩

private theorem reduction_column_head (A : Mat Val) (j : Nat)
    (hwf : A.WF) (hm : 0 < A.m) (hj : j < A.n) :
    ∃ a rest, A.col j = a :: rest ∧ a = A.data.getD (A.m * j) .missing := by
  have hindex : A.m * j < A.data.length := by
    rw [hwf]
    exact Nat.mul_lt_mul_of_pos_left hj hm
  obtain ⟨a, rest, hd⟩ := reduction_drop_nonempty A.data (A.m * j) hindex
  have hfirst := reduction_drop_head A.data (A.m * j) a rest .missing hd
  refine ⟨a, rest.take (A.m - 1), ?_, hfirst.symm⟩
  unfold Mat.col
  rw [hd]
  cases heq : A.m with
  | zero => omega
  | succ m => simp [List.take_succ_cons, heq]

private theorem reduction_firstSlice_nonempty (A : Mat Val) (d : Nat)
    (hwf : A.WF) (hm : 0 < A.m) (hn : 0 < A.n) (hd : d = 1 ∨ d = 2) :
    firstSlice A d ≠ [] := by
  have hmne : A.m ≠ 0 := by omega
  have hnne : A.n ≠ 0 := by omega
  rcases hd with rfl | rfl
  · have hlen : (A.row 0).length = A.n := by simp [Mat.row]
    intro h
    have hr : A.row 0 = [] := by simpa [firstSlice, hmne] using h
    have hz := congrArg List.length hr
    simp only [hlen, List.length_nil] at hz
    omega
  · obtain ⟨a, rest, hc, _⟩ := reduction_column_head A 0 hwf hm hn
    intro h
    have hr : A.col 0 = [] := by simpa [firstSlice, hnne] using h
    rw [hc] at hr
    cases hr

private theorem reduction_firstSlice_mem_data (A : Mat Val) (d : Nat)
    (hwf : A.WF) (hm : 0 < A.m) (hn : 0 < A.n) (hd : d = 1 ∨ d = 2)
    (v : Val) (hv : v ∈ firstSlice A d) : v ∈ A.data := by
  have hmne : A.m ≠ 0 := by omega
  have hnne : A.n ≠ 0 := by omega
  rcases hd with rfl | rfl
  · have hr : v ∈ A.row 0 := by simpa [firstSlice, hmne] using hv
    change v ∈ (List.range A.n).map (fun j => A.data.getD (0 + A.m * j) .missing) at hr
    obtain ⟨j, hj, hvalue⟩ := List.mem_map.mp hr
    have hjn := List.mem_range.mp hj
    have hindex : A.m * j < A.data.length := by
      rw [hwf]
      exact Nat.mul_lt_mul_of_pos_left hjn hm
    rw [← hvalue]
    simpa only [Nat.zero_add] using reduction_getD_mem A.data (A.m * j) .missing hindex
  · have hc : v ∈ A.col 0 := by simpa [firstSlice, hnne] using hv
    unfold Mat.col at hc
    apply reductionBlock_mem_drop (A.m * 0) A.data v
    exact reductionBlock_mem_take A.m (A.data.drop (A.m * 0)) v hc

private theorem reduction_firstRow_mem (A : Mat Val) (j : Nat)
    (hm : 0 < A.m) (hj : j < A.n) :
    A.data.getD (A.m * j) .missing ∈ firstSlice A 1 := by
  have hmne : A.m ≠ 0 := by omega
  have hr : A.data.getD (A.m * j) .missing ∈ A.row 0 := by
    apply List.mem_map.mpr
    exact ⟨j, List.mem_range.mpr hj, by simp only [Nat.zero_add]; rfl⟩
  simpa [firstSlice, hmne] using hr

private theorem reduction_firstColumn_mem (A : Mat Val) (i : Nat)
    (hwf : A.WF) (hn : 0 < A.n) (hi : i < A.m) :
    A.data.getD i .missing ∈ firstSlice A 2 := by
  have hnne : A.n ≠ 0 := by omega
  have hsize : A.m ≤ A.data.length := by
    rw [hwf]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left A.m (show 1 ≤ A.n by omega)
  have htake : i < (A.data.take A.m).length := by
    rw [List.length_take, Nat.min_eq_left hsize]
    exact hi
  have hv := reduction_getD_mem (A.data.take A.m) i .missing htake
  rw [reduction_getD_take A.data A.m i .missing hi] at hv
  simpa [firstSlice, hnne, Mat.col] using hv

end JuliaLean.Reduce

namespace JuliaLean.Reduce

private theorem reductionMapped_native_absorb (seed : JInt .i64) (v : Val)
    (hseed0 : 0 ≤ seed.val)
    (hv : ∃ x : JInt .i64, v = .int .i64 x ∧ seed.val ≤ x.val) :
    reductionMappedOp (fun x => .ok x) (fun x y => .ok (Val.vmax x y))
      v (.int .i64 (JInt.lit .i64 0)) =
    reductionMappedOp (fun x => .ok x) (fun x y => .ok (Val.vmax x y))
      v (.int .i64 seed) := by
  obtain ⟨x, rfl, hx⟩ := hv
  change Except.ok (Val.vmax (.int .i64 (JInt.lit .i64 0)) (.int .i64 x)) =
    Except.ok (Val.vmax (.int .i64 seed) (.int .i64 x))
  have hz : (JInt.lit .i64 0).val ≤ x.val := by
    change (0 : Int) ≤ x.val
    omega
  rw [reductionBlock_max_absorb _ _ hz, reductionBlock_max_absorb _ _ hx]

private theorem reductionColumn_firstRow_absorb (A : Mat Val) (seed : JInt .i64)
    (hwf : A.WF) (hm : 0 < A.m) (hseed0 : 0 ≤ seed.val)
    (hvalues : ∀ v ∈ firstSlice A 1, ∃ x : JInt .i64,
      v = .int .i64 x ∧ seed.val ≤ x.val) (j : Nat) (hj : j < A.n) :
    (A.col j).foldlM
      (fun acc a => reductionMappedOp (fun x => .ok x)
        (fun x y => .ok (Val.vmax x y)) a acc) (.int .i64 (JInt.lit .i64 0)) =
    (A.col j).foldlM
      (fun acc a => reductionMappedOp (fun x => .ok x)
        (fun x y => .ok (Val.vmax x y)) a acc) (.int .i64 seed) := by
  obtain ⟨a, rest, hcol, ha⟩ := reduction_column_head A j hwf hm hj
  rw [hcol]
  apply reduction_foldlM_head
  apply reductionMapped_native_absorb seed a hseed0
  apply hvalues a
  rw [ha]
  exact reduction_firstRow_mem A j hm hj

private theorem reductionColumn_firstColumn_absorb (A : Mat Val) (seed : JInt .i64)
    (hwf : A.WF) (hm : 0 < A.m) (hn : 0 < A.n) (hseed0 : 0 ≤ seed.val)
    (hvalues : ∀ v ∈ firstSlice A 2, ∃ x : JInt .i64,
      v = .int .i64 x ∧ seed.val ≤ x.val) :
    (A.col 0).foldlM
      (fun acc a => reductionMappedOp (fun x => .ok x)
        (fun x y => .ok (Val.vmax x y)) a acc) (.int .i64 (JInt.lit .i64 0)) =
    (A.col 0).foldlM
      (fun acc a => reductionMappedOp (fun x => .ok x)
        (fun x y => .ok (Val.vmax x y)) a acc) (.int .i64 seed) := by
  obtain ⟨a, rest, hcol, _⟩ := reduction_column_head A 0 hwf hm hn
  rw [hcol]
  apply reduction_foldlM_head
  apply reductionMapped_native_absorb seed a hseed0
  apply hvalues a
  have ha : a ∈ A.col 0 := by rw [hcol]; exact List.mem_cons_self
  have hnne : A.n ≠ 0 := by omega
  simpa [firstSlice, hnne] using ha

private theorem reductionBlock_native_absorb (A : Mat Val) (ls k : Nat)
    (seed : JInt .i64) (hseed0 : 0 ≤ seed.val)
    (hall : ∀ v ∈ A.data, ∃ x : JInt .i64, v = .int .i64 x ∧ 0 ≤ x.val)
    (hindex : k * ls < A.data.length)
    (hfirst : ∃ x : JInt .i64,
      A.data.getD (k * ls) .missing = .int .i64 x ∧ seed.val ≤ x.val) :
    reductionBlockRaw (fun x => .ok x) (fun x y => .ok (Val.vmax x y)) 1024 A ls k
      (.int .i64 (JInt.lit .i64 0)) =
    reductionBlockRaw (fun x => .ok x) (fun x y => .ok (Val.vmax x y)) 1024 A ls k
      (.int .i64 seed) := by
  obtain ⟨a, rest, hd⟩ := reduction_drop_nonempty A.data (k * ls) hindex
  have ha := reduction_drop_head A.data (k * ls) a rest .missing hd
  obtain ⟨x, hx, hbound⟩ := hfirst
  have hax : a = .int .i64 x := ha.symm.trans hx
  unfold reductionBlockRaw
  rw [hd]
  apply reductionBlock_seed_absorption (fun v => .ok v) 1024 a
    (rest.take (ls - 1)) x seed
  · rw [hax]
  · intro v hv
    have hr := reductionBlock_mem_take (ls - 1) rest v hv
    have hdrop : v ∈ A.data.drop (k * ls) := by
      rw [hd]
      exact List.mem_cons_of_mem a hr
    obtain ⟨y, hy, _⟩ := hall v
      (reductionBlock_mem_drop (k * ls) A.data v hdrop)
    exact ⟨y, congrArg Except.ok hy⟩
  · exact hseed0
  · exact hbound

private theorem reductionZeroSeed_equiv (A : Mat Val) (d : Nat) (seed : JInt .i64)
    (hwf : A.WF) (hm : 0 < A.m) (hn : 0 < A.n) (hd : d = 1 ∨ d = 2)
    (hall : ∀ v ∈ A.data, ∃ x : JInt .i64, v = .int .i64 x ∧ 0 ≤ x.val)
    (hseed0 : 0 ≤ seed.val)
    (hvalues : ∀ v ∈ firstSlice A d, ∃ x : JInt .i64,
      v = .int .i64 x ∧ seed.val ≤ x.val) :
    (do
      let initial ← initArray (.int .i64) A.m A.n d (.int .i64 (JInt.lit .i64 0))
      mapreducedim (fun x => .ok x) (fun x y => .ok (Val.vmax x y)) 1024 initial A d) =
    (do
      let initial ← initArray (.int .i64) A.m A.n d (.int .i64 seed)
      mapreducedim (fun x => .ok x) (fun x y => .ok (Val.vmax x y)) 1024 initial A d) := by
  have hnotempty : A.m * A.n ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hm hn)
  rcases hd with rfl | rfl
  · simp only [initArray, reducedShape, if_true, Ty.convert, Ty.isa, Val.typeOf,
      decide_true, if_pos (Eq.refl true), Nat.one_mul, bind, Except.bind, Pure.pure, Except.pure]
    unfold mapreducedim
    simp only [hnotempty, ite_false, List.length_replicate]
    by_cases hlarge : 16 < A.m
    · have hls : lsiz A.m A.n 1 = A.m := by
        simp [lsiz, show 1 < A.m by omega]
      simp only [hls, hlarge, ite_true]
      change (List.range A.n).foldlM
          (reductionBlockStep (fun x => .ok x) (fun x y => .ok (Val.vmax x y)) 1024 A A.m)
          (reductionArrayOf (.int .i64) 1 A.n
            (List.replicate A.n (.int .i64 (JInt.lit .i64 0)))) =
        (List.range A.n).foldlM
          (reductionBlockStep (fun x => .ok x) (fun x y => .ok (Val.vmax x y)) 1024 A A.m)
          (reductionArrayOf (.int .i64) 1 A.n (List.replicate A.n (.int .i64 seed)))
      apply reductionBlocks_seed_independent
      intro k hk
      apply reductionBlock_native_absorb A A.m k seed hseed0 hall
      · rw [hwf]
        simpa only [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hk hm
      · apply hvalues
        simpa only [Nat.mul_comm] using reduction_firstRow_mem A k hm hk
    · have hls : ¬ lsiz A.m A.n 1 > 16 := by
        simp only [lsiz, if_pos rfl]
        by_cases hm1 : 1 < A.m <;> simp [hm1, hlarge]
      simp only [hls, ite_false, if_pos rfl]
      change (List.range A.n).foldlM
          (reductionColumnStep (fun x => .ok x) (fun x y => .ok (Val.vmax x y)) A)
          (reductionArrayOf (.int .i64) 1 A.n
            (List.replicate A.n (.int .i64 (JInt.lit .i64 0)))) =
        (List.range A.n).foldlM
          (reductionColumnStep (fun x => .ok x) (fun x y => .ok (Val.vmax x y)) A)
          (reductionArrayOf (.int .i64) 1 A.n (List.replicate A.n (.int .i64 seed)))
      apply reductionColumns_seed_independent
      exact reductionColumn_firstRow_absorb A seed hwf hm hseed0 hvalues
  · simp only [initArray, reducedShape, show (2 : Nat) ≠ 1 by decide, ite_false,
      if_true, Ty.convert, Ty.isa, Val.typeOf, decide_true, if_pos (Eq.refl true),
      Nat.mul_one, bind, Except.bind, Pure.pure, Except.pure]
    unfold mapreducedim
    simp only [hnotempty, ite_false, List.length_replicate]
    by_cases hmone : A.m = 1
    · rw [hmone]
      by_cases hlarge : 16 < A.n
      · have hls : lsiz 1 A.n 2 = A.n := by
          simp [lsiz, show 1 < A.n by omega]
        simp only [hls, hlarge, ite_true]
        change (List.range 1).foldlM
            (reductionBlockStep (fun x => .ok x) (fun x y => .ok (Val.vmax x y)) 1024 A A.n)
            (reductionArrayOf (.int .i64) 1 1
              (List.replicate 1 (.int .i64 (JInt.lit .i64 0)))) =
          (List.range 1).foldlM
            (reductionBlockStep (fun x => .ok x) (fun x y => .ok (Val.vmax x y)) 1024 A A.n)
            (reductionArrayOf (.int .i64) 1 1 (List.replicate 1 (.int .i64 seed)))
        apply reductionBlocks_seed_independent
        intro k hk
        have hk0 : k = 0 := by omega
        subst k
        apply reductionBlock_native_absorb A A.n 0 seed hseed0 hall
        · rw [hwf]
          simpa only [Nat.zero_mul] using Nat.mul_pos hm hn
        · apply hvalues
          simpa only [Nat.zero_mul] using reduction_firstColumn_mem A 0 hwf hn hm
      · have hls : ¬ lsiz 1 A.n 2 > 16 := by
          simp only [lsiz, show (2 : Nat) ≠ 1 by decide, ite_false, if_pos rfl]
          by_cases hn1 : 1 < A.n <;> simp [hn1, hlarge]
        simp only [hls, ite_false, if_pos rfl]
        change (List.range A.n).foldlM
            (reductionColumnStep (fun x => .ok x) (fun x y => .ok (Val.vmax x y)) A)
            (reductionArrayOf (.int .i64) 1 1 [.int .i64 (JInt.lit .i64 0)]) =
          (List.range A.n).foldlM
            (reductionColumnStep (fun x => .ok x) (fun x y => .ok (Val.vmax x y)) A)
            (reductionArrayOf (.int .i64) 1 1 [.int .i64 seed])
        apply reductionColumns_singleton_seed_independent
        · exact hn
        · exact reductionColumn_firstColumn_absorb A seed hwf hm hn hseed0 hvalues
    · have hls : ¬ lsiz A.m A.n 2 > 16 := by
        simp only [lsiz, show (2 : Nat) ≠ 1 by decide, ite_false, if_pos rfl,
          hmone, ite_false]
        by_cases hn1 : 1 < A.n <;> simp [hn1]
      simp only [hls, hmone, ite_false]
      change (List.range A.n).foldlM
          (reductionRowStep (fun x => .ok x) (fun x y => .ok (Val.vmax x y)) A)
          (reductionArrayOf (.int .i64) A.m 1
            (List.replicate A.m (.int .i64 (JInt.lit .i64 0)))) =
        (List.range A.n).foldlM
          (reductionRowStep (fun x => .ok x) (fun x y => .ok (Val.vmax x y)) A)
          (reductionArrayOf (.int .i64) A.m 1 (List.replicate A.m (.int .i64 seed)))
      apply reductionRows_seed_independent
      · exact hn
      · intro i hi
        apply reductionMapped_native_absorb seed (A.data.getD i .missing) hseed0
        exact hvalues _ (reduction_firstColumn_mem A i hwf hn hi)

end JuliaLean.Reduce

namespace JuliaLean.Reduce

/-- The absolute-value specialization and ordinary maximum have the same
    dimensional kernel once the absolute values cannot overflow. -/
private theorem reductionMaxAbs_bridge (A : Mat Val) (d : Nat)
    (hwf : A.WF) (hd : d = 1 ∨ d = 2) (hm : 0 < A.m) (hn : 0 < A.n)
    (hall : ∀ v ∈ A.data, ∃ x : JInt .i64,
      v = .int .i64 x ∧ ReasonableJInt x) :
    maxAbsDims (.int .i64) A d =
      maxminDims (fun x => .ok x) true (.int .i64)
        (reductionMappedMatrix Val.vabs A) d := by
  let B := reductionMappedMatrix Val.vabs A
  have hwfB : B.WF := by
    change (A.data.map Val.vabs).length = A.m * A.n
    simpa only [Mat.WF, List.length_map] using hwf
  have hallB : ∀ v ∈ B.data, ∃ x : JInt .i64,
      v = .int .i64 x ∧ 0 ≤ x.val := by
    intro v hv
    obtain ⟨a, ha, hav⟩ := List.mem_map.mp hv
    obtain ⟨x, rfl, hx⟩ := hall a ha
    obtain ⟨y, hy, hnonneg⟩ := reductionAbs64_nonnegative x hx
    exact ⟨y, hav.symm.trans hy, hnonneg⟩
  have hslice : ∀ v ∈ firstSlice B d, ∃ x : JInt .i64,
      v = .int .i64 x ∧ 0 ≤ x.val := by
    intro v hv
    exact hallB v (reduction_firstSlice_mem_data B d hwfB hm hn hd v hv)
  obtain ⟨seed, hseed0, hinit, hvalues⟩ :=
    reduction_initMinMax64 B d hm hn
      (reduction_firstSlice_nonempty B d hwfB hm hn hd) hslice
  have hseed := reductionZeroSeed_equiv B d seed hwfB hm hn hd hallB hseed0 hvalues
  have hkernel :
      (fun initial : Arr =>
        mapreducedim (fun x => .ok (Val.vabs x))
          (fun x y => .ok (Val.vmax x y)) 1024 initial A d) =
      (fun initial : Arr =>
        mapreducedim (fun x => .ok x)
          (fun x y => .ok (Val.vmax x y)) 1024 initial B d) := by
    funext initial
    exact (reduction_mapreducedim_map Val.vabs rfl (fun x => .ok x)
      (fun x y => .ok (Val.vmax x y)) 1024 initial A d).symm
  have habs : maxAbsDims (.int .i64) A d =
      (do
        let initial ← initArray (.int .i64) B.m B.n d (.int .i64 (JInt.lit .i64 0))
        mapreducedim (fun x => .ok x)
          (fun x y => .ok (Val.vmax x y)) 1024 initial B d) := by
    exact congrArg (fun next : Arr → R Arr => do
      let initial ← initArray (.int .i64) B.m B.n d (.int .i64 (JInt.lit .i64 0))
      next initial) hkernel
  rw [habs, hseed]
  change (do
      let initial ← initArray (.int .i64) B.m B.n d (.int .i64 seed)
      mapreducedim (fun x => .ok x)
        (fun x y => .ok (Val.vmax x y)) 1024 initial B d) =
    (do
      let initial ← initMinMax (fun x => .ok x) true (.int .i64) (.int .i64) B d
      mapreducedim (fun x => .ok x)
        (fun x y => .ok (Val.vmax x y)) 1024 initial B d)
  rw [hinit]

end JuliaLean.Reduce


namespace JuliaLean.ReduceCov.Dims

open JuliaLean.Reasonable

private theorem findMaxSmall_failure :
    findMaxInplace false 100 [1, 2] ≠ ([1, 2] : List Int).foldl max 100 := by
  decide

end JuliaLean.ReduceCov.Dims

namespace JuliaLean.Reduce

/-- The statement, restricted only on the input shape and dimension. -/
def AnyDimsSlicesReasonable : Prop :=
  ∀ (A : Mat Val) (d : Nat),
    reductionMatrixReasonable A → ReasonableInt (Int.ofNat d) →
    A.WF → (d = 1 ∨ d = 2) → 0 < A.m → 0 < A.n →
    (∀ x ∈ A.data, x = .missing ∨ x = .bool true ∨ x = .bool false) →
    ∃ Rr, anyDims id A d = .ok Rr ∧
      ∀ k < Rr.data.length, Vec.any id (A.slice d k) = .ok (Rr.get k)

theorem AnyDimsSlicesReasonable_weaken :
    AnyDimsSlices → AnyDimsSlicesReasonable := by
  intro h A d _ _
  apply h A d

theorem AnyDimsSlicesReasonable_refuted : ¬ AnyDimsSlicesReasonable := by
  intro h
  rcases h reasonableMissingMatrix 1 reasonableMissingMatrix_bound (by decide)
      (by rfl) (Or.inl rfl) (by decide) (by decide)
      (by simp [reasonableMissingMatrix]) with ⟨Rr, hrun, _⟩
  have hc := congrArg Except.toOption hrun
  rw [reasonableMissingAny_error] at hc
  cases hc

def MaxDimsUnionReasonable : Prop :=
  ∀ (A : Mat Val) (d : Nat) (ty : Ty),
    reductionMatrixReasonable A → ReasonableInt (Int.ofNat d) →
    A.WF → (d = 1 ∨ d = 2) → 0 < A.m → 0 < A.n →
    (ty = .int .i64 ∨ ty = .f64 ∨ ty = .union (.int .i64) .f64) →
    (∀ x ∈ A.data, ty.isa x = true ∧ x.isnan = false) →
    ∃ Rr, maxminDims (fun x => .ok x) true ty A d = .ok Rr ∧
      ∀ k < Rr.data.length, ∃ y, Vec.maximum (A.slice d k) = .ok y ∧ Val.numEq (Rr.get k) y

theorem MaxDimsUnionReasonable_weaken :
    MaxDimsUnion → MaxDimsUnionReasonable := by
  intro h A d ty _ _
  apply h A d ty

theorem MaxDimsUnionReasonable_refuted : ¬ MaxDimsUnionReasonable := by
  intro h
  have hmat : reductionMatrixReasonable ⟨2, 1, [Val.i64 1, .f64 f2p5]⟩ := by
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · change ReasonableJInt (JInt.lit .i64 1)
      decide
    · change ReasonableF64 f2p5
      decide
  obtain ⟨Rr, hR, -⟩ := h ⟨2, 1, [Val.i64 1, .f64 f2p5]⟩ 1 (.union (.int .i64) .f64)
    hmat (by decide) rfl (.inl rfl) (by decide) (by decide) (.inr (.inr rfl)) (by decide)
  have he : maxminDims (fun x => .ok x) true (.union (.int .i64) .f64)
      ⟨2, 1, [Val.i64 1, .f64 f2p5]⟩ 1 = .error .inexactError := by decide
  rw [he] at hR
  cases hR

def MaxDimsMissingReasonable : Prop :=
  ∀ (A : Mat Val) (d : Nat) (isMax : Bool),
    reductionMatrixReasonable A → ReasonableInt (Int.ofNat d) →
    A.WF → (d = 1 ∨ d = 2) → 0 < A.m → 0 < A.n →
    (∀ x ∈ A.data, x = .missing) →
    ∃ Rr, maxminDims (fun x => .ok x) isMax .missing A d = .ok Rr ∧
      ∀ k < Rr.data.length, Rr.get k = .missing

theorem MaxDimsMissingReasonable_weaken :
    MaxDimsMissing → MaxDimsMissingReasonable := by
  intro h A d isMax _ _
  apply h A d isMax

theorem MaxDimsMissingReasonable_refuted : ¬ MaxDimsMissingReasonable := by
  intro h
  rcases h reasonableMissingMatrix 1 true reasonableMissingMatrix_bound (by decide)
      (by rfl) (Or.inl rfl) (by decide) (by decide)
      (by simp [reasonableMissingMatrix]) with ⟨Rr, hrun, _⟩
  have hc := congrArg Except.toOption hrun
  rw [reasonableMissingMaximum_error] at hc
  cases hc

def MaxAbsDimsReasonable : Prop :=
  ∀ (A : Mat Val) (d : Nat),
    reductionMatrixReasonable A → ReasonableInt (Int.ofNat d) →
    A.WF → (d = 1 ∨ d = 2) → 0 < A.m → 0 < A.n →
    (∀ x ∈ A.data, ∃ y, x = .int .i64 y) →
    ∃ Rr, maxAbsDims (.int .i64) A d = .ok Rr ∧
      ∀ k < Rr.data.length, Vec.maxAbs (.int .i64) (A.slice d k) = .ok (Rr.get k)

theorem MaxAbsDimsReasonable_weaken :
    MaxAbsDims → MaxAbsDimsReasonable := by
  intro h A d _ _
  apply h A d

def SumDimsInitReasonable : Prop :=
  ∀ (t s : IntTy) (A : Mat Val) (d : Nat),
    reductionMatrixReasonable A → ReasonableInt (Int.ofNat d) →
    smallTy t → smallTy s → A.WF → (d = 1 ∨ d = 2) →
    (∀ x ∈ A.data, ∃ y, x = .int t y) →
    ∃ Rr, mapreduceDimsInit (fun x => .ok x) (fun x y => .ok (Val.addSum x y)) 1024
        (.int s (JInt.lit s 0)) A d = .ok Rr ∧
      ∀ k < Rr.data.length,
        Val.intVal (Rr.get k) = Val.intVal (Vec.sumInit (.int s (JInt.lit s 0)) (A.slice d k))

theorem SumDimsInitReasonable_weaken :
    SumDimsInit → SumDimsInitReasonable := by
  intro h t s A d _ _
  apply h t s A d

theorem SumDimsInitReasonable_refuted : ¬ SumDimsInitReasonable := by
  intro h
  rcases h .i8 .i8 reasonableNarrowMatrix 1 reasonableNarrowMatrix_bound (by decide)
      (by decide) (by decide) (by rfl) (Or.inl rfl)
      (by
        intro v hv
        have he : v = Val.int .i8 (JInt.lit .i8 100) := by
          simpa only [reasonableNarrowMatrix, List.mem_cons, List.not_mem_nil, or_false, or_self] using hv
        exact ⟨_, he⟩) with ⟨Rr, hrun, _⟩
  have hc := congrArg Except.toOption hrun
  rw [reasonableNarrowSum_error] at hc
  cases hc

end JuliaLean.Reduce


namespace JuliaLean.Reduce

theorem MaxAbsDimsReasonable_proven : MaxAbsDimsReasonable := by
  intro A d hreasonable _ hwf hd hm hn htypes
  have hall : ∀ v ∈ A.data, ∃ x : JInt .i64,
      v = .int .i64 x ∧ ReasonableJInt x := by
    intro v hv
    obtain ⟨x, rfl⟩ := htypes v hv
    exact ⟨x, rfl, hreasonable.2.2.2 _ hv⟩
  let B := reductionMappedMatrix Val.vabs A
  have hwfB : B.WF := by
    change (A.data.map Val.vabs).length = A.m * A.n
    simpa only [Mat.WF, List.length_map] using hwf
  have htypesB : ∀ v ∈ B.data, ∃ x : JInt .i64, v = .int .i64 x := by
    intro v hv
    obtain ⟨a, ha, hav⟩ := List.mem_map.mp hv
    obtain ⟨x, rfl, hx⟩ := hall a ha
    obtain ⟨y, hy, _⟩ := reductionAbs64_nonnegative x hx
    exact ⟨y, hav.symm.trans hy⟩
  obtain ⟨Rr, hrun, _, _, hslices⟩ :=
    maxDimsInt_proven B d true hwfB hd hm hn htypesB
  refine ⟨Rr, ?_, ?_⟩
  · exact (reductionMaxAbs_bridge A d hwf hd hm hn hall).trans hrun
  · intro k hk
    have hs : Vec.maximum (B.slice d k) = .ok (Rr.get k) := hslices k hk
    have hmap : B.slice d k = (A.slice d k).map Val.vabs :=
      reductionMappedMatrix_slice Val.vabs rfl A d k
    have hne : A.slice d k ≠ [] := by
      intro hempty
      rw [hmap, hempty] at hs
      cases hs
    rw [reductionAbs_scalar_map _ hne, ← hmap]
    exact hs

end JuliaLean.Reduce

namespace JuliaLean.ReduceCov.Dims

/-- This proposition has no variable numeric input. -/
def InplaceEmptyErrorReasonable : Prop :=
  ∀ _ : Unit,
    initExtremaInplace true [] = .error (argErr "reducing over an empty collection is not allowed") ∧
    mapfirstForInit [] = .error (argErr "reducing over an empty collection is not allowed") ∧
    inplaceExtrema true [] = .error (argErr "reducing over an empty collection is not allowed")

theorem InplaceEmptyErrorReasonable_weaken :
    InplaceEmptyError → InplaceEmptyErrorReasonable := by
  intro h u
  apply h u

theorem InplaceEmptyErrorReasonable_refuted : ¬ InplaceEmptyErrorReasonable := by
  intro h
  have hc := h ()
  simp [initExtremaInplace, mapfirstForInit, inplaceExtrema, boundsErr, argErr] at hc

def FindInplaceInitReasonable : Prop :=
  (∀ (old : Int) (xs : List Int),
    ReasonableInt old → ReasonableInt (Int.ofNat xs.length) →
    (∀ x ∈ xs, ReasonableInt x) →
    findMaxInplace false old xs = xs.foldl max old) ∧
  (∀ (old : Int) (xs : List Int),
    ReasonableInt old → ReasonableInt (Int.ofNat xs.length) →
    (∀ x ∈ xs, ReasonableInt x) →
    findMinInplace false old xs = xs.foldl min old)

theorem FindInplaceInitReasonable_weaken :
    FindInplaceInit → FindInplaceInitReasonable := by
  intro h
  apply And.intro
  · intro old xs _ _ _
    apply h.1 old xs
  · intro old xs _ _ _
    apply h.2 old xs

theorem FindInplaceInitReasonable_refuted : ¬ FindInplaceInitReasonable := by
  intro h
  have hc := h.1 100 [1, 2] (by decide) (by decide)
    (by simp [ReasonableInt])
  exact findMaxSmall_failure hc

end JuliaLean.ReduceCov.Dims
namespace JuliaLean.Proofs.base.reducedim

open JuliaLean.Registry

def entries : List Entry := [
  { id := "reducedim-reshaped-default-errors", juliaFile := "base/reducedim.jl",
    juliaFns := ["_sum(::ReshapedArray, ::Colon)", "_prod(::ReshapedArray, ::Colon)",
      "_maximum(::ReshapedArray, ::Colon)", "_minimum(::ReshapedArray, ::Colon)", "_extrema(::ReshapedArray, ::Colon)"],
    statement := "Reshaped-array whole reductions use default initialization and preserve any exception from the parent reduction with no initial value.",
    source := "base/reducedim.jl:989-1004", status := .proven,
    prop := ``ReshapedDefaultErrors, thm := some ``reshapedDefaultErrors_proven },
  { id := "reducedim-reduced-axes-rank", juliaFile := "base/reducedim.jl",
    juliaFns := ["reduced_indices(::Indices, region)", "reduced_indices0(::Indices, region)"],
    statement := "Successful reduced-axis computation preserves the number of input axes, including the variant that preserves empty axes.",
    source := "base/reducedim.jl:20-28", status := .proven,
    prop := ``ReducedAxesRank, thm := some ``reducedAxesRank_proven },
  { id := "reduce-sumdims-exact", juliaFile := "base/reducedim.jl",
    juliaFns := ["sum(A; dims)", "mapreducedim!", "reducedim_init"],
    statement := "sum(A; dims=1 or 2) over a BitInteger matrix has the reduced shape and returns exact slice sums in Julia's widened result type (Int/UInt for small inputs), including the pairwise path.",
    source := "base/reducedim.jl:464-510 (sum dimensions docstrings)",
    status := .proven, prop := ``JuliaLean.Reduce.SumDimsExact, thm := some ``JuliaLean.Reduce.sumDimsExact_proven,
    notes := "The BitInteger matrix scope is essential: TopicSectionD.sumDimsExact_refuted shows that only(sum([-0.0]; dims=1)) is +0.0 while sum([-0.0]) is -0.0." },
  { id := "reduce-maxdims-int", juliaFile := "base/reducedim.jl",
    juliaFns := ["maximum(A; dims)", "minimum(A; dims)", "reducedim_init"],
    statement := "maximum/minimum(A; dims=1 or 2) on a nonempty Matrix{Int} has the reduced shape and equals maximum/minimum of each slice.",
    source := "base/reducedim.jl:613-743 (maximum/minimum dimensions docstrings)",
    status := .proven, prop := ``JuliaLean.Reduce.MaxDimsInt, thm := some ``JuliaLean.Reduce.maxDimsInt_proven,
    notes := "This covers implicit initialization. TopicSectionD.maxMinDimsExact_refuted shows that with Int64[2] and init=Int8(1), dims=1 stores Int8(2) while the whole reduction returns Int64(2)." },
  { id := "reduce-finddims-slices", juliaFile := "base/reducedim.jl",
    juliaFns := ["findmax(A; dims)", "findmin(A; dims)", "findminmax!"],
    statement := "findmax/findmin(A; dims=1 or 2) on a nonempty Matrix{Float64} returns each slice's extremal value and CartesianIndex.",
    source := "base/reducedim.jl:1096-1212 (findmin/findmax dimensions docstrings)",
    status := .proven, prop := ``JuliaLean.Reduce.FindDimsSlices, thm := some ``JuliaLean.Reduce.findDimsSlices_proven,
    notes := "The registered nonempty Float64 scope excludes the empty-shape witness in TopicSectionD.reducedimFindIdentity_refuted; reduce-finddims-empty-shape retains that case." },
  { id := "reduce-any-dims-missing", juliaFile := "base/reducedim.jl",
    juliaFns := ["any(A; dims)", "all(A; dims)", "or_any", "and_all"],
    statement := "any(A; dims) returns any(slice) for each slice of a Bool-and-missing matrix, with the same three-valued behavior as any(A).",
    source := "base/reducedim.jl:841-988 (all/any dimensions docstrings)",
    rprop := some ``JuliaLean.Reduce.AnyDimsSlicesReasonable,
    rweaken := some ``JuliaLean.Reduce.AnyDimsSlicesReasonable_weaken,
    rstatus := .refuted, rthm := some ``JuliaLean.Reduce.AnyDimsSlicesReasonable_refuted,
    status := .refuted, prop := ``JuliaLean.Reduce.AnyDimsSlices, thm := some ``JuliaLean.Reduce.anyDimsSlices_refuted,
    issue := "#58185 (related)",
    notes := "any([missing false]; dims=2) throws TypeError while any([missing false]) returns missing. all([missing true]; dims=2) throws by the analogous Bool assertion in and_all." },
  { id := "reduce-maxdims-union-eltype", juliaFile := "base/reducedim.jl",
    juliaFns := ["maximum(A; dims)", "minimum(A; dims)", "reducedim_init"],
    statement := "maximum(A; dims) with valid dimensions succeeds on nonempty matrices of Int, Float64, or Union{Int, Float64}, and each output is the maximum of its slice.",
    source := "base/reducedim.jl:613-743 (maximum/minimum dimensions docstrings)",
    rprop := some ``JuliaLean.Reduce.MaxDimsUnionReasonable,
    rweaken := some ``JuliaLean.Reduce.MaxDimsUnionReasonable_weaken,
    rstatus := .refuted, rthm := some ``JuliaLean.Reduce.MaxDimsUnionReasonable_refuted,
    status := .refuted, prop := ``JuliaLean.Reduce.MaxDimsUnion, thm := some ``JuliaLean.Reduce.maxDimsUnion_refuted,
    issue := "#55213, #32366, #58418 (related)",
    notes := "maximum(Union{Int,Float64}[1; 2.5;;]; dims=1) throws InexactError while the whole reduction returns 2.5. The valid dimension satisfies the added MaxMinUnionSuccess premise." },
  { id := "reduce-maxdims-all-missing", juliaFile := "base/reducedim.jl",
    juliaFns := ["maximum(A; dims)", "minimum(A; dims)", "reducedim_init"],
    statement := "maximum(A; dims) and minimum(A; dims) of a nonempty all-missing matrix return missing for every slice.",
    source := "base/reducedim.jl:613-743; base/missing.jl:129-137",
    rprop := some ``JuliaLean.Reduce.MaxDimsMissingReasonable,
    rweaken := some ``JuliaLean.Reduce.MaxDimsMissingReasonable_weaken,
    rstatus := .refuted, rthm := some ``JuliaLean.Reduce.MaxDimsMissingReasonable_refuted,
    status := .refuted, prop := ``JuliaLean.Reduce.MaxDimsMissing, thm := some ``JuliaLean.Reduce.maxDimsMissing_refuted,
    issue := "#35308 (related)",
    notes := "maximum([missing;;]; dims=1) and minimum([missing;;]; dims=1) call typemin/typemax on Union{} and throw." },
  { id := "reduce-maxabs-dims-typemin", juliaFile := "base/reducedim.jl",
    juliaFns := ["maximum(f, A; dims)", "maximum(abs, A; dims)", "maximum(abs2, A; dims)", "reducedim_init"],
    statement := "maximum(abs, A; dims) on a nonempty Matrix{Int} equals maximum(abs, slice) for every slice.",
    source := "base/reducedim.jl:641-664 (maximum(f, A; dims) docstring)",
    rprop := some ``JuliaLean.Reduce.MaxAbsDimsReasonable,
    rweaken := some ``JuliaLean.Reduce.MaxAbsDimsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Reduce.MaxAbsDimsReasonable_proven,
    status := .refuted, prop := ``JuliaLean.Reduce.MaxAbsDims, thm := some ``JuliaLean.Reduce.maxAbsDims_refuted,
    issue := "#54920 (related)",
    notes := "maximum(abs, [typemin(Int);;]; dims=1) returns [0;;], while the slice maximum is typemin(Int)." },
  { id := "reduce-sumdims-init-narrow", juliaFile := "base/reducedim.jl",
    juliaFns := ["sum(A; dims, init)", "count(A; dims, init)", "mapreduce(f, op, A; dims, init)"],
    statement := "sum(A; dims, init=zero(S)) over a small-integer matrix equals sum(slice; init=zero(S)) for every slice.",
    source := "base/reducedim.jl:328-352,485-510; base/reduce.jl:546-557",
    rprop := some ``JuliaLean.Reduce.SumDimsInitReasonable,
    rweaken := some ``JuliaLean.Reduce.SumDimsInitReasonable_weaken,
    rstatus := .refuted, rthm := some ``JuliaLean.Reduce.SumDimsInitReasonable_refuted,
    status := .refuted, prop := ``JuliaLean.Reduce.SumDimsInit, thm := some ``JuliaLean.Reduce.sumDimsInit_refuted,
    issue := "#58374, #58241 (related)",
    notes := "sum(Int8[100; 100;;]; dims=1, init=Int8(0)) throws InexactError storing 200 in Int8, while the whole reduction returns 200. TopicSectionD.mapreduceDimsSliceValues_refuted separately shows the broader implicit Float64 signed-zero discrepancy." },
  { id := "reduce-finddims-empty-shape", juliaFile := "base/reducedim.jl",
    juliaFns := ["findmax(A; dims)", "findmin(A; dims)", "argmax(A; dims)", "argmin(A; dims)"],
    statement := "findmax(A; dims) returns value and index arrays with the same reduced shape as sum(A; dims), including singleton axes for selected dimensions.",
    source := "base/reducedim.jl:1096-1212 (findmin/findmax dimensions docstrings)",
    rprop := some ``TopicSectionD.FindDimsAllShapesReasonable,
    rweaken := some ``TopicSectionD.findDimsAllShapesReasonable_weaken,
    rstatus := .refuted, rthm := some ``TopicSectionD.findDimsAllShapesReasonable_refuted,
    status := .refuted, prop := ``TopicSectionD.FindDimsAllShapes, thm := some ``TopicSectionD.findDimsAllShapes_refuted,
    issue := "#55628 (related)",
    notes := "For a 0-by-0 matrix and dims=1, findmax and findmin return 0-by-0 arrays while sum returns a 1-by-0 array." },

  { id := "multidimcov-reducedim-repair-find", juliaFile := "base/reducedim.jl",
    juliaFns := ["findminmax!(f, op, Rval, Rind, A)", "findmin!", "findmax!", "findmin(A; dims)", "findmax(A; dims)", "findmin(f, A; dims)", "findmax(f, A; dims)", "argmin", "argmax"],
    statement := "Find reductions return a matching extremal input index per slice; their value and index arrays have the reduced shape, argmin/argmax return the matching index array, and in-place methods update both outputs.",
    source := "base/reducedim.jl:1032-1288 (find methods)",
    rprop := some ``TopicSectionD.FindReductionsReasonable,
    rweaken := some ``TopicSectionD.findReductionsReasonable_weaken,
    rstatus := .refuted, rthm := some ``TopicSectionD.findReductionsReasonable_refuted,
    status := .refuted, prop := ``TopicSectionD.FindReductions, thm := some ``TopicSectionD.findReductions_refuted,
    issue := "#55628 (related)",
    notes := "The ordinary reduced-shape conjunct fails on a 0-by-0 matrix and dims=1, as in reduce-finddims-empty-shape." },
  { id := "reducedim-count-contract", juliaFile := "base/reducedim.jl",
    juliaFns := ["count(A; dims)", "count(f, A; dims)", "_count", "count!(R, A)", "count!(f, R, A)"],
    statement := "Count returns true predicate totals over the input or each selected slice, and count! updates its supplied output array.",
    source := "base/reducedim.jl:397-461 (count docstring and methods)",
    rprop := some ``TopicSectionD.CountReductionsReasonable,
    rweaken := some ``TopicSectionD.countReductionsReasonable_weaken,
    rstatus := .refuted, rthm := some ``TopicSectionD.countReductionsReasonable_refuted,
    status := .refuted, prop := ``TopicSectionD.CountReductions,
    thm := some ``TopicSectionD.countReductions_refuted, issue := "#59869 (related)",
    notes := "count([true, false]; init=0.0) throws a MethodError evaluating (n + x[i]) % Float64 instead of returning the tally 1.0. The whole-array method calls the specialized Bool-array counter in base/reduce.jl; see reduce-count-init-float." },
  { id := "reducedim-generated-wrappers", juliaFile := "base/reducedim.jl",
    juliaFns := ["mapreduce(f, op, A; dims)", "reduce(op, A; dims)", "sum(A; dims)", "sum(f, A; dims)", "prod(A; dims)", "prod(f, A; dims)", "maximum(A; dims)", "maximum(f, A; dims)", "minimum(A; dims)", "minimum(f, A; dims)", "extrema(A; dims)", "extrema(f, A; dims)", "all(A; dims)", "all(f, A; dims)", "any(A; dims)", "any(f, A; dims)", "sum!(f, R, A)", "prod!(f, R, A)", "maximum!(f, R, A)", "minimum!(f, R, A)", "extrema!(f, R, A)", "all!(f, R, A)", "any!(f, R, A)"],
    statement := "Dimensional wrappers return the full reduction of each corresponding slice with reduced axes, honor initial and empty-input behavior, propagate NaN for maximum/minimum, and update the supplied array in in-place forms.",
    source := "base/reducedim.jl:328-392,485-1027 (reduction methods and generated wrappers)",
    rprop := some ``TopicSectionD.GeneratedReductionWrappersReasonable,
    rweaken := some ``TopicSectionD.generatedReductionWrappersReasonable_weaken,
    rstatus := .refuted, rthm := some ``TopicSectionD.generatedReductionWrappersReasonable_refuted,
    status := .refuted, prop := ``TopicSectionD.GeneratedReductionWrappers, thm := some ``TopicSectionD.generatedReductionWrappers_refuted,
    issue := "#54920 (related)",
    notes := "only(maximum(abs, Int8[-128]; dims=1)) is 0, while maximum(abs, Int8[-128]) is -128." },
  { id := "reducecov-maximum-inplace-empty", juliaFile := "base/reducedim.jl",
    juliaFns := ["maximum!", "maximum!(f, r, A)", "minimum!", "minimum!(f, r, A)", "extrema!", "extrema!(f, r, A)"],
    statement := "In-place maximum, minimum, and extrema throw the same empty-reduction ArgumentError as allocating reductions when the output axes describe a selected empty slice.",
    source := "base/reducedim.jl:45-46,89-95,131-137,241-254,1020-1022 (extrema initialization and in-place wrappers)",
    rprop := some ``JuliaLean.ReduceCov.Dims.InplaceEmptyErrorReasonable,
    rweaken := some ``JuliaLean.ReduceCov.Dims.InplaceEmptyErrorReasonable_weaken,
    rstatus := .refuted, rthm := some ``JuliaLean.ReduceCov.Dims.InplaceEmptyErrorReasonable_refuted,
    status := .refuted, prop := ``JuliaLean.ReduceCov.Dims.InplaceEmptyError, thm := some ``JuliaLean.ReduceCov.Dims.inplaceEmptyError_refuted,
    issue := "none found",
    notes := "maximum!(zeros(1), zeros(0)) throws BoundsError from an internal first-slice view; maximum(zeros(0); dims=1) throws the empty-reduction ArgumentError." },
  { id := "reducecov-findmax-inplace-init", juliaFile := "base/reducedim.jl",
    juliaFns := ["findmin!", "findmax!"],
    statement := "With init=false, an existing in-place find value remains a bound on the result; findmin! cannot return a larger value and findmax! cannot return a smaller value.",
    source := "base/reducedim.jl:1091-1094,1164-1167 (find in-place methods)",
    rprop := some ``JuliaLean.ReduceCov.Dims.FindInplaceInitReasonable,
    rweaken := some ``JuliaLean.ReduceCov.Dims.FindInplaceInitReasonable_weaken,
    rstatus := .refuted, rthm := some ``JuliaLean.ReduceCov.Dims.FindInplaceInitReasonable_refuted,
    status := .refuted, prop := ``JuliaLean.ReduceCov.Dims.FindInplaceInit, thm := some ``JuliaLean.ReduceCov.Dims.findInplaceInit_refuted,
    issue := "#38660 (related)",
    notes := "findmax!([100], [1], [1, 2]; init=false) returns ([2], [2]); the wrapper zeroes indices even with init=false." },
]

end JuliaLean.Proofs.base.reducedim
