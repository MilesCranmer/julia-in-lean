import JuliaLean.Proofs.base.multidimensional.except_decidability

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean JuliaLean.base.multidimensional JuliaLean.Registry
namespace Models1Group6
/-!
Independent statements for the native-field bounds partials.
-/

namespace NativeBounds

abbrev Axis := JuliaLean.base.multidimensional.Models1Group6.NativeBounds.Axis
abbrev Input := JuliaLean.base.multidimensional.Models1Group6.NativeBounds.Input
abbrev Component := JuliaLean.base.multidimensional.Models1Group6.NativeBounds.Component
abbrev CartesianStepRange :=
  JuliaLean.base.multidimensional.Models1Group6.NativeBounds.CartesianStepRange

/-- A Julia tuple has a machine Int field count (`tuple.jl:28`, nfields).
This is an actual arity invariant on the tuple representation, not an array
size/product, successful-execution, or arithmetic no-overflow assumption. -/
def TupleArity {Value : Type} (values : List Value) : Prop :=
  (values.length : Int) ≤ IntTy.max .i64

/-- Every actual mixed argument tuple, and every CartesianIndex's stored
coordinate tuple, has constructible machine arity. Their mathematical
concatenation need not have machine arity: the source never constructs it. -/
def InputArities (inputs : List Input) : Prop :=
  TupleArity inputs ∧
    ∀ input ∈ inputs,
      match input with
      | .scalar _ => True
      | .cartesian coordinates => TupleArity coordinates

/-- Independent signed-interval description of the native scalar protocol.
For a nonnegative OneTo stop, its accepted values form the ordinary interval
1:stop. A negative unchecked stop instead accepts two signed intervals:
all values at most stop, and all positive values. This describes the observable
unsigned-word comparison mathematically without copying its wrapping body.
UnitRange always uses its ordinary closed endpoint interval.
Source: base/abstractarray.jl:751,753; base/range.jl:503. -/
def AxisAccepted (axis : Axis) (coordinate : I64) : Prop :=
  match axis with
  | .oneTo range =>
      if 0 ≤ range.stop.val then
        1 ≤ coordinate.val ∧ coordinate.val ≤ range.stop.val
      else coordinate.val ≤ range.stop.val ∨ 1 ≤ coordinate.val
  | .unitRange range =>
      range.start.val ≤ coordinate.val ∧ coordinate.val ≤ range.stop.val

/-- A native remaining axis has machine length one exactly for these field
configurations. UnitRange subtraction/addition may wrap, but two signed Int64
endpoints with difference divisible by 2^64 must be equal. No sum-of-lengths,
small-axis, or no-overflow premise is assumed.
Source: base/abstractarray.jl:728; base/range.jl:794-804,817. -/
def SingletonAxis : Axis → Prop
  | .oneTo range => range.stop.val = 1
  | .unitRange range => range.start.val = range.stop.val

/-- Parallel, independent coordinate specification. Shared axes/coordinates
are checked by their interval predicates; surplus coordinates must equal one;
surplus axes must be singleton. It uses one zip and two suffixes, not the
recursive model's head/tail or Cartesian split implementation.
Source: base/abstractarray.jl:722-728; multidimensional.jl:757,764. -/
def CoordinatesAccepted (axes : List Axis) (coordinates : CI) : Prop :=
  (∀ pair ∈ axes.zip coordinates, AxisAccepted pair.1 pair.2) ∧
  (∀ coordinate ∈ coordinates.drop axes.length, coordinate.val = 1) ∧
  (∀ axis ∈ axes.drop coordinates.length, SingletonAxis axis)

/-- The native Bool bounds protocol agrees with the independent coordinate
specification for every raw signed field and every tuple rank, including zero
rank, offset singleton axes, missing axes, negative unchecked OneTo stops and
wrapped UnitRange lengths. Both true and false outcomes are specified, so
unexpected errors cannot satisfy the law. This is a full-domain invariant of
the declared native projection, not a claim about custom array/range methods.
Source: base/multidimensional.jl:757-765. -/
def CartesianProtocol : Prop :=
  ∀ (axes : List Axis) (coordinates : CI),
    TupleArity axes → TupleArity coordinates →
    let direct := JuliaLean.base.multidimensional.Models1Group6.NativeBounds.checkCartesian
      axes coordinates
    let outer := JuliaLean.base.multidimensional.Models1Group6.NativeBounds.checkboundsCartesian
      axes coordinates
    (direct = .ok true ↔ CoordinatesAccepted axes coordinates) ∧
    (direct = .ok false ↔ ¬ CoordinatesAccepted axes coordinates) ∧
    (outer = .ok true ↔ CoordinatesAccepted axes coordinates) ∧
    (outer = .ok false ↔ ¬ CoordinatesAccepted axes coordinates)

/-- Reachable stored-field invariant for the native axis constructors.
All OneTo signed stops are allowed because unchecked_oneto constructs them.
A UnitRange's stored stop is either at/above start or the normalized empty
stop. This is an actual field invariant, not an assumed bounds conclusion.
Source: base/range.jl:428-441,503. -/
def AxisConstructible : Axis → Prop
  | .oneTo _ => True
  | .unitRange range =>
      range.start.val ≤ range.stop.val ∨ range.stop.val = range.start.val - 1

/-- Ordinary mathematical membership in the signed endpoint interval.
It intentionally does not compensate for negative OneTo's unsigned checker.
Source: checkindex's documented bounds meaning at base/abstractarray.jl:731-748.
-/
def AxisInterval (axis : Axis) (coordinate : I64) : Prop :=
  match axis with
  | .oneTo range => 1 ≤ coordinate.val ∧ coordinate.val ≤ range.stop.val
  | .unitRange range =>
      range.start.val ≤ coordinate.val ∧ coordinate.val ≤ range.stop.val

/-- Ordinary coordinate-wise membership with the documented trailing singleton
rule, using axis intervals instead of the specialized implementation predicate.
The axes and coordinates are native tuples, not materialized arrays. -/
def CoordinateIntervals (axes : List Axis) (coordinates : CI) : Prop :=
  (∀ pair ∈ axes.zip coordinates, AxisInterval pair.1 pair.2) ∧
  (∀ coordinate ∈ coordinates.drop axes.length, coordinate.val = 1) ∧
  (∀ axis ∈ axes.drop coordinates.length, SingletonAxis axis)

/-- The documented bounds-membership promise for every constructible native
axis field configuration. This remains an open, deliberately falsifiable
statement: unchecked OneTo stops are not excluded, so a discrepancy between
unsigned scalar checking and signed interval membership can refute it.
No successful-result, nonnegative-stop, product-size, or no-overflow premise
has been inserted. The field projection does not claim to construct a target
array or implement arbitrary axes(A).
Source: base/abstractarray.jl:731-753; multidimensional.jl:757,764. -/
def CartesianIntervalPromise : Prop :=
  ∀ (axes : List Axis) (coordinates : CI),
    TupleArity axes → TupleArity coordinates →
    (∀ axis ∈ axes, AxisConstructible axis) →
    ((JuliaLean.base.multidimensional.Models1Group6.NativeBounds.checkCartesian axes coordinates =
        .ok true) ↔ CoordinateIntervals axes coordinates) ∧
    ((JuliaLean.base.multidimensional.Models1Group6.NativeBounds.checkboundsCartesian axes coordinates =
        .ok true) ↔ CoordinateIntervals axes coordinates)

/-- The first axis of Julia's `0:typemax(Int)` has a wrapped negative stop. -/
theorem cartesianIntervalPromise_refuted : ¬ CartesianIntervalPromise := by
  intro h
  let axis : Axis := .oneTo ⟨int (-9223372036854775808)⟩
  have axesFit : TupleArity [axis] := by unfold TupleArity; decide
  have coordsFit : TupleArity [int 1] := by unfold TupleArity; decide
  have constructible : ∀ a ∈ [axis], AxisConstructible a := by
    intro a ha
    have he := List.mem_singleton.mp ha
    subst a
    trivial
  let nsScalar := JuliaLean.base.multidimensional.Models1Group6.NativeBounds.checkScalar
  have scalar : nsScalar axis (int 1) = true := by decide
  have accepted : JuliaLean.base.multidimensional.Models1Group6.NativeBounds.checkCartesian
      [axis] [int 1] = .ok true := by
    unfold JuliaLean.base.multidimensional.Models1Group6.NativeBounds.checkCartesian
    rw [JuliaLean.base.multidimensional.Models1Group6.NativeBounds.checkScalarTuple]
    change (if nsScalar axis (int 1) then
        JuliaLean.base.multidimensional.Models1Group6.NativeBounds.checkScalarTuple [] []
      else pure false) = .ok true
    rw [scalar]
    simp only [if_true, JuliaLean.base.multidimensional.Models1Group6.NativeBounds.checkScalarTuple,
      JuliaLean.base.multidimensional.Models1Group6.NativeBounds.remainingSingleton]
    rfl
  have intervals := (h [axis] [int 1] axesFit coordsFit constructible).1.mp accepted
  have interval := intervals.1 (axis, int 1) (by simp)
  have impossible : ¬ ((int 1).val ≤ (int (-9223372036854775808)).val) := by decide
  exact impossible interval.2

/-- Scalar slots and Cartesian coordinate tuples contribute their coordinates
in source order. This flattening is only an independent mathematical statement
about the explicitly supported native Int/CartesianIndex tail grammar. -/
def ExpandedCoordinates (inputs : List Input) : CI :=
  inputs.flatMap fun input =>
    match input with
    | .scalar coordinate => [coordinate]
    | .cartesian coordinates => coordinates

/-- The restricted native mixed-index recursion has the same coordinate-wise
acceptance contract, including empty CartesianIndex components. This checks
the split boundaries independently instead of comparing to another recursion.
The full source760 Vararg domain is broader and remains blocked.
Source: base/multidimensional.jl:760-765; abstractarray.jl:722-728. -/
def MixedProtocol : Prop :=
  ∀ (axes : List Axis) (inputs : List Input),
    TupleArity axes → InputArities inputs →
    let actual := JuliaLean.base.multidimensional.Models1Group6.NativeBounds.checkInputs axes inputs
    (actual = .ok true ↔ CoordinatesAccepted axes (ExpandedCoordinates inputs)) ∧
    (actual = .ok false ↔ ¬ CoordinatesAccepted axes (ExpandedCoordinates inputs))

/-- Actual representation constraints for the supported native range type
StepRangeLen{CartesianIndex{N},CartesianIndex{N},CartesianIndex{N},Int}.
Both Cartesian tuples have the same constructible machine arity. Length is
nonnegative and offset is in the exact constructor interval, including the
empty-range offset one. No multiplication/addition no-overflow assumption is
imposed, and length may be any permitted native Int value.
Source: base/range.jl:527-544; multidimensional.jl:76-79. -/
def CartesianRangeConstructible (range : CartesianStepRange) : Prop :=
  TupleArity range.ref ∧ TupleArity range.step ∧
  range.ref.length = range.step.length ∧
  0 ≤ range.len.val ∧ 1 ≤ range.offset.val ∧
  range.offset.val ≤ max 1 range.len.val

/-- Independent affine-coordinate reference for a native Cartesian range
endpoint. The complete mathematical affine expression is reduced modulo 2^64
once; the source instead wraps each subtraction/multiplication/addition.
This is a coordinate-level mathematical promise, not a copy of its callee
composition. It applies equally to position zero for an empty range's last.
Source: base/range.jl:986-989. -/
def CartesianRangePointReference (range : CartesianStepRange) (position : Int) : CI :=
  (range.ref.zip range.step).map fun pair =>
    JInt.wrap .i64 (pair.1.val + (position - range.offset.val) * pair.2.val)

/-- Independent endpoint/emptiness specification of source766 on the native
StepRangeLen projection. It includes empty ranges, zero Cartesian steps,
offset references, native arithmetic wrapping, trailing singleton target axes
and unchecked OneTo stops. The model must return the appropriate Boolean;
an unexpected endpoint/conversion error cannot satisfy either outcome clause.

Only actual tuple/rank/constructor invariants restrict the domain. The full
AbstractRange-of-CartesianIndex signature remains blocked for other field
types, rank combinations, custom methods, and wider/custom axes.
Source: base/multidimensional.jl:766-767; range.jl:527-544,712,869,878,986-989. -/
def CartesianRangeProtocol : Prop :=
  ∀ (axes : List Axis) (range : CartesianStepRange),
    TupleArity axes → CartesianRangeConstructible range →
    let accepted := range.len.val = 0 ∨
      (CoordinatesAccepted axes (CartesianRangePointReference range 1) ∧
        CoordinatesAccepted axes (CartesianRangePointReference range range.len.val))
    let actual := JuliaLean.base.multidimensional.Models1Group6.NativeBounds.checkCartesianRange
      axes range
    (actual = .ok true ↔ accepted) ∧ (actual = .ok false ↔ ¬ accepted)

/-- Independent field-order interpretation of native component emptiness.
The raw StepRange case includes zero step so that the protocol invariant also
checks non-constructible raw records; actual StepRange constructors reject it.
Source: base/range.jl:708-711. -/
def ComponentEmpty : Component → Prop
  | .oneTo range => range.stop.val < 1
  | .unitRange range => range.stop.val < range.start.val
  | .stepRange range =>
      (0 < range.step.val ∧ range.stop.val < range.start.val) ∨
      (range.step.val ≤ 0 ∧ range.start.val < range.stop.val)

/-- First and last native component values, independently observed as stored
fields. These are not calls to the model's endpoint helpers. -/
def ComponentEndpoints : Component → I64 × I64
  | .oneTo range => (int 1, range.stop)
  | .unitRange range => (range.start, range.stop)
  | .stepRange range => (range.start, range.stop)

/-- A dimension's range is accepted if empty or if both native endpoint
checks accept. This is a field-order/interval contract, independent of the
eager operational sequence used to compute it.
Source: base/abstractarray.jl:756-757. -/
def ComponentAccepted (axis : Axis) (component : Component) : Prop :=
  ComponentEmpty component ∨
    (AxisAccepted axis (ComponentEndpoints component).1 ∧
      AxisAccepted axis (ComponentEndpoints component).2)

/-- Independent dimension-wise specification for the native region checker.
An empty component affects its own dimension only. Surplus component ranges
must be empty or have both endpoints equal to one; surplus target axes must
be singleton. No Cartesian product is materialized. -/
def ComponentsAccepted (axes : List Axis) (components : List Component) : Prop :=
  (∀ pair ∈ axes.zip components, ComponentAccepted pair.1 pair.2) ∧
  (∀ component ∈ components.drop axes.length,
    ComponentEmpty component ∨
      ((ComponentEndpoints component).1.val = 1 ∧
        (ComponentEndpoints component).2.val = 1)) ∧
  (∀ axis ∈ axes.drop components.length, SingletonAxis axis)

/-- Source786's supported native component tuples obey the independent
dimension-wise endpoint/emptiness contract, including zero rank, empty and
descending components, offsets, missing axes, negative unchecked OneTo stops
and wrapped trailing lengths. Both Boolean outcomes are specified, without
assuming success or adding no-overflow/size restrictions. Wider/custom axes
and user-defined OrdinalRange getters are explicitly outside this partial
projection and remain blocked in the inventory.
Source: base/multidimensional.jl:786-787; abstractarray.jl:722-728,756-757. -/
def RegionProtocol : Prop :=
  ∀ (axes : List Axis) (components : List Component),
    TupleArity axes → TupleArity components →
    let actual := JuliaLean.base.multidimensional.Models1Group6.NativeBounds.checkCartesianIndices
      axes components
    (actual = .ok true ↔ ComponentsAccepted axes components) ∧
    (actual = .ok false ↔ ¬ ComponentsAccepted axes components)

end NativeBounds


/-! Independent shared-memory contracts for native CI{1} Array{Any} access.
Both complete source rows remain blocked outside this native partial. -/

namespace NativeArrayCartesian

open JuliaLean.base.multidimensional.Models1Group6.NativeArrayCartesian

abbrev Heap := JuliaLean.base.essentials.Heap
abbrev Object := JuliaLean.base.essentials.MemObj
abbrev Value := JuliaLean.BootCov.JVal
abbrev NativeError := JuliaLean.base.essentials.Err

/-- Mathematical header length reduced once modulo Int64, independently of
the model's recursive wrapped dimension multiplication. -/
def HeaderLength {Identity : Type} (array : ArrayRef Identity) : Int :=
  wrapInt .i64 ((array.header.size.map (·.val)).prod)

/-- Independent signed-interval characterization of the native unsigned-word
linear bounds test, including unusual raw negative wrapped header lengths.
The erased compiler context accepts every coordinate at this header stage.
Source: base/essentials.jl:385-393,1073-1084. -/
def HeaderAllows {Identity : Type} (boundsChecks : Bool) (array : ArrayRef Identity)
    (index : CartesianOne) : Prop :=
  boundsChecks = false ∨
    if 0 ≤ HeaderLength array then
      1 ≤ index.coordinate.val ∧ index.coordinate.val ≤ HeaderLength array
    else index.coordinate.val ≤ HeaderLength array ∨ 1 ≤ index.coordinate.val

/-- Mathematical backing slot, including the real MemoryRef offset and size_t
wraparound. Different Array headers can designate the same slot. -/
def Slot {Identity : Type} (array : ArrayRef Identity) (index : CartesianOne) : Nat :=
  (((array.header.ref.index : Int) + index.coordinate.val - 1) % (2 ^ 64 : Int)).toNat

/-- A located native non-atomic backing cell after both independent bounds
conditions. No condition on the old cell's initialization is included. -/
def Ready {Identity : Type} (boundsChecks : Bool) (array : ArrayRef Identity)
    (index : CartesianOne) (initial : Heap) (object : Object) : Prop :=
  HeaderAllows boundsChecks array index ∧
  initial[array.header.ref.mem.handle]? = some object ∧
  Slot array index < object.slots.length ∧ object.atomic = false

/-- Independent error-priority relation for the common pre-access protocol.
Header rejection suppresses a dangling-handle observation; backing-reference
bounds precede access-order rejection. No model primitive or execution-result
oracle occurs in this relation. The message is the selected native read/write
operation's exact access-order error. -/
def CommonError {Identity : Type} (message : String) (boundsChecks : Bool)
    (array : ArrayRef Identity) (index : CartesianOne) (initial : Heap) : NativeError → Prop
  | .core .bounds =>
      ¬ HeaderAllows boundsChecks array index ∨
        (HeaderAllows boundsChecks array index ∧ ∃ object,
          initial[array.header.ref.mem.handle]? = some object ∧
          object.slots.length ≤ Slot array index)
  | .undefinedBehaviour what =>
      what = "dangling memory handle" ∧ HeaderAllows boundsChecks array index ∧
        initial[array.header.ref.mem.handle]? = none
  | .concurrency text =>
      text = message ∧ HeaderAllows boundsChecks array index ∧ ∃ object,
        initial[array.header.ref.mem.handle]? = some object ∧
        Slot array index < object.slots.length ∧ object.atomic = true
  | _ => False

/-- Read errors additionally expose an undefined boxed slot after all common
checks. The address relation is independent of the array's apparent shape. -/
def ReadError {Identity : Type} (boundsChecks : Bool) (array : ArrayRef Identity)
    (index : CartesianOne) (initial : Heap) (error : NativeError) : Prop :=
  CommonError "memoryrefget: atomic memory cannot be accessed non-atomically"
    boundsChecks array index initial error ∨
  (error = .core .undefRef ∧ ∃ object, Ready boundsChecks array index initial object ∧
    object.slots[Slot array index]? = some none)

/-- Pointwise shared-heap frame and alias contract after one successful store.
Every other memory object and slot is unchanged. The addressed slot is defined
and contains exactly the supplied value; memory layout, length and order flags
are retained. This describes effects without calling List.set or rerunning
the model's store algorithm. Any Array alias of this handle/slot sees the same
new cell because there is only one shared heap. -/
def StoredAt {Identity : Type} (array : ArrayRef Identity) (index : CartesianOne)
    (value : Value) (object : Object) (initial final : Heap) : Prop :=
  final.length = initial.length ∧
  (∀ handle, handle ≠ array.header.ref.mem.handle → final[handle]? = initial[handle]?) ∧
  ∃ changed, final[array.header.ref.mem.handle]? = some changed ∧
    changed.atomic = object.atomic ∧ changed.elsize = object.elsize ∧
    changed.isunion = object.isunion ∧ changed.slots.length = object.slots.length ∧
    (∀ position,
      changed.slots[position]? =
        if position = Slot array index then some (some value) else object.slots[position]?)

/-- Full read/error/poststate invariant for the declared native CI{1} closure.
The native Int conversion must succeed; the operation cannot diverge or invent
another exception. Every result/error is classified by the independent header,
address, heap and initialization relations. The entire heap remains unchanged.
All raw header/heap fields and both boundscheck contexts are quantified, so no
successful-window, in-bounds, initialized-storage or no-overflow premise hides
an error case. Source: multidimensional772; essentials1073-1077. -/
def ReadCellAndErrors : Prop :=
  ∀ (Identity : Type) (boundsChecks : Bool) (array : ArrayRef Identity)
    (index : CartesianOne) (initial : Heap),
    let actual := JuliaLean.base.multidimensional.Models1Group6.NativeArrayCartesian.get
      boundsChecks array index initial
    actual.2 = initial ∧
    (∃ outcome : Except NativeError Value, actual.1 = some (outcome.mapError Sum.inr)) ∧
    (∀ value, actual.1 = some (.ok value) ↔ ∃ object,
      Ready boundsChecks array index initial object ∧
        object.slots[Slot array index]? = some (some value)) ∧
    (∀ error, actual.1 = some (.error (.inr error)) ↔
      ReadError boundsChecks array index initial error)

/-- Full write/error/identity/alias invariant for the declared native CI{1}
closure. Writing may initialize an undefined slot. It returns the exact original
Array object, updates only the single shared backing cell, and retains the
entire incoming heap on any failure. The model cannot diverge or throw an
integer-conversion error on its actual native Int coordinate. No callee success,
conversion correctness, disjointness, bounds or no-overflow law is assumed.
Source: multidimensional774; essentials1079-1084. -/
def WriteCellIdentityAndErrors : Prop :=
  ∀ (Identity : Type) (boundsChecks : Bool) (array : ArrayRef Identity)
    (value : Value) (index : CartesianOne) (initial : Heap),
    let actual := JuliaLean.base.multidimensional.Models1Group6.NativeArrayCartesian.set
      boundsChecks array value index initial
    (∃ outcome : Except NativeError (ArrayRef Identity),
      actual.1 = some (outcome.mapError Sum.inr)) ∧
    (actual.1 = some (.ok array) ↔ ∃ object, Ready boundsChecks array index initial object) ∧
    (∀ returned, actual.1 = some (.ok returned) → returned = array) ∧
    (∀ error, actual.1 = some (.error (.inr error)) ↔
      CommonError "memoryrefset!: atomic memory cannot be written non-atomically"
        boundsChecks array index initial error) ∧
    (∀ error, actual.1 = some (.error error) → actual.2 = initial) ∧
    (∀ object, Ready boundsChecks array index initial object →
      StoredAt array index value object initial actual.2)

end NativeArrayCartesian


/-!
Independent native CartesianIndices array-bounds contracts. Every
list is a tuple or a mathematical sequence of dimensional obligations; none
represents ordinary Julia array storage.
-/

namespace NativeRegionBounds

abbrev Axis := NativeBounds.Axis
abbrev Component := NativeBounds.Component
abbrev Input := NativeBounds.Input
abbrev Region := JuliaLean.base.multidimensional.Models1Group6.NativeRegionBounds.Region

/-- An independent dimensional obligation: either one coordinate or the two
endpoints of one native range component, unless that component is empty.
The source may group such dimensions inside CartesianIndex or CartesianIndices
objects, but those grouping boundaries do not alter the dimensional contract.
-/
inductive Slot where
  | coordinate (value : I64)
  | component (range : Component)

/-- Independent per-axis acceptance. Emptiness applies separately to each
component, rather than to the Cartesian product as a whole. This is essential
for source786, which delegates to tuple bounds recursion. -/
def SlotAccepted (axis : Axis) : Slot → Prop
  | .coordinate value => NativeBounds.AxisAccepted axis value
  | .component range =>
      NativeBounds.ComponentEmpty range ∨
        (NativeBounds.AxisAccepted axis (NativeBounds.ComponentEndpoints range).1 ∧
         NativeBounds.AxisAccepted axis (NativeBounds.ComponentEndpoints range).2)

/-- A dimension beyond the target's tuple uses OneTo(1). An empty component
is accepted; a nonempty component must have both stored endpoints equal one.
-/
def ExtraSlotAccepted : Slot → Prop
  | .coordinate value => value.val = 1
  | .component range =>
      NativeBounds.ComponentEmpty range ∨
        ((NativeBounds.ComponentEndpoints range).1.val = 1 ∧
         (NativeBounds.ComponentEndpoints range).2.val = 1)

/-- Parallel dimensional contract using one zip and two suffixes. This does
not call the source split, component checker, mixed checker, or a recursive
copy of their control flow. Signed raw OneTo semantics are inherited from the
independent AxisAccepted predicate, and unused axes must be singleton.
-/
def SlotsAccepted (axes : List Axis) (slots : List Slot) : Prop :=
  (∀ pair ∈ axes.zip slots, SlotAccepted pair.1 pair.2) ∧
  (∀ slot ∈ slots.drop axes.length, ExtraSlotAccepted slot) ∧
  (∀ axis ∈ axes.drop slots.length, NativeBounds.SingletonAxis axis)

/-- Independent mathematical expansion only. The source never constructs
this concatenated sequence, so no aggregate machine-arity bound is imposed.
Each actual input tuple retains its own representation invariant below.
-/
def Obligations (region : Region) (tail : List Input) : List Slot :=
  region.map Slot.component ++
    (NativeBounds.ExpandedCoordinates tail).map Slot.coordinate

/-- Source782's native region-head closure satisfies the per-dimension contract
for every native axes tuple, stored component tuple and supported tail tuple.
Only actual tuple-field arities are assumed: the full head-plus-tail argument
tuple, each CartesianIndex coordinate tuple, axes tuple and CartesianIndices
component tuple must fit machine Int. No product-size, nonempty-region, in-bounds,
successful-execution, no-overflow, or aggregate expansion premise is used.

Both Bool outcomes are constrained, so an unexpected exception violates the
contract. Rank-zero regions contribute zero obligations and consume no axes;
other components still receive their own endpoint checks if one is empty.
Source: base/multidimensional.jl:782-787; abstractarray.jl:722-728,756-757.
-/
def HeadRegionProtocol : Prop :=
  ∀ (axes : List Axis) (region : Region) (tail : List Input),
    NativeBounds.TupleArity axes → NativeBounds.TupleArity region →
    NativeBounds.InputArities tail →
    (tail.length : Int) + 1 ≤ IntTy.max .i64 →
    let actual := JuliaLean.base.multidimensional.Models1Group6.NativeRegionBounds.checkHeadRegion
      axes region tail
    (actual = .ok true ↔ SlotsAccepted axes (Obligations region tail)) ∧
    (actual = .ok false ↔ ¬ SlotsAccepted axes (Obligations region tail))

/-- Source779's native CartesianIndices specialization agrees with the
independent component-wise bounds contract. Empty products are not treated as
universally valid: each nonempty component must fit its assigned axis. Actual
component/axis tuple arities are the only premises. This property concerns the
declared native field projection and does not assert that arbitrary target
axes metadata or arbitrary index-array storage has been implemented.
Source: base/multidimensional.jl:779-787.
-/
def OuterRegionProtocol : Prop :=
  ∀ (axes : List Axis) (region : Region),
    NativeBounds.TupleArity axes → NativeBounds.TupleArity region →
    let actual := JuliaLean.base.multidimensional.Models1Group6.NativeRegionBounds.checkboundsRegion
      axes region
    (actual = .ok true ↔ NativeBounds.ComponentsAccepted axes region) ∧
    (actual = .ok false ↔ ¬ NativeBounds.ComponentsAccepted axes region)

end NativeRegionBounds


end Models1Group6
end JuliaLean.Proofs.base.multidimensional
