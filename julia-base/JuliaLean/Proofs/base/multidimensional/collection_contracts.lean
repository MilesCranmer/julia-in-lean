import JuliaLean.Proofs.base.multidimensional.cartesian_contracts_native

namespace JuliaLean.Proofs.base.multidimensional
namespace Models1Group5
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.promotion
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
namespace Collection


open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.base.multidimensional.Models1Group5.Collection

/-- The mathematical signed representative, used only by specifications of machine size.
Source: base/multidimensional.jl:488; base/range.jl:810-842. -/
def Signed64 (value : Int) : Int :=
  (value + (2 : Int) ^ 63) % ((2 : Int) ^ 64) - (2 : Int) ^ 63

/-- A unit/stepped range's machine dimension represents its cardinality modulo 2^64.
OneTo's length is its stored signed stop, including unchecked negative endpoints.
Source: base/multidimensional.jl:488; base/range.jl:810-842. -/
def DimensionValue : OrdinalRange64 → Int
  | .oneTo r => r.stop.val
  | r => Signed64 (rangeCardinality r)

/-- Per-axis mathematical description of the machine dimension tuple.
Source: base/multidimensional.jl:488,635. -/
def DimensionValues (ranges : Region64) : List Int := ranges.map DimensionValue

/-- Unbounded mathematical cardinality of the Cartesian product; no source length or
iterator is called to define the specification. Source: base/multidimensional.jl:216-225,638. -/
def Cardinality (ranges : Region64) : Nat := (ranges.map rangeCardinality).prod

/-- Independent first-coordinate-fastest ordinal relation; no callable iterator or
collection body appears in the expected element sequence.
Source: base/multidimensional.jl:216-225,445-456,638. -/
def Position : Region64 → CI → Nat → Prop
  | [], [], ordinal => ordinal = 0
  | axis :: axes, coordinate :: coordinates, ordinal =>
      ∃ digit rest : Nat, digit < rangeCardinality axis ∧
        coordinate.val = (rangeFirst axis).val + (digit : Int) * (rangeStep axis).val ∧
        Position axes coordinates rest ∧
        ordinal = digit + rangeCardinality axis * rest
  | _, _, _ => False

/-- Constructible tuple-rank and concrete range-constructor invariants only. Lazy axis
cardinalities and their product remain unbounded.
Source: base/multidimensional.jl:294-302,488; base/range.jl:339-398,425-428,485-504. -/
def RegionDomain (ranges : Region64) : Prop :=
  (ranges.length : Int) ≤ IntTy.max .i64 ∧
    ∀ axis : OrdinalRange64, axis ∈ ranges → RangeConstructible axis

/-- Preexisting memory objects have machine-representable sizes. This is a storage
representation invariant, not an imposed bound on any lazy input range.
Source: base/boot.jl:762; installed base/array.lean memorynew and VectorHeap boundary. -/
def HeapDomain (heap : CollectionHeap) : Prop :=
  ∀ slots : List (Option CI), slots ∈ heap → (slots.length : Int) ≤ IntTy.max .i64

/-- The existing allocation-layout boundary carries the concrete 64-bit CartesianIndex
storage layout: one inline tuple of N Int64 fields, with no boxed pointers or union tag.
This is datatype metadata, not an invented allocation success condition.
Source: base/multidimensional.jl:75-78; base/array.jl:218-226. -/
def LayoutForRegion (layout : JuliaLean.base.array.MemoryLayout) (ranges : Region64) : Prop :=
  layout.size = 8 * ranges.length ∧ layout.isboxed = false ∧ layout.isunion = false

/-- Independent mathematical version of the installed Array dimension and memory-size
admission limits. It does not invoke checked_dims, memorynew, heap allocation or collect.
The one-dimension specialization defers its size validation to Memory; multi-dimensional
checked_dims rejects a dimension equal to typemax(Int), even alongside a zero dimension.
Physical allocation failure remains at the existing successful-allocation runtime boundary.
Source: base/boot.jl:781-818; installed base/array.lean model of src/genericmemory.c:55-102. -/
def AllocationAdmitted (layout : JuliaLean.base.array.MemoryLayout) (dimensions : List Int) : Prop :=
  (∀ dimension : Int, dimension ∈ dimensions → 0 ≤ dimension) ∧
  (dimensions.length ≤ 1 ∨
    ∀ dimension : Int, dimension ∈ dimensions → dimension < IntTy.max .i64) ∧
  dimensions.prod ≤ IntTy.max .i64 ∧
  (dimensions.prod = 0 ∨
    (dimensions.prod < IntTy.max .i64 - 1 ∧
      dimensions.prod *
        ((if layout.isboxed then 8 else (layout.size : Int)) +
          (if layout.isunion then 1 else 0)) < IntTy.max .i64 - 1))

/-- Distinguish the assigned specialized body, general body, and public tag dispatch.
Source: base/multidimensional.jl:631-641. -/
inductive CollectionMethod where
  | unit
  | general
  | selected

/-- Actual method-selection restrictions, rather than a numerical cardinality bound.
Source: base/multidimensional.jl:631-641. -/
def MethodDomain (method : CollectionMethod) (ranges : Region64) : Prop :=
  match method with
  | .unit => ∀ axis : OrdinalRange64, axis ∈ ranges →
      match axis with | .oneTo _ | .unit _ => True | .stepped _ => False
  | .general => ∃ axis : OrdinalRange64, axis ∈ ranges ∧
      match axis with | .stepped _ => True | _ => False
  | .selected => True

/-- Evaluate the selected existing callable model, exposing its existing loop, exception
and heap effects for the independent contracts below.
Source: base/multidimensional.jl:631-641. -/
def RunCollection (method : CollectionMethod) (layout : JuliaLean.base.array.MemoryLayout)
    (ranges : Region64) (heap : CollectionHeap) :
    Option (Except CollectionFailure (CollectionArray × CollectionHeap)) :=
  match method with
  | .unit => (collectUnit layout ranges heap).run
  | .general => (collectGeneral layout ranges heap).run
  | .selected => (collectRegion layout ranges heap).run

/-- A successful collection preserves the source rank and machine shape, has exactly
one fully assigned slot for each mathematical region position in iteration order, and
does not mutate any preexisting heap object. This independently specifies observable
shape, content and mutation, including rank zero, empty axes, descending axes and huge
lazy ranges. An unsafe-site marker is accounted for separately by the safety property.
Source: base/multidimensional.jl:631-641; base/array.jl:720-732. -/
def CollectedGeometry (ranges : Region64) (before : CollectionHeap)
    (array : CollectionArray) (after : CollectionHeap) : Prop :=
  array.elementType = ranges.length ∧
  array.dimensions = (DimensionValues ranges).map Int.toNat ∧
  array.axes = (DimensionValues ranges).map (fun dimension => (1, dimension.toNat)) ∧
  (∀ handle : Nat, handle < before.length → after[handle]? = before[handle]?) ∧
  ∃ slots : List (Option CI), after[array.handle]? = some slots ∧
    slots.length = Cardinality ranges ∧
    ∀ ordinal : Nat, ordinal < Cardinality ranges →
      ∃ coordinates : CI, slots[ordinal]? = some (some coordinates) ∧
        Position ranges coordinates ordinal

/-- Full represented-domain collection contract. ArgumentError has an independent
allocation-limit witness; source arithmetic is not silently restricted to avoid size
wraparound. inboundsViolation denotes an unmet explicit obligation rather than an
observable Julia exception, and is separately prohibited by CollectionMemorySafety.
Source: base/multidimensional.jl:631-641; base/array.jl:788-797. -/
def CollectionGeometryAndErrors : Prop :=
  ∀ (method : CollectionMethod) (layout : JuliaLean.base.array.MemoryLayout)
    (ranges : Region64) (heap : CollectionHeap),
    RegionDomain ranges → HeapDomain heap → LayoutForRegion layout ranges →
    MethodDomain method ranges →
    match RunCollection method layout ranges heap with
    | some (.ok (array, after)) => CollectedGeometry ranges heap array after
    | some (.error (.inl (.argument _))) => ¬ AllocationAdmitted layout (DimensionValues ranges)
    | some (.error (.inr .inboundsViolation)) => True
    | some (.error _) | none => False

/-- Every unchecked destination write is within the allocated memory. No restriction
on a lazy axis or product cardinality is imposed. In particular a full-width StepRange
whose machine length wraps to zero remains in the domain and can refute this candidate.
Source: base/multidimensional.jl:638; base/array.jl:1036-1041;
base/abstractarray.jl:1104-1105. -/
def CollectionMemorySafety : Prop :=
  ∀ (method : CollectionMethod) (layout : JuliaLean.base.array.MemoryLayout)
    (ranges : Region64) (heap : CollectionHeap),
    RegionDomain ranges → HeapDomain heap → LayoutForRegion layout ranges →
    MethodDomain method ranges →
    RunCollection method layout ranges heap ≠ some (.error (.inr .inboundsViolation))

/-- The collect methods report allocation ArgumentError exactly for the independently
specified invalid dimensions/address-width sizes, before attempting iteration or writes.
Source: base/multidimensional.jl:631-641; base/boot.jl:781-845;
installed base/array.lean model of src/genericmemory.c:55-102. -/
def CollectionAllocationErrors : Prop :=
  ∀ (method : CollectionMethod) (layout : JuliaLean.base.array.MemoryLayout)
    (ranges : Region64) (heap : CollectionHeap),
    RegionDomain ranges → HeapDomain heap → LayoutForRegion layout ranges →
    MethodDomain method ranges →
    ((∃ message : String,
      RunCollection method layout ranges heap = some (.error (.inl (.argument message)))) ↔
      ¬ AllocationAdmitted layout (DimensionValues ranges))


end Collection

namespace CollectionPartition


open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.CollectionPartition
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies

/-- A concrete reshape partition's type retains the original element and parent type
identities, declares exactly one UnitRange{Int64} indexing dimension, and advertises
the same fast-linear capability as the selected reshape family. The tuple/type rank
is constructible; no restriction is imposed on the parent element type or array values.
Source: base/multidimensional.jl:651-652; base/subarray.jl:8-12. -/
def PartitionReshapedMetadataCorrect : Prop :=
  (∀ (E P : Type) (N : Nat), (N : Int) ≤ IntTy.max .i64 →
    let result := partitionLinearType E P N
    result.elementType = E ∧ result.dimensions = 1 ∧
      result.parentType = ReshapedTypeValue E N P Unit ∧
      result.indexTypes.length = 1 ∧
      (∀ indexType : Type, indexType ∈ result.indexTypes →
        indexType = JuliaLean.base.range.UnitRange I64) ∧
      result.linear = true) ∧
  (∀ (E P MI : Type) (N : Nat), (N : Int) ≤ IntTy.max .i64 →
    let result := partitionCartesianType E P MI N
    result.elementType = E ∧ result.dimensions = 1 ∧
      result.parentType = ReshapedTypeValue E N P MI ∧
      result.indexTypes.length = 1 ∧
      (∀ indexType : Type, indexType ∈ result.indexTypes →
        indexType = JuliaLean.base.range.UnitRange I64) ∧
      result.linear = false)

/-- Type-level encoding of the selected `UnitRange{E}` result. Unlike Lean's
`Type`, Julia type descriptors expose their parameter list. -/
def partitionOneToDescriptor (element : JuliaLean.base.promotion.PType) :
    JuliaLean.base.promotion.PType :=
  .data ⟨"Base", "UnitRange"⟩ "UnitRange" [element] none

/-- Turning the known OneTo element type into the type of a partition preserves
inhabitation. Its Julia type descriptor stores the element type parameter
injectively; this does not assume injectivity of Lean's `Type` constructors.
Source: base/multidimensional.jl:655; base/range.jl:425-429. -/
def PartitionOneToMetadataCorrect : Prop :=
  (∀ E : Type, Nonempty (partitionOneToType E) ↔ Nonempty E) ∧
  (∀ E F : JuliaLean.base.promotion.PType,
    partitionOneToDescriptor E = partitionOneToDescriptor F → E = F)

theorem PartitionOneToMetadataCorrect_proven : PartitionOneToMetadataCorrect := by
  constructor
  · intro E
    constructor
    · rintro ⟨range⟩
      exact ⟨range.start⟩
    · rintro ⟨value⟩
      exact ⟨⟨value, value⟩⟩
  · intro E F h
    unfold partitionOneToDescriptor at h
    have params : [E] = [F] := by injection h
    exact (List.cons.inj params).1


/-- The selected reshape/range forwarding bodies know their element type for every
non-bottom source type. Delegating the bottom source type preserves ArgumentError.
This makes no whole-runtime dispatch claim for potentially ambiguous bottom overloads.
Source: base/multidimensional.jl:653,657; base/generator.jl:130-132. -/
def PartitionIteratorTraitsCorrect : Prop :=
  (∀ N : Nat, (N : Int) ≤ IntTy.max .i64 →
    partitionReshapedTrait false N = .ok .hasEltype ∧
    (match partitionReshapedTrait true N with
      | .error (.argumentError _) => True
      | _ => False)) ∧
  partitionRangeTrait false = .ok .hasEltype ∧
  (match partitionRangeTrait true with
    | .error (.argumentError _) => True
    | _ => False)

theorem PartitionIteratorTraitsCorrect_proven : PartitionIteratorTraitsCorrect := by
  refine ⟨fun N _ => ⟨rfl, trivial⟩, rfl, trivial⟩

/-- The already-installed range partition type identity cannot conflate distinct
source range type objects. Source: base/multidimensional.jl:656. -/
def PartitionRangeTypeIdentityInjective : Prop :=
  ∀ (Ty : Type) (a b : Ty),
    partitionEltypeRange a = partitionEltypeRange b → a = b

theorem PartitionRangeTypeIdentityInjective_proven : PartitionRangeTypeIdentityInjective := by
  intro Ty a b h
  exact h

/-- The mathematical positions selected by a stored builtin/offset unit-range index. -/
def SelectorCardinality (selector : JuliaLean.base.indices.AxisRange) : Nat :=
  rangeCardinality (baseRangeOrdinal (selectorBase selector))

/-- Actual source range-field construction invariants only. The rank-one reshape
and SubArray default constructors do not require dimension or selection consistency,
so this domain intentionally adds neither a bounds premise nor a no-overflow premise. -/
def PartitionVectorDomain (view : CartesianPartitionVector64) : Prop :=
  RangeConstructible view.parent.parentAxis ∧
    RangeConstructible (baseRangeOrdinal (selectorBase view.selection))

/-- The first iterated partition value corresponds to its first selected linear position;
the continuation starts at count one and keeps the yielded CartesianIndex. No precondition
excludes overflowing lazy selector lengths. The empty/nonempty promise is therefore a
falsifiable candidate at length wraparound, not a claim about a confirmed Julia bug.
Source: base/multidimensional.jl:659-663; base/iterators.jl:1421-1433;
base/indices.jl:327-338,356-365. -/
def PartitionVectorFirstGeometry : Prop :=
  ∀ view : CartesianPartitionVector64, PartitionVectorDomain view →
    match partitionVectorIterateFirst view with
    | .ok none => SelectorCardinality view.selection = 0
    | .ok (some (value, (state, counter))) =>
        0 < SelectorCardinality view.selection ∧
        state = value ∧ counter.val = 1 ∧
        ∃ coordinate : I64, value = [coordinate] ∧
          (coordinate.val -
            ((rangeFirst view.parent.parentAxis).val +
              ((selectorFirst view.selection).val - 1) *
                (rangeStep view.parent.parentAxis).val)) % ((2 : Int) ^ 64) = 0
    | .error _ => False


end CollectionPartition

/-- The OneTo display transformation selects the original stop component for every
stored element type and value. Source: base/multidimensional.jl:321. -/
def OneToDisplayComponentCorrect : Prop :=
  ∀ (T : Type) (range : JuliaLean.base.range.OneTo T),
    oneToDisplayIndex range = range.stop


theorem OneToDisplayComponentCorrect_proven : OneToDisplayComponentCorrect := by
  intro T range
  rfl

end Models1Group5

end JuliaLean.Proofs.base.multidimensional
