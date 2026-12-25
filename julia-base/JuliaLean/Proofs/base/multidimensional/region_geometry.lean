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
namespace ConversionContracts

open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies

/-- The mathematical sequence of one stored integer progression, observed without
calling a constructor, conversion, indexing, or equality model. -/
def AxisValueAt (axis : OrdinalRange64) (position : Nat) : Option Int :=
  if position < rangeCardinality axis then
    some ((rangeFirst axis).val + (position : Int) * (rangeStep axis).val)
  else none

/-- Per-axis sequence agreement also distinguishes coordinate order. Empty axes
have the empty sequence irrespective of their normalized stored endpoints. -/
def SameAxisValues (a b : OrdinalRange64) : Prop :=
  ∀ position : Nat, AxisValueAt a position = AxisValueAt b position

def SameRegionAxisValues (a b : Region64) : Prop :=
  a.length = b.length ∧
  ∀ (position : Nat) (left right : OrdinalRange64),
    a[position]? = some left → b[position]? = some right → SameAxisValues left right

def SameStoredTag (a b : OrdinalRange64) : Prop :=
  match a, b with
  | .oneTo _, .oneTo _ | .unit _, .unit _ | .stepped _, .stepped _ => True
  | _, _ => False

def IsUnitTag : OrdinalRange64 → Prop
  | .unit _ => True
  | _ => False

def IsStepTag : OrdinalRange64 → Prop
  | .stepped _ => True
  | _ => False

/-- A target type requirement, independent of the conversion implementation. -/
inductive ConversionGoal where
  | ordinal
  | stepped
  | abstractUnit
  | unit

def TargetAccepts (target : ConversionGoal) (input : Region64) : Prop :=
  match target with
  | .ordinal | .stepped => True
  | .abstractUnit | .unit => ∀ axis ∈ input, ¬IsStepTag axis

def TargetTags (target : ConversionGoal) (input output : Region64) : Prop :=
  match target with
  | .ordinal | .abstractUnit =>
    ∀ (position : Nat) (a b : OrdinalRange64),
      input[position]? = some a → output[position]? = some b → SameStoredTag a b
  | .stepped => ∀ axis ∈ output, IsStepTag axis
  | .unit => ∀ axis ∈ output, IsUnitTag axis

/-- Conversion preserves every mathematical axis sequence and the requested
target's subtype constraints. A failed AbstractUnitRange or UnitRange conversion
must be explained by an actual StepRange input tag, even when its stride is 1. -/
def ConversionOutcome (target : ConversionGoal) (input : Region64)
    (outcome : RegionResult Region64) : Prop :=
  match outcome with
  | .ok output =>
    TargetAccepts target input ∧ RegionDomain output ∧
    SameRegionAxisValues input output ∧ TargetTags target input output
  | .error (.jl (.methodError _)) => ¬TargetAccepts target input
  | .error _ => False

/-- All represented tuple-conversion overloads preserve their axis sequences and
requested target tags, or reject exactly a StepRange-to-unit-range conversion.
The complete represented domain includes negative unchecked OneTo stops and
machine-wrapped lengths; no cardinality or coordinate bounds are added.
Source: base/multidimensional.jl:359-375; base/range.jl:288,1338-1373. -/
def RegionConversionsPreserveCoordinates : Prop :=
  ∀ input : Region64, RegionDomain input →
    ConversionOutcome .ordinal input (regionConvertOrdinal input) ∧
    ConversionOutcome .stepped input (regionConvertStepped input) ∧
    ConversionOutcome .abstractUnit input (regionConvertAbstractUnitInt input) ∧
    ConversionOutcome .abstractUnit input (regionConvertAbstractUnit input) ∧
    ConversionOutcome .unit input (regionConvertUnitInt input) ∧
    ConversionOutcome .unit input (regionConvertUnit input) ∧
    ConversionOutcome .abstractUnit input (regionConvertVarargAbstractUnitInt input) ∧
    ConversionOutcome .abstractUnit input (regionConvertVarargAbstractUnit input) ∧
    ConversionOutcome .unit input (regionConvertVarargUnitInt input) ∧
    ConversionOutcome .unit input (regionConvertVarargUnit input)

/-- The two closed concrete tuple-type targets preserve their axis sequences and
the requested concrete field type. The unrestricted Julia target R and its final
type assertion remain an explicitly unclosed boundary, not a precondition.
Source: base/multidimensional.jl:378-379. -/
def ConcreteRegionConversionPreservesCoordinates : Prop :=
  ∀ input : Region64, RegionDomain input →
    ConversionOutcome .unit input (regionConvertConcrete .unit input) ∧
    ConversionOutcome .stepped input (regionConvertConcrete .stepped input)

/-- Built-in region equality terminates, is reflexive and symmetric, and a true
comparison implies agreement of every mathematical axis sequence. If all axes
are nonempty, sequence agreement also suffices. This deliberately does not
identify all empty stored OneTo values: their source equality compares stops.
Source: base/multidimensional.jl:382-383; base/range.jl:1151-1177. -/
def RegionEqualityGeometry : Prop :=
  (∀ a : Region64, RegionDomain a → regionEqual a a = .ok true) ∧
  ∀ (a b : Region64), RegionDomain a → RegionDomain b → a.length = b.length →
    ∃ equal : Bool,
      regionEqual a b = .ok equal ∧ regionEqual b a = .ok equal ∧
      (equal = true → SameRegionAxisValues a b) ∧
      ((∀ axis ∈ a, 0 < rangeCardinality axis) →
       (∀ axis ∈ b, 0 < rangeCardinality axis) →
       (equal = true ↔ SameRegionAxisValues a b))

/-- All represented built-in range tags have one-based axes, including an empty
axis or an unchecked negative OneTo stop. Custom range/offset-axis dispatch is
outside this concrete tagged closure and remains recorded as blocked.
Source: base/multidimensional.jl:388; base/abstractarray.jl:102-103;
base/range.jl:744-747. -/
def BuiltInRegionOffsetAxes : Prop :=
  ∀ input : Region64, RegionDomain input → regionHasOffsetAxes input = .ok false

end ConversionContracts

open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies

/-- Construction from already-typed range fields preserves the represented rectangle and
all original range-family tags. The independent sequence relation quantifies over every
mathematical position; it does not construct the expected result by replaying conversion.
Source: base/multidimensional.jl:213-249,299-302. -/
def RegionRangeConstructorCorrect : Prop :=
  ∀ ranges : Region64, RegionDomain ranges →
    match regionFromRanges ranges with
    | .ok result =>
        RegionDomain result ∧ ConversionContracts.SameRegionAxisValues ranges result ∧
        ∀ (k : Nat) (before after : OrdinalRange64),
          ranges[k]? = some before → result[k]? = some after →
          ConversionContracts.SameStoredTag before after
    | .error _ => False

/-- Only the tagged tuple's constructibility and actual input range invariants are required.
The BigInt-value interface is unbounded; inexact field conversion remains in the outcome. -/
def MixedRegionDomain (arguments : List DimensionArg64) : Prop :=
  TupleFits arguments ∧ ∀ argument ∈ arguments,
    match argument with
    | .size _ => True
    | .ordinal range => RangeConstructible range

def MixedDimensionsFit (arguments : List DimensionArg64) : Prop :=
  ∀ argument ∈ arguments,
    match argument with
    | .size size => max 0 size.value ≤ IntTy.max .i64
    | .ordinal _ => True

/-- The expected axis is specified by its sequence, cardinality and public range type.
Integer sizes clip at zero before Int64 conversion; ordinal inputs keep their complete
mathematical sequence, with AbstractUnitRange reconstruction producing a UnitRange. -/
def MixedDimensionGeometry (argument : DimensionArg64) (result : OrdinalRange64) : Prop :=
  match argument with
  | .size size =>
    (∃ stop : I64, result = .oneTo ⟨stop⟩ ∧ stop.val = max 0 size.value) ∧
      rangeCardinality result = (max 0 size.value).toNat
  | .ordinal input =>
    ConversionContracts.SameAxisValues input result ∧
      match input, result with
      | .oneTo _, .unit _ | .unit _, .unit _ | .stepped _, .stepped _ => True
      | _, _ => False

/-- The represented mixed constructor preserves the input coordinate sequences and expected
range families. The only conversion failure in its valid represented domain is InexactError
for a clipped positive dimension outside Int64; a huge negative BigInt becomes zero.
This covers all tagged integer values, empty tuples and unrestricted lazy cardinalities.
Source: base/multidimensional.jl:299-313. -/
def RegionMixedConstructorCorrect : Prop :=
  ∀ arguments : List DimensionArg64, MixedRegionDomain arguments →
    match regionMixed arguments with
    | .ok result =>
        MixedDimensionsFit arguments ∧ RegionDomain result ∧
        result.length = arguments.length ∧
        ∀ (k : Nat) (argument : DimensionArg64), arguments[k]? = some argument →
          ∃ axis : OrdinalRange64, result[k]? = some axis ∧ MixedDimensionGeometry argument axis
    | .error (.jl (.inexactError _)) => ¬MixedDimensionsFit arguments
    | .error _ => False

/-- The terminal endpoint and reset endpoint are mathematical coordinate observations.
Forward navigation carries at the last coordinate; backward navigation borrows at the first. -/
def NavigationTerminal (forward : Bool) (axis : OrdinalRange64) : Int :=
  if forward then (rangeLast axis).val else (rangeFirst axis).val

def NavigationReset (forward : Bool) (axis : OrdinalRange64) : Int :=
  if forward then (rangeFirst axis).val else (rangeLast axis).val

/-- Full-domain carry/borrow invariant, including arbitrary out-of-bounds input coordinates.
A pivot is the earliest coordinate that can move, or the final coordinate if all are terminal.
Earlier coordinates reset; later coordinates are unchanged; the pivot changes by the signed
stride modulo 2^64. This relation performs no recursive model call and imposes no validity or
no-overflow condition on the source index. The empty tuple remains empty. -/
def NavigationGeometry (forward : Bool) (ranges : Region64) (before after : CI) : Prop :=
  after.length = before.length ∧
  (if before.isEmpty then after.isEmpty = true else
    ∃ pivot : Nat, pivot < before.length ∧
      (∀ (k : Nat) (axis : OrdinalRange64) (coordinate : I64), k < pivot →
        ranges[k]? = some axis → before[k]? = some coordinate →
        coordinate.val = NavigationTerminal forward axis) ∧
      (pivot + 1 < before.length →
        ∃ (axis : OrdinalRange64) (coordinate : I64),
          ranges[pivot]? = some axis ∧ before[pivot]? = some coordinate ∧
          coordinate.val ≠ NavigationTerminal forward axis) ∧
      ∀ (k : Nat) (axis : OrdinalRange64) (coordinate : I64),
        ranges[k]? = some axis → before[k]? = some coordinate →
        ∃ result : I64, after[k]? = some result ∧
          if k < pivot then result.val = NavigationReset forward axis
          else if k = pivot then
            (result.val - coordinate.val -
              (if forward then 1 else -1) * (rangeStep axis).val) % ((2 : Int)^64) = 0
          else result = coordinate)

/-- The nextind downstream closure satisfies complete carry geometry even for explicit
out-of-bounds input indices and empty component ranges; there is no valid-state premise.
The arbitrary AbstractArray axes method remains the separately documented runtime boundary.
Source: base/multidimensional.jl:159-164,459-483. -/
def NextFromAxesCorrect : Prop :=
  ∀ (ranges : Region64) (index : CI), RegionDomain ranges → ranges.length = index.length →
    match nextFromAxes ranges index with
    | .ok result => NavigationGeometry true ranges index result
    | .error _ => False

/-- The prevind downstream closure satisfies complete borrow geometry, including empty ranges,
all extreme coordinates and explicit out-of-bounds states. The all-first endpoint borrow is
allowed to leave the rectangle, as documented for prevind. Source:
base/multidimensional.jl:165-170,586-607; base/tuple.jl:77-108. -/
def PreviousFromAxesCorrect : Prop :=
  ∀ (ranges : Region64) (index : CI), RegionDomain ranges → ranges.length = index.length →
    match previousFromAxes ranges index with
    | .ok result => NavigationGeometry false ranges index result
    | .error _ => False

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies

/-- Coordinatewise relation between two finite tuples, expressed without any model call. -/
def Coordinatewise {A B : Type} (relation : A → B → Prop) : List A → List B → Prop
  | [], [] => True
  | x :: xs, y :: ys => relation x y ∧ Coordinatewise relation xs ys
  | _, _ => False

/-- Membership in the signed one-based interval exposed by a component's actual machine
axis length. Negative unchecked OneTo endpoints describe an empty mathematical interval. -/
def DeclaredAxisMember (axis : OrdinalRange64) (i : I64) : Prop :=
  ∃ count : I64, MachineAxisCount axis count ∧ 1 ≤ i.val ∧ i.val ≤ count.val

def DeclaredRegionMember (region : Region64) (indices : CI) : Prop :=
  Coordinatewise DeclaredAxisMember region indices

/-- The unsigned machine offset lies within the machine axis extent. This deliberately
retains wrapped lengths and signed indices instead of imposing a no-overflow condition. -/
def MachineAxisAddress (axis : OrdinalRange64) (i : I64) : Prop :=
  ∃ count : I64, MachineAxisCount axis count ∧
    (i.val - 1) % ((2 : Int) ^ 64) < count.val % ((2 : Int) ^ 64)

def MachineRegionAddress (region : Region64) (indices : CI) : Prop :=
  Coordinatewise MachineAxisAddress region indices

/-- The independently specified affine coordinate at a machine address, interpreted modulo
2^64. Intermediate machine additions and multiplications are not copied into this relation. -/
def AddressedCoordinate (axis : OrdinalRange64) (i coordinate : I64) : Prop :=
  (coordinate.val - ((rangeFirst axis).val + (i.val - 1) * (rangeStep axis).val)) %
    ((2 : Int) ^ 64) = 0

/-- Axes preserve tuple rank and expose OneTo of each exact signed machine length, including
negative unchecked OneTo stops resulting from huge lazy ranges. Constructors are not allowed
to clamp these axis endpoints. Getter observations also preserve those stored endpoints.
Source: base/multidimensional.jl:387; base/abstractarray.jl:100-103,140-141. -/
def RegionAxesCorrect : Prop :=
  ∀ region : Region64, RegionDomain region →
    match regionAxes region with
    | .ok axes =>
        axes.length = region.length ∧
        ∀ (k : Nat) (axis : OrdinalRange64), region[k]? = some axis →
          ∃ count : I64, axes[k]? = some (.oneTo ⟨count⟩) ∧ MachineAxisCount axis count ∧
            (regionFirst axes)[k]? = some (int 1) ∧
            (regionLast axes)[k]? = some count ∧
            (regionStep axes)[k]? = some (int 1)
    | .error _ => False

/-- isassigned agrees with the ordinary signed membership of every component's declared
one-based axis, including empty axes, rank zero and wrapped machine lengths.
The matching-rank premise is the exact Vararg{Int,N} method's dispatch invariant.
Source: base/multidimensional.jl:389-394; base/range.jl:946-950. -/
def RegionAssignedCorrect : Prop :=
  ∀ (region : Region64) (indices : CI), RegionDomain region →
    region.length = indices.length →
    ∃ answer : Bool, regionAssigned region indices = .ok answer ∧
      (answer = true ↔ DeclaredRegionMember region indices)

/-- Eager outer checking uses the whole tuple of machine axis addresses before the unchecked
coordinate arithmetic. Successful results satisfy the independent affine relation at every
coordinate; BoundsError occurs precisely when at least one machine address fails. This is a
source-level machine representation invariant, not a claim that wrapped axes obey ordinary
signed interval membership. Source: base/multidimensional.jl:397-408;
base/abstractarray.jl:682-693,753; base/range.jl:968-985. -/
def RegionScalarAccessMachineGeometry : Prop :=
  ∀ (region : Region64) (indices : CI), RegionDomain region →
    region.length = indices.length →
    match regionScalarGet region indices with
    | .ok result =>
        MachineRegionAddress region indices ∧ result.length = region.length ∧
        ∀ (k : Nat) (axis : OrdinalRange64) (i : I64),
          region[k]? = some axis → indices[k]? = some i →
          ∃ coordinate : I64, result[k]? = some coordinate ∧ AddressedCoordinate axis i coordinate
    | .error (.jl .boundsError) => ¬MachineRegionAddress region indices
    | .error _ => False

/-- Independent public axis-consistency candidate: scalar getindex should succeed exactly at
members of the indices advertised by axes. The full constructible domain is retained, so this
statement may be refutable for machine-length overflow. In particular, a UnitRange 0:typemax(Int)
has a negative machine length; checkindex's unsigned fast path may accept i=1 while the declared
OneTo axis has no mathematical members. This is an unchecked candidate, not a Julia bug claim.
Source promise: doc/src/manual/interfaces.md:231 (axes returns valid indices);
base/multidimensional.jl:387,397-408. -/
def RegionScalarAccessRespectsDeclaredAxes : Prop :=
  ∀ (region : Region64) (indices : CI), RegionDomain region →
    region.length = indices.length →
    match regionScalarGet region indices with
    | .ok _ => DeclaredRegionMember region indices
    | .error (.jl .boundsError) => ¬DeclaredRegionMember region indices
    | .error _ => False

open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies

/-- Selector tuples are machine-constructible, with actual range constructor invariants.
No bound is imposed on a lazy selector's mathematical cardinality. -/
def SliceSelectorDomain (selectors : List SliceIndex64) : Prop :=
  TupleFits selectors ∧ ∀ selector ∈ selectors,
    match selector with
    | .colon => True
    | .ordinal r => RangeConstructible r

/-- Mathematical description of the outer machine-address check. Empty selectors are allowed
at arbitrary endpoints; nonempty selectors must have both endpoint addresses in the axis.
This relation calls no slicing, bounds-check, or range-membership implementation. -/
def SliceAxisAddress (axis : OrdinalRange64) (selector : SliceIndex64) : Prop :=
  match selector with
  | .colon => True
  | .ordinal r =>
    rangeCardinality r = 0 ∨
      (MachineAxisAddress axis (rangeFirst r) ∧ MachineAxisAddress axis (rangeLast r))

def SliceAddresses (ranges : Region64) (selectors : List SliceIndex64) : Prop :=
  Coordinatewise SliceAxisAddress ranges selectors

/-- Mathematical stride after composing two affine coordinate maps, reduced only in this
specification to the signed machine residue. -/
def SliceStrideValue (axis : OrdinalRange64) (selector : SliceIndex64) : Int :=
  match selector with
  | .colon => (rangeStep axis).val
  | .ordinal r => lineSignedResidue ((rangeStep axis).val * (rangeStep r).val)

def SliceStartValue (axis : OrdinalRange64) (selector : SliceIndex64) : Int :=
  match selector with
  | .colon => (rangeFirst axis).val
  | .ordinal r => lineSignedResidue
      ((rangeFirst axis).val + ((rangeFirst r).val - 1) * (rangeStep axis).val)

/-- An empty selected progression cannot be stored if its adjacent excluded endpoint would
leave Int64. This independent representability condition explains _empty_stop OverflowError;
it does not invoke that helper or a constructor. -/
def EmptySliceEndpointUnavailable (axis : OrdinalRange64) (selector : SliceIndex64) : Prop :=
  match selector with
  | .colon => False
  | .ordinal r =>
    rangeCardinality r = 0 ∧
      ((0 < SliceStrideValue axis selector ∧ SliceStartValue axis selector = IntTy.min .i64) ∨
       (SliceStrideValue axis selector ≤ 0 ∧ SliceStartValue axis selector = IntTy.max .i64))

/-- Result family constraints of built-in selection, independent of the dispatch code. -/
def SliceResultTag (input : OrdinalRange64) (selector : SliceIndex64)
    (output : OrdinalRange64) : Prop :=
  match selector with
  | .colon => ConversionContracts.SameStoredTag input output
  | .ordinal index =>
    match input, index, output with
    | .oneTo _, .oneTo _, .oneTo _ => True
    | .oneTo _, .unit _, .unit _ | .unit _, .oneTo _, .unit _ | .unit _, .unit _, .unit _ => True
    | .stepped _, _, .stepped _ | _, .stepped _, .stepped _ => True
    | _, _, _ => False

/-- Slicing composes two mathematical coordinate maps. The result cardinality equals the
selector cardinality, and every position agrees modulo Int64 with the selected source point.
Colon preserves the full original sequence. This does not replay start/length/stop construction
and deliberately includes overflow, huge selectors and empty axes. -/
def SliceAxisGeometry (input : OrdinalRange64) (selector : SliceIndex64)
    (output : OrdinalRange64) : Prop :=
  SliceResultTag input selector output ∧
  match selector with
  | .colon => ConversionContracts.SameAxisValues input output
  | .ordinal index =>
    rangeCardinality output = rangeCardinality index ∧
      ∀ n : Nat, n < rangeCardinality index →
        (rangeFirst output).val + (n : Int) * (rangeStep output).val =
          lineSignedResidue ((rangeFirst input).val +
            ((rangeFirst index).val + (n : Int) * (rangeStep index).val - 1) *
              (rangeStep input).val)

def SliceRegionGeometry (ranges : Region64) (selectors : List SliceIndex64)
    (output : Region64) : Prop :=
  RegionDomain output ∧ output.length = ranges.length ∧
    ∀ (k : Nat) (axis : OrdinalRange64) (selector : SliceIndex64),
      ranges[k]? = some axis → selectors[k]? = some selector →
      ∃ result : OrdinalRange64, output[k]? = some result ∧ SliceAxisGeometry axis selector result

/-- Full represented slicing outcome: bounds failures are explained by machine addresses;
empty-endpoint OverflowError and wrapped-zero-stride ArgumentError are justified explicitly.
Successful output must have the independent composed sequence and dispatch type. -/
def SliceRegionOutcome (ranges : Region64) (selectors : List SliceIndex64)
    (outcome : RegionResult Region64) : Prop :=
  match outcome with
  | .ok output => SliceAddresses ranges selectors ∧ SliceRegionGeometry ranges selectors output
  | .error (.jl .boundsError) => ¬SliceAddresses ranges selectors
  | .error (.jl (.overflowError _)) =>
    SliceAddresses ranges selectors ∧
      ∃ (k : Nat) (axis : OrdinalRange64) (selector : SliceIndex64),
        ranges[k]? = some axis ∧ selectors[k]? = some selector ∧
          EmptySliceEndpointUnavailable axis selector
  | .error (.jl (.argumentError _)) =>
    SliceAddresses ranges selectors ∧
      ∃ (k : Nat) (axis : OrdinalRange64) (selector : SliceIndex64),
        ranges[k]? = some axis ∧ selectors[k]? = some selector ∧ SliceStrideValue axis selector = 0
  | .error _ => False

/-- Full-domain source413 selected-body slicing contract. Any matching-rank tuple of represented
range/Colon selectors is included; input or output overflow is not excluded to make the claim
provable. The public rank-zero scalar overload is characterized separately below.
Source: base/multidimensional.jl:409-420; doc/src/manual/arrays.md:532-551. -/
def RegionSlicingCorrect : Prop :=
  ∀ (ranges : Region64) (selectors : List SliceIndex64),
    RegionDomain ranges → SliceSelectorDomain selectors → ranges.length = selectors.length →
    SliceRegionOutcome ranges selectors (regionSlice ranges selectors)

/-- Public raw-selector results distinguish the zero-dimensional scalar overload from a region
selection. Error outcomes have the same independent address/representability requirements. -/
def PublicSelectionOutcome (ranges : Region64) (selectors : List SliceIndex64)
    (outcome : RegionResult RegionSelection64) : Prop :=
  match outcome with
  | .ok (.scalar index) => ranges.length = 0 ∧ selectors.length = 0 ∧ index.length = 0
  | .ok (.region output) =>
    0 < ranges.length ∧ SliceRegionOutcome ranges selectors (.ok output)
  | .error error => SliceRegionOutcome ranges selectors (.error error)

/-- The special view overload follows the public indexing result type: zero arguments on a
rank-zero region produce CartesianIndex(), while positive rank preserves immutable region
slicing geometry and exact errors. It introduces no mutable SubArray wrapper.
Source: base/multidimensional.jl:397-420,428-430. -/
def RegionViewCorrect : Prop :=
  ∀ (ranges : Region64) (selectors : List SliceIndex64),
    RegionDomain ranges → SliceSelectorDomain selectors → ranges.length = selectors.length →
    PublicSelectionOutcome ranges selectors (regionSelect ranges selectors) ∧
    PublicSelectionOutcome ranges selectors (regionView ranges selectors)

/-- A CartesianIndices selector always produces a region, including its separate rank-zero
identity overload. Indexing and viewing both satisfy composed coordinate geometry and the
same exact error-class invariants. Source: base/multidimensional.jl:421-433. -/
def RegionSelectorSlicingCorrect : Prop :=
  ∀ (ranges selectors : Region64), RegionDomain ranges → RegionDomain selectors →
    ranges.length = selectors.length →
    SliceRegionOutcome ranges (selectors.map SliceIndex64.ordinal) (regionSliceRegion ranges selectors) ∧
    SliceRegionOutcome ranges (selectors.map SliceIndex64.ordinal) (regionViewRegion ranges selectors)

open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies

/-- Independent array-axis geometry with exact signed machine dimensions. Each advertised
axis is OneTo of the corresponding mathematical count reduced modulo Int64; stored unchecked
OneTo inputs retain their actual signed stop. No model axes or constructor call is used. -/
def ArrayAxisGeometry (array axes : Region64) : Prop :=
  axes.length = array.length ∧
    ∀ (k : Nat) (range : OrdinalRange64), array[k]? = some range →
      ∃ count : I64, axes[k]? = some (.oneTo ⟨count⟩) ∧ MachineAxisCount range count

/-- Complete get/default promise on the represented same-rank CartesianIndices-array subtype.
The default retains its exact value and type on invalid addresses; successful coordinates obey
the independent affine machine geometry. The source repeats checked indexing after the guard.
Source: base/multidimensional.jl:108; base/abstractarray.jl:1638-1639. -/
def RegionGetDefaultCorrect : Prop :=
  ∀ (D : Type) (array : Region64) (index : CI) (default : D),
    RegionDomain array → array.length = index.length →
    match regionGetDefaultSameRank array index default with
    | .ok (.inr value) => value = default ∧ ¬MachineRegionAddress array index
    | .ok (.inl result) =>
        MachineRegionAddress array index ∧ result.length = array.length ∧
        ∀ (k : Nat) (axis : OrdinalRange64) (i : I64),
          array[k]? = some axis → index[k]? = some i →
          ∃ coordinate : I64, result[k]? = some coordinate ∧ AddressedCoordinate axis i coordinate
    | .error _ => False

/-- Constructing CartesianIndices from a represented CartesianIndices array and selecting
IndexCartesian eachindex both return its full machine-axis geometry, including rank zero and
negative/zero wrapped extents. Source: base/multidimensional.jl:308,435;
base/abstractarray.jl:337-373. -/
def RegionArrayIndicesCorrect : Prop :=
  ∀ array : Region64, RegionDomain array →
    (match regionFromArray array with
     | .ok axes => RegionDomain axes ∧ ArrayAxisGeometry array axes
     | .error _ => False) ∧
    (match eachindexRegion array with
     | .ok axes => RegionDomain axes ∧ ArrayAxisGeometry array axes
     | .error _ => False)

/-- Array shapes agree exactly in their signed machine extents, distinguishing different
negative unchecked OneTo values even when both describe an empty mathematical set. -/
def MatchingArrayShapes (a b : Region64) : Prop :=
  a.length = b.length ∧
    ∀ (k : Nat) (left right : OrdinalRange64),
      a[k]? = some left → b[k]? = some right →
      ∃ count : I64, MachineAxisCount left count ∧ MachineAxisCount right count

/-- All input axes must agree before a common Cartesian eachindex is returned; otherwise
DimensionMismatch is required. Every input's axes computation precedes any equality test in
the model, while the independent promise compares mathematical signed machine shapes.
Source: base/multidimensional.jl:437-443; base/abstractarray.jl:337-373. -/
def RegionArraysEachindexCorrect : Prop :=
  ∀ (array : Region64) (others : List Region64), RegionDomain array →
    TupleFits others → (∀ other ∈ others, RegionDomain other) →
    match eachindexRegions array others with
    | .ok axes =>
      (∀ other ∈ others, MatchingArrayShapes array other) ∧
        RegionDomain axes ∧ ArrayAxisGeometry array axes
    | .error (.dimensionMismatch _) => ¬(∀ other ∈ others, MatchingArrayShapes array other)
    | .error _ => False

/-- Concrete array navigation includes the complete axes dispatch. Its result has full-domain
carry/borrow geometry over those actual signed machine axes, including out-of-bounds input
coordinates and all wrapped lengths. No validity-of-index premise is imposed.
Source: base/multidimensional.jl:159-170,308,387,459-483,586-607. -/
def RegionArrayNavigationCorrect : Prop :=
  ∀ (array : Region64) (index : CI), RegionDomain array → array.length = index.length →
    ∃ axes : Region64, RegionDomain axes ∧ ArrayAxisGeometry array axes ∧
      (match nextOnRegion array index with
       | .ok result => NavigationGeometry true axes index result
       | .error _ => False) ∧
      (match previousOnRegion array index with
       | .ok result => NavigationGeometry false axes index result
       | .error _ => False)

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies

/-- Exact mathematical element-sequence preservation or reversal for one axis. It includes
empty ranges and all Int64 strides, without excluding typemin or using machine negation in
the expected sequence. -/
def AxisSequenceRelation (original result : OrdinalRange64) (reversed : Bool) : Prop :=
  rangeCardinality result = rangeCardinality original ∧
  ∀ position : Nat, position < rangeCardinality original →
    (rangeFirst result).val + (position : Int) * (rangeStep result).val =
      (rangeFirst original).val +
        ((if reversed then rangeCardinality original - 1 - position else position : Nat) : Int) *
          (rangeStep original).val

/-- The selected dimensions reverse their mathematical axis sequences; every other dimension
preserves its sequence. The dimension list is mathematical data, never a supplied law. -/
def RegionSequenceReversal (original result : Region64) (dimensions : List Int) : Prop :=
  RegionDomain result ∧ result.length = original.length ∧
  ∀ (k : Nat) (axis : OrdinalRange64), original[k]? = some axis →
    ∃ resultAxis : OrdinalRange64, result[k]? = some resultAxis ∧
      AxisSequenceRelation axis resultAxis (decide ((k : Int) + 1 ∈ dimensions))

def ValidReverseDimensions (rank : Nat) (dimensions : List JuliaLean.base.tuple.Index) : Prop :=
  (dimensions.map JuliaLean.base.tuple.Index.value).Nodup ∧
  ∀ dimension ∈ dimensions, 1 ≤ dimension.value ∧ dimension.value ≤ (rank : Int)

/-- The complete reverse result, including dimensional validation errors before any reversal. -/
def RegionReverseOutcome (original : Region64)
    (dimensions : List JuliaLean.base.tuple.Index) (outcome : RegionResult Region64) : Prop :=
  match outcome with
  | .ok result =>
      ValidReverseDimensions original.length dimensions ∧
      RegionSequenceReversal original result (dimensions.map JuliaLean.base.tuple.Index.value)
  | .error (.jl (.argumentError _)) => ¬ValidReverseDimensions original.length dimensions
  | .error _ => False

/-- Reversal over all dimensions must reverse every component sequence, including empty,
singleton, and extreme-stride ranges. The full constructible domain is deliberate: machine
negation of typemin stride may falsify this candidate. No Julia runtime bug claim is made.
Source: base/arraymath.jl:63-92; base/multidimensional.jl:547-549. -/
def RegionReverseAllCorrect : Prop :=
  ∀ region : Region64, RegionDomain region →
    match reverseRegionAll region with
    | .ok result =>
        RegionSequenceReversal region result
          ((List.range region.length).map (fun k : Nat => (k : Int) + 1))
    | .error _ => False

/-- Scalar dimension selection reverses exactly the requested valid axis; any dimension outside
1:rank raises ArgumentError. Bool, every BitInteger type and BigInt-value dimensions are
included. Source: base/multidimensional.jl:551-556; base/arraymath.jl:63-92. -/
def RegionReverseDimensionCorrect : Prop :=
  ∀ (region : Region64) (dimension : JuliaLean.base.tuple.Index), RegionDomain region →
    RegionReverseOutcome region [dimension] (reverseRegionDimension region dimension)

/-- Tuple dimension selection rejects duplicated numeric values and out-of-range dimensions;
otherwise it reverses precisely those dimensions. The empty dimension tuple is included.
No restriction is imposed on component range cardinalities or strides.
Source: base/multidimensional.jl:558-566; base/arraymath.jl:63-92. -/
def RegionReverseDimensionsCorrect : Prop :=
  ∀ (region : Region64) (dimensions : List JuliaLean.base.tuple.Index),
    RegionDomain region → TupleFits dimensions →
    RegionReverseOutcome region dimensions (reverseRegionDimensions region dimensions)

/-- The special one-dimensional singleton tuple overload obeys the same independent dimensional
validation and element-sequence contract. Source: base/multidimensional.jl:569-570. -/
def RegionReverseSingleTupleCorrect : Prop :=
  ∀ (region : Region64) (dimension : JuliaLean.base.tuple.Index),
    RegionDomain region → region.length = 1 →
    RegionReverseOutcome region [dimension] (reverseRegionSingleTuple region dimension)

/-- A split is characterized uniquely by reassembly and prefix length. Non-Int Val parameters
raise TypeError, and negative Int parameters raise ArgumentError, before any source elements
are inspected. This specification does not call take/drop or either recursive split helper. -/
def SplitOutcome {α : Type} (source : List α) (rank : SplitRank)
    (outcome : Result (List α × List α)) : Prop :=
  match rank with
  | .other => outcome = .error .typeError
  | .machine n =>
      if n.val < 0 then ∃ message, outcome = .error (.argumentError message)
      else
        match outcome with
        | .ok (front, suffix) =>
            front ++ suffix = source ∧ front.length = min n.val.toNat source.length
        | .error _ => False

/-- Splitting a CartesianIndex preserves its complete coordinate sequence and assigns the
requested prefix length, capped at rank. Includes rank zero, oversize split positions, and
all negative or non-Int Val errors. Source: base/multidimensional.jl:523-540;
base/ntuple.jl:65-72. -/
def SplitIndexCorrect : Prop :=
  ∀ (index : CI) (rank : SplitRank), TupleFits index →
    SplitOutcome index rank (splitIndexChecked index rank)

/-- Splitting the represented CartesianIndices tuple preserves the actual stored ranges and
their type tags in order, with the requested capped prefix rank and exact Val error classes.
Source: base/multidimensional.jl:523-535,541-544; base/ntuple.jl:65-72. -/
def SplitRegionCorrect : Prop :=
  ∀ (region : Region64) (rank : SplitRank), RegionDomain region →
    SplitOutcome region rank (splitRegionChecked region rank)

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5

/-- Independent dimension consumption metadata. A scalar/range/Colon consumes one axis; CartesianIndex and CartesianIndices consume their rank. This is a mathematical position measure, not a call to split or the recursive implementation.
Julia source: base/multidimensional.jl:497-503 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/multidimensional.jl:497-503 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     @inline function to_indices(A, inds, I::Tuple{CartesianIndices{N}, Vararg}) where N
--         _, indstail = split(inds, Val(N))
--         (map(Fix1(to_index, A), I[1].indices)..., to_indices(A, indstail, tail(I))...)
--     end
--     # but preserve CartesianIndices{0} as they consume a dimension.
--     @inline to_indices(A, inds, I::Tuple{CartesianIndices{0}, Vararg}) =
--         (first(I), to_indices(A, inds, tail(I))...)
-- /Source
def ToIndicesAxisConsumption : IndexArgument64 → Nat
  | .cartesian index => index.length
  | .region ranges => ranges.length
  | .scalar _ | .ordinal _ | .colon => 1

/-- Independent output arity metadata. A zero-dimensional CartesianIndices remains one array index, whereas CartesianIndex{0} contributes no scalar fields. No model result is inspected to compute this measure.
Julia source: base/multidimensional.jl:497-503 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/multidimensional.jl:497-503 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     @inline function to_indices(A, inds, I::Tuple{CartesianIndices{N}, Vararg}) where N
--         _, indstail = split(inds, Val(N))
--         (map(Fix1(to_index, A), I[1].indices)..., to_indices(A, indstail, tail(I))...)
--     end
--     # but preserve CartesianIndices{0} as they consume a dimension.
--     @inline to_indices(A, inds, I::Tuple{CartesianIndices{0}, Vararg}) =
--         (first(I), to_indices(A, inds, tail(I))...)
-- /Source
def ToIndicesOutputWidth : IndexArgument64 → Nat
  | .cartesian index => index.length
  | .region [] => 1
  | .region ranges => ranges.length
  | .scalar _ | .ordinal _ | .colon => 1

/-- Actual normalized built-in field invariants, including every negative OneTo stop reachable through unchecked_oneto. No size/product or coordinate-value restriction is added.
Julia source: base/range.jl:439-442 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/range.jl:439-442 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- unitrange_last(start::Integer, stop::Integer) =
--     stop >= start ? stop : convert(typeof(stop),
--         _range_wrapping_sub(start, oneunit(_range_wrapping_sub(start, stop))))
-- # otherwise, use `floor` as a more efficient way to compute modulus with step=1
-- /Source
def ToIndicesAxisValid : JuliaLean.base.indices.BaseRange → Prop
  | .oneTo _ => True
  | .unitRange first last => first.val ≤ last.val ∨ last.val = first.val - 1

/-- Constructible CartesianIndices value in the represented built-in range family.
Julia source: base/multidimensional.jl:294-296 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/multidimensional.jl:294-296 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     struct CartesianIndices{N,R<:NTuple{N,OrdinalRangeInt}} <: AbstractArray{CartesianIndex{N},N}
--         indices::R
--     end
-- /Source
def ToIndicesRegionValid (ranges : Region64) : Prop :=
  (ranges.length : Int) ≤ IntTy.max .i64 ∧
    ∀ range ∈ ranges, RangeDependencies.RangeConstructible range

/-- Representation invariants of each supported selector. Bool and out-of-range integer values are deliberately included and must produce their real source errors.
Julia source: base/multidimensional.jl:497-503 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/multidimensional.jl:497-503 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     @inline function to_indices(A, inds, I::Tuple{CartesianIndices{N}, Vararg}) where N
--         _, indstail = split(inds, Val(N))
--         (map(Fix1(to_index, A), I[1].indices)..., to_indices(A, indstail, tail(I))...)
--     end
--     # but preserve CartesianIndices{0} as they consume a dimension.
--     @inline to_indices(A, inds, I::Tuple{CartesianIndices{0}, Vararg}) =
--         (first(I), to_indices(A, inds, tail(I))...)
-- /Source
def ToIndicesArgumentValid : IndexArgument64 → Prop
  | .scalar _ | .colon => True
  | .cartesian index => (index.length : Int) ≤ IntTy.max .i64
  | .region ranges => ToIndicesRegionValid ranges
  | .ordinal range => RangeDependencies.RangeConstructible range

/-- Constructible tuples for the represented call, including the tuple type produced by splatting. This is the existing finite Julia-tuple representation boundary; tuple allocation/type construction beyond machine-sized arity remains unclosed. No numerical index, axis cardinality or no-overflow premise is imposed.
Julia source: base/multidimensional.jl:497-503 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/multidimensional.jl:497-503 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     @inline function to_indices(A, inds, I::Tuple{CartesianIndices{N}, Vararg}) where N
--         _, indstail = split(inds, Val(N))
--         (map(Fix1(to_index, A), I[1].indices)..., to_indices(A, indstail, tail(I))...)
--     end
--     # but preserve CartesianIndices{0} as they consume a dimension.
--     @inline to_indices(A, inds, I::Tuple{CartesianIndices{0}, Vararg}) =
--         (first(I), to_indices(A, inds, tail(I))...)
-- /Source
def ToIndicesTupleDomain (array : Region64) (axes : IndexAxes64)
    (inputs : List IndexArgument64) : Prop :=
  ToIndicesRegionValid array ∧
  (axes.length : Int) ≤ IntTy.max .i64 ∧ (∀ axis ∈ axes, ToIndicesAxisValid axis) ∧
  (inputs.length : Int) ≤ IntTy.max .i64 ∧
  (∀ input ∈ inputs, ToIndicesArgumentValid input) ∧
  ((inputs.map ToIndicesOutputWidth).sum : Int) ≤ IntTy.max .i64

/-- Mathematical validity of a scalar index conversion. Bool is rejected as a type regardless of its numerical value. Every other represented Integer is convertible exactly when its value is representable as Int64.
Julia source: base/indices.jl:258-259 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/indices.jl:258-259 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- to_index(i::Integer) = convert(Int,i)::Int
-- to_index(i::Bool) = throw(ArgumentError("invalid index: $i of type Bool"))
-- /Source
def ToIndicesArgumentConvertible : IndexArgument64 → Prop
  | .scalar (.bool _) => False
  | .scalar value => IntTy.min .i64 ≤ value.value ∧ value.value ≤ IntTy.max .i64
  | _ => True

/-- Independent first-error ordering predicate over original selector positions.
Julia source: base/indices.jl:322-323 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/indices.jl:322-323 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- to_indices(A, inds, I::Tuple{Any, Vararg}) =
--     (@inline; (to_index(A, I[1]), to_indices(A, safe_tail(inds), tail(I))...))
-- /Source
def ToIndicesEarlierValid (inputs : List IndexArgument64) (position : Nat) : Prop :=
  ∀ (earlier : Nat) (input : IndexArgument64), earlier < position →
    inputs[earlier]? = some input → ToIndicesArgumentConvertible input

/-- Independent positional output specification. Prefix sums over the original input metadata determine both the output position and the original axis a Colon must wrap; no recursion, split, conversion, to_index, or uncolon model appears in the expected result. Range fields and tags are preserved exactly and numeric scalar values are specified mathematically.
Julia source: base/multidimensional.jl:497-503 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/multidimensional.jl:497-503 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     @inline function to_indices(A, inds, I::Tuple{CartesianIndices{N}, Vararg}) where N
--         _, indstail = split(inds, Val(N))
--         (map(Fix1(to_index, A), I[1].indices)..., to_indices(A, indstail, tail(I))...)
--     end
--     # but preserve CartesianIndices{0} as they consume a dimension.
--     @inline to_indices(A, inds, I::Tuple{CartesianIndices{0}, Vararg}) =
--         (first(I), to_indices(A, inds, tail(I))...)
-- /Source
def ToIndicesOutputPosition (axes : IndexAxes64) (inputs : List IndexArgument64)
    (output : List NormalizedIndex64) (position : Nat) (input : IndexArgument64) : Prop :=
  let offset := ((inputs.take position).map ToIndicesOutputWidth).sum
  let consumed := ((inputs.take position).map ToIndicesAxisConsumption).sum
  match input with
  | .scalar value =>
    ∃ converted : I64, output[offset]? = some (.scalar converted) ∧ converted.val = value.value
  | .ordinal range => output[offset]? = some (.ordinal range)
  | .cartesian index =>
    ∀ (component : Nat) (coordinate : I64), index[component]? = some coordinate →
      output[offset + component]? = some (.scalar coordinate)
  | .region [] => output[offset]? = some (.region [])
  | .region ranges =>
    ∀ (component : Nat) (range : RangeDependencies.OrdinalRange64), ranges[component]? = some range →
      output[offset + component]? = some (.ordinal range)
  | .colon =>
    ∃ slice : JuliaLean.base.indices.Slice JuliaLean.base.indices.BaseRange,
      output[offset]? = some (.slice slice) ∧
      match axes[consumed]? with
      | some axis => slice.indices = axis
      | none => slice.indices = .oneTo (JInt.lit .i64 1)

/-- Normalization outcome specified by original positions and mathematical metadata. Success preserves every supported selector's values and type tags at its independently computed slot. Failure must be the first invalid scalar selector: Bool gives ArgumentError and an unrepresentable Integer gives InexactError. No bounds or shape check is permitted.
Julia source: base/indices.jl:271-307 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/indices.jl:271-307 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     to_indices(A, I::Tuple)
-- 
-- Convert the tuple `I` to a tuple of indices for use in indexing into array `A`.
-- 
-- The returned tuple must only contain either `Int`s or `AbstractArray`s of
-- scalar indices that are supported by array `A`. It will error upon encountering
-- a novel index type that it does not know how to process.
-- 
-- For simple index types, it defers to the unexported `Base.to_index(A, i)` to
-- process each index `i`. While this internal function is not intended to be
-- called directly, `Base.to_index` may be extended by custom array or index types
-- to provide custom indexing behaviors.
-- 
-- More complicated index types may require more context about the dimension into
-- which they index. To support those cases, `to_indices(A, I)` calls
-- `to_indices(A, axes(A), I)`, which then recursively walks through both the
-- given tuple of indices and the dimensional indices of `A` in tandem. As such,
-- not all index types are guaranteed to propagate to `Base.to_index`.
-- 
-- # Examples
-- ```jldoctest
-- julia> A = zeros(1,2,3,4);
-- 
-- julia> to_indices(A, (1,1,2,2))
-- (1, 1, 2, 2)
-- 
-- julia> to_indices(A, (1,1,2,20)) # no bounds checking
-- (1, 1, 2, 20)
-- 
-- julia> to_indices(A, (CartesianIndex((1,)), 2, CartesianIndex((3,4)))) # exotic index
-- (1, 2, 3, 4)
-- 
-- julia> to_indices(A, ([1,1], 1:2, 3, 4))
-- ([1, 1], 1:2, 3, 4)
-- 
-- julia> to_indices(A, (1,2)) # no shape checking
-- (1, 2)
-- /Source
def ToIndicesOutcome (axes : IndexAxes64) (inputs : List IndexArgument64)
    (outcome : Result (List NormalizedIndex64)) : Prop :=
  match outcome with
  | .ok output =>
    (∀ input ∈ inputs, ToIndicesArgumentConvertible input) ∧
    output.length = (inputs.map ToIndicesOutputWidth).sum ∧
    ∀ (position : Nat) (input : IndexArgument64), inputs[position]? = some input →
      ToIndicesOutputPosition axes inputs output position input
  | .error (.argumentError _) =>
    ∃ (position : Nat) (value : Bool),
      inputs[position]? = some (.scalar (.bool value)) ∧ ToIndicesEarlierValid inputs position
  | .error (.inexactError _) =>
    ∃ (position : Nat) (value : JuliaLean.base.tuple.Index),
      inputs[position]? = some (.scalar value) ∧
      (value.value < IntTy.min .i64 ∨ IntTy.max .i64 < value.value) ∧
      ToIndicesEarlierValid inputs position
  | .error _ => False

/-- Contract for the assigned nonzero CartesianIndices-head overload. Every supported recursive tail is included, with arbitrary relative array/axis sizes and index values: the implementation must normalize selectors and consume their axis ranks without performing bounds or shape validation.
Julia source: base/multidimensional.jl:497-500 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/multidimensional.jl:497-500 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     @inline function to_indices(A, inds, I::Tuple{CartesianIndices{N}, Vararg}) where N
--         _, indstail = split(inds, Val(N))
--         (map(Fix1(to_index, A), I[1].indices)..., to_indices(A, indstail, tail(I))...)
--     end
-- /Source
def ToIndicesRegionHeadCorrect : Prop :=
  ∀ (array : Region64) (axes : IndexAxes64) (head : Region64) (tail : List IndexArgument64),
    ToIndicesTupleDomain array axes (.region head :: tail) → head ≠ [] →
    ToIndicesOutcome axes (.region head :: tail)
      (toIndicesOnRegion array axes (.region head :: tail))

/-- Contract for preserving the zero-dimensional CartesianIndices array index. The independent positional specification gives it output width one but axis consumption zero, so any following Colon uses the original first available axis. CartesianIndex{0} in the tail remains a distinct zero-width selector.
Julia source: base/multidimensional.jl:502-503 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/multidimensional.jl:502-503 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     @inline to_indices(A, inds, I::Tuple{CartesianIndices{0}, Vararg}) =
--         (first(I), to_indices(A, inds, tail(I))...)
-- /Source
def ToIndicesZeroRegionHeadCorrect : Prop :=
  ∀ (array : Region64) (axes : IndexAxes64) (tail : List IndexArgument64),
    ToIndicesTupleDomain array axes (.region [] :: tail) →
    ToIndicesOutcome axes (.region [] :: tail)
      (toIndicesOnRegion array axes (.region [] :: tail))

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5

/-- The existing CartesianIndices representation invariant for built-in range fields, with finite machine-constructible tuple arity. No coordinate, cardinality, or product representability bound is imposed.
Julia source: base/multidimensional.jl:294-296 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/multidimensional.jl:294-296 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     struct CartesianIndices{N,R<:NTuple{N,OrdinalRangeInt}} <: AbstractArray{CartesianIndex{N},N}
--         indices::R
--     end
-- /Source
def LinearRegionDomain (ranges : Region64) : Prop :=
  (ranges.length : Int) ≤ IntTy.max .i64 ∧
    ∀ axis ∈ ranges, RangeDependencies.RangeConstructible axis

/-- Source type membership observed from the stored tag. This specification does not call the model dispatch discriminator.
Julia source: base/multidimensional.jl:612-614 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/multidimensional.jl:612-614 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     function Base.LinearIndices(inds::CartesianIndices{N,R}) where {N,R<:NTuple{N, AbstractUnitRange}}
--         LinearIndices{N,R}(inds.indices)
--     end
-- /Source
def LinearAxisHasUnitType : RangeDependencies.OrdinalRange64 → Prop
  | .oneTo _ | .unit _ => True
  | .stepped _ => False

/-- Mathematical first coordinate read from input fields, with the OneTo type defining one.
Julia source: base/range.jl:867-868 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/range.jl:867-868 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- first(r::OrdinalRange{T}) where {T} = convert(T, r.start)
-- first(r::OneTo{T}) where {T} = oneunit(T)
-- /Source
def LinearAxisFirstValue : RangeDependencies.OrdinalRange64 → Int
  | .oneTo _ => 1
  | .unit r => r.start.val
  | .stepped r => r.start.val

/-- Mathematical stored last coordinate, including normalized empty stops.
Julia source: base/range.jl:877-877 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/range.jl:877-877 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- last(r::OrdinalRange{T}) where {T} = convert(T, r.stop) # via steprange_last
-- /Source
def LinearAxisLastValue : RangeDependencies.OrdinalRange64 → Int
  | .oneTo r => r.stop.val
  | .unit r => r.stop.val
  | .stepped r => r.stop.val

/-- Mathematical declared stride; built-in OneTo/UnitRange types always have unit stride.
Julia source: base/range.jl:735-736 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/range.jl:735-736 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- step(r::StepRange) = r.step
-- step(r::AbstractUnitRange{T}) where {T} = oneunit(T) - zero(T)
-- /Source
def LinearAxisStrideValue : RangeDependencies.OrdinalRange64 → Int
  | .oneTo _ | .unit _ => 1
  | .stepped r => r.step.val

/-- Signed Int64 residue used only by mathematical shape observations. It is not a model arithmetic operation.
Julia source: base/int.jl:86-89 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/int.jl:86-89 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- (-)(x::BitInteger)                    = neg_int(x)
-- (-)(x::T, y::T) where {T<:BitInteger} = sub_int(x, y)
-- (+)(x::T, y::T) where {T<:BitInteger} = add_int(x, y)
-- (*)(x::T, y::T) where {T<:BitInteger} = mul_int(x, y)
-- /Source
def linearShapeResidue (z : Int) : Int :=
  (z + (2 : Int)^63) % ((2 : Int)^64) - (2 : Int)^63

/-- Independent mathematical observation of the source machine dimension. Unit/step cardinalities are reduced modulo Int64; OneTo retains its actual stored stop, including negative values reachable through unchecked_oneto. This does not invoke a range length or construction model.
Julia source: base/range.jl:794-830 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/range.jl:794-830 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- function length(r::AbstractUnitRange{T}) where T
--     @inline
--     start, stop = first(r), last(r)
--     a = oneunit(zero(stop) - zero(start))
--     if a isa Signed || stop >= start
--         a += stop - start # Signed are allowed to go negative
--     else
--         a = zero(a) # Unsigned don't necessarily underflow
--     end
--     return Integer(a)
-- end
-- 
-- length(r::OneTo) = Integer(r.stop - zero(r.stop))
-- length(r::StepRangeLen) = r.len
-- length(r::LinRange) = r.len
-- 
-- let bigints = Union{Int, UInt, Int64, UInt64, Int128, UInt128},
--     smallints = (Int === Int64 ?
--                 Union{Int8, UInt8, Int16, UInt16, Int32, UInt32} :
--                 Union{Int8, UInt8, Int16, UInt16}),
--     bitints = Union{bigints, smallints}
--     global length, checked_length, firstindex
--     # compile optimization for which promote_type(T, Int) == T
--     length(r::OneTo{T}) where {T<:bigints} = r.stop
--     # slightly more accurate length and checked_length in extreme cases
--     # (near typemax) for types with known `unsigned` functions
--     function length(r::OrdinalRange{T}) where T<:bigints
--         s = step(r)
--         diff = last(r) -% first(r)
--         isempty(r) && return zero(diff)
--         # Compute `(diff ÷ s) + 1` in a manner robust to signed overflow
--         # by using the absolute values as unsigneds for non-empty ranges.
--         # Note that `s` may be a different type from T and diff; it may not
--         # even be a BitInteger that supports `unsigned`. Handle with care.
--         a = div(unsigned(flipsign(diff, s)), s) % typeof(diff)
--         return flipsign(a, s) + oneunit(a)
--     end
-- /Source
def LinearAxisSizeValue : RangeDependencies.OrdinalRange64 → Int
  | .oneTo r => r.stop.val
  | .unit r => linearShapeResidue (r.stop.val - r.start.val + 1)
  | .stepped r =>
    if (0 < r.step.val ∧ r.stop.val < r.start.val) ∨
        (r.step.val < 0 ∧ r.start.val < r.stop.val) then 0
    else linearShapeResidue ((r.stop.val - r.start.val) / r.step.val + 1)

/-- Ordered mathematical shape of the represented source array. Its rank is the tuple arity, regardless of lazy cardinality products.
Julia source: base/indices.jl:507-507 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/indices.jl:507-507 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
-- size(iter::LinearIndices) = map(length, iter.indices)
-- /Source
def LinearShapeValue (ranges : Region64) : List Int :=
  ranges.map LinearAxisSizeValue

/-- Typed constructor invariants for the complete source612 method. The original field carrier is retained, every tuple position preserves its original value, and dependent per-axis type tags retain their order. For the represented built-ins, this additionally preserves the independently observed machine shape. These are observable rank/type/shape invariants; the expected result is not a constructed LinearIndices record. Julia dispatch supplies valid AbstractUnitRange{Int} field typing, which this method does not re-check.
Julia source: base/multidimensional.jl:612-614 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/multidimensional.jl:612-614 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     function Base.LinearIndices(inds::CartesianIndices{N,R}) where {N,R<:NTuple{N, AbstractUnitRange}}
--         LinearIndices{N,R}(inds.indices)
--     end
-- /Source
def LinearUnitConstructorCorrect : Prop :=
  (∀ (R : Type) (fields : List R), (fields.length : Int) ≤ IntTy.max .i64 →
    let result := linearIndicesUnitStored fields
    result.indices.length = fields.length ∧
      ∀ (position : Nat) (value : R),
        result.indices[position]? = some value ↔ fields[position]? = some value) ∧
  (∀ (Tag : Type) (Value : Tag → Type) (fields : List (Sigma Value)),
    (fields.length : Int) ≤ IntTy.max .i64 →
    (linearIndicesUnitStored fields).indices.map (fun field => field.1) =
      fields.map (fun field => field.1)) ∧
  (∀ ranges : Region64, LinearRegionDomain ranges →
    (∀ axis ∈ ranges, LinearAxisHasUnitType axis) →
    LinearShapeValue (linearIndicesUnitStored ranges).indices = LinearShapeValue ranges)

/-- Fallback support, shape and interval-geometry contract on the complete represented dispatch domain. A non-unit stride must produce ArgumentError; otherwise the returned rank and mathematical machine shape agree with the input and each output is a normalized UnitRange describing the same integer interval. The shape claim deliberately retains negative unchecked OneTo values and overflow cases. Documentation: base/indices.jl:430-461.
Julia source: base/multidimensional.jl:615-625 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
-- Source: base/multidimensional.jl:615-625 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
--     function Base.LinearIndices(inds::CartesianIndices)
--         indices = inds.indices
--         if all(x->step(x)==1, indices)
--             indices = map(rng->first(rng):last(rng), indices)
--             LinearIndices{length(indices), typeof(indices)}(indices)
--         else
--             # Given the fact that StepRange 1:2:4 === 1:2:3, we lost the original size information
--             # and thus cannot calculate the correct linear indices when the steps are not 1.
--             throw(ArgumentError(LazyString("LinearIndices for ", typeof(inds), " with non-1 step size is not yet supported.")))
--         end
--     end
-- /Source
def LinearGeneralConstructorCorrect : Prop :=
  ∀ ranges : Region64, LinearRegionDomain ranges →
    (∃ axis ∈ ranges, ¬ LinearAxisHasUnitType axis) →
    match linearIndicesGeneralStored ranges with
    | .error (.jl (.argumentError _)) =>
        ∃ axis ∈ ranges, LinearAxisStrideValue axis ≠ 1
    | .error _ => False
    | .ok result =>
        (∀ axis ∈ ranges, LinearAxisStrideValue axis = 1) ∧
        result.indices.length = ranges.length ∧
        LinearShapeValue result.indices = LinearShapeValue ranges ∧
        ∀ (position : Nat) (before : RangeDependencies.OrdinalRange64),
          ranges[position]? = some before →
          ∃ after : JuliaLean.base.range.UnitRange I64,
            result.indices[position]? = some (.unit after) ∧
            RangeDependencies.RangeConstructible (.unit after) ∧
            after.start.val = LinearAxisFirstValue before ∧
            ∀ value : Int,
              (after.start.val ≤ value ∧ value ≤ after.stop.val) ↔
                (LinearAxisFirstValue before ≤ value ∧ value ≤ LinearAxisLastValue before)


namespace SetContracts

open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies

/-- Membership in the independently defined mathematical rectangle. -/
def ContainsPoint (region : Region64) (point : CI) : Prop :=
  ∃ position : Nat, RegionPosition region point position

/-- Exact mathematical input whose residue determines the machine array product.
Unchecked OneTo retains its signed stop rather than substituting cardinality zero.
This observation is confined to properties; no model uses unbounded products. -/
def ArrayProductInput (region : Region64) : Int :=
  (region.map (fun axis => match axis with
    | .oneTo r => r.stop.val
    | .unit _ | .stepped _ => (rangeCardinality axis : Int))).prod

/-- A mathematical witness for the checked stride operation to exceed Int64.
No lcm, gcd or intersection implementation is invoked by this specification. -/
def StrideIntersectionOverflow (a b : Region64) : Prop :=
  ∃ (position : Nat) (r s : JuliaLean.base.range.StepRange I64 I64),
    a[position]? = some (.stepped r) ∧ b[position]? = some (.stepped s) ∧
    0 < rangeCardinality (.stepped r) ∧ 0 < rangeCardinality (.stepped s) ∧
    (IntTy.max .i64).toNat < Nat.lcm r.step.val.natAbs s.step.val.natAbs

/-- The documented intersection consists exactly of common points, preserving
the Cartesian rank. The source's checked stride LCM may throw OverflowError;
that exception requires an independent mathematical overflow witness. Empty
axes, arbitrary Int64 endpoints, and product-size overflow remain in the domain.
This is an unproved full-domain candidate and may expose unchecked intermediate
arithmetic in the Julia algorithm rather than being silently narrowed.
Source: base/multidimensional.jl:644-645; base/abstractset.jl:114-121;
base/range.jl:1206-1276; base/intfuncs.jl:136-145. -/
def RegionIntersectionGeometry : Prop :=
  ∀ (a b : Region64), RegionDomain a → RegionDomain b → a.length = b.length →
    match (regionIntersect a b).run with
    | some (.ok output) =>
        RegionDomain output ∧ output.length = a.length ∧
        ∀ point : CI, TupleFits point →
          (ContainsPoint output point ↔ ContainsPoint a point ∧ ContainsPoint b point)
    | some (.error (.jl (.overflowError _))) => StrideIntersectionOverflow a b
    | some (.error _) | none => False

/-- The documented subset relation means every mathematical point of the first
rectangle belongs to the second. This candidate deliberately includes zero
machine products of nonempty lazy rectangles and negative unchecked OneTo
stops. Those inputs can refute the documented mathematical expectation; no
no-overflow or ordinary-constructor precondition conceals them.
Source: base/multidimensional.jl:646-647; base/abstractset.jl:311-315. -/
def RegionSubsetGeometry : Prop :=
  ∀ (a b : Region64), RegionDomain a → RegionDomain b → a.length = b.length →
    ∃ answer : Bool,
      (regionSubset a b).run = some (.ok answer) ∧
      (answer = true ↔
        ∀ point : CI, TupleFits point → ContainsPoint a point → ContainsPoint b point)

/-- The array length is the unique Int64 representative of the independent
mathematical product of its signed axis counts. Emptiness is equivalent to
divisibility of that product by 2^64, including the singleton rank-zero product.
This exposes the exact machine behavior used by the public subset method.
Source: base/essentials.jl:13; base/tuple.jl:688-693;
base/abstractarray.jl:1262; base/multidimensional.jl:488,646-647. -/
def RegionArrayMachineProduct : Prop :=
  ∀ a : Region64, RegionDomain a →
    ∃ length : I64,
      RegionSetDependencies.regionLength64 a = .ok length ∧
      (length.val - ArrayProductInput a) % ((2 : Int) ^ 64) = 0 ∧
      ∃ empty : Bool,
        RegionSetDependencies.regionIsEmpty64 a = .ok empty ∧
        (empty = true ↔ ArrayProductInput a % ((2 : Int) ^ 64) = 0)

/-- A machine-zero array product forces the source's subset early return for any
same-rank right operand. This independent modular criterion does not inspect the
model's size, length, emptiness, or component-subset functions.
Source: base/multidimensional.jl:646-647; base/essentials.jl:13;
base/tuple.jl:688-693; base/abstractarray.jl:1262. -/
def RegionSubsetMachineZero : Prop :=
  ∀ (a b : Region64), RegionDomain a → RegionDomain b → a.length = b.length →
    (ArrayProductInput a % ((2 : Int) ^ 64) = 0 →
      (regionSubset a b).run = some (.ok true))

end SetContracts

end Models1Group5
end JuliaLean.Proofs.base.multidimensional
