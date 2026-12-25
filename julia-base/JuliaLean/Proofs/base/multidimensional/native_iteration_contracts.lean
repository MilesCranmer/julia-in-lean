import JuliaLean.Proofs.base.multidimensional.native_bounds

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean JuliaLean.base.multidimensional JuliaLean.Registry
namespace Models1Group6
/-!
Independent native prechecked-iterator contracts. These concern
concrete native partial domains without in-bounds or no-overflow assumptions.
-/

namespace NativePrechecked

open JuliaLean.base.multidimensional.Models1Group6.NativePrechecked

/-- Static native runtime type observation. -/
def ValueType : IntegerValue → IntegerType
  | .bits type _ => .bits type
  | .boolean _ => .boolean

/-- Mathematical integer denoted by a native value, including Bool's 0/1. -/
def ValueInteger : IntegerValue → Int
  | .bits _ value => value.val
  | .boolean value => if value then 1 else 0

/-- Independent declared-type contribution of each concrete range family.
Wrapper eltype is Int regardless of the wrapped endpoint type. -/
def DeclaredElement : UnitRangeFields → IntegerType
  | .oneToBits type _ | .unitBits type _ => .bits type
  | .oneToBool _ | .unitBool _ => .boolean
  | .slice _ | .identity _ => .bits .i64

/-- Static promoted addition type. Same-width signed/unsigned ties choose the
unsigned type; Bool does not widen another numeric type, while Bool+Bool is Int.
This is a type relation, not a simulation of arithmetic or conversion. -/
def AdditionType : IntegerType → IntegerType → IntTy
  | .bits left, .bits right => left.promote right
  | .bits type, .boolean | .boolean, .bits type => type
  | .boolean, .boolean => .i64

/-- Mathematical representability in the range's declared element type. -/
def Fits : IntegerType → Int → Prop
  | .bits type, value => type.min ≤ value ∧ value ≤ type.max
  | .boolean, value => value = 0 ∨ value = 1

/-- A converted native result has the requested runtime type and the same
mathematical value; successful conversion is not a wrapping operation. -/
def Represents (target : IntegerType) (number : Int) (value : IntegerValue) : Prop :=
  ValueType value = target ∧ ValueInteger value = number

/-- Complete success/InexactError interpretation of a checked native successor.
All other exception classes fail this specification. -/
def CheckedPairOutcome (target : IntegerType) (number : Int)
    (actual : JuliaLean.base.range.JlX (IntegerValue × IntegerValue)) : Prop :=
  match actual with
  | .ok (value, state) =>
      value = state ∧ Fits target number ∧ Represents target number value
  | .error (.jl (.inexactError _)) => ¬ Fits target number
  | .error _ => False

/-- For every supported native range and every BitInteger/Bool state, source968
adds one in the promoted Julia type, wraps there, then either returns that same
number in the declared range eltype or raises InexactError. The arithmetic
reference performs one mathematical successor and one explicit modulus; it
does not call the model's step, add or convert operations. Empty ranges, all
signed/unsigned extrema, Bool ranges and wider wrapper endpoints are included.
Source: multidimensional968-971; range736-737; int809-822,1092-1100; bool145,170.
-/
def UnitSuccessorArithmetic : Prop :=
  ∀ (range : UnitRangeFields) (state : IntegerValue),
    let target := DeclaredElement range
    let promoted := AdditionType (ValueType state) target
    let number := (JInt.wrap promoted (ValueInteger state + 1)).val
    CheckedPairOutcome target number
      (JuliaLean.base.multidimensional.Models1Group6.NativePrechecked.unitNext range state)

/-- Source973 adds native Int one and preserves the resulting promoted type;
it performs no conversion back to LinearIndices' Int eltype. The two outputs
are identical. This includes Bool, all widths, unsigned ties and wraparound.
Source: multidimensional973-976; int809-822,1092-1100; bool6.
-/
def LinearSuccessorArithmetic : Prop :=
  ∀ (Iterator : Type) (iterator : Iterator) (state : IntegerValue),
    let promoted := AdditionType (ValueType state) (.bits .i64)
    let expected := IntegerValue.bits promoted (JInt.wrap promoted (ValueInteger state + 1))
    JuliaLean.base.multidimensional.Models1Group6.NativePrechecked.linearNext iterator state =
      (expected, expected)

/-- Independent endpoint interpretation from actual stored native fields.
Wrapper constructors do not change the first endpoint's runtime type. -/
def FirstFieldValue : UnitRangeFields → IntegerValue
  | .oneToBits type _ => .bits type (JInt.lit type 1)
  | .unitBits type range => .bits type range.start
  | .oneToBool _ => .boolean true
  | .unitBool range => .boolean range.start
  | .slice indices | .identity indices => FirstFieldValue indices

/-- Prechecked native UnitRange initialization returns the first endpoint as
both item and state, including empty stored ranges. It must not convert a
wrapper's raw wider/Bool first result to its declared Int eltype at this stage.
Source: multidimensional967; range867-868; indices347,374.
-/
def UnitFirstFields : Prop :=
  ∀ (range : UnitRangeFields),
    JuliaLean.base.multidimensional.Models1Group6.NativePrechecked.unitFirst range =
      .ok (FirstFieldValue range, FirstFieldValue range)

/-- Independent rank-one LinearIndices first value. Plain native ranges have
OneTo axes with origin one. Offset wrappers expose the wrapped endpoint and its
actual runtime type. This differs from first(axis) for a plain UnitRange. -/
def LinearAxisFirst : LinearAxis → IntegerValue
  | .oneTo _ | .unitRange _ => .bits .i64 (int 1)
  | .slice indices | .identity indices => FirstFieldValue indices

/-- LinearIndices rank metadata chooses the rank-one endpoint rule only for
one stored axis; all other ranks have native first one. -/
def LinearFirstReference (iterator : LinearFields) : IntegerValue :=
  match iterator.axes with
  | [axis] => LinearAxisFirst axis
  | _ => .bits .i64 (int 1)

/-- Prechecked native LinearIndices initialization preserves the actual origin,
rank dispatch and wider/Bool offset-wrapper first value. It does not treat
emptiness as completed iteration. The carrier imposes only actual tuple arity.
Source: multidimensional972; indices524-527,344-345,371-372.
-/
def LinearFirstFields : Prop :=
  ∀ (iterator : LinearFields),
    JuliaLean.base.multidimensional.Models1Group6.NativePrechecked.linearFirst iterator =
      .ok (LinearFirstReference iterator, LinearFirstReference iterator)

/-- Native Cartesian first coordinates are each component's stored/native
endpoint, independently of whether the product region is empty. Actual tuple
arity is retained by the carrier, and no aggregate-size bound is invented.
Source: multidimensional493,977.
-/
def CartesianFirstFields : Prop :=
  ∀ (iterator : CartesianFields),
    let expected := iterator.ranges.map fun range =>
      (JuliaLean.Proofs.base.multidimensional.Models1Group6.NativeBounds.ComponentEndpoints range).1
    JuliaLean.base.multidimensional.Models1Group6.NativePrechecked.cartesianFirst iterator =
      .ok (expected, expected)

/-- First of the underlying native AbstractUnitRange itself, without LinearIndices'
axes transformation. Source: reinterpretarray301. -/
def SpecialAxisFirst : LinearAxis → IntegerValue
  | .oneTo _ => .bits .i64 (int 1)
  | .unitRange range => .bits .i64 range.start
  | .slice indices | .identity indices => FirstFieldValue indices

/-- Native SCartesianIndices2 first retains arbitrary K metadata, sets the first
coordinate to one, and checks representability of the actual wrapped-range first
in Int64. A wider first value may cause InexactError even though the axis declares
Int; it is never silently truncated. Both source first calls produce identical
native values. No K positivity/type premise is introduced because this method
does not invoke the separate public iterator constructor.
Source: multidimensional982; reinterpretarray275-278,301.
-/
def SpecialFirstFields : Prop :=
  ∀ (Parameter : Type) (K : Parameter) (indices2 : LinearAxis),
    let number := ValueInteger (SpecialAxisFirst indices2)
    match JuliaLean.base.multidimensional.Models1Group6.NativePrechecked.specialFirst K indices2 with
    | .ok (value, state) =>
        value.i = int 1 ∧ value.j.val = number ∧
        state.i = value.i ∧ state.j = value.j
    | .error (.jl (.inexactError _)) => ¬ Fits (.bits .i64) number
    | .error _ => False

end NativePrechecked


namespace NativeTupleIteration

open JuliaLean.base.multidimensional.Models1Group6.NativeTupleIteration

/-- The default native tuple iteration returns exactly its first stored payload
with the second one-based position, or ends on an empty tuple. This independent
sequence contract calls neither the iterator nor its tuple-indexing callee to
manufacture the expected result. Actual tuple arity is carried by Fields.
Source: base/multidimensional.jl:964; base/tuple.jl:69-73. -/
def FirstIsHead : Prop :=
  ∀ (Value : Type) (fields : Fields Value),
    JuliaLean.base.multidimensional.Models1Group6.NativeTupleIteration.first fields =
      .ok (fields.items.head?.map (fun value => (value, int 2)))

/-- Independent positional contract. Native state p denotes one-based field
position p, rather than an unbounded array index. The mathematical positions
of stored fields characterize termination; a successful pair retains that
exact payload and advances modulo Int64. All other state types require the
pinned dispatch MethodError, without an implicit integer conversion. -/
def PositionOutcome {Value Other : Type} (fields : Fields Value)
    (state : State Other) (actual : Outcome Value) : Prop :=
  match state with
  | .nonInt _ => actual = .error (.julia (.methodError "iterate"))
  | .native position =>
      (∃ result, actual = .ok result) ∧
      (actual = .ok none ↔
        ∀ entry ∈ fields.items.zipIdx, (entry.2 : Int) + 1 ≠ position.val) ∧
      (∀ (value : Value) (cursor : I64),
        actual = .ok (some (value, cursor)) ↔
          ∃ index : Nat, fields.items[index]? = some value ∧
            position.val = (index : Int) + 1 ∧
            cursor.val = wrapInt .i64 ((index : Int) + 2))

/-- Complete native Tuple fallback invariant, including every machine-Int
state, every other runtime state tag, empty tuples and wrapped final successors.
There is no in-bounds, success, no-overflow or artificially smaller tuple bound.
A callee error on native Int states violates the property; non-Int dispatch
must return its exact MethodError. The complete generic965 remains blocked for
other iterators and selected user-defined Tuple overloads.
Source: base/multidimensional.jl:965; base/tuple.jl:28,33,69-73. -/
def NextMatchesPositions : Prop :=
  ∀ (Value Other : Type) (fields : Fields Value) (state : State Other),
    PositionOutcome fields state
      (JuliaLean.base.multidimensional.Models1Group6.NativeTupleIteration.next fields state)

end NativeTupleIteration


/-!
Independent native overlap invariant for assigned1170/1172/1174
and their required1166 recursive dependency.
-/

namespace NativeOverlap

open JuliaLean.base.multidimensional.Models1Group6.NativePrechecked
open JuliaLean.base.multidimensional.Models1Group6.NativeOverlap
open JuliaLean.Proofs.base.multidimensional.Models1Group6.NativePrechecked

/-- Last endpoint read directly from actual stored native fields. In contrast
to the model, this mathematical reference performs no getter dispatch or
conversion; Slice/Identity preserve the endpoint's actual raw type. -/
def LastFieldValue : UnitRangeFields → IntegerValue
  | .oneToBits type range => .bits type range.stop
  | .unitBits type range => .bits type range.stop
  | .oneToBool range => .boolean range.stop
  | .unitBool range => .boolean range.stop
  | .slice indices | .identity indices => LastFieldValue indices

/-- Mathematical inclusive interval support of the native field observation.
This includes empty stored unit ranges and unchecked negative OneTo stops. -/
def Endpoints (range : UnitRangeFields) : Int × Int :=
  (ValueInteger (FirstFieldValue range), ValueInteger (LastFieldValue range))

/-- Independent local terminal decision. Compatible native coordinate supports
contribute no terminal decision; disjoint supports contribute false; an actual
non-Real/non-array fallback contributes true. The closed-interval comparisons
use mathematical values and do not invoke the model's native min/max/equality,
membership, range getters or recursive overlap implementation. -/
def CoordinateDecision {Other : Type} : Index Other → Index Other → Option Bool
  | .scalar left, .scalar right =>
      if ValueInteger left = ValueInteger right then none else some false
  | .unitRange left, .unitRange right =>
      if max (Endpoints left).1 (Endpoints right).1 ≤
          min (Endpoints left).2 (Endpoints right).2 then none else some false
  | .scalar value, .unitRange range =>
      if (Endpoints range).1 ≤ ValueInteger value ∧
          ValueInteger value ≤ (Endpoints range).2 then none else some false
  | .unitRange range, .scalar value =>
      if (Endpoints range).1 ≤ ValueInteger value ∧
          ValueInteger value ≤ (Endpoints range).2 then none else some false
  | _, _ => some true

/-- Complete native decision and malformed-tail contract. The first terminal
coordinate event controls the result, independently computed by filtering the
zipped input supports. Only if there is no terminal event is unequal tuple
arity an ErrorException; otherwise equal arity yields true. Thus early false
or an opaque fallback can suppress a later malformed tail. Every native width,
Bool value, empty range, wrapper endpoint and machine-arity tuple is included.
No assumed callee law, no-overflow premise or successful-result premise is used.
The property also rejects any unexpected native range exception.
Source: multidimensional1158-1188; range1489; int573-598; promotion676-677.
-/
def TupleDecisionAndMalformedTail : Prop :=
  ∀ (Other : Type) (left right : IndexTuple Other),
    let terminal := ((List.zip left.items right.items).filterMap
      (fun pair => CoordinateDecision pair.1 pair.2)).head?
    JuliaLean.base.multidimensional.Models1Group6.NativeOverlap.overlap left right =
      match terminal with
      | some value => .ok value
      | none =>
          if left.items.length = right.items.length then .ok true
          else .error (.inr (.errorException "malformed subarray"))

end NativeOverlap


/-!
Independent native983 invariant.
-/

namespace NativeSpecial

open JuliaLean.base.multidimensional.Models1Group6.NativePrechecked
open JuliaLean.base.multidimensional.Models1Group6.NativeSpecial
open JuliaLean.Proofs.base.multidimensional.Models1Group6.NativePrechecked

/-- Native integer successor described by a mathematical increment followed by
the single modulus of the independently determined Julia result type. -/
def SuccessorCoordinate (value : IntegerValue) : IntegerType × Int :=
  let type := AdditionType (ValueType value) (.bits .i64)
  (.bits type, (JInt.wrap type (ValueInteger value + 1)).val)

/-- Independent two-coordinate destination selected by mathematical integer
order. The unselected field is either retained exactly or replaced by one;
the reference never invokes the model's comparison, addition or constructor.
-/
def Destination (K : IntegerValue) (state : StateFields) :
    (IntegerType × Int) × (IntegerType × Int) :=
  if ValueInteger state.i < ValueInteger K then
    (SuccessorCoordinate state.i, (ValueType state.j, ValueInteger state.j))
  else
    ((.bits .i64, 1), SuccessorCoordinate state.j)

/-- Exact existing Int64 conversion error payload selected from source type
metadata. Bool conversion cannot fail, so it contributes no possible error name.
-/
def Int64FailureName : IntegerType → Option String
  | .bits type => some (if type.bits = 64 then "convert" else "trunc")
  | .boolean => none

/-- Every native source983 state reaches the mathematically selected coordinate
pair, with the actual promoted modulus applied to only the incremented field.
Success returns equal item/state fields; failed field construction raises the
existing InexactError for the first nonrepresentable coordinate, preserving the
source type's convert/trunc name. This exposes constructor order when the two
fields would fail with different names. All native K types, Bool values,
signed/unsigned extrema, inconsistent caller-state coordinates and branch
overflow are quantified without a success, range or positivity premise.
Source: multidimensional983-986; reinterpretarray275-278; int84,573-589,
809-822,1092-1100; bool6,135; boot1071-1195.
-/
def SuccessorCoordinatesAndFirstFailure : Prop :=
  ∀ (K : IntegerValue) (state : StateFields),
    let destination := Destination K state
    let firstFits := Fits (.bits .i64) destination.1.2
    let secondFits := Fits (.bits .i64) destination.2.2
    match JuliaLean.base.multidimensional.Models1Group6.NativeSpecial.next K state with
    | .ok (value, nextState) =>
        firstFits ∧ secondFits ∧
        value.i.val = destination.1.2 ∧ value.j.val = destination.2.2 ∧
        nextState.i = value.i ∧ nextState.j = value.j
    | .error (.jl (.inexactError name)) =>
        (¬ firstFits ∧ Int64FailureName destination.1.1 = some name) ∨
        (firstFits ∧ ¬ secondFits ∧ Int64FailureName destination.2.1 = some name)
    | .error _ => False

end NativeSpecial


end Models1Group6
end JuliaLean.Proofs.base.multidimensional
