import JuliaLean.Proofs.base.multidimensional.except_decidability

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean JuliaLean.base.multidimensional JuliaLean.Registry
namespace Models1Group6
/-!
Independent native Bool-range917 contracts.
-/

namespace NativeBoolRange

abbrev Mask := JuliaLean.base.multidimensional.Models1Group6.NativeBoolRange.Mask
abbrev Axis := JuliaLean.base.multidimensional.Models1Group6.NativeBounds.Axis

/-- The actual Boolean elements described independently by the six possible
native range field configurations. This finite sequence is a specification,
not a substitute implementation of native range length or array storage.
Source: base/range.jl:425-429,485-504,867-877; base/bool.jl:135-146. -/
def Elements : Mask → List Bool
  | .oneTo range => if range.stop then [true] else []
  | .unitRange range =>
      match range.start, range.stop with
      | false, false => [false]
      | false, true => [false, true]
      | true, false => []
      | true, true => [true]

/-- Independent metadata promise: native Boolean ranges expose a one-based
Int axis whose stop is their mathematical element count. This detects an
incorrect Bool-valued length, dispatch to the bigints OneTo shortcut, omission
of the native signed subtraction case, or use of mask values as target indices.
Every native Boolean field configuration is quantified, with no successful
execution or arithmetic premise. Source: base/range.jl:706,794-806;
base/abstractarray.jl:100-103,141. -/
def LengthAndAxes : Prop :=
  ∀ (mask : Mask),
    let count := JInt.wrap .i64 ((Elements mask).length : Int)
    JuliaLean.base.multidimensional.Models1Group6.NativeBoolRange.length mask = .ok count ∧
    JuliaLean.base.multidimensional.Models1Group6.NativeBoolRange.axes1 mask = .ok ⟨count⟩

theorem LengthAndAxes_proven : LengthAndAxes := by
  intro mask
  cases mask with
  | oneTo r => cases r with | mk stop => cases stop <;> decide
  | unitRange r => cases r with | mk start stop => cases start <;> cases stop <;> decide

/-- Independent mask-axis compatibility. A OneTo target must have exactly
the mathematical mask count as its stored stop, including zero. Against a
UnitRange target, an empty mask matches every empty endpoint interval;
otherwise the target must start at one and end at the mask's element count.
This deliberately retains range-family dispatch: a negative unchecked OneTo
stop is not equal to a zero-length mask axis, despite describing an empty
range. The specification calls no model metadata or equality helper.
Source: base/multidimensional.jl:917; base/range.jl:1163-1167. -/
def Compatible (indices : Axis) (mask : Mask) : Bool :=
  let elements := Elements mask
  match indices with
  | .oneTo range => decide (range.stop.val = (elements.length : Int))
  | .unitRange range =>
      if elements.isEmpty then decide (range.stop.val < range.start.val)
      else decide (range.start.val = 1 ∧ range.stop.val = (elements.length : Int))

/-- Complete invariant of the declared native source917 projection. It covers
both target families with every signed stored endpoint and every Boolean mask
field configuration, including empty and offset targets. Both Bool outcomes
and the absence of unexpected callee errors are constrained. It asserts no
closure for arbitrary AbstractRange{Bool} families or custom target methods.
No in-bounds, nonempty, no-overflow or successful-result premise is introduced.
Source: base/multidimensional.jl:917; base/range.jl:1163-1167. -/
def CheckindexCompatible : Prop :=
  ∀ (indices : Axis) (mask : Mask),
    JuliaLean.base.multidimensional.Models1Group6.NativeBoolRange.checkindex indices mask =
      .ok (Compatible indices mask)

theorem CheckindexCompatible_proven : CheckindexCompatible := by
  intro indices mask
  have convertSelf (x : I64) :
      JuliaLean.base.range.JConvert.convert (T := I64) x = .ok x := by
    simp [JuliaLean.base.range.JConvert.convert, JuliaLean.base.range.liftJl,
      JuliaLean.base.int.convert, JInt.convert, x.property]
  have wrapZero : (JInt.wrap .i64 0).val = 0 := by decide
  have wrapOne : (JInt.wrap .i64 1).val = 1 := by decide
  have wrapTwo : (JInt.wrap .i64 2).val = 2 := by decide
  have litOne : (JuliaLean.base.int.lit .i64 1).val = 1 := by decide
  have decideEqComm (a b : Int) : decide (a = b) = decide (b = a) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact eq_comm
  unfold JuliaLean.base.multidimensional.Models1Group6.NativeBoolRange.checkindex
  rw [(LengthAndAxes_proven mask).2]
  cases indices with
  | oneTo target =>
      cases mask with
      | oneTo range =>
          cases range with
          | mk stop =>
              cases stop <;>
                simp [JuliaLean.base.multidimensional.Models1Group6.NativeBoolRange.equalAxis,
                  JuliaLean.base.range.eq_OneTo_OneTo,
                  JuliaLean.base.range.last_OrdinalRange,
                  JuliaLean.Proofs.base.int.eq_eq,
                  wrapZero, wrapOne, wrapTwo,
                  convertSelf, bind, pure, Except.bind, Except.pure, Compatible, Elements] <;>
                first
                | omega
                | simp only [decide_eq_true_eq]; omega
                | exact decideEqComm _ _
                | rw [decideEqComm, decideEqComm]
      | unitRange range =>
          cases range with
          | mk start stop =>
              cases start <;> cases stop <;>
                simp [JuliaLean.base.multidimensional.Models1Group6.NativeBoolRange.equalAxis,
                  JuliaLean.base.range.eq_OneTo_OneTo,
                  JuliaLean.base.range.last_OrdinalRange,
                  JuliaLean.Proofs.base.int.eq_eq,
                  wrapZero, wrapOne, wrapTwo,
                  convertSelf, bind, pure, Except.bind, Except.pure, Compatible, Elements] <;>
                first
                | omega
                | simp only [decide_eq_true_eq]; omega
                | exact decideEqComm _ _
                | rw [decideEqComm, decideEqComm]
  | unitRange target =>
      cases mask with
      | oneTo range =>
          cases range with
          | mk stop =>
              cases stop <;>
                simp [JuliaLean.base.multidimensional.Models1Group6.NativeBoolRange.equalAxis,
                  JuliaLean.base.range.eq_AbstractUnitRange_AbstractUnitRange,
                  JuliaLean.base.range.isempty_AbstractUnitRange,
                  JuliaLean.base.range.first_OneTo,
                  JuliaLean.base.range.first_OrdinalRange,
                  JuliaLean.base.range.last_OrdinalRange,
                  JuliaLean.Proofs.base.int.eq_eq,
                  JuliaLean.Proofs.base.int.lt_eq,
                  JuliaLean.base.range.JOneunit.oneunit,
                  wrapZero, wrapOne, wrapTwo, litOne,
                  convertSelf, bind, pure, Except.bind, Except.pure, Compatible, Elements] <;>
                first
                | omega
                | simp only [decide_eq_true_eq]; omega
                | exact decideEqComm _ _
                | by_cases hs : target.start.val = 1 <;>
                    by_cases ht1 : target.stop.val = 1 <;>
                    by_cases ht2 : target.stop.val = 2 <;> simp_all
      | unitRange range =>
          cases range with
          | mk start stop =>
              cases start <;> cases stop <;>
                simp [JuliaLean.base.multidimensional.Models1Group6.NativeBoolRange.equalAxis,
                  JuliaLean.base.range.eq_AbstractUnitRange_AbstractUnitRange,
                  JuliaLean.base.range.isempty_AbstractUnitRange,
                  JuliaLean.base.range.first_OneTo,
                  JuliaLean.base.range.first_OrdinalRange,
                  JuliaLean.base.range.last_OrdinalRange,
                  JuliaLean.Proofs.base.int.eq_eq,
                  JuliaLean.Proofs.base.int.lt_eq,
                  JuliaLean.base.range.JOneunit.oneunit,
                  wrapZero, wrapOne, wrapTwo, litOne,
                  convertSelf, bind, pure, Except.bind, Except.pure, Compatible, Elements] <;>
                first
                | omega
                | simp only [decide_eq_true_eq]; omega
                | exact decideEqComm _ _
                | by_cases hs : target.start.val = 1 <;>
                    by_cases ht1 : target.stop.val = 1 <;>
                    by_cases ht2 : target.stop.val = 2 <;> simp_all


end NativeBoolRange



abbrev BitArrayFields := JuliaLean.base.multidimensional.Models1Group6.BitArrayFields

/-- Mathematical dimension observations, independently projected from the
rank and stored fields. Dimension numbers here are zero-based specification
indices, not Julia machine-integer arithmetic. -/
def BitDimensionValue {rank : Nat} (B : BitArrayFields rank) (dimension : Nat) : Int :=
  if rank = 1 then
    if dimension = 0 then B.len.val else 1
  else
    match B.storedDims.val[dimension]? with
    | some value => value.val
    | none => 1

/-- Closed-form column-major address before reducing modulo the Int64 modulus.
The specification uses products and a sum of mathematical integers, rather
than the model's sequential wrapped stride/index updates. -/
def BitExactLinearIndex {rank : Nat} (B : BitArrayFields rank) (I0 : I64) (I : CI) : Int :=
  I0.val + (I.zipIdx.map (fun (coordinate, dimension) =>
    (coordinate.val - 1) *
      ((List.range (dimension + 1)).map (BitDimensionValue B)).prod)).sum

/-- The generated loop checks every index except the final supplied index
against the corresponding dimension. The final scalar query tests only the
wrapped linear address. This aggregate condition is independent of the loop. -/
def BitLeadingCoordinatesWithin {rank : Nat} (B : BitArrayFields rank)
    (I0 : I64) (I : CI) : Bool :=
  (((I0 :: I).take I.length).zipIdx).all (fun (coordinate, dimension) =>
    decide (1 ≤ coordinate.val ∧ coordinate.val ≤ BitDimensionValue B dimension))

/-- Exact full-field-domain protocol invariant, including mutable BitArray
metadata with negative or inconsistent stored lengths/dimensions. Only the
actual machine-size invariant on Julia tuple arity is imposed. Size lookup
must succeed for every generated positive dimension; the address agrees
with the mathematical column-major sum modulo 2^64.
Source: base/multidimensional.jl:1621-1635; base/bitarray.jl:102-106. -/
def BitAssignedModularProtocol : Prop :=
  ∀ (rank : Nat) (B : BitArrayFields rank) (I0 : I64) (I : CI),
    (rank : Int) ≤ IntTy.max .i64 → (I.length : Int) ≤ IntTy.max .i64 →
    JuliaLean.base.multidimensional.Models1Group6.bitArrayIsassigned B I0 I =
      .ok (BitLeadingCoordinatesWithin B I0 I &&
        decide (1 ≤ wrapInt .i64 (BitExactLinearIndex B I0 I) ∧
          wrapInt .i64 (BitExactLinearIndex B I0 I) ≤ B.len.val))

/-- The same aggregate native-field invariant in both compiler contexts.
Erasing @boundscheck removes the leading-coordinate predicate alone; it does
not remove size reads, wrapped stride/address calculations or the final scalar
isassigned comparison, which is not a boundscheck annotation.
Source: base/multidimensional.jl:1621-1635; base/bitarray.jl:106. -/
def BitAssignedCompilerContextProtocol : Prop :=
  ∀ (rank : Nat) (B : BitArrayFields rank) (I0 : I64) (I : CI)
    (boundsChecks : Bool),
    (rank : Int) ≤ IntTy.max .i64 → (I.length : Int) ≤ IntTy.max .i64 →
    JuliaLean.base.multidimensional.Models1Group6.bitArrayIsassigned B I0 I boundsChecks =
      .ok ((!boundsChecks || BitLeadingCoordinatesWithin B I0 I) &&
        decide (1 ≤ wrapInt .i64 (BitExactLinearIndex B I0 I) ∧
          wrapInt .i64 (BitExactLinearIndex B I0 I) ≤ B.len.val))

/-- Mathematical shape of the bit array. Rank-one size is tied to `len`,
including the constructor's intentionally unused stored dimension tuple. -/
def BitShapeValues {rank : Nat} (B : BitArrayFields rank) : List Int :=
  if rank = 1 then [B.len.val] else B.storedDims.val.map (·.val)

/-- Native constructor metadata invariant, reusing the supplied concrete
Core.checked_dims model at base/boot.jl:782-818. In particular, rank at least
two rejects an individual dimension equal to typemax(Int), even with a zero
product; rank one has its separate checked_dims identity fast path. It constrains
neither caller indices nor intermediate linear-address arithmetic. Chunk
contents and allocation outcomes are absent because assignment queries never
read or allocate chunks. -/
def BitConstructorMetadata {rank : Nat} (B : BitArrayFields rank) : Prop :=
  (rank : Int) ≤ IntTy.max .i64 ∧
  (∀ size ∈ BitShapeValues B, 0 ≤ size) ∧
  JuliaLean.base.array.checkedDims (m := Except JuliaLean.base.array.Error)
    ((BitShapeValues B).map (JInt.wrap .i64)) = .ok B.len

/-- Independent documented indexing domain: a sole index is linear; multiple
indices address their corresponding axes, may omit only trailing singleton
axes, and may add only coordinates one beyond the array rank. -/
def BitDocumentedBounds {rank : Nat} (B : BitArrayFields rank) (I0 : I64) (I : CI) : Bool :=
  if I.isEmpty then decide (1 ≤ I0.val ∧ I0.val ≤ B.len.val)
  else
    let shape := BitShapeValues B
    let coordinates := I0 :: I
    (shape.zip coordinates).all (fun pair =>
      decide (1 ≤ pair.2.val ∧ pair.2.val ≤ pair.1)) &&
    (coordinates.drop shape.length).all (fun coordinate => decide (coordinate.val = 1)) &&
    (shape.drop coordinates.length).all (fun size => decide (size = 1))

/-- The public `isassigned` documentation promises false for out-of-bounds
indices. BitArray's elements have no undefined-reference state, so the query
should agree with its documented linear/Cartesian bounds over every valid
constructor shape and every Int64 index tuple. Overflow is deliberately not
excluded. Source: base/essentials.jl:1124-1127; manual/arrays.md:985-1036;
base/multidimensional.jl:1621-1635.

Expected source counterexample, not yet run in Julia: a 2-by-2 BitArray,
I0=1 and I=[typemin(Int)+1]. The negative final coordinate wraps its linear
contribution to zero, and the source returns true. Another predicted case is
an omitted nonsingleton trailing axis. This statement remains unproved .todo. -/
def BitAssignedBoundsCorrect : Prop :=
  ∀ (rank : Nat) (B : BitArrayFields rank) (I0 : I64) (I : CI),
    BitConstructorMetadata B → (I.length : Int) ≤ IntTy.max .i64 →
    JuliaLean.base.multidimensional.Models1Group6.bitArrayIsassigned B I0 I =
      .ok (BitDocumentedBounds B I0 I)


namespace NativeBitAssigned

abbrev NonSingleIndices :=
  JuliaLean.base.multidimensional.Models1Group6.NativeBitAssigned.NonSingleIndices

/-- Independent native OneTo membership, including negative unchecked stops.
For a nonnegative stop it is the ordinary one-based interval. For a negative
stop the source's unsigned-word comparison accepts every positive coordinate
and negative coordinates no greater than that stop. No model bounds helper
is called by this mathematical interval predicate.
Source: base/abstractarray.jl:753. -/
def AxisAllows (stop coordinate : Int) : Bool :=
  if 0 ≤ stop then decide (1 ≤ coordinate ∧ coordinate ≤ stop)
  else decide (coordinate ≤ stop ∨ 1 ≤ coordinate)

/-- Independent zipped-axis bounds contract for the non-single-index source
checkbounds call. The stored native shape determines shared dimensions; extra
coordinates must be one and omitted dimensions must have stored length one.
This includes unusual signed mutable metadata and is not a cardinality model.
Source: base/abstractarray.jl:682-685,722-728,753; bitarray.jl:103-104. -/
def CoordinatesWithin {rank : Nat} (B : BitArrayFields rank) (indices : CI) : Bool :=
  let shape := BitShapeValues B
  (shape.zip indices).all (fun pair => AxisAllows pair.1 pair.2.val) &&
    (indices.drop shape.length).all (fun coordinate => decide (coordinate.val = 1)) &&
    (shape.drop indices.length).all (fun length => decide (length = 1))

/-- Mathematical _to_linear_index reference. Empty indices yield one; a
single index is unchanged; the vector specialization returns the first index
even if more are provided. Otherwise the address is an independent sum of
coordinate offsets weighted by prefix products of the stored dimensions.
After the last axis the prefix product remains unchanged, matching trailing
singleton dimensions. Reduction modulo Int64 occurs only in the outer law.
Source: base/abstractarray.jl:1398-1401,3167-3208. -/
def LinearAddress {rank : Nat} (B : BitArrayFields rank) (indices : CI) : Int :=
  match indices with
  | [] => 1
  | [coordinate] => coordinate.val
  | first :: _ =>
      if rank = 1 then first.val
      else 1 + (indices.zipIdx.map (fun (coordinate, dimension) =>
        (coordinate.val - 1) * ((BitShapeValues B).take dimension).prod)).sum

/-- Full native-field invariant for the declared source1641 branch projection.
It retains all index values, raw mutable metadata, checked/erased contexts,
empty indices and extra/missing dimensions. No bounds, successful-result,
constructor-product or arithmetic no-overflow premise is supplied. The input
grammar openly excludes the one-index branch whose selected generic body
really accesses BitArray chunks; the full method remains blocked there.
Source: base/multidimensional.jl:1641-1663. -/
def IntegerBranchProtocol : Prop :=
  ∀ (rank : Nat) (B : BitArrayFields rank) (input : NonSingleIndices)
    (boundsChecks : Bool),
    (rank : Int) ≤ IntTy.max .i64 →
    (input.coordinates.length : Int) ≤ IntTy.max .i64 →
    JuliaLean.base.multidimensional.Models1Group6.NativeBitAssigned.integersNonSingle
      B input boundsChecks =
      .ok ((!boundsChecks || CoordinatesWithin B input.coordinates) &&
        decide (1 ≤ wrapInt .i64 (LinearAddress B input.coordinates) ∧
          wrapInt .i64 (LinearAddress B input.coordinates) ≤ B.len.val))

/-- Independent source1637 outcome on native BitArray. A zero-dimensional
CartesianIndex expands to no arguments, so its source1641 boundscheck may
inspect every axis before the ordinary scalar-one length query. A nonempty
tuple has the generated method's aggregate leading-coordinate/address law;
that law also covers one coordinate, whose leading prefix is empty and whose
address is the coordinate itself. No coordinate arity is silently omitted.
Source: base/multidimensional.jl:1621-1663; bitarray.jl:106. -/
def CartesianOutcome {rank : Nat} (B : BitArrayFields rank) (indices : CI)
    (boundsChecks : Bool) : Bool :=
  match indices with
  | [] => (!boundsChecks || CoordinatesWithin B []) && decide (1 ≤ B.len.val)
  | first :: rest =>
      (!boundsChecks || BitLeadingCoordinatesWithin B first rest) &&
        decide (1 ≤ wrapInt .i64 (BitExactLinearIndex B first rest) ∧
          wrapInt .i64 (BitExactLinearIndex B first rest) ≤ B.len.val)

/-- Every native BitArray field projection and every constructible coordinate
tuple follows the independent zero/nonzero-coordinate outcome above, in both
actual boundscheck compiler contexts. It is a usable native partial invariant,
not a claim that arbitrary AbstractArray dispatch or Core call-splat resource
and arity limits are modelled. Unexpected callee errors violate the equality.
Source: base/multidimensional.jl:1637. -/
def CartesianProtocol : Prop :=
  ∀ (rank : Nat) (B : BitArrayFields rank) (indices : CI) (boundsChecks : Bool),
    (rank : Int) ≤ IntTy.max .i64 → (indices.length : Int) ≤ IntTy.max .i64 →
    JuliaLean.base.multidimensional.Models1Group6.NativeBitAssigned.cartesian
      B indices boundsChecks = .ok (CartesianOutcome B indices boundsChecks)

end NativeBitAssigned


abbrev ShortIntTuple := JuliaLean.base.multidimensional.Models1Group6.ShortIntTuple
abbrev RankedAxes := JuliaLean.base.multidimensional.Models1Group6.RankedAxes

/-- A finite sequence is a permutation when its mathematical integer entries
are exactly the numbers 1 through its length, each once. This independent
specification is not used by the `isperm` implementation. -/
abbrev ShortTuplePermutation (permutation : ShortIntTuple) : Prop :=
  (permutation.val.map (·.val)).Perm
    ((List.range permutation.val.length).map (fun index => Int.ofNat (index + 1)))

/-- The concrete nonallocating tuple dispatch decides the mathematical
permutation predicate across its complete supported domain, including empty,
negative, repeated and extreme Int64 values. -/
def ShortTuplePermutationCorrect : Prop :=
  ∀ permutation : ShortIntTuple,
    JuliaLean.base.multidimensional.Models1Group6.ispermShortTuple permutation =
      .ok (decide (ShortTuplePermutation permutation))

/-- Independent ordered comparison result after shape/permutation validation.
The reference pairs destination axes with the permuted source axis sequence,
then selects the first non-true equality outcome in aggregate. -/
def PermutedAxesReference {Axis : Type} {rank : Nat}
    (axisEqual : Axis → Axis → Result Bool)
    (destination source : RankedAxes Axis rank) (permutation : ShortIntTuple) :
    Result Unit :=
  if permutation.val.length ≠ rank then
    .error (.argumentError ("expected permutation of size " ++ toString rank ++
      ", but length(perm)=" ++ toString permutation.val.length))
  else if ¬ ShortTuplePermutation permutation then
    .error (.argumentError "input is not a permutation")
  else
    let outcomes : List (Result Bool) := (destination.val.zip permutation.val).map (fun pair =>
      match source.val[(pair.2.val - 1).toNat]? with
      | none => .error .boundsError
      | some sourceAxis => axisEqual pair.1 sourceAxis)
    match outcomes.find? (fun outcome => match outcome with
      | .ok true => false
      | _ => true) with
    | none => .ok ()
    | some (.ok _) => .error (.dimensionMismatch "destination tensor of incorrect size")
    | some (.error error) => .error error

/-- Complete protocol invariant within the explicitly supported short-Int-
tuple permutation domain. Axes observations and equality outcomes are wholly
unconstrained at the inherited runtime interface: errors and nonstandard
ranges are retained, and no equality correctness law is assumed. Effectful
custom equality and non-Bool equality results are outside this pure interface.
Length and
permutation validation precede all axis comparisons. This is a partial closure
of the full Julia signature, whose other permutation containers and Any32
allocation path remain blocked.
Source: base/multidimensional.jl:1678-1686; combinatorics.jl:87-99. -/
def CheckDimsPermShortProtocol : Prop :=
  ∀ (Axis : Type) (rank : Nat)
    (axisEqual : Axis → Axis → Result Bool)
    (destinationAxes sourceAxes : Result (RankedAxes Axis rank))
    (permutation : ShortIntTuple),
    (rank : Int) ≤ IntTy.max .i64 →
    JuliaLean.base.multidimensional.Models1Group6.checkDimsPermArraysShort
      axisEqual destinationAxes sourceAxes permutation =
      match destinationAxes, sourceAxes with
      | .error error, _ => .error error
      | .ok _, .error error => .error error
      | .ok destination, .ok source =>
          PermutedAxesReference axisEqual destination source permutation

end Models1Group6
end JuliaLean.Proofs.base.multidimensional
