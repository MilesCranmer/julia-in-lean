import JuliaLean.Core
import JuliaLean.base.abstractarray
import JuliaLean.base.array
import JuliaLean.base.reduce
import JuliaLean.base.indices
import JuliaLean.base.range
import JuliaLean.base.missing

set_option linter.unusedVariables false

/-!
# Typed model of `base/reducedim.jl`

The array, mutation, range, integer, and scalar-reduction interfaces are typed
operations. Dimension normalization and all reduction methods in this file
call the local source mirrors directly.
-/

namespace JuliaLean.base.reducedim

open JuliaLean

abbrev Result := JuliaLean.base.abstractarray.Result
abbrev I64 := JInt .i64

def int (n : Int) : I64 := JInt.lit .i64 n

def iadd (a b : I64) : I64 := JInt.wrap .i64 (a.val + b.val)
def imul (a b : I64) : I64 := JInt.wrap .i64 (a.val * b.val)

inductive AxisKind where
  | oneTo
  | wrapped
  | unitRange
  deriving Repr, DecidableEq
inductive TypeTag where
  | any
  | abstractComplex
  | complex (realPart : TypeTag)
  | union (left right : TypeTag)
  /-- `Tuple{first, second}`. -/
  | tuple2 (first second : TypeTag)
  | named (name : String)
  deriving Repr, DecidableEq

structure ShapeIndexer (Index : Type) where
  keep : List Nat
  default : List Index

inductive InitArg (α : Type) where
  | implicit
  | explicit (value : α)
  deriving Repr

inductive ReducedResult (Array : Type → Type) (α : Type) where
  | scalar (value : α)
  | array (value : Array α)

structure FindResult (Array : Type → Type) (Index Value : Type) where
  values : Array Value
  indices : Array Index

structure Operations where
  Input : Type → Type
  Array : Type → Type
  Reshaped : Type → Type
  Axis : Type
  Dimension : Type
  Region : Type
  Index : Type
  State : Type
  Function : Type
  Operator : Type
  typeName : Axis → String
  axisKind : Axis → AxisKind
  oneForAxis : Axis → Result Index
  makeOneTo : Index → Result Axis
  firstIndex : Axis → Result Index
  unitRange : Index → Index → Result Axis
  ofType : Axis → Axis → Result Axis
  isSlice : Axis → Bool
  firstSliceOneTo : Axis → Result Axis
  sliceIndices : Axis → Axis
  wrapSlice : Axis → Result Axis
  axisGetRange : Axis → Axis → Result Axis
  axesEqual : List Axis → List Axis → Bool
  renderAxes : List Axis → String
  axisEqual : Axis → Axis → Bool
  indexEqual : Index → Index → Bool
  axisLength : Axis → I64
  axisEmpty : Axis → Bool
  axisAt : List Axis → I64 → Result Axis
  axisInputAt : {α : Type} → Input α → I64 → Result Axis
  axisArrayAt : {α : Type} → Array α → I64 → Result Axis
  axesInput : {α : Type} → Input α → Result (List Axis)
  axesArray : {α : Type} → Array α → Result (List Axis)
  ndimsInput : {α : Type} → Input α → I64
  ndimsArray : {α : Type} → Array α → I64
  regionItems : Region → List Dimension
  isInteger : Dimension → Bool
  toInt : Dimension → Result I64
  showDimension : Dimension → String
  inRegion : Region → I64 → Result Bool
  isColon : Region → Bool
  colonRegion : Region
  similar : {α β : Type} → Input α → TypeTag → List Axis → Result (Array β)
  fill : {α : Type} → Array α → α → Result (Array α)
  view : {α : Type} → Input α → List Axis → Result (Input α)
  mapArray : {F α β : Type} → F → Input α → Result (Array β)
  mapInto : {F α β : Type} → F → Array β → Input α → Result (Array β)
  isEmptyInput : {α : Type} → Input α → Result Bool
  isEmptyArray : {α : Type} → Array α → Result Bool
  getInput : {α : Type} → Input α → List Index → Result α
  getInputLinear : {α : Type} → Input α → Index → Result α
  getArray : {α : Type} → Array α → List Index → Result α
  eachIndexInput : {α : Type} → Input α → Result (List Index)
  setArray : {α : Type} → Array α → α → List Index → Result (Array α)
  getArrayLinear : {α : Type} → Array α → Index → Result α
  setArrayLinear : {α : Type} → Array α → α → Index → Result (Array α)
  axisIndices : Axis → Result (List Index)
  cartesianIndices : List Axis → Result (List (List Index))
  safeTail : List Axis → List Axis
  shapeIndexer : List Axis → Result (ShapeIndexer Index)
  newIndex : List Index → ShapeIndexer Index → List Index → Result (List Index)
  firstAxis : Axis → Result Index
  axes1 : {α : Type} → Array α → Result Axis
  eachIndexArray : {α : Type} → Array α → Result (List Index)
  firstLinearIndex : {α : Type} → Input α → Result Index
  indexZero : {α : Type} → Input α → Result Index
  indexOne : Index
  indexAdd : Index → Index → Result Index
  indexSub : Index → Index → Result Index
  indexAddLength : Index → I64 → Result Index
  hasFastLinearIndex : {α : Type} → Input α → Bool
  mapreduceImpl : {F O α β γ : Type} → F → O → Input α → Index → Index → Result γ
  iterate : {α : Type} → Input α → Result (Option (α × State))
  rest : {α : Type} → Input α → State → Result (List α)
  mapreduceNoInit : {F O α β γ : Type} → F → O → Input α → Result γ
  mapMany : {F α β : Type} → F → Input α → List (Input α) → Result (Input β)
  parent : {α : Type} → Reshaped α → Input α
  applyFunction : {F α β : Type} → F → α → Result β
  applyOperator : {O A B : Type} → O → A → B → Result A
  applyPredicate : {O A B : Type} → O → A → B → Result Bool
  identity : Function
  addSum : Operator
  mulProd : Operator
  maximum : Operator
  minimum : Operator
  extremaRF : Operator
  andAll : Operator
  orAny : Operator
  bitAnd : Operator
  bitOr : Operator
  sum : {α β : Type} → Function → Input α → Result β
  makeExtremaMap : Function → Function
  less : Operator
  greater : Operator
  prod : {α β : Type} → Function → Input α → Result β
  functionKind : Function → JuliaLean.base.reduce.MappingIdentity
  operatorKind : {O : Type} → O → String
  operatorResultType : Operator → TypeTag
  convertValue : {α β : Type} → α → Result β
  convertArray : {α β : Type} → Array α → TypeTag → Result (Array β)
  elementType : {α : Type} → Input α → TypeTag
  valueType : {α : Type} → α → TypeTag
  promoteType : TypeTag → TypeTag → Result TypeTag
  abstractComplex : TypeTag → Bool
  complexParameter : TypeTag → Option TypeTag
  realType : TypeTag
  applicableZero : TypeTag → Bool
  isAnyType : TypeTag → Bool
  zeroType : {α : Type} → TypeTag → Result α
  oneType : {α : Type} → TypeTag → Result α
  zeroValue : {α : Type} → α → Result α
  oneValue : {α : Type} → α → Result α
  valueTypeOf : {α : Type} → α → TypeTag
  isInstance : {α : Type} → α → TypeTag → Bool
  isNumber : {α : Type} → α → Bool
  isNaN : {α : Type} → α → Bool
  isUnordered : {α : Type} → α → Bool
  infinity : {α : Type} → α → Bool → Result α
  nonmissingType : TypeTag → TypeTag
  machineNumericType : TypeTag → Bool
  typeExtreme : {α : Type} → TypeTag → Bool → Result α
  allUnordered : {α : Type} → Input α → Result Bool
  filterOrdered : {α : Type} → Input α → Result (Input α)
  emptyReduce : {α : Type} → Result α
  simpleCount : {α β : Type} → Function → Input α → β → Result β
  /-- `_any(f, itr, ::Colon)` (anyall.jl:120-132), more specific than reducedim.jl's `_any(f, A, dims)`. -/
  anyColon : {α β : Type} → Function → Input α → Result β
  /-- `_all(f, itr, ::Colon)` (anyall.jl:207-220), more specific than reducedim.jl's `_all(f, A, dims)`. -/
  allColon : {α β : Type} → Function → Input α → Result β
  boolFunction : Function → Function
  iteratorError : {α : Type} → Result α
  containsMissing : TypeTag → Bool
  missingType : TypeTag
  toBool : {α : Type} → α → Result Bool
  zeroArray : {α : Type} → Array α → Result α
  oneArray : {α : Type} → Array α → Result α
  trueArrayValue : Bool
  falseArrayValue : Bool
  promoteOp : {F : Type} → F → TypeTag → TypeTag
  keysElementType : {α : Type} → Input α → TypeTag
  zeroIndexOfType : TypeTag → Result Index
  firstInput : {α : Type} → Input α → Result α
  findInitialType : {F α : Type} → F → Input α → TypeTag
  isVector : {α : Type} → Input α → Bool
  indexStyle : {α : Type} → Input α → JuliaLean.base.indices.IndexStyle

/-!
The source uses Julia dispatch on range types. `axisKind` records the already
selected range method; it does not replace the method bodies below.
-/

def reducedIndexOneTo (ops : Operations) (i : ops.Axis) : Result ops.Axis := do
  ops.makeOneTo (← ops.oneForAxis i)

def reducedIndexWrapped (ops : Operations) (i : ops.Axis) : Result ops.Axis := do
  let first ← ops.firstIndex i
  let singleton ← ops.unitRange first first
  ops.ofType i singleton

def reducedIndexUnitRange (ops : Operations) (i : ops.Axis) : Result ops.Axis :=
  .error (.julia (.argumentError ("\nNo method is implemented for reducing index range of type " ++
    ops.typeName i ++ ". Please implement\nreduced_index for this index type or report this as an issue.\n")))

def reducedIndex (ops : Operations) (i : ops.Axis) : Result ops.Axis :=
  match ops.axisKind i with
  | .oneTo => reducedIndexOneTo ops i
  | .wrapped => reducedIndexWrapped ops i
  | .unitRange => reducedIndexUnitRange ops i

/-!
Julia source: base/reducedim.jl:6-6 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
reduced_index(i::OneTo{T}) where {T} = OneTo(one(T))
```
-/
def reduced_index_oneTo (ops : Operations) (i : ops.Axis) : Result ops.Axis :=
  reducedIndexOneTo ops i

/-!
Julia source: base/reducedim.jl:7-7 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
reduced_index(i::Union{Slice, IdentityUnitRange}) = oftype(i, first(i):first(i))
```
-/
def reduced_index_wrapped (ops : Operations) (i : ops.Axis) : Result ops.Axis :=
  reducedIndexWrapped ops i

/-!
Julia source: base/reducedim.jl:8-14 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
reduced_index(i::AbstractUnitRange) =
    throw(ArgumentError(
"""
No method is implemented for reducing index range of type $(typeof(i)). Please implement
reduced_index for this index type or report this as an issue.
"""
    ))
```
-/
def reduced_index_unitRange (ops : Operations) (i : ops.Axis) : Result ops.Axis :=
  reducedIndexUnitRange ops i

def checkValidRegionLoop (ops : Operations) : List ops.Dimension → Result Unit
  | [] => pure ()
  | d :: ds => do
      if !ops.isInteger d then
        throw (.julia (.argumentError "reduced dimension(s) must be integers"))
      let dInt ← ops.toInt d
      if dInt.val < 1 then
        throw (.julia (.argumentError ("region dimension(s) must be ≥ 1, got " ++ ops.showDimension d)))
      checkValidRegionLoop ops ds

/-!
Julia source: base/reducedim.jl:30-35 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function _check_valid_region(region)
    for d in region
        isa(d, Integer) || throw(ArgumentError("reduced dimension(s) must be integers"))
        Int(d) < 1 && throw(ArgumentError("region dimension(s) must be ≥ 1, got $d"))
    end
end
```
-/
def check_valid_region (ops : Operations) (region : ops.Region) : Result Unit :=
  checkValidRegionLoop ops (ops.regionItems region)

def reducedIndicesLoop (ops : Operations) (region : ops.Region) (dim : Nat) :
    List ops.Axis → Result (List ops.Axis)
  | [] => pure []
  | axis :: rest => do
      let position := int (Int.ofNat (dim + 1))
      let selected ← ops.inRegion region position
      let outAxis ← if selected then reducedIndex ops axis else pure axis
      let outRest ← reducedIndicesLoop ops region (dim + 1) rest
      pure (outAxis :: outRest)

def reducedIndicesLoop0 (ops : Operations) (region : ops.Region) (dim : Nat) :
    List ops.Axis → Result (List ops.Axis)
  | [] => pure []
  | axis :: rest => do
      let position := int (Int.ofNat (dim + 1))
      let selected ← ops.inRegion region position
      let outAxis ← if selected && !ops.axisEmpty axis then reducedIndex ops axis else pure axis
      let outRest ← reducedIndicesLoop0 ops region (dim + 1) rest
      pure (outAxis :: outRest)

/-!
Julia source: base/reducedim.jl:20-23 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function reduced_indices(axs::Indices{N}, region) where N
    _check_valid_region(region)
    ntuple(d -> d in region ? reduced_index(axs[d]) : axs[d], Val(N))
end
```
-/
def reduced_indices_axes (ops : Operations) (axes : List ops.Axis) (region : ops.Region) :
    Result (List ops.Axis) := do
  check_valid_region ops region
  reducedIndicesLoop ops region 0 axes

/-!
Julia source: base/reducedim.jl:25-28 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function reduced_indices0(axs::Indices{N}, region) where N
    _check_valid_region(region)
    ntuple(d -> d in region && !isempty(axs[d]) ? reduced_index(axs[d]) : axs[d], Val(N))
end
```
-/
def reduced_indices0_axes (ops : Operations) (axes : List ops.Axis) (region : ops.Region) :
    Result (List ops.Axis) := do
  check_valid_region ops region
  reducedIndicesLoop0 ops region 0 axes

/-!
Julia source: base/reducedim.jl:15-15 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
reduced_indices(a::AbstractArrayOrBroadcasted, region) = reduced_indices(axes(a), region)
```
-/
def reduced_indices_input {α : Type} (ops : Operations) (a : ops.Input α) (region : ops.Region) :
    Result (List ops.Axis) := do
  reduced_indices_axes ops (← ops.axesInput a) region

/-!
Julia source: base/reducedim.jl:18-18 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
reduced_indices0(a::AbstractArray, region) = reduced_indices0(axes(a), region)
```
-/
def reduced_indices0_input {α : Type} (ops : Operations) (a : ops.Input α) (region : ops.Region) :
    Result (List ops.Axis) := do
  reduced_indices0_axes ops (← ops.axesInput a) region

def checkReducedimsLoop (ops : Operations) {α β : Type}
    (R : ops.Array β) (A : ops.Input α) (rank : Nat) (dim : Nat)
    (lsiz : I64) (hadNonreduc : Bool) : Result I64 := do
  if dim > rank then
    return lsiz
  let d := int (Int.ofNat dim)
  let Ri ← ops.axisArrayAt R d
  let Ai ← ops.axisInputAt A d
  let sRi := ops.axisLength Ri
  let sAi := ops.axisLength Ai
  if sRi.val == 1 then
    if sAi.val > 1 then
      if hadNonreduc then
        checkReducedimsLoop ops R A rank (dim + 1) (int 0) hadNonreduc
      else
        checkReducedimsLoop ops R A rank (dim + 1) (imul lsiz sAi) hadNonreduc
    else
      checkReducedimsLoop ops R A rank (dim + 1) lsiz hadNonreduc
  else if ops.axisEqual Ri Ai then
    checkReducedimsLoop ops R A rank (dim + 1) lsiz true
  else
    throw (.dimensionMismatch
      ("reduction on array with indices " ++ ops.renderAxes (← ops.axesInput A) ++
        " with output with indices " ++ ops.renderAxes (← ops.axesArray R)))
termination_by rank + 1 - dim
decreasing_by all_goals omega

/-!
Julia source: base/reducedim.jl:205-234 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function check_reducedims(R, A)
    # Check whether R has compatible dimensions w.r.t. A for reduction
    #
    # It returns an integer value (useful for choosing implementation)
    # - If it reduces only along leading dimensions, e.g. sum(A, dims=1) or sum(A, dims=(1,2)),
    #   it returns the length of the leading slice. For the two examples above,
    #   it will be size(A, 1) or size(A, 1) * size(A, 2).
    # - Otherwise, e.g. sum(A, dims=2) or sum(A, dims=(1,3)), it returns 0.
    #
    ndims(R) <= ndims(A) || throw(DimensionMismatch("cannot reduce $(ndims(A))-dimensional array to $(ndims(R)) dimensions"))
    lsiz = 1
    had_nonreduc = false
    for i = 1:ndims(A)
        Ri, Ai = axes(R, i), axes(A, i)
        sRi, sAi = length(Ri), length(Ai)
        if sRi == 1
            if sAi > 1
                if had_nonreduc
                    lsiz = 0  # to reduce along i, but some previous dimensions were non-reducing
                else
                    lsiz *= sAi  # if lsiz was set to zero, it will stay to be zero
                end
            end
        else
            Ri == Ai || throw(DimensionMismatch("reduction on array with indices $(axes(A)) with output with indices $(axes(R))"))
            had_nonreduc = true
        end
    end
    return lsiz
end
```
-/
def check_reducedims {α β : Type} (ops : Operations) (R : ops.Array β)
    (A : ops.Input α) : Result I64 := do
  let ndR := ops.ndimsArray R
  let ndA := ops.ndimsInput A
  if ndR.val > ndA.val then
    throw (.dimensionMismatch
      ("cannot reduce " ++ toString ndA.val ++ "-dimensional array to " ++
        toString ndR.val ++ " dimensions"))
  checkReducedimsLoop ops R A ndA.val.toNat 1 (int 1) false

/-!
Julia source: base/reducedim.jl:248-248 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
_firstreducedslice(::Tuple{}, a::Tuple{}) = ()
```
-/
def firstReducedSliceEmpty : List Axis → Result (List Axis)
  | [] => pure []
  | _ :: _ => pure []

/-!
Julia source: base/reducedim.jl:249-249 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
_firstreducedslice(::Tuple, ::Tuple{}) = ()
```
-/
def firstReducedSliceNoInput : List Axis → Result (List Axis)
  | _ => pure []

def firstSliceGeneric (ops : Operations) (i : ops.Axis) : Result ops.Axis := do
  let first ← ops.firstIndex i
  let last ← ops.firstIndex i
  let singleton ← ops.unitRange first last
  ops.axisGetRange i singleton

/-!
Julia source: base/reducedim.jl:252-252 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
_firstslice(i::OneTo) = OneTo(1)
```
-/
def firstSliceOneTo (ops : Operations) (i : ops.Axis) : Result ops.Axis :=
  ops.firstSliceOneTo i

/-!
Julia source: base/reducedim.jl:253-253 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
_firstslice(i::Slice) = Slice(_firstslice(i.indices))
```
-/
def firstSliceSlice (ops : Operations) (i : ops.Axis) : Result ops.Axis := do
  let indices := ops.sliceIndices i
  let first ← firstSliceGeneric ops indices
  ops.wrapSlice first

/-!
Julia source: base/reducedim.jl:254-254 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
_firstslice(i) = i[firstindex(i):firstindex(i)]
```
-/
def firstSliceOther (ops : Operations) (i : ops.Axis) : Result ops.Axis :=
  firstSliceGeneric ops i
def firstSlice (ops : Operations) (i : ops.Axis) : Result ops.Axis := do
  match ops.axisKind i with
  | .oneTo => firstSliceOneTo ops i
  | .wrapped => if ops.isSlice i then firstSliceSlice ops i else firstSliceOther ops i
  | .unitRange => firstSliceOther ops i


/-!
Julia source: base/reducedim.jl:250-250 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
@inline _firstreducedslice(::Tuple{}, a::Tuple) = (_firstslice(a[1]), _firstreducedslice((), tail(a))...)
```
-/
def firstReducedSliceNoOutput (ops : Operations) : List ops.Axis → Result (List ops.Axis)
  | [] => pure []
  | a :: as => do
      let first ← firstSlice ops a
      pure (first :: (← firstReducedSliceNoOutput ops as))

/-!
Julia source: base/reducedim.jl:251-251 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
@inline _firstreducedslice(r::Tuple, a::Tuple) = (length(r[1])==1 ? _firstslice(a[1]) : r[1], _firstreducedslice(tail(r), tail(a))...)
```
-/
def firstReducedSlice (ops : Operations) : List ops.Axis → List ops.Axis → Result (List ops.Axis)
  | [], [] => pure []
  | _ :: _, [] => pure []
  | [], a :: as => do
      let first ← firstSlice ops a
      pure (first :: (← firstReducedSliceNoOutput ops as))
  | r :: rs, a :: as => do
      let first ← if (ops.axisLength r).val == 1 then firstSlice ops a else pure r
      pure (first :: (← firstReducedSlice ops rs as))

/-!
Julia source: base/reducedim.jl:241-245 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function mapfirst!(f::F, R::AbstractArray, A::AbstractArray{<:Any,N}) where {N, F}
    check_reducedims(R, A)
    t = _firstreducedslice(axes(R), axes(A))
    map!(f, R, view(A, t...))
end
```
-/
def mapfirst! {α β : Type} (ops : Operations) (f : ops.Function) (R : ops.Array β)
    (A : ops.Input α) : Result (ops.Array β) := do
  let _ ← check_reducedims ops R A
  let firstSlice ← firstReducedSlice ops (← ops.axesArray R) (← ops.axesInput A)
  ops.mapInto f R (← ops.view A firstSlice)

/-!
Julia source: base/reducedim.jl:239-239 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
copyfirst!(R::AbstractArray, A::AbstractArray) = mapfirst!(identity, R, A)
```
-/
def copyfirst! {α β : Type} (ops : Operations) (R : ops.Array β) (A : ops.Input α) :
    Result (ops.Array β) :=
  mapfirst! ops ops.identity R A

/-!
Julia source: base/reducedim.jl:202-202 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
has_fast_linear_indexing(a::AbstractArrayOrBroadcasted) = IndexStyle(a) === IndexLinear()
```
-/
def has_fast_linear_indexing_generic {α : Type} (ops : Operations) (a : ops.Input α) : Bool :=
  ops.indexStyle a == .linear

/-!
Julia source: base/reducedim.jl:203-203 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
has_fast_linear_indexing(a::AbstractVector) = true
```
-/
def has_fast_linear_indexing_vector {α : Type} (ops : Operations) (_a : ops.Input α) : Bool :=
  true

def hasFastLinearIndexing {α : Type} (ops : Operations) (a : ops.Input α) : Bool :=
  if ops.isVector a then has_fast_linear_indexing_vector ops a
  else has_fast_linear_indexing_generic ops a
/-!
Julia source: base/reducedim.jl:1238-1238 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
reducedim1(R) = length(axes1(R)) == 1
```
-/
def reducedim1 {α : Type} (ops : Operations) (R : ops.Array α) : Result Bool := do
  return (ops.axisLength (← ops.axes1 R)).val == 1

/-!
Julia source: base/reducedim.jl:256-293 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function _mapreducedim!(f, op, R::AbstractArray, A::AbstractArrayOrBroadcasted)
    lsiz = check_reducedims(R,A)
    isempty(A) && return R

    if has_fast_linear_indexing(A) && lsiz > 16
        # use mapreduce_impl, which is probably better tuned to achieve higher performance
        ibase = first(LinearIndices(A))-1
        for i in eachindex(R)
            r = op(@inbounds(R[i]), mapreduce_impl(f, op, A, ibase+1, ibase+lsiz))
            @inbounds R[i] = r
            ibase += lsiz
        end
        return R
    end
    indsAt, indsRt = safe_tail(axes(A)), safe_tail(axes(R)) # handle d=1 manually
    keep, Idefault = Broadcast.shapeindexer(indsRt)
    if reducedim1(R)
        # keep the accumulator as a local variable when reducing along the first dimension
        i1 = first(axes1(R))
        for IA in CartesianIndices(indsAt)
            IR = Broadcast.newindex(IA, keep, Idefault)
            @inbounds r = R[i1,IR]
            @simd for i in axes(A, 1)
                r = op(r, f(@inbounds(A[i, IA])))
            end
            @inbounds R[i1,IR] = r
        end
    else
        for IA in CartesianIndices(indsAt)
            IR = Broadcast.newindex(IA, keep, Idefault)
            @simd for i in axes(A, 1)
                v = op(@inbounds(R[i,IR]), f(@inbounds(A[i,IA])))
                @inbounds R[i,IR] = v
            end
        end
    end
    return R
end
```
-/
def _mapreducedim! {α β γ : Type} (ops : Operations) (f : ops.Function) (op : ops.Operator)
    (R : ops.Array β) (A : ops.Input α) : Result (ops.Array β) := do
  let lsiz ← check_reducedims ops R A
  if ← ops.isEmptyInput A then return R
  if hasFastLinearIndexing ops A && lsiz.val > 16 then
    let ibase ← ops.indexSub (← ops.firstLinearIndex A) ops.indexOne
    let indices ← ops.eachIndexArray R
    let (R, _) ← indices.foldlM (fun (R, ibase) i => do
      let start ← ops.indexAdd ibase ops.indexOne
      let stop ← ops.indexAddLength ibase lsiz
      let current ← ops.getArrayLinear R i
      let reduced ← ops.mapreduceImpl (F := ops.Function) (O := ops.Operator)
        (α := α) (β := γ) (γ := β) f op A start stop
      let value ← ops.applyOperator (O := ops.Operator) (A := β) (B := β)
        op current reduced
      let R ← ops.setArrayLinear R value i
      let ibase ← ops.indexAddLength ibase lsiz
      pure (R, ibase)) (R, ibase)
    return R
  let indsAt := ops.safeTail (← ops.axesInput A)
  let indsRt := ops.safeTail (← ops.axesArray R)
  let shape ← ops.shapeIndexer indsRt
  let outer ← ops.cartesianIndices indsAt
  if ← reducedim1 ops R then
    let i1 ← ops.firstAxis (← ops.axes1 R)
    let axis ← ops.axisInputAt A (int 1)
    let indices ← ops.axisIndices axis
    outer.foldlM (fun R IA => do
      let IR ← ops.newIndex IA shape shape.default
      let initial ← ops.getArray R (i1 :: IR)
      let value ← indices.foldlM (fun value i => do
        let x ← ops.getInput A (i :: IA)
        let mapped ← ops.applyFunction (F := ops.Function) (α := α) (β := γ) f x
        ops.applyOperator (O := ops.Operator) (A := β) (B := γ) op value mapped) initial
      ops.setArray R value (i1 :: IR)) R
  else
    let axis ← ops.axisInputAt A (int 1)
    let indices ← ops.axisIndices axis
    outer.foldlM (fun R IA => do
      let IR ← ops.newIndex IA shape shape.default
      indices.foldlM (fun R i => do
        let current ← ops.getArray R (i :: IR)
        let x ← ops.getInput A (i :: IA)
        let mapped ← ops.applyFunction (F := ops.Function) (α := α) (β := γ) f x
        let value ← ops.applyOperator (O := ops.Operator) (A := β) (B := γ)
          op current mapped
        ops.setArray R value (i :: IR)) R) R

/-!
Julia source: base/reducedim.jl:295-296 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
mapreducedim!(f, op, R::AbstractArray, A::AbstractArrayOrBroadcasted) =
    (_mapreducedim!(f, op, R, A); R)
```
-/
def mapreducedim! {α β γ : Type} (ops : Operations) (f : ops.Function) (op : ops.Operator)
    (R : ops.Array β) (A : ops.Input α) : Result (ops.Array β) :=
  -- `ops.Array` is a value: the `R` that `_mapreducedim!` writes into is its return value.
  _mapreducedim! (γ := γ) ops f op R A

/-!
Julia source: base/reducedim.jl:298-299 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
reducedim!(op, R::AbstractArray{RT}, A::AbstractArrayOrBroadcasted) where {RT} =
    mapreducedim!(identity, op, R, A)
```
-/
def reducedim! {α β : Type} (ops : Operations) (op : ops.Operator)
    (R : ops.Array β) (A : ops.Input α) : Result (ops.Array β) :=
  mapreducedim! (γ := α) ops ops.identity op R A


def reducedim_initarray_type {α β : Type} (ops : Operations) (A : ops.Input α)
    (region : ops.Region) (init : β) (resultType : TypeTag) : Result (ops.Array β) := do
  let axes ← reduced_indices_input ops A region
  let result ← ops.similar A resultType axes
  ops.fill result init

/-!
Julia source: base/reducedim.jl:52-52 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
reducedim_initarray(A::AbstractArrayOrBroadcasted, region, init, ::Type{R}) where {R} = fill!(similar(A,R,reduced_indices(A,region)), init)
```
-/
def reducedim_initarray_explicit {α β : Type} (ops : Operations) (A : ops.Input α)
    (region : ops.Region) (init : β) (resultType : TypeTag) : Result (ops.Array β) :=
  reducedim_initarray_type ops A region init resultType

/-!
Julia source: base/reducedim.jl:53-53 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
reducedim_initarray(A::AbstractArrayOrBroadcasted, region, init::T) where {T} = reducedim_initarray(A, region, init, T)
```
-/
def reducedim_initarray {α β : Type} (ops : Operations) (A : ops.Input α)
    (region : ops.Region) (init : β) : Result (ops.Array β) :=
  reducedim_initarray_explicit ops A region init (ops.valueTypeOf init)

/-!
Julia source: base/reducedim.jl:42-42 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
    @eval initarray!(a::AbstractArray{T}, ::Any, ::$(Op), init::Bool, src::AbstractArray) where {T} = (init && fill!(a, $(initfun)(T)); a)
```
-/
def initarray_sum {α : Type} (ops : Operations) (a : ops.Array α) (init : Bool) :
    Result (ops.Array α) := do
  if init then
    ops.fill a (← ops.zeroArray a)
  else
    pure a

/-!
Julia source: base/reducedim.jl:42-42 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
    @eval initarray!(a::AbstractArray{T}, ::Any, ::$(Op), init::Bool, src::AbstractArray) where {T} = (init && fill!(a, $(initfun)(T)); a)
```
-/
def initarray_prod {α : Type} (ops : Operations) (a : ops.Array α) (init : Bool) :
    Result (ops.Array α) := do
  if init then
    ops.fill a (← ops.oneArray a)
  else
    pure a

/-!
Julia source: base/reducedim.jl:45-46 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
initarray!(a::AbstractArray{T}, f, ::Union{typeof(min),typeof(max),typeof(_extrema_rf)},
    init::Bool, src::AbstractArray) where {T} = (init && mapfirst!(f, a, src); a)
```
-/
def initarray_minmax {F α β : Type} (ops : Operations) (a : ops.Array β) (f : ops.Function)
    (src : ops.Input α) (init : Bool) : Result (ops.Array β) := do
  if init then
    mapfirst! ops f a src
  else
    pure a

/-!
Julia source: base/reducedim.jl:49-49 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
    @eval initarray!(a::AbstractArray, ::Any, ::$(Op), init::Bool, src::AbstractArray) = (init && fill!(a, $initval); a)
```
-/
def initarray_all {β : Type} (ops : Operations) (a : ops.Array β) (init : Bool) :
    Result (ops.Array β) := do
  if init then
    ops.fill a (← ops.convertValue (α := Bool) (β := β) true)
  else
    pure a

/-!
Julia source: base/reducedim.jl:49-49 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
    @eval initarray!(a::AbstractArray, ::Any, ::$(Op), init::Bool, src::AbstractArray) = (init && fill!(a, $initval); a)
```
-/
def initarray_any {β : Type} (ops : Operations) (a : ops.Array β) (init : Bool) :
    Result (ops.Array β) := do
  if init then
    ops.fill a (← ops.convertValue (α := Bool) (β := β) false)
  else
    pure a

def promote_union (ops : Operations) : TypeTag → Result TypeTag
  | .union left right => do
      let left ← promote_union ops left
      let right ← promote_union ops right
      ops.promoteType left right
  | t => pure t

/-!
Julia source: base/reducedim.jl:59-59 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
promote_union(T::Union) = promote_type(promote_union(T.a), promote_union(T.b))
```
-/
def promote_union_union (ops : Operations) (left right : TypeTag) : Result TypeTag := do
  let left ← promote_union ops left
  let right ← promote_union ops right
  ops.promoteType left right

/-!
Julia source: base/reducedim.jl:60-60 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
promote_union(T) = T
```
-/
def promote_union_other (_ops : Operations) (t : TypeTag) : Result TypeTag :=
  pure t

/-!
Julia source: base/reducedim.jl:62-62 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
_realtype(::Type{<:Complex}) = Real
```
-/
def realtype_complex (ops : Operations) (_t : TypeTag) : TypeTag :=
  ops.realType

/-!
Julia source: base/reducedim.jl:63-63 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
_realtype(::Type{Complex{T}}) where T<:Real = T
```
-/
def realtype_complexValue (_ops : Operations) (realPart : TypeTag) : TypeTag :=
  realPart

/-!
Julia source: base/reducedim.jl:64-64 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
_realtype(T::Type) = T
```
-/
def realtype_type (_ops : Operations) (t : TypeTag) : TypeTag :=
  t

def realtype_dispatch (ops : Operations) (f : ops.Function) (t : TypeTag) : TypeTag :=
  match ops.functionKind f with
  | .abs | .abs2 =>
      match t with
      | .abstractComplex => realtype_complex ops t
      | .complex realPart => realtype_complexValue ops realPart
      | _ => realtype_type ops t
  | _ => t

/-!
Julia source: base/reducedim.jl:65-65 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
_realtype(::Union{typeof(abs),typeof(abs2)}, T) = _realtype(T)
```
-/
def realtype_abs (ops : Operations) (f : ops.Function) (t : TypeTag) : TypeTag :=
  realtype_dispatch ops f t

/-!
Julia source: base/reducedim.jl:66-66 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
_realtype(::Any, T) = T
```
-/
def realtype_other (ops : Operations) (_f : ops.Function) (t : TypeTag) : TypeTag :=
  t

def realtype (ops : Operations) (f : ops.Function) (t : TypeTag) : TypeTag :=
  match ops.functionKind f with
  | .abs | .abs2 => realtype_abs ops f t
  | _ => realtype_other ops f t

/-!
Julia source: base/reducedim.jl:74-85 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function _reducedim_init(f, op, fv, fop, A, region)
    T = _realtype(f, promote_union(eltype(A)))
    if T !== Any && applicable(zero, T)
        x = f(zero(T))
        z = op(fv(x), fv(x))
        Tr = z isa T ? T : typeof(z)
    else
        z = fv(fop(f, A))
        Tr = typeof(z)
    end
    return reducedim_initarray(A, region, z, Tr)
end
```
-/
def _reducedim_init {α β : Type} (ops : Operations) (f : ops.Function)
    (op : ops.Operator) (zeroType : TypeTag → Result α) (fv : β → Result β)
    (fop : ops.Function → ops.Input α → Result β) (A : ops.Input α)
    (region : ops.Region) : Result (ops.Array β) := do
  let T := realtype ops f (← promote_union ops (ops.elementType A))
  let z ← if !ops.isAnyType T && ops.applicableZero T then do
    let x ← ops.applyFunction f (← zeroType T)
    let left ← fv x
    let right ← fv x
    let z ← ops.applyOperator (O := ops.Operator) (A := β) (B := β) op left right
    pure z
  else do
    fv (← fop f A)
  let resultType := if ops.isInstance z T then T else ops.valueTypeOf z
  reducedim_initarray_type ops A region z resultType

/-!
Julia source: base/reducedim.jl:68-70 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function reducedim_init(f, op::Union{typeof(+),typeof(add_sum)}, A::AbstractArray, region)
    _reducedim_init(f, op, zero, sum, A, region)
end
```
-/
def reducedim_init_add {α β : Type} (ops : Operations) (f : ops.Function)
    (op : ops.Operator) (A : ops.Input α) (region : ops.Region) : Result (ops.Array β) :=
  _reducedim_init ops f op ops.zeroType ops.zeroValue ops.sum A region

/-!
Julia source: base/reducedim.jl:71-73 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function reducedim_init(f, op::Union{typeof(*),typeof(mul_prod)}, A::AbstractArray, region)
    _reducedim_init(f, op, one, prod, A, region)
end
```
-/
def reducedim_init_prod {α β : Type} (ops : Operations) (f : ops.Function)
    (op : ops.Operator) (A : ops.Input α) (region : ops.Region) : Result (ops.Array β) :=
  _reducedim_init ops f op ops.oneType ops.oneValue ops.prod A region

def hasEmptyRegionAxis {α : Type} (ops : Operations) (A : ops.Input α) :
    List ops.Dimension → Result Bool
  | [] => pure false
  | d :: ds => do
      let dimension ← ops.toInt d
      let axis ← ops.axisInputAt A dimension
      if ops.axisEmpty axis then pure true else hasEmptyRegionAxis ops A ds

def mapreduceNoInit {F O α β : Type} (ops : Operations) (f : F) (op : O)
    (A : ops.Input α) : Result β :=
  ops.mapreduceNoInit (F := F) (O := O) (α := α) (β := β) (γ := β) f op A

def reducedimInitMinMax {α β : Type} (ops : Operations) (isMax : Bool)
    (f : ops.Function) (A : ops.Input α) (region : ops.Region) :
    Result (ops.Array β) := do
  let reducedAxes ← reduced_indices_input ops A region
  if ← hasEmptyRegionAxis ops A (ops.regionItems region) then
    ops.emptyReduce
  let A1 ← ops.view A reducedAxes
  if ← ops.isEmptyInput A1 then
    ops.mapArray f A1
  else
    let opposite := if isMax then ops.minimum else ops.maximum
    let v0 ← mapreduceNoInit ops f opposite A1
    let T := realtype ops f (← promote_union ops (ops.elementType A))
    let initialType := if ops.isInstance v0 T then T else ops.valueTypeOf v0
    let v1 ← if ops.isNumber v0 && ops.isNaN v0 then
        ops.infinity v0 (!isMax)
      else if ops.isUnordered v0 then
        let orderedType := ops.nonmissingType initialType
        if ops.machineNumericType orderedType then
          ops.typeExtreme orderedType (!isMax)
        else if ← ops.allUnordered A1 then
          pure v0
        else do
          mapreduceNoInit ops f opposite (← ops.filterOrdered A1)
      else
        pure v0
    let resultType := if ops.isInstance v1 T then T else ops.valueTypeOf v1
    reducedim_initarray_type ops A region v1 resultType

/-!
Julia source: base/reducedim.jl:89-128 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
    @eval function reducedim_init(f, op::typeof($f1), A::AbstractArray, region)
        # First compute the reduce indices. This will throw an ArgumentError
        # if any region is invalid
        ri = reduced_indices(A, region)

        # Next, throw if reduction is over a region with length zero
        any(i -> isempty(axes(A, i)), region) && _empty_reduce_error()

        # Make a view of the first slice of the region
        A1 = view(A, ri...)

        if isempty(A1)
            # If the slice is empty just return non-view version as the initial array
            return map(f, A1)
        else
            # otherwise use the min/max of the first slice as initial value
            v0 = mapreduce(f, $f2, A1)

            T = _realtype(f, promote_union(eltype(A)))
            Tr = v0 isa T ? T : typeof(v0)

            # but NaNs, missing and unordered values need to be avoided as initial values
            if v0 isa Number && isnan(v0)
                # v0 is NaN
                v0 = oftype(v0, $initval)
            elseif isunordered(v0)
                # v0 is missing or a third-party unordered value
                Tnm = nonmissingtype(Tr)
                if Tnm <: Union{BitInteger, IEEEFloat, BigFloat}
                    v0 = $typeextreme(Tnm)
                elseif !all(isunordered, A1)
                    v0 = mapreduce(f, $f2, Iterators.filter(!isunordered, A1))
                end
            end
            # v0 may have changed type.
            Tr = v0 isa T ? T : typeof(v0)

            return reducedim_initarray(A, region, v0, Tr)
        end
    end
```
-/
def reducedim_init_min {α β : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (region : ops.Region) : Result (ops.Array β) :=
  reducedimInitMinMax ops false f A region

/-!
Julia source: base/reducedim.jl:89-128 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
    @eval function reducedim_init(f, op::typeof($f1), A::AbstractArray, region)
        # First compute the reduce indices. This will throw an ArgumentError
        # if any region is invalid
        ri = reduced_indices(A, region)

        # Next, throw if reduction is over a region with length zero
        any(i -> isempty(axes(A, i)), region) && _empty_reduce_error()

        # Make a view of the first slice of the region
        A1 = view(A, ri...)

        if isempty(A1)
            # If the slice is empty just return non-view version as the initial array
            return map(f, A1)
        else
            # otherwise use the min/max of the first slice as initial value
            v0 = mapreduce(f, $f2, A1)

            T = _realtype(f, promote_union(eltype(A)))
            Tr = v0 isa T ? T : typeof(v0)

            # but NaNs, missing and unordered values need to be avoided as initial values
            if v0 isa Number && isnan(v0)
                # v0 is NaN
                v0 = oftype(v0, $initval)
            elseif isunordered(v0)
                # v0 is missing or a third-party unordered value
                Tnm = nonmissingtype(Tr)
                if Tnm <: Union{BitInteger, IEEEFloat, BigFloat}
                    v0 = $typeextreme(Tnm)
                elseif !all(isunordered, A1)
                    v0 = mapreduce(f, $f2, Iterators.filter(!isunordered, A1))
                end
            end
            # v0 may have changed type.
            Tr = v0 isa T ? T : typeof(v0)

            return reducedim_initarray(A, region, v0, Tr)
        end
    end
```
-/
def reducedim_init_max {α β : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (region : ops.Region) : Result (ops.Array β) :=
  reducedimInitMinMax ops true f A region

/-!
Julia source: base/reducedim.jl:131-170 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function reducedim_init(f::ExtremaMap, op::typeof(_extrema_rf), A::AbstractArray, region)
    # First compute the reduce indices. This will throw an ArgumentError
    # if any region is invalid
    ri = reduced_indices(A, region)

    # Next, throw if reduction is over a region with length zero
    any(i -> isempty(axes(A, i)), region) && _empty_reduce_error()

    # Make a view of the first slice of the region
    A1 = view(A, ri...)

    isempty(A1) && return map(f, A1)
    # use the max/min of the first slice as initial value for non-empty cases
    v0 = reverse(mapreduce(f, op, A1)) # turn minmax to maxmin

    T = _realtype(f.f, promote_union(eltype(A)))
    Tmin = v0[1] isa T ? T : typeof(v0[1])
    Tmax = v0[2] isa T ? T : typeof(v0[2])

    # but NaNs and missing need to be avoided as initial values
    if v0[1] isa Number && isnan(v0[1])
        # v0 is NaN
        v0 = oftype(v0[1], Inf), oftype(v0[2], -Inf)
    elseif isunordered(v0[1])
        # v0 is missing or a third-party unordered value
        Tminnm = nonmissingtype(Tmin)
        Tmaxnm = nonmissingtype(Tmax)
        if Tminnm <: Union{BitInteger, IEEEFloat, BigFloat} &&
            Tmaxnm <: Union{BitInteger, IEEEFloat, BigFloat}
            v0 = (typemax(Tminnm), typemin(Tmaxnm))
        elseif !all(isunordered, A1)
            v0 = reverse(mapreduce(f, op, Iterators.filter(!isunordered, A1)))
        end
    end
    # v0 may have changed type.
    Tmin = v0[1] isa T ? T : typeof(v0[1])
    Tmax = v0[2] isa T ? T : typeof(v0[2])

    return reducedim_initarray(A, region, v0, Tuple{Tmin,Tmax})
end
```
-/
def reducedim_init_extrema {α β : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (region : ops.Region) : Result (ops.Array (β × β)) := do
  let reducedAxes ← reduced_indices_input ops A region
  if ← hasEmptyRegionAxis ops A (ops.regionItems region) then
    ops.emptyReduce
  let A1 ← ops.view A reducedAxes
  let mappedF : JuliaLean.base.reduce.ExtremaMap ops.Function := ⟨f⟩
  if ← ops.isEmptyInput A1 then
    ops.mapArray mappedF A1
  else
    let reduced ← ops.mapreduceNoInit (F := JuliaLean.base.reduce.ExtremaMap ops.Function)
      (O := ops.Operator) (α := α) (β := β × β) (γ := β × β)
      mappedF ops.extremaRF A1
    let v0 := (reduced.2, reduced.1)
    let T := realtype ops f (← promote_union ops (ops.elementType A))
    let minType := if ops.isInstance v0.1 T then T else ops.valueTypeOf v0.1
    let maxType := if ops.isInstance v0.2 T then T else ops.valueTypeOf v0.2
    let v1 ← if ops.isNumber v0.1 && ops.isNaN v0.1 then do
        pure (← ops.infinity v0.1 true, ← ops.infinity v0.2 false)
      else if ops.isUnordered v0.1 then
        let minOrdered := ops.nonmissingType minType
        let maxOrdered := ops.nonmissingType maxType
        if ops.machineNumericType minOrdered && ops.machineNumericType maxOrdered then
          pure (← ops.typeExtreme minOrdered true, ← ops.typeExtreme maxOrdered false)
        else if ← ops.allUnordered A1 then
          pure v0
        else
          let filtered ← ops.filterOrdered A1
          let result ← ops.mapreduceNoInit (F := JuliaLean.base.reduce.ExtremaMap ops.Function)
            (O := ops.Operator) (α := α) (β := β × β) (γ := β × β)
            mappedF ops.extremaRF filtered
          pure (result.2, result.1)
      else
        pure v0
    let minType := if ops.isInstance v1.1 T then T else ops.valueTypeOf v1.1
    let maxType := if ops.isInstance v1.2 T then T else ops.valueTypeOf v1.2
    reducedim_initarray_type ops A region v1 (.tuple2 minType maxType)

/-!
Julia source: base/reducedim.jl:172-173 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
reducedim_init(f::Union{typeof(abs),typeof(abs2)}, op::typeof(max), A::AbstractArray{T}, region) where {T} =
    reducedim_initarray(A, region, zero(f(zero(T))), _realtype(f, T))
```
-/
def reducedim_init_absmax {α β : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (region : ops.Region) : Result (ops.Array β) := do
  let elementType := ops.elementType A
  let initial ← ops.zeroType (α := α) elementType
  let mapped ← ops.applyFunction (F := ops.Function) (α := α) (β := β) f initial
  let z ← ops.zeroValue (α := β) mapped
  reducedim_initarray_type ops A region z (realtype ops f elementType)

/-!
Julia source: base/reducedim.jl:175-175 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
reducedim_init(f, op::typeof(and_all), A::AbstractArrayOrBroadcasted, region) = reducedim_initarray(A, region, true)
```
-/
def reducedim_init_all {α : Type} (ops : Operations) (A : ops.Input α) (region : ops.Region) :
    Result (ops.Array Bool) :=
  reducedim_initarray ops A region true

/-!
Julia source: base/reducedim.jl:176-176 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
reducedim_init(f, op::typeof(or_any), A::AbstractArrayOrBroadcasted, region) = reducedim_initarray(A, region, false)
```
-/
def reducedim_init_any {α : Type} (ops : Operations) (A : ops.Input α) (region : ops.Region) :
    Result (ops.Array Bool) :=
  reducedim_initarray ops A region false

/-!
Julia source: base/reducedim.jl:179-179 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
reducedim_init(f, op::typeof(&), A::AbstractArrayOrBroadcasted, region) = reducedim_initarray(A, region, true)
```
-/
def reducedim_init_bitAnd {α : Type} (ops : Operations) (A : ops.Input α)
    (region : ops.Region) : Result (ops.Array Bool) :=
  reducedim_initarray ops A region true

/-!
Julia source: base/reducedim.jl:180-180 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
reducedim_init(f, op::typeof(|), A::AbstractArrayOrBroadcasted, region) = reducedim_initarray(A, region, false)
```
-/
def reducedim_init_bitOr {α : Type} (ops : Operations) (A : ops.Input α)
    (region : ops.Region) : Result (ops.Array Bool) :=
  reducedim_initarray ops A region false

/-!
Julia source: base/reducedim.jl:190-193 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
    global function reducedim_init(f, op::Union{typeof(+),typeof(add_sum)}, A::T, region)
        z = zero(f(zero(eltype(A))))
        reducedim_initarray(A, region, op(z, z))
    end
```
-/
def reducedim_init_add_numeric {α β : Type} (ops : Operations) (f : ops.Function)
    (op : ops.Operator) (A : ops.Input α) (region : ops.Region) : Result (ops.Array β) := do
  let initial ← ops.zeroType (α := α) (ops.elementType A)
  let mapped ← ops.applyFunction (F := ops.Function) (α := α) (β := β) f initial
  let z ← ops.zeroValue (α := β) mapped
  let initial ← ops.applyOperator (O := ops.Operator) (A := β) (B := β) op z z
  reducedim_initarray ops A region initial

/-!
Julia source: base/reducedim.jl:194-197 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
    global function reducedim_init(f, op::Union{typeof(*),typeof(mul_prod)}, A::T, region)
        u = one(f(one(eltype(A))))
        reducedim_initarray(A, region, op(u, u))
    end
```
-/
def reducedim_init_prod_numeric {α β : Type} (ops : Operations) (f : ops.Function)
    (op : ops.Operator) (A : ops.Input α) (region : ops.Region) : Result (ops.Array β) := do
  let initial ← ops.oneType (α := α) (ops.elementType A)
  let mapped ← ops.applyFunction (F := ops.Function) (α := α) (β := β) f initial
  let u ← ops.oneValue (α := β) mapped
  let initial ← ops.applyOperator (O := ops.Operator) (A := β) (B := β) op u u
  reducedim_initarray ops A region initial

def reducedim_init_dispatch {α β γ : Type} (ops : Operations) (f : ops.Function)
    (op : ops.Operator) (A : ops.Input α) (region : ops.Region) :
    Result (ops.Array β) := do
  let kind := ops.operatorKind op
  let functionKind := ops.functionKind f
  let elementType := ops.elementType A
  if kind == "add_sum" || kind == "+" then
    if ops.machineNumericType elementType then
      reducedim_init_add_numeric ops f op A region
    else
      reducedim_init_add ops f op A region
  else if kind == "mul_prod" || kind == "*" then
    if ops.machineNumericType elementType then
      reducedim_init_prod_numeric ops f op A region
    else
      reducedim_init_prod ops f op A region
  else if kind == "min" then
    reducedim_init_min ops f A region
  else if kind == "max" && (functionKind == .abs || functionKind == .abs2) then
    reducedim_init_absmax ops f A region
  else if kind == "max" then
    reducedim_init_max ops f A region
  else if kind == "extrema" then do
    let result ← reducedim_init_extrema (β := γ) ops f A region
    ops.convertArray result (ops.operatorResultType op)
  else if kind == "and_all" then do
    let result ← reducedim_init_all ops A region
    ops.convertArray result (ops.operatorResultType op)
  else if kind == "or_any" then do
    let result ← reducedim_init_any ops A region
    ops.convertArray result (ops.operatorResultType op)
  else if kind == "&" then do
    let result ← reducedim_init_bitAnd ops A region
    ops.convertArray result (ops.operatorResultType op)
  else if kind == "|" then do
    let result ← reducedim_init_bitOr ops A region
    ops.convertArray result (ops.operatorResultType op)
  else
    .error (.julia (.methodError "reducedim_init"))

def foldMappedRest {F O α β γ : Type} (ops : Operations) (f : F) (op : O)
    (initial : β) : List α → Result β
  | [] => pure initial
  | x :: xs => do
      let mapped ← ops.applyFunction (F := F) (α := α) (β := γ) f x
      let value ← ops.applyOperator (O := O) (A := β) (B := γ) op initial mapped
      foldMappedRest (γ := γ) ops f op value xs

/-!
Julia source: base/reducedim.jl:333-343 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function _mapreduce_dim(f, op, nt, A::AbstractArrayOrBroadcasted, ::Colon)
    # equivalent to `mapfoldl_impl(f, op, nt, A)` this logic is expanded here
    # to work around limitations in inference's recursion heuristic
    y = iterate(A)
    y === nothing && return nt
    v = op(nt, f(y[1]))
    for x in Iterators.rest(A, y[2])
        v = op(v, f(x))
    end
    return v
end
```
-/
def _mapreduce_dim_colon_init {α β γ : Type} (ops : Operations) (f : ops.Function)
    (op : ops.Operator) (initial : β) (A : ops.Input α) : Result β := do
  let first ← ops.iterate A
  match first with
  | none => pure initial
  | some (x, state) => do
      let mapped ← ops.applyFunction (F := ops.Function) (α := α) (β := γ) f x
      let value ← ops.applyOperator (O := ops.Operator) (A := β) (B := γ) op initial mapped
      foldMappedRest (γ := γ) ops f op value (← ops.rest A state)

/-!
Julia source: base/reducedim.jl:345-346 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
_mapreduce_dim(f, op, ::_InitialValue, A::AbstractArrayOrBroadcasted, ::Colon) =
    _mapreduce(f, op, IndexStyle(A), A)
```
-/
def _mapreduce_dim_colon_implicit {α β : Type} (ops : Operations)
    (f : ops.Function) (op : ops.Operator) (A : ops.Input α) : Result β :=
  mapreduceNoInit ops f op A

/-!
Julia source: base/reducedim.jl:348-349 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
_mapreduce_dim(f, op, nt, A::AbstractArrayOrBroadcasted, dims::D) where {D} =
    mapreducedim!(f, op, reducedim_initarray(A, dims, nt), A)
```
-/
def _mapreduce_dim_dims_init {α β γ : Type} (ops : Operations) (f : ops.Function)
    (op : ops.Operator) (initial : β) (A : ops.Input α) (dims : ops.Region) :
    Result (ops.Array β) := do
  let R ← reducedim_initarray ops A dims initial
  mapreducedim! (γ := γ) ops f op R A

/-!
Julia source: base/reducedim.jl:351-352 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
_mapreduce_dim(f, op, ::_InitialValue, A::AbstractArrayOrBroadcasted, dims::D) where {D} =
    mapreducedim!(f, op, reducedim_init(f, op, A, dims), A)
```
-/
def _mapreduce_dim_dims_implicit {α β γ : Type} (ops : Operations) (f : ops.Function)
    (op : ops.Operator) (A : ops.Input α) (dims : ops.Region) : Result (ops.Array β) := do
  let R ← reducedim_init_dispatch (γ := γ) ops f op A dims
  mapreducedim! (γ := γ) ops f op R A

/-!
Julia source: base/reducedim.jl:354-355 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
_mapreduce_dim(f, op, nt, R::ReshapedArray, ::Colon) =
    _mapreduce_dim(f, op, nt, parent(R), :)
```
-/
def _mapreduce_dim_reshaped_init {α β γ : Type} (ops : Operations) (f : ops.Function)
    (op : ops.Operator) (initial : β) (A : ops.Reshaped α) : Result β :=
  _mapreduce_dim_colon_init (γ := γ) ops f op initial (ops.parent A)

/-!
Julia source: base/reducedim.jl:357-358 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
_mapreduce_dim(f, op, i::_InitialValue, R::ReshapedArray, ::Colon) =
    _mapreduce_dim(f, op, i, parent(R), :)
```
-/
def _mapreduce_dim_reshaped_implicit {α β : Type} (ops : Operations) (f : ops.Function)
    (op : ops.Operator) (A : ops.Reshaped α) : Result β :=
  _mapreduce_dim_colon_implicit ops f op (ops.parent A)

/-!
Julia source: base/reducedim.jl:328-329 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
mapreduce(f, op, A::AbstractArrayOrBroadcasted; dims::D=:, init=_InitialValue()) where {D} =
    _mapreduce_dim(f, op, init, A, dims)
```
-/
def mapreduce {α β γ : Type} (ops : Operations) (f : ops.Function) (op : ops.Operator)
    (A : ops.Input α) (dims : ops.Region) (init : InitArg β) :
    Result (ReducedResult ops.Array β) := do
  if ops.isColon dims then
    match init with
    | .implicit => return .scalar (← _mapreduce_dim_colon_implicit (β := β) ops f op A)
    | .explicit value => return .scalar (← _mapreduce_dim_colon_init (γ := γ) ops f op value A)
  else
    match init with
    | .implicit => return .array (← _mapreduce_dim_dims_implicit (γ := γ) ops f op A dims)
    | .explicit value => return .array (← _mapreduce_dim_dims_init (γ := γ) ops f op value A dims)

/-!
Julia source: base/reducedim.jl:392-392 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
reduce(op, A::AbstractArray; kw...) = mapreduce(identity, op, A; kw...)
```
-/
def reduce {α β : Type} (ops : Operations) (op : ops.Operator) (A : ops.Input α)
    (dims : ops.Region) (init : InitArg β) :
    Result (ReducedResult ops.Array β) :=
  mapreduce (γ := α) ops ops.identity op A dims init

/-!
Julia source: base/reducedim.jl:330-331 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
mapreduce(f, op, A::AbstractArrayOrBroadcasted, B::AbstractArrayOrBroadcasted...; kw...) =
    reduce(op, map(f, A, B...); kw...)
```
-/
def mapreduce_multi {α β γ : Type} (ops : Operations) (f : ops.Function)
    (op : ops.Operator) (A : ops.Input α) (rest : List (ops.Input α))
    (dims : ops.Region) (init : InitArg γ) :
    Result (ReducedResult ops.Array γ) := do
  let mapped ← ops.mapMany (F := ops.Function) (α := α) (β := β) f A rest
  reduce (β := γ) ops op mapped dims init

/-- Ordered entries in the NamedTuple backing Julia's keyword `Pairs`. -/
inductive ReductionKeyword (Dim Init Extra : Type) where
  | dims (value : Dim)
  | init (value : Init)
  | extra (name : {s : String // s ≠ "dims" ∧ s ≠ "init"}) (value : Extra)

def ReductionKeyword.name : ReductionKeyword Dim Init Extra → String
  | .dims _ => "dims"
  | .init _ => "init"
  | .extra key _ => key.val

def ReductionPacket (Dim Init Extra : Type) :=
  {entries : List (ReductionKeyword Dim Init Extra) // (entries.map ReductionKeyword.name).Nodup}

def decodeReductionKeywords (dims : Dim) (keywords : List (ReductionKeyword Dim Init Extra)) :
    Option (Dim × InitArg Init) :=
  go dims .implicit keywords
where
  go (dims : Dim) (init : InitArg Init) : List (ReductionKeyword Dim Init Extra) →
      Option (Dim × InitArg Init)
    | [] => some (dims, init)
    | .dims value :: rest => go value init rest
    | .init value :: rest => go dims (.explicit value) rest
    | .extra _ _ :: _ => none

/-- Capture the keyword-call arguments when the selected Base `mapreduce` method
does not accept the full packet. Custom keyword methods are selected at the call site. -/
structure ReductionKeywordError (F O A D I X : Type) where
  mapper : F
  reducer : O
  input : A
  packet : ReductionPacket D I X

def mapreduceKeywords {α β γ Extra : Type} (ops : Operations)
    (f : ops.Function) (op : ops.Operator) (a : ops.Input α)
    (packet : ReductionPacket ops.Region β Extra) :
    Except (ReductionKeywordError ops.Function ops.Operator (ops.Input α) ops.Region β Extra)
      (Result (ReducedResult ops.Array β)) :=
  match decodeReductionKeywords ops.colonRegion packet.val with
  | none => .error ⟨f, op, a, packet⟩
  | some (dims, init) => .ok (mapreduce (γ := γ) ops f op a dims init)

/-- `mapreduce(f, op, A, B...; kw...)`, lines 330–331. -/
def mapreduceMultiKeywords {α β γ Extra : Type} (ops : Operations)
    (reduceCall : ops.Operator → ops.Input β → ReductionPacket ops.Region γ Extra →
      Result (ReducedResult ops.Array γ))
    (f : ops.Function) (op : ops.Operator) (a : ops.Input α) (rest : List (ops.Input α))
    (packet : ReductionPacket ops.Region γ Extra) : Result (ReducedResult ops.Array γ) := do
  let mapped ← ops.mapMany f a rest
  reduceCall op mapped packet

inductive GeneratedReduction where
  | sum | prod | maximum | minimum | extrema

/-- The five generated mapped Colon specializations, line 1001. -/
def generatedMappedColonKeywords {α β Extra : Type} (ops : Operations)
    (mapreduceCall : ops.Function → ops.Operator → ops.Input α →
      ReductionPacket ops.Region β Extra → Result (ReducedResult ops.Array β))
    (kind : GeneratedReduction) (f : ops.Function) (a : ops.Input α)
    (packet : ReductionPacket ops.Region β Extra) : Result (ReducedResult ops.Array β) :=
  let (mapper, reducer) := match kind with
    | .sum => (f, ops.addSum)
    | .prod => (f, ops.mulProd)
    | .maximum => (f, ops.maximum)
    | .minimum => (f, ops.minimum)
    | .extrema => (ops.makeExtremaMap f, ops.extremaRF)
  mapreduceCall mapper reducer a packet

/-- The five generated unmapped Colon specializations, line 1000. -/
def generatedColonKeywords {α β Extra : Type} (ops : Operations)
    (mapreduceCall : ops.Function → ops.Operator → ops.Input α →
      ReductionPacket ops.Region β Extra → Result (ReducedResult ops.Array β))
    (kind : GeneratedReduction) (a : ops.Input α) (packet : ReductionPacket ops.Region β Extra) :
    Result (ReducedResult ops.Array β) :=
  generatedMappedColonKeywords ops mapreduceCall kind ops.identity a packet

mutual
/--
Julia source: base/reducedim.jl:996-996 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        @inline ($fname)(a::AbstractArray; dims::D=:, kw...) where {D} = ($_fname)(a, dims; kw...)
```
-/
def sum {α β : Type} (ops : Operations) (A : ops.Input α) (dims : ops.Region)
    (init : InitArg β) : Result (ReducedResult ops.Array β) :=
  _sum ops A dims init

/--
Julia source: base/reducedim.jl:997-997 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        @inline ($fname)(f, a::AbstractArray; dims::D=:, kw...) where {D} = ($_fname)(f, a, dims; kw...)
```
-/
def sum_function {α β γ : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (dims : ops.Region) (init : InitArg β) :
    Result (ReducedResult ops.Array β) :=
  _sum_function (γ := γ) ops f A dims init

/--
Julia source: base/reducedim.jl:1024-1024 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        $(_fname)(A, dims::D; kw...) where {D} = $(_fname)(identity, A, dims; kw...)
```
-/
def _sum {α β : Type} (ops : Operations) (A : ops.Input α) (dims : ops.Region)
    (init : InitArg β) : Result (ReducedResult ops.Array β) :=
  _sum_function (γ := α) ops ops.identity A dims init

/--
Julia source: base/reducedim.jl:1025-1025 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        $(_fname)(f, A, dims::D; kw...) where {D} = mapreduce($mapf, $(op), A; dims=dims, kw...)
```
-/
def _sum_function {α β γ : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (dims : ops.Region) (init : InitArg β) :
    Result (ReducedResult ops.Array β) :=
  mapreduce (γ := γ) ops f ops.addSum A dims init

/--
Julia source: base/reducedim.jl:1000-1000 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        ($_fname)(a, ::Colon; kw...) = ($_fname)(identity, a, :; kw...)
```
-/
def _sum_colon {α β : Type} (ops : Operations) (A : ops.Input α)
    (init : InitArg β) : Result (ReducedResult ops.Array β) :=
  _sum_function_colon (γ := α) ops ops.identity A init

/--
Julia source: base/reducedim.jl:1001-1001 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        ($_fname)(f, a, ::Colon; kw...) = mapreduce($mapf, $op, a; kw...)
```
-/
def _sum_function_colon {α β γ : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (init : InitArg β) : Result (ReducedResult ops.Array β) :=
  mapreduce (γ := γ) ops f ops.addSum A ops.colonRegion init

/--
Julia source: base/reducedim.jl:1003-1003 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        ($_fname)(R::ReshapedArray, ::Colon) = ($fname)(parent(R))
```
-/
def _sum_reshaped_colon {α β : Type} (ops : Operations) (A : ops.Reshaped α) :
    Result (ReducedResult ops.Array β) :=
  sum ops (ops.parent A) ops.colonRegion .implicit

/--
Julia source: base/reducedim.jl:996-996 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        @inline ($fname)(a::AbstractArray; dims::D=:, kw...) where {D} = ($_fname)(a, dims; kw...)
```
-/
def prod {α β : Type} (ops : Operations) (A : ops.Input α) (dims : ops.Region)
    (init : InitArg β) : Result (ReducedResult ops.Array β) :=
  _prod ops A dims init

/--
Julia source: base/reducedim.jl:997-997 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        @inline ($fname)(f, a::AbstractArray; dims::D=:, kw...) where {D} = ($_fname)(f, a, dims; kw...)
```
-/
def prod_function {α β γ : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (dims : ops.Region) (init : InitArg β) :
    Result (ReducedResult ops.Array β) :=
  _prod_function (γ := γ) ops f A dims init

/--
Julia source: base/reducedim.jl:1024-1024 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        $(_fname)(A, dims::D; kw...) where {D} = $(_fname)(identity, A, dims; kw...)
```
-/
def _prod {α β : Type} (ops : Operations) (A : ops.Input α) (dims : ops.Region)
    (init : InitArg β) : Result (ReducedResult ops.Array β) :=
  _prod_function (γ := α) ops ops.identity A dims init

/--
Julia source: base/reducedim.jl:1025-1025 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        $(_fname)(f, A, dims::D; kw...) where {D} = mapreduce($mapf, $(op), A; dims=dims, kw...)
```
-/
def _prod_function {α β γ : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (dims : ops.Region) (init : InitArg β) :
    Result (ReducedResult ops.Array β) :=
  mapreduce (γ := γ) ops f ops.mulProd A dims init

/--
Julia source: base/reducedim.jl:1000-1000 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        ($_fname)(a, ::Colon; kw...) = ($_fname)(identity, a, :; kw...)
```
-/
def _prod_colon {α β : Type} (ops : Operations) (A : ops.Input α)
    (init : InitArg β) : Result (ReducedResult ops.Array β) :=
  _prod_function_colon (γ := α) ops ops.identity A init

/--
Julia source: base/reducedim.jl:1001-1001 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        ($_fname)(f, a, ::Colon; kw...) = mapreduce($mapf, $op, a; kw...)
```
-/
def _prod_function_colon {α β γ : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (init : InitArg β) : Result (ReducedResult ops.Array β) :=
  mapreduce (γ := γ) ops f ops.mulProd A ops.colonRegion init

/--
Julia source: base/reducedim.jl:1003-1003 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        ($_fname)(R::ReshapedArray, ::Colon) = ($fname)(parent(R))
```
-/
def _prod_reshaped_colon {α β : Type} (ops : Operations) (A : ops.Reshaped α) :
    Result (ReducedResult ops.Array β) :=
  prod ops (ops.parent A) ops.colonRegion .implicit

/--
Julia source: base/reducedim.jl:996-996 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        @inline ($fname)(a::AbstractArray; dims::D=:, kw...) where {D} = ($_fname)(a, dims; kw...)
```
-/
def maximum {α β : Type} (ops : Operations) (A : ops.Input α) (dims : ops.Region)
    (init : InitArg β) : Result (ReducedResult ops.Array β) :=
  _maximum ops A dims init

/--
Julia source: base/reducedim.jl:997-997 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        @inline ($fname)(f, a::AbstractArray; dims::D=:, kw...) where {D} = ($_fname)(f, a, dims; kw...)
```
-/
def maximum_function {α β γ : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (dims : ops.Region) (init : InitArg β) :
    Result (ReducedResult ops.Array β) :=
  _maximum_function (γ := γ) ops f A dims init

/--
Julia source: base/reducedim.jl:1024-1024 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        $(_fname)(A, dims::D; kw...) where {D} = $(_fname)(identity, A, dims; kw...)
```
-/
def _maximum {α β : Type} (ops : Operations) (A : ops.Input α) (dims : ops.Region)
    (init : InitArg β) : Result (ReducedResult ops.Array β) :=
  _maximum_function (γ := α) ops ops.identity A dims init

/--
Julia source: base/reducedim.jl:1025-1025 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        $(_fname)(f, A, dims::D; kw...) where {D} = mapreduce($mapf, $(op), A; dims=dims, kw...)
```
-/
def _maximum_function {α β γ : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (dims : ops.Region) (init : InitArg β) :
    Result (ReducedResult ops.Array β) :=
  mapreduce (γ := γ) ops f ops.maximum A dims init

/--
Julia source: base/reducedim.jl:1000-1000 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        ($_fname)(a, ::Colon; kw...) = ($_fname)(identity, a, :; kw...)
```
-/
def _maximum_colon {α β : Type} (ops : Operations) (A : ops.Input α)
    (init : InitArg β) : Result (ReducedResult ops.Array β) :=
  _maximum_function_colon (γ := α) ops ops.identity A init

/--
Julia source: base/reducedim.jl:1001-1001 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        ($_fname)(f, a, ::Colon; kw...) = mapreduce($mapf, $op, a; kw...)
```
-/
def _maximum_function_colon {α β γ : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (init : InitArg β) : Result (ReducedResult ops.Array β) :=
  mapreduce (γ := γ) ops f ops.maximum A ops.colonRegion init

/--
Julia source: base/reducedim.jl:1003-1003 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        ($_fname)(R::ReshapedArray, ::Colon) = ($fname)(parent(R))
```
-/
def _maximum_reshaped_colon {α β : Type} (ops : Operations) (A : ops.Reshaped α) :
    Result (ReducedResult ops.Array β) :=
  maximum ops (ops.parent A) ops.colonRegion .implicit

/--
Julia source: base/reducedim.jl:996-996 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        @inline ($fname)(a::AbstractArray; dims::D=:, kw...) where {D} = ($_fname)(a, dims; kw...)
```
-/
def minimum {α β : Type} (ops : Operations) (A : ops.Input α) (dims : ops.Region)
    (init : InitArg β) : Result (ReducedResult ops.Array β) :=
  _minimum ops A dims init

/--
Julia source: base/reducedim.jl:997-997 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        @inline ($fname)(f, a::AbstractArray; dims::D=:, kw...) where {D} = ($_fname)(f, a, dims; kw...)
```
-/
def minimum_function {α β γ : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (dims : ops.Region) (init : InitArg β) :
    Result (ReducedResult ops.Array β) :=
  _minimum_function (γ := γ) ops f A dims init

/--
Julia source: base/reducedim.jl:1024-1024 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        $(_fname)(A, dims::D; kw...) where {D} = $(_fname)(identity, A, dims; kw...)
```
-/
def _minimum {α β : Type} (ops : Operations) (A : ops.Input α) (dims : ops.Region)
    (init : InitArg β) : Result (ReducedResult ops.Array β) :=
  _minimum_function (γ := α) ops ops.identity A dims init

/--
Julia source: base/reducedim.jl:1025-1025 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        $(_fname)(f, A, dims::D; kw...) where {D} = mapreduce($mapf, $(op), A; dims=dims, kw...)
```
-/
def _minimum_function {α β γ : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (dims : ops.Region) (init : InitArg β) :
    Result (ReducedResult ops.Array β) :=
  mapreduce (γ := γ) ops f ops.minimum A dims init

/--
Julia source: base/reducedim.jl:1000-1000 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        ($_fname)(a, ::Colon; kw...) = ($_fname)(identity, a, :; kw...)
```
-/
def _minimum_colon {α β : Type} (ops : Operations) (A : ops.Input α)
    (init : InitArg β) : Result (ReducedResult ops.Array β) :=
  _minimum_function_colon (γ := α) ops ops.identity A init

/--
Julia source: base/reducedim.jl:1001-1001 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        ($_fname)(f, a, ::Colon; kw...) = mapreduce($mapf, $op, a; kw...)
```
-/
def _minimum_function_colon {α β γ : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (init : InitArg β) : Result (ReducedResult ops.Array β) :=
  mapreduce (γ := γ) ops f ops.minimum A ops.colonRegion init

/--
Julia source: base/reducedim.jl:1003-1003 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        ($_fname)(R::ReshapedArray, ::Colon) = ($fname)(parent(R))
```
-/
def _minimum_reshaped_colon {α β : Type} (ops : Operations) (A : ops.Reshaped α) :
    Result (ReducedResult ops.Array β) :=
  minimum ops (ops.parent A) ops.colonRegion .implicit

/--
Julia source: base/reducedim.jl:996-996 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        @inline ($fname)(a::AbstractArray; dims::D=:, kw...) where {D} = ($_fname)(a, dims; kw...)
```
-/
def extrema {α β : Type} (ops : Operations) (A : ops.Input α) (dims : ops.Region)
    (init : InitArg β) : Result (ReducedResult ops.Array β) :=
  _extrema ops A dims init

/--
Julia source: base/reducedim.jl:997-997 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        @inline ($fname)(f, a::AbstractArray; dims::D=:, kw...) where {D} = ($_fname)(f, a, dims; kw...)
```
-/
def extrema_function {α β γ : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (dims : ops.Region) (init : InitArg β) :
    Result (ReducedResult ops.Array β) :=
  _extrema_function (γ := γ × γ) ops f A dims init

/--
Julia source: base/reducedim.jl:1024-1024 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        $(_fname)(A, dims::D; kw...) where {D} = $(_fname)(identity, A, dims; kw...)
```
-/
def _extrema {α β : Type} (ops : Operations) (A : ops.Input α) (dims : ops.Region)
    (init : InitArg β) : Result (ReducedResult ops.Array β) :=
  _extrema_function (γ := α × α) ops ops.identity A dims init

/--
Julia source: base/reducedim.jl:1025-1025 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        $(_fname)(f, A, dims::D; kw...) where {D} = mapreduce($mapf, $(op), A; dims=dims, kw...)
```
-/
def _extrema_function {α β γ : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (dims : ops.Region) (init : InitArg β) :
    Result (ReducedResult ops.Array β) :=
  mapreduce (γ := γ) ops (ops.makeExtremaMap f) ops.extremaRF A dims init

/--
Julia source: base/reducedim.jl:1000-1000 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        ($_fname)(a, ::Colon; kw...) = ($_fname)(identity, a, :; kw...)
```
-/
def _extrema_colon {α β : Type} (ops : Operations) (A : ops.Input α)
    (init : InitArg β) : Result (ReducedResult ops.Array β) :=
  _extrema_function_colon (γ := α × α) ops ops.identity A init

/--
Julia source: base/reducedim.jl:1001-1001 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        ($_fname)(f, a, ::Colon; kw...) = mapreduce($mapf, $op, a; kw...)
```
-/
def _extrema_function_colon {α β γ : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (init : InitArg β) : Result (ReducedResult ops.Array β) :=
  mapreduce (γ := γ) ops (ops.makeExtremaMap f) ops.extremaRF A ops.colonRegion init

/--
Julia source: base/reducedim.jl:1003-1003 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        ($_fname)(R::ReshapedArray, ::Colon) = ($fname)(parent(R))
```
-/
def _extrema_reshaped_colon {α β : Type} (ops : Operations) (A : ops.Reshaped α) :
    Result (ReducedResult ops.Array β) :=
  extrema ops (ops.parent A) ops.colonRegion .implicit
end

def initarray! {α β : Type} (ops : Operations) (f : ops.Function)
    (op : ops.Operator) (R : ops.Array β) (A : ops.Input α) (init : Bool) :
    Result (ops.Array β) := do
  match ops.operatorKind op with
  | "add_sum" => initarray_sum ops R init
  | "mul_prod" => initarray_prod ops R init
  | "min" | "max" | "extrema" => initarray_minmax (F := ops.Function) ops R f A init
  | "and_all" => initarray_all ops R init
  | "or_any" => initarray_any ops R init
  | _ => .error (.julia (.methodError "initarray!"))

mutual
/--
Julia source: base/reducedim.jl:1007-1007 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
any(a::AbstractArray; kw...) = any(identity, a; kw...)
```
-/
def any {α β : Type} (ops : Operations) (A : ops.Input α) (dims : ops.Region)
    (init : InitArg β) : Result (ReducedResult ops.Array β) :=
  any_function (γ := α) ops ops.identity A dims init

/--
Julia source: base/reducedim.jl:1008-1008 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
any(f, a::AbstractArray; dims::D=:) where D = _any(f, a, dims)
```
-/
def any_function {α β γ : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (dims : ops.Region) (init : InitArg β) :
    Result (ReducedResult ops.Array β) :=
  _any_function (γ := γ) ops f A dims init

/--
Julia source: base/reducedim.jl:1009-1009 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
all(a::AbstractArray; kw...) = all(identity, a; kw...)
```
-/
def all {α β : Type} (ops : Operations) (A : ops.Input α) (dims : ops.Region)
    (init : InitArg β) : Result (ReducedResult ops.Array β) :=
  all_function (γ := α) ops ops.identity A dims init

/--
Julia source: base/reducedim.jl:1010-1010 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
all(f, a::AbstractArray; dims::D=:) where D = _all(f, a, dims)
```
-/
def all_function {α β γ : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (dims : ops.Region) (init : InitArg β) :
    Result (ReducedResult ops.Array β) :=
  _all_function (γ := γ) ops f A dims init

/--
Julia source: base/reducedim.jl:1024-1024 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        $(_fname)(A, dims::D; kw...) where {D} = $(_fname)(identity, A, dims; kw...)
```
-/
def _any {α β : Type} (ops : Operations) (A : ops.Input α) (dims : ops.Region)
    (init : InitArg β) : Result (ReducedResult ops.Array β) :=
  _any_function (γ := α) ops ops.identity A dims init

/--
Julia source: base/reducedim.jl:1025-1025 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        $(_fname)(f, A, dims::D; kw...) where {D} = mapreduce($mapf, $(op), A; dims=dims, kw...)
```
-/
def _any_function {α β γ : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (dims : ops.Region) (init : InitArg β) :
    Result (ReducedResult ops.Array β) :=
  if ops.isColon dims then do
    return .scalar (← ops.anyColon f A)
  else
    mapreduce (γ := γ) ops f ops.orAny A dims init

/--
Julia source: base/reducedim.jl:1024-1024 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        $(_fname)(A, dims::D; kw...) where {D} = $(_fname)(identity, A, dims; kw...)
```
-/
def _all {α β : Type} (ops : Operations) (A : ops.Input α) (dims : ops.Region)
    (init : InitArg β) : Result (ReducedResult ops.Array β) :=
  _all_function (γ := α) ops ops.identity A dims init

/--
Julia source: base/reducedim.jl:1025-1025 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        $(_fname)(f, A, dims::D; kw...) where {D} = mapreduce($mapf, $(op), A; dims=dims, kw...)
```
-/
def _all_function {α β γ : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (dims : ops.Region) (init : InitArg β) :
    Result (ReducedResult ops.Array β) :=
  if ops.isColon dims then do
    return .scalar (← ops.allColon f A)
  else
    mapreduce (γ := γ) ops f ops.andAll A dims init

end

mutual
/--
Julia source: base/reducedim.jl:425-425 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
count(A::AbstractArrayOrBroadcasted; dims::D=:, init=0) where {D} = count(identity, A; dims, init)
```
-/
def count {α β : Type} (ops : Operations) (A : ops.Input α) (dims : ops.Region)
    (init : β) : Result (ReducedResult ops.Array β) :=
  count_function ops ops.identity A dims init

/--
Julia source: base/reducedim.jl:426-426 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
count(f, A::AbstractArrayOrBroadcasted; dims::D=:, init=0) where {D} = _count(f, A, dims, init)
```
-/
def count_function {α β : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (dims : ops.Region) (init : β) :
    Result (ReducedResult ops.Array β) :=
  _count (γ := Bool) ops f A dims init

/--
Julia source: base/reducedim.jl:428-428 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
_count(f, A::AbstractArrayOrBroadcasted, dims::Colon, init) = _simple_count(f, A, init)
```
-/
def _count {α β γ : Type} (ops : Operations) (f : ops.Function) (A : ops.Input α)
    (dims : ops.Region) (init : β) : Result (ReducedResult ops.Array β) := do
  if ops.isColon dims then
    return .scalar (← _count_colon ops f A init)
  else
    return .array (← _count_dims (γ := Bool) ops f A dims init)

def _count_colon {α β : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (init : β) : Result β :=
  ops.simpleCount f A init

/--
Julia source: base/reducedim.jl:429-429 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
_count(f, A::AbstractArrayOrBroadcasted, dims, init) = mapreduce(_bool(f), add_sum, A; dims, init)
```
-/
def _count_dims {α β γ : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (dims : ops.Region) (init : β) : Result (ops.Array β) :=
  do mapreduce (γ := Bool) ops (ops.boolFunction f) ops.addSum A dims (.explicit init) >>= fun result =>
      match result with
      | .array values => pure values
      | .scalar _ => ops.emptyReduce

end

mutual
/--
Julia source: base/reducedim.jl:459-459 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
count!(r::AbstractArray, A::AbstractArrayOrBroadcasted; init::Bool=true) = count!(identity, r, A; init=init)
```
-/
def countInPlaceIdentity {α β : Type} (ops : Operations) (R : ops.Array β)
    (A : ops.Input α) (init : Bool) : Result (ops.Array β) :=
  countInPlace (γ := α) ops ops.identity R A init

/--
Julia source: base/reducedim.jl:460-461 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
count!(f, r::AbstractArray, A::AbstractArrayOrBroadcasted; init::Bool=true) =
    mapreducedim!(_bool(f), add_sum, initarray!(r, f, add_sum, init, A), A)
```
-/
def countInPlace {α β γ : Type} (ops : Operations) (f : ops.Function)
    (R : ops.Array β) (A : ops.Input α) (init : Bool) :
    Result (ops.Array β) := do
  let initial ← initarray! ops f ops.addSum R A init
  mapreducedim! (γ := Bool) ops (ops.boolFunction f) ops.addSum initial A

end

/-!
Julia source: base/reducedim.jl:1020-1021 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        $(fname!)(f, r::AbstractArray, A::AbstractArray; init::Bool=true) =
            mapreducedim!($mapf, $(op), initarray!(r, $mapf, $(op), init, A), A)
```
-/
def sumInPlace {α β γ : Type} (ops : Operations) (f : ops.Function)
    (R : ops.Array β) (A : ops.Input α) (init : Bool) :
    Result (ops.Array β) := do
  let initial ← initarray! ops f ops.addSum R A init
  mapreducedim! (γ := γ) ops f ops.addSum initial A

/-!
Julia source: base/reducedim.jl:1022-1022 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        $(fname!)(r::AbstractArray, A::AbstractArray; init::Bool=true) = $(fname!)(identity, r, A; init=init)
```
-/
def sumInPlaceIdentity {α β γ : Type} (ops : Operations) (R : ops.Array β)
    (A : ops.Input α) (init : Bool) : Result (ops.Array β) :=
  sumInPlace (γ := α) ops ops.identity R A init

/-!
Julia source: base/reducedim.jl:1020-1021 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        $(fname!)(f, r::AbstractArray, A::AbstractArray; init::Bool=true) =
            mapreducedim!($mapf, $(op), initarray!(r, $mapf, $(op), init, A), A)
```
-/
def prodInPlace {α β γ : Type} (ops : Operations) (f : ops.Function)
    (R : ops.Array β) (A : ops.Input α) (init : Bool) :
    Result (ops.Array β) := do
  let initial ← initarray! ops f ops.mulProd R A init
  mapreducedim! (γ := γ) ops f ops.mulProd initial A

/-!
Julia source: base/reducedim.jl:1022-1022 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        $(fname!)(r::AbstractArray, A::AbstractArray; init::Bool=true) = $(fname!)(identity, r, A; init=init)
```
-/
def prodInPlaceIdentity {α β γ : Type} (ops : Operations) (R : ops.Array β)
    (A : ops.Input α) (init : Bool) : Result (ops.Array β) :=
  prodInPlace (γ := α) ops ops.identity R A init

/-!
Julia source: base/reducedim.jl:1020-1021 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        $(fname!)(f, r::AbstractArray, A::AbstractArray; init::Bool=true) =
            mapreducedim!($mapf, $(op), initarray!(r, $mapf, $(op), init, A), A)
```
-/
def maximumInPlace {α β γ : Type} (ops : Operations) (f : ops.Function)
    (R : ops.Array β) (A : ops.Input α) (init : Bool) :
    Result (ops.Array β) := do
  let initial ← initarray! ops f ops.maximum R A init
  mapreducedim! (γ := γ) ops f ops.maximum initial A

/-!
Julia source: base/reducedim.jl:1022-1022 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        $(fname!)(r::AbstractArray, A::AbstractArray; init::Bool=true) = $(fname!)(identity, r, A; init=init)
```
-/
def maximumInPlaceIdentity {α β γ : Type} (ops : Operations) (R : ops.Array β)
    (A : ops.Input α) (init : Bool) : Result (ops.Array β) :=
  maximumInPlace (γ := α) ops ops.identity R A init

/-!
Julia source: base/reducedim.jl:1020-1021 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        $(fname!)(f, r::AbstractArray, A::AbstractArray; init::Bool=true) =
            mapreducedim!($mapf, $(op), initarray!(r, $mapf, $(op), init, A), A)
```
-/
def minimumInPlace {α β γ : Type} (ops : Operations) (f : ops.Function)
    (R : ops.Array β) (A : ops.Input α) (init : Bool) :
    Result (ops.Array β) := do
  let initial ← initarray! ops f ops.minimum R A init
  mapreducedim! (γ := γ) ops f ops.minimum initial A

/-!
Julia source: base/reducedim.jl:1022-1022 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        $(fname!)(r::AbstractArray, A::AbstractArray; init::Bool=true) = $(fname!)(identity, r, A; init=init)
```
-/
def minimumInPlaceIdentity {α β γ : Type} (ops : Operations) (R : ops.Array β)
    (A : ops.Input α) (init : Bool) : Result (ops.Array β) :=
  minimumInPlace (γ := α) ops ops.identity R A init

/-!
Julia source: base/reducedim.jl:1020-1021 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        $(fname!)(f, r::AbstractArray, A::AbstractArray; init::Bool=true) =
            mapreducedim!($mapf, $(op), initarray!(r, $mapf, $(op), init, A), A)
```
-/
def extremaInPlace {α β γ : Type} (ops : Operations) (f : ops.Function)
    (R : ops.Array β) (A : ops.Input α) (init : Bool) :
    Result (ops.Array β) := do
  let mapped := ops.makeExtremaMap f
  let initial ← initarray! ops mapped ops.extremaRF R A init
  mapreducedim! (γ := γ × γ) ops mapped ops.extremaRF initial A

/-!
Julia source: base/reducedim.jl:1022-1022 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        $(fname!)(r::AbstractArray, A::AbstractArray; init::Bool=true) = $(fname!)(identity, r, A; init=init)
```
-/
def extremaInPlaceIdentity {α β γ : Type} (ops : Operations) (R : ops.Array β)
    (A : ops.Input α) (init : Bool) : Result (ops.Array β) :=
  extremaInPlace (γ := α) ops ops.identity R A init

/-!
Julia source: base/reducedim.jl:1020-1021 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        $(fname!)(f, r::AbstractArray, A::AbstractArray; init::Bool=true) =
            mapreducedim!($mapf, $(op), initarray!(r, $mapf, $(op), init, A), A)
```
-/
def allInPlace {α β γ : Type} (ops : Operations) (f : ops.Function)
    (R : ops.Array β) (A : ops.Input α) (init : Bool) :
    Result (ops.Array β) := do
  let initial ← initarray! ops f ops.andAll R A init
  mapreducedim! (γ := γ) ops f ops.andAll initial A

/-!
Julia source: base/reducedim.jl:1022-1022 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        $(fname!)(r::AbstractArray, A::AbstractArray; init::Bool=true) = $(fname!)(identity, r, A; init=init)
```
-/
def allInPlaceIdentity {α β γ : Type} (ops : Operations) (R : ops.Array β)
    (A : ops.Input α) (init : Bool) : Result (ops.Array β) :=
  allInPlace (γ := α) ops ops.identity R A init

/-!
Julia source: base/reducedim.jl:1020-1021 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        $(fname!)(f, r::AbstractArray, A::AbstractArray; init::Bool=true) =
            mapreducedim!($mapf, $(op), initarray!(r, $mapf, $(op), init, A), A)
```
-/
def anyInPlace {α β γ : Type} (ops : Operations) (f : ops.Function)
    (R : ops.Array β) (A : ops.Input α) (init : Bool) :
    Result (ops.Array β) := do
  let initial ← initarray! ops f ops.orAny R A init
  mapreducedim! (γ := γ) ops f ops.orAny initial A

/-!
Julia source: base/reducedim.jl:1022-1022 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        $(fname!)(r::AbstractArray, A::AbstractArray; init::Bool=true) = $(fname!)(identity, r, A; init=init)
```
-/
def anyInPlaceIdentity {α β γ : Type} (ops : Operations) (R : ops.Array β)
    (A : ops.Input α) (init : Bool) : Result (ops.Array β) :=
  anyInPlace (γ := α) ops ops.identity R A init

def productAxisLengths (ops : Operations) : List ops.Axis → I64
  | [] => int 1
  | axis :: rest => imul (ops.axisLength axis) (productAxisLengths ops rest)

def findMinMaxAxisFirst {α β : Type} (ops : Operations) (f : ops.Function)
    (op : ops.Operator) (zeroIndex : ops.Index) (A : ops.Input α)
    (outer : List ops.Index) (keys : List ops.Index) (axis : List ops.Index)
    (value : β) (index : ops.Index) :
    Result (β × ops.Index × List ops.Index) := do
  match axis with
  | [] => pure (value, index, keys)
  | i :: rest =>
      match keys with
      | [] => ops.iteratorError
      | key :: remaining => do
          let input ← ops.getInput A (i :: outer)
          let mapped ← ops.applyFunction (F := ops.Function) (α := α) (β := β) f input
          let replace := ops.indexEqual index zeroIndex ||
            (← ops.applyPredicate (O := ops.Operator) (A := β) (B := β) op value mapped)
          if replace then
            findMinMaxAxisFirst ops f op zeroIndex A outer remaining rest mapped key
          else
            findMinMaxAxisFirst ops f op zeroIndex A outer remaining rest value index
termination_by axis.length

def findMinMaxOuterFirst {α β : Type} (ops : Operations) (f : ops.Function)
    (op : ops.Operator) (zeroIndex : ops.Index) (A : ops.Input α)
    (shape : ShapeIndexer ops.Index) (first : ops.Index) (axis : List ops.Index)
    (coords : List (List ops.Index)) (keys : List ops.Index)
    (Rval : ops.Array β) (Rind : ops.Array ops.Index) :
    Result (ops.Array β × ops.Array ops.Index × List ops.Index) := do
  match coords with
  | [] => pure (Rval, Rind, keys)
  | outer :: rest => do
      let resultIndices ← ops.newIndex outer shape shape.default
      let coordinate := first :: resultIndices
      let value ← ops.getArray Rval coordinate
      let index ← ops.getArray Rind coordinate
      let (value, index, keys) ←
        findMinMaxAxisFirst ops f op zeroIndex A outer keys axis value index
      let Rval ← ops.setArray Rval value coordinate
      let Rind ← ops.setArray Rind index coordinate
      findMinMaxOuterFirst ops f op zeroIndex A shape first axis rest keys Rval Rind
termination_by coords.length

def findMinMaxAxisSlow {α β : Type} (ops : Operations) (f : ops.Function)
    (op : ops.Operator) (zeroIndex : ops.Index) (A : ops.Input α)
    (outer : List ops.Index) (keys : List ops.Index) (axis : List ops.Index)
    (Rval : ops.Array β) (Rind : ops.Array ops.Index) (resultIndices : List ops.Index) :
    Result (ops.Array β × ops.Array ops.Index × List ops.Index) := do
  match axis with
  | [] => pure (Rval, Rind, keys)
  | i :: rest =>
      match keys with
      | [] => ops.iteratorError
      | key :: remaining => do
          let coordinate := i :: resultIndices
          let input ← ops.getInput A (i :: outer)
          let mapped ← ops.applyFunction (F := ops.Function) (α := α) (β := β) f input
          let value ← ops.getArray Rval coordinate
          let index ← ops.getArray Rind coordinate
          let replace := ops.indexEqual index zeroIndex ||
            (← ops.applyPredicate (O := ops.Operator) (A := β) (B := β) op value mapped)
          if replace then
            let Rval ← ops.setArray Rval mapped coordinate
            let Rind ← ops.setArray Rind key coordinate
            findMinMaxAxisSlow ops f op zeroIndex A outer remaining rest Rval Rind resultIndices
          else
            findMinMaxAxisSlow ops f op zeroIndex A outer remaining rest Rval Rind resultIndices
termination_by axis.length

def findMinMaxOuterSlow {α β : Type} (ops : Operations) (f : ops.Function)
    (op : ops.Operator) (zeroIndex : ops.Index) (A : ops.Input α)
    (shape : ShapeIndexer ops.Index) (axis : List ops.Index)
    (coords : List (List ops.Index)) (keys : List ops.Index)
    (Rval : ops.Array β) (Rind : ops.Array ops.Index) :
    Result (ops.Array β × ops.Array ops.Index × List ops.Index) := do
  match coords with
  | [] => pure (Rval, Rind, keys)
  | outer :: rest => do
      let resultIndices ← ops.newIndex outer shape shape.default
      let (Rval, Rind, keys) ←
        findMinMaxAxisSlow ops f op zeroIndex A outer keys axis Rval Rind resultIndices
      findMinMaxOuterSlow ops f op zeroIndex A shape axis rest keys Rval Rind
termination_by coords.length
/-!
Julia source: base/reducedim.jl:1032-1080 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function findminmax!(f, op, Rval, Rind, A::AbstractArray{T,N}) where {T,N}
    (isempty(Rval) || isempty(A)) && return Rval, Rind
    check_reducedims(Rval, A)
    for i = 1:N
        axes(Rval, i) == axes(Rind, i) || throw(DimensionMismatch("Find-reduction: outputs must have the same indices"))
    end
    # If we're reducing along dimension 1, for efficiency we can make use of a temporary.
    # Otherwise, keep the result in Rval/Rind so that we traverse A in storage order.
    indsAt, indsRt = safe_tail(axes(A)), safe_tail(axes(Rval))
    keep, Idefault = Broadcast.shapeindexer(indsRt)
    ks = keys(A)
    y = iterate(ks)
    zi = zero(eltype(ks))
    if reducedim1(Rval)
        i1 = first(axes1(Rval))
        for IA in CartesianIndices(indsAt)
            IR = Broadcast.newindex(IA, keep, Idefault)
            @inbounds tmpRv = Rval[i1,IR]
            @inbounds tmpRi = Rind[i1,IR]
            for i in axes(A,1)
                k, kss = y::Tuple
                tmpAv = f(@inbounds(A[i,IA]))
                if tmpRi == zi || op(tmpRv, tmpAv)
                    tmpRv = tmpAv
                    tmpRi = k
                end
                y = iterate(ks, kss)
            end
            @inbounds Rval[i1,IR] = tmpRv
            @inbounds Rind[i1,IR] = tmpRi
        end
    else
        for IA in CartesianIndices(indsAt)
            IR = Broadcast.newindex(IA, keep, Idefault)
            for i in axes(A, 1)
                k, kss = y::Tuple
                tmpAv = f(@inbounds(A[i,IA]))
                @inbounds tmpRv = Rval[i,IR]
                @inbounds tmpRi = Rind[i,IR]
                if tmpRi == zi || op(tmpRv, tmpAv)
                    @inbounds Rval[i,IR] = tmpAv
                    @inbounds Rind[i,IR] = k
                end
                y = iterate(ks, kss)
            end
        end
    end
    Rval, Rind
end
```
-/
def findminmax! {α β : Type} (ops : Operations) (f : ops.Function) (op : ops.Operator)
    (Rval : ops.Array β) (Rind : ops.Array ops.Index) (A : ops.Input α) :
    Result (ops.Array β × ops.Array ops.Index) := do
  if ← ops.isEmptyArray Rval then
    return (Rval, Rind)
  if ← ops.isEmptyInput A then
    return (Rval, Rind)
  let _ ← check_reducedims ops Rval A
  let axesVal ← ops.axesArray Rval
  let axesInd ← ops.axesArray Rind
  if !ops.axesEqual axesVal axesInd then
    throw (.dimensionMismatch "Find-reduction: outputs must have the same indices")
  let axesInput ← ops.axesInput A
  let indsAt := ops.safeTail axesInput
  let indsRt := ops.safeTail axesVal
  let shape ← ops.shapeIndexer indsRt
  let keys ← ops.eachIndexInput A
  let zeroIndex ← ops.indexZero A
  let firstAxis ← ops.axisInputAt A (int 1)
  let axis ← ops.axisIndices firstAxis
  let outer ← ops.cartesianIndices indsAt
  if ← reducedim1 ops Rval then
    let resultFirst ← ops.firstAxis (← ops.axes1 Rval)
    let (Rval, Rind, _) ← findMinMaxOuterFirst ops f op zeroIndex A shape resultFirst
      axis outer keys Rval Rind
    return (Rval, Rind)
  else
    let (Rval, Rind, _) ←
      findMinMaxOuterSlow ops f op zeroIndex A shape axis outer keys Rval Rind
    return (Rval, Rind)

/-!
Julia source: base/reducedim.jl:1091-1094 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function findmin!(rval::AbstractArray, rind::AbstractArray, A::AbstractArray;
                  init::Bool=true)
    findminmax!(identity, isgreater, init && !isempty(A) ? fill!(rval, first(A)) : rval, fill!(rind,zero(eltype(keys(A)))), A)
end
```
-/
def findminInPlace {α : Type} (ops : Operations) (Rval : ops.Array α)
    (Rind : ops.Array ops.Index) (A : ops.Input α) (init : Bool) :
    Result (ops.Array α × ops.Array ops.Index) := do
  let empty ← ops.isEmptyInput A
  let Rval ← if init && !empty then ops.fill Rval (← ops.firstInput A) else pure Rval
  let Rind ← ops.fill Rind (← ops.indexZero A)
  findminmax! ops ops.identity ops.greater Rval Rind A

/-!
Julia source: base/reducedim.jl:1164-1167 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function findmax!(rval::AbstractArray, rind::AbstractArray, A::AbstractArray;
                  init::Bool=true)
    findminmax!(identity, isless, init && !isempty(A) ? fill!(rval, first(A)) : rval, fill!(rind,zero(eltype(keys(A)))), A)
end
```
-/
def findmaxInPlace {α : Type} (ops : Operations) (Rval : ops.Array α)
    (Rind : ops.Array ops.Index) (A : ops.Input α) (init : Bool) :
    Result (ops.Array α × ops.Array ops.Index) := do
  let empty ← ops.isEmptyInput A
  let Rval ← if init && !empty then ops.fill Rval (← ops.firstInput A) else pure Rval
  let Rind ← ops.fill Rind (← ops.indexZero A)
  findminmax! ops ops.identity ops.less Rval Rind A

def findMinMaxInitialType {α γ : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) : Result TypeTag := do
  let T ← promote_union ops (ops.elementType A)
  let T := realtype ops f T
  let value ← ops.applyFunction (F := ops.Function) (α := α) (β := γ) f (← ops.firstInput A)
  if ops.isInstance value T then
    pure T
  else if ops.containsMissing (ops.elementType A) then
    pure (.union ops.missingType (ops.valueType value))
  else
    pure (ops.valueType value)


/-!
Julia source: base/reducedim.jl:1141-1153 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function _findmin(f, A, region::D) where {D}
    ri = reduced_indices0(A, region)
    if isempty(A)
        if prod(map(length, reduced_indices(A, region))) != 0
            throw(ArgumentError("collection slices must be non-empty"))
        end
        similar(A, promote_op(f, eltype(A)), ri), zeros(eltype(keys(A)), ri)
    else
        fA = f(first(A))
        findminmax!(f, isgreater, fill!(similar(A, _findminmax_inittype(f, A), ri), fA),
                    zeros(eltype(keys(A)), ri), A)
    end
end
```
-/
def _findmin {α γ : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (region : ops.Region) :
    Result (FindResult ops.Array ops.Index γ) := do
  let resultAxes ← reduced_indices0_input ops A region
  let reducedAxes ← reduced_indices_input ops A region
  if ← ops.isEmptyInput A then
    if (productAxisLengths ops reducedAxes).val != 0 then
      throw (.julia (.argumentError "collection slices must be non-empty"))
    let values ← ops.similar A (ops.promoteOp (F := ops.Function) f (ops.elementType A)) resultAxes
    let indexType := ops.keysElementType A
    let indices ← ops.similar A indexType resultAxes
    let zeroIndex ← ops.zeroIndexOfType indexType
    let indices ← ops.fill indices zeroIndex
    return ⟨values, indices⟩
  let first ← ops.firstInput A
  let firstMapped ← ops.applyFunction (F := ops.Function) (α := α) (β := γ) f first
  let valueType ← findMinMaxInitialType (γ := γ) ops f A
  let values ← ops.similar A valueType resultAxes
  let values ← ops.fill values firstMapped
  let indexType := ops.keysElementType A
  let indices ← ops.similar A indexType resultAxes
  let zeroIndex ← ops.zeroIndexOfType indexType
  let indices ← ops.fill indices zeroIndex
  let (values, indices) ← findminmax! ops f ops.greater values indices A
  return ⟨values, indices⟩

/-!
Julia source: base/reducedim.jl:1139-1139 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
findmin(f, A::AbstractArray; dims::D=:) where {D} = _findmin(f, A, dims)
```
-/
def findmin_function {α γ : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (dims : ops.Region) :
    Result (FindResult ops.Array ops.Index γ) :=
  _findmin ops f A dims

/-!
Julia source: base/reducedim.jl:1117-1117 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
_findmin(A, dims::D) where {D} = _findmin(identity, A, dims)
```
-/
def _findmin_identity {α : Type} (ops : Operations) (A : ops.Input α)
    (dims : ops.Region) : Result (FindResult ops.Array ops.Index α) :=
  _findmin ops ops.identity A dims

/-!
Julia source: base/reducedim.jl:1116-1116 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
findmin(A::AbstractArray; dims::D=:) where {D} = _findmin(A, dims)
```
-/
def findmin {α : Type} (ops : Operations) (A : ops.Input α) (dims : ops.Region) :
    Result (FindResult ops.Array ops.Index α) :=
  _findmin_identity ops A dims
/-!
Julia source: base/reducedim.jl:1214-1226 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function _findmax(f, A, region::D) where {D}
    ri = reduced_indices0(A, region)
    if isempty(A)
        if prod(map(length, reduced_indices(A, region))) != 0
            throw(ArgumentError("collection slices must be non-empty"))
        end
        similar(A, promote_op(f, eltype(A)), ri), zeros(eltype(keys(A)), ri)
    else
        fA = f(first(A))
        findminmax!(f, isless, fill!(similar(A, _findminmax_inittype(f, A), ri), fA),
                    zeros(eltype(keys(A)), ri), A)
    end
end
```
-/
def _findmax {α γ : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (region : ops.Region) :
    Result (FindResult ops.Array ops.Index γ) := do
  let resultAxes ← reduced_indices0_input ops A region
  let reducedAxes ← reduced_indices_input ops A region
  if ← ops.isEmptyInput A then
    if (productAxisLengths ops reducedAxes).val != 0 then
      throw (.julia (.argumentError "collection slices must be non-empty"))
    let values ← ops.similar A (ops.promoteOp (F := ops.Function) f (ops.elementType A)) resultAxes
    let indexType := ops.keysElementType A
    let indices ← ops.similar A indexType resultAxes
    let zeroIndex ← ops.zeroIndexOfType indexType
    let indices ← ops.fill indices zeroIndex
    return ⟨values, indices⟩
  let first ← ops.firstInput A
  let firstMapped ← ops.applyFunction (F := ops.Function) (α := α) (β := γ) f first
  let valueType ← findMinMaxInitialType (γ := γ) ops f A
  let values ← ops.similar A valueType resultAxes
  let values ← ops.fill values firstMapped
  let indexType := ops.keysElementType A
  let indices ← ops.similar A indexType resultAxes
  let zeroIndex ← ops.zeroIndexOfType indexType
  let indices ← ops.fill indices zeroIndex
  let (values, indices) ← findminmax! ops f ops.less values indices A
  return ⟨values, indices⟩

/-!
Julia source: base/reducedim.jl:1190-1190 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
_findmax(A, dims::D) where {D} = _findmax(identity, A, dims)
```
-/
def _findmax_identity {α : Type} (ops : Operations) (A : ops.Input α)
    (dims : ops.Region) : Result (FindResult ops.Array ops.Index α) :=
  _findmax ops ops.identity A dims

/-!
Julia source: base/reducedim.jl:1189-1189 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
findmax(A::AbstractArray; dims::D=:) where {D} = _findmax(A, dims)
```
-/
def findmax {α : Type} (ops : Operations) (A : ops.Input α) (dims : ops.Region) :
    Result (FindResult ops.Array ops.Index α) :=
  _findmax_identity ops A dims

/-!
Julia source: base/reducedim.jl:1212-1212 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
findmax(f, A::AbstractArray; dims::D=:) where {D} = _findmax(f, A, dims)
```
-/
def findmax_function {α γ : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) (dims : ops.Region) :
    Result (FindResult ops.Array ops.Index γ) :=
  _findmax ops f A dims

/-!
Julia source: base/reducedim.jl:1228-1236 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function _findminmax_inittype(f, A::AbstractArray)
    T = _realtype(f, promote_union(eltype(A)))
    v0 = f(first(A))
    # First conditional: T is >: typeof(v0), so return it
    # Second conditional: handle missing specifically, as most often, f(missing) = missing;
    # certainly, some predicate functions return Bool, but not all.
    # Else, return the type of the transformation.
    return v0 isa T ? T : Missing <: eltype(A) ? Union{Missing, typeof(v0)} : typeof(v0)
end
```
-/
def _findminmax_inittype {α γ : Type} (ops : Operations) (f : ops.Function)
    (A : ops.Input α) : Result TypeTag :=
  findMinMaxInitialType (γ := γ) ops f A

/-!
Julia source: base/reducedim.jl:1263-1263 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
argmin(A::AbstractArray; dims::D=:) where {D} = findmin(A; dims=dims)[2]
```
-/
def argmin {α : Type} (ops : Operations) (A : ops.Input α) (dims : ops.Region) :
    Result (ops.Array ops.Index) := do
  let result ← findmin ops A dims
  pure result.indices

/-!
Julia source: base/reducedim.jl:1288-1288 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
argmax(A::AbstractArray; dims::D=:) where {D} = findmax(A; dims=dims)[2]
```
-/
def argmax {α : Type} (ops : Operations) (A : ops.Input α) (dims : ops.Region) :
    Result (ops.Array ops.Index) := do
  let result ← findmax ops A dims
  pure result.indices
end JuliaLean.base.reducedim

namespace JuliaLean.Reduce

namespace Ty

/-- `promote_union(T)`, `base/reducedim.jl:59-60`. -/
def promoteUnion : Ty → Ty
  | .union a b => promote (promoteUnion a) (promoteUnion b)
  | t => t

end Ty

variable {α β γ : Type}

/-- `_mapreduce_dim(f, op, nt, A, ::Colon)` with an `init`, `base/reducedim.jl:333-343`:
`v = op(nt, f(y[1]))`, then `v = op(v, f(x))` for the rest. -/
def mapreduceInit (f : α → β) (op : γ → β → γ) (init : γ) (A : List α) : γ :=
  A.foldl (fun v x => op v (f x)) init

end JuliaLean.Reduce

namespace JuliaLean.Reduce.Vec

/-- `sum(v; init)`: `_mapreduce_dim(identity, add_sum, init, v, :)`, a left fold. -/
def sumInit (init : Val) (v : List Val) : Val := mapreduceInit id Val.addSum init v

/-- `prod(v; init)`. -/
def prodInit (init : Val) (v : List Val) : Val := mapreduceInit id Val.mulProd init v

/-- `maximum(v; init)`: a left fold of `max` from `init`. -/
def maximumInit (init : Val) (v : List Val) : Val := mapreduceInit id Val.vmax init v

end JuliaLean.Reduce.Vec
/-!
Reductions and accumulations over a dimension of a matrix, `base/reducedim.jl` and
`base/accumulate.jl`.

A matrix is `Mat α`: `m` rows, `n` columns, entries in column-major order
(`data.length = m * n`), entry `(i, j)` (0-based) at position `i + m * j`. A
vector is the `m × 1` case where Julia's code is the same. `dims = d` is a
single positive integer; `d ≥ 3` reduces over a trailing singleton dimension.
Result arrays are `Arr`: an element type, a shape and column-major entries.
Every `setindex!` into a result converts to its element type (`Ty.convert`).
-/

open JuliaLean.Float
namespace JuliaLean.Reduce

/-- A column-major `m × n` matrix. -/
structure Mat (α : Type) where
  m : Nat
  n : Nat
  data : List α
  deriving DecidableEq

/-- A result array: element type, shape, column-major entries. -/
structure Arr where
  ty : Ty
  m : Nat
  n : Nat
  data : List Val
  deriving DecidableEq

namespace Mat
variable {α : Type}

/-- Column `j` (0-based). -/
def col (A : Mat α) (j : Nat) : List α := (A.data.drop (A.m * j)).take A.m

/-- Row `i` (0-based). -/
def row [Inhabited α] (A : Mat α) (i : Nat) : List α :=
  (List.range A.n).map fun j => A.data.getD (i + A.m * j) default

/-- Well-formed: `length(data) == m * n`. -/
def WF (A : Mat α) : Prop := A.data.length = A.m * A.n

end Mat

/-- `size(reduced_indices(A, d))`, `base/reducedim.jl:20-23`: dimension `d` becomes 1. -/
def reducedShape (m n d : Nat) : Nat × Nat :=
  if d = 1 then (1, n) else if d = 2 then (m, 1) else (m, n)

/-- `size(reduced_indices0(A, d))`, `base/reducedim.jl:25-28`: dimension `d` becomes 1
unless it is empty. -/
def reducedShape0 (m n d : Nat) : Nat × Nat :=
  if d = 1 then (if m = 0 then 0 else 1, n) else if d = 2 then (m, if n = 0 then 0 else 1)
  else (m, n)

/-- `check_reducedims(R, A)`, `base/reducedim.jl:205-234`, for `R` of `reducedShape m n d`:
the length of the leading reduced block, or 0 when a non-reduced dimension precedes a
reduced one. -/
def lsiz (m n d : Nat) : Nat :=
  if d = 1 then (if m > 1 then m else 1)
  else if d = 2 then (if m = 1 then (if n > 1 then n else 1) else if n > 1 then 0 else 1)
  else 1

/-- `reducedim_initarray(A, region, init, R)`, `base/reducedim.jl:52-53`: `fill!` of an
array of element type `ty` and the reduced shape; `fill!` converts `init` once. -/
def initArray (ty : Ty) (m n d : Nat) (init : Val) : R Arr := do
  let v ← ty.convert init
  let (rm, rn) := reducedShape m n d
  pure { ty, m := rm, n := rn, data := List.replicate (rm * rn) v }

/-- `R[k] = v` (linear index `k`, 0-based), converting to the element type. -/
def Arr.store (Rr : Arr) (k : Nat) (v : Val) : R Arr := do
  let w ← Rr.ty.convert v
  pure { Rr with data := Rr.data.set k w }

/-- `R[k]`. -/
def Arr.get (Rr : Arr) (k : Nat) : Val := Rr.data.getD k .missing

/-- Lift of a throwing `op` to thrown-or-returned arguments, evaluating left first. -/
def liftOp (op : Val → Val → R Val) (a b : R Val) : R Val := do
  let x ← a
  let y ← b
  op x y

/-- `_mapreducedim!(f, op, R, A)`, `base/reducedim.jl:256-293`. `blk` is
`pairwise_blocksize(f, op)`. -/
def mapreducedim (f : Val → R Val) (op : Val → Val → R Val) (blk : Nat) (Rr : Arr)
    (A : Mat Val) (d : Nat) : R Arr :=
  if A.m * A.n = 0 then .ok Rr
  else
    let ls := lsiz A.m A.n d
    if ls > 16 then
      (List.range Rr.data.length).foldlM (fun Rr k => do
        let blockv ← match A.data.drop (k * ls) with
          | [] => f .missing
          | a :: rest => mrImpl f (liftOp op) f blk a (rest.take (ls - 1))
        let r ← op (Rr.get k) blockv
        Rr.store k r) Rr
    else if Rr.m = 1 then
      (List.range A.n).foldlM (fun Rr j => do
        let jr := if Rr.n = 1 then 0 else j
        let r ← (A.col j).foldlM (fun r a => do op r (← f a)) (Rr.get jr)
        Rr.store jr r) Rr
    else
      (List.range A.n).foldlM (fun Rr j => do
        let jr := if Rr.n = 1 then 0 else j
        (List.range A.m).foldlM (fun Rr i => do
          let k := i + Rr.m * jr
          let a := A.data.getD (i + A.m * j) .missing
          let v ← op (Rr.get k) (← f a)
          Rr.store k v) Rr) Rr

/-- `view(A, ri...)` for the reduced indices `ri`, `base/reducedim.jl:98`: the first row
(`d = 1`), the first column (`d = 2`), or the whole array. -/
def firstSlice (A : Mat Val) (d : Nat) : List Val :=
  if d = 1 then (if A.m = 0 then [] else A.row 0)
  else if d = 2 then (if A.n = 0 then [] else A.col 0)
  else A.data

/-- `reducedim_init(f, op::typeof(min|max), A, region)`, `base/reducedim.jl:88-129`.
`isMax` selects `max` (`f2 = min`, `initval = -Inf`, `typemin`); `eltype` is
`eltype(A)` and `realty` is `_realtype(f, promote_union(eltype(A)))`. An empty first slice
returns `map(f, A1)`, an empty array whose inferred element type is recorded as `eltype`
(Julia infers `Real` for `Union{Int, Float64}`, which `Ty` does not represent). -/
def initMinMax (f : Val → R Val) (isMax : Bool) (eltype realty : Ty) (A : Mat Val) (d : Nat) :
    R Arr := do
  let (rm, rn) := reducedShape A.m A.n d
  if (d = 1 ∧ A.m = 0) ∨ (d = 2 ∧ A.n = 0) then .error .argumentError
  else
    let A1 := firstSlice A d
    if A1 = [] then pure { ty := eltype, m := rm, n := rn, data := [] }
    else
      let f2 := if isMax then Val.vmin else Val.vmax
      let v0 ← foldView f f2 A1
      let tr := if realty.isa v0 then realty else v0.typeOf
      let v0 ← if v0.isnan then
          pure (Val.f64 (F64.inf isMax))
        else if v0.isunordered then
          let tnm := tr.nonmissing
          if tnm.bitIntFloat then (if isMax then tnm.typemin else tnm.typemax)
          else if !(A1.all Val.isunordered) then foldView f f2 (A1.filter fun x => !x.isunordered)
          else pure v0
        else pure v0
      let tr := if realty.isa v0 then realty else v0.typeOf
      initArray tr A.m A.n d v0

/-- `zero(x)` of a value. -/
def zeroOf : Val → Val
  | .int t _ => .int t (JInt.lit t 0)
  | .f64 _ => .f64 F64.zero
  | .bool _ => .bool false
  | .missing => .missing

/-- `one(x)` of a value. -/
def oneOf : Val → Val
  | .int t _ => .int t (JInt.lit t 1)
  | .f64 _ => .f64 F64.one
  | .bool _ => .bool true
  | .missing => .missing

/-- `reducedim_init(f, op::Union{typeof(+), typeof(add_sum)}, A, region)` and the `*`/
`mul_prod` analogue, `base/reducedim.jl:68-85, 184-198`. For an array with a concrete
`BitInteger` or `Float64` element type `T` the specialised method computes
`z = fv(f(fv(T)))` and fills with `op(z, z)` of its own type; otherwise
`_reducedim_init` uses `T = promote_union(eltype(A))`, `x = f(zero(T))`,
`z = op(fv(x), fv(x))` and the element type `z isa T ? T : typeof(z)`. `fv` is `zero`
(sum) or `one` (prod) of a value. The branch for element types without `zero(T)`
(`z = fv(fop(f, A))`) is not modelled and returns `methodError`. -/
def initSumProd (f : Val → R Val) (op : Val → Val → Val) (fv : Val → Val) (eltype : Ty)
    (A : Mat Val) (d : Nat) : R Arr :=
  match eltype with
  | .int _ | .f64 =>
    match Ty.zero eltype with
    | some z0 => do
      let x ← f (fv z0)
      let z := fv x
      let v := op z z
      initArray v.typeOf A.m A.n d v
    | none => .error .methodError
  | _ =>
    let T := eltype.promoteUnion
    match T.zero with
    | some z0 => do
      let x ← f z0
      let z := op (fv x) (fv x)
      let tr := if T.isa z then T else z.typeOf
      initArray tr A.m A.n d z
    | none => .error .methodError

/-- `sum(f, A; dims = d)`: `mapreduce(f, add_sum, A; dims)` with `reducedim_init`,
`base/reducedim.jl:351-352, 1024-1025`. -/
def sumDims (f : Val → R Val) (eltype : Ty) (A : Mat Val) (d : Nat) : R Arr := do
  let Rr ← initSumProd f Val.addSum zeroOf eltype A d
  mapreducedim f (fun x y => .ok (Val.addSum x y)) 1024 Rr A d

/-- `prod(f, A; dims = d)`. -/
def prodDims (f : Val → R Val) (eltype : Ty) (A : Mat Val) (d : Nat) : R Arr := do
  let Rr ← initSumProd f Val.mulProd oneOf eltype A d
  mapreducedim f (fun x y => .ok (Val.mulProd x y)) 1024 Rr A d

/-- `mapreduce(f, op, A; dims = d, init)`, `base/reducedim.jl:348-349`: the result array
has element type `typeof(init)`. -/
def mapreduceDimsInit (f : Val → R Val) (op : Val → Val → R Val) (blk : Nat) (init : Val)
    (A : Mat Val) (d : Nat) : R Arr := do
  let Rr ← initArray init.typeOf A.m A.n d init
  mapreducedim f op blk Rr A d

/-- `maximum(f, A; dims = d)` (`isMax`) or `minimum(f, A; dims = d)`. -/
def maxminDims (f : Val → R Val) (isMax : Bool) (eltype : Ty) (A : Mat Val) (d : Nat) :
    R Arr := do
  let Rr ← initMinMax f isMax eltype eltype.promoteUnion A d
  let op := if isMax then Val.vmax else Val.vmin
  mapreducedim f (fun x y => .ok (op x y)) 1024 Rr A d

/-- `maximum(abs, A; dims = d)`: `reducedim_init(f::Union{typeof(abs),typeof(abs2)},
op::typeof(max), A::AbstractArray{T}, region)`, `base/reducedim.jl:172-173`, fills with
`zero(f(zero(T)))` of element type `_realtype(f, T) = T` for real `T`. -/
def maxAbsDims (eltype : Ty) (A : Mat Val) (d : Nat) : R Arr := do
  let z ← match eltype.zero with
    | some z0 => pure (zeroOf (Val.vabs z0))
    | none => .error .methodError
  let Rr ← initArray eltype A.m A.n d z
  mapreducedim (fun x => .ok (Val.vabs x)) (fun x y => .ok (Val.vmax x y)) 1024 Rr A d

/-- `any(f, A; dims = d)`: `mapreduce(f, or_any, A; dims)` with `reducedim_init` filling
`false` into a `Bool` array, `base/reducedim.jl:176, 1008, 1025`. -/
def anyDims (f : Val → Val) (A : Mat Val) (d : Nat) : R Arr := do
  let Rr ← initArray .bool A.m A.n d (.bool false)
  mapreducedim (fun x => .ok (f x)) Val.orAny 1024 Rr A d

/-- `all(f, A; dims = d)`, with `and_all` and `true`. -/
def allDims (f : Val → Val) (A : Mat Val) (d : Nat) : R Arr := do
  let Rr ← initArray .bool A.m A.n d (.bool true)
  mapreducedim (fun x => .ok (f x)) Val.andAll 1024 Rr A d

/-- `count(f, A; dims = d, init)`, `base/reducedim.jl:426-429`:
`mapreduce(_bool(f), add_sum, A; dims, init)`. -/
def countDims (f : Val → Val) (init : Val) (A : Mat Val) (d : Nat) : R Arr :=
  mapreduceDimsInit (boolf f) (fun x y => .ok (Val.addSum x y)) 1024 init A d

/-! ### `findmax`, `findmin` with `dims` -/

/-- A `findmax` result: the value array and the `CartesianIndex` array (1-based
`(row, column)`, `(0, 0)` for `zero(CartesianIndex{2})`). -/
structure FindRes where
  vals : Arr
  idx : List (Nat × Nat)
  deriving DecidableEq

/-- `findminmax!(f, op, Rval, Rind, A)`, `base/reducedim.jl:1032-1080`; `op` is `isless`
(findmax) or `isgreater` (findmin). -/
def findminmax (f : Val → Val) (op : Val → Val → Bool) (Rv : Arr) (Ri : List (Nat × Nat))
    (A : Mat Val) : R FindRes :=
  if Rv.data.length = 0 ∨ A.m * A.n = 0 then .ok ⟨Rv, Ri⟩
  else if Rv.m = 1 then
    (List.range A.n).foldlM (fun (st : FindRes) j => do
      let jr := if st.vals.n = 1 then 0 else j
      let (tv, ti) := (List.range A.m).foldl (fun (acc : Val × (Nat × Nat)) i =>
          let av := f (A.data.getD (i + A.m * j) .missing)
          if acc.2 = (0, 0) ∨ op acc.1 av then (av, (i + 1, j + 1)) else acc)
        (st.vals.get jr, st.idx.getD jr (0, 0))
      let vals ← st.vals.store jr tv
      pure ⟨vals, st.idx.set jr ti⟩) ⟨Rv, Ri⟩
  else
    (List.range A.n).foldlM (fun (st : FindRes) j => do
      let jr := if st.vals.n = 1 then 0 else j
      (List.range A.m).foldlM (fun (st : FindRes) i => do
        let k := i + st.vals.m * jr
        let av := f (A.data.getD (i + A.m * j) .missing)
        if st.idx.getD k (0, 0) = (0, 0) ∨ op (st.vals.get k) av then
          let vals ← st.vals.store k av
          pure ⟨vals, st.idx.set k (i + 1, j + 1)⟩
        else pure st) st) ⟨Rv, Ri⟩

/-- `_findminmax_inittype(f, A)`, `base/reducedim.jl:1228-1236`. -/
def findInitType (eltype : Ty) (v0 : Val) : Ty :=
  let T := eltype.promoteUnion
  if T.isa v0 then T
  else if Ty.isa .missing eltype then .union v0.typeOf .missing else v0.typeOf

/-- `_findmax(f, A, region)` (`isMax`, op `isless`) and `_findmin` (op `isgreater`),
`base/reducedim.jl:1141-1153, 1214-1226`. -/
def findDims (f : Val → Val) (isMax : Bool) (eltype : Ty) (A : Mat Val) (d : Nat) :
    R FindRes :=
  let (r0m, r0n) := reducedShape0 A.m A.n d
  if A.m * A.n = 0 then
    let (rm, rn) := reducedShape A.m A.n d
    if rm * rn ≠ 0 then .error .argumentError
    else .ok ⟨{ ty := eltype, m := r0m, n := r0n, data := [] }, []⟩
  else do
    let fA := f (A.data.getD 0 .missing)
    let Rv ← initArrayShape (findInitType eltype fA) r0m r0n fA
    let op : Val → Val → Bool := if isMax then Val.visless
      else fun x y => if x.isunordered || y.isunordered then Val.visless x y else Val.visless y x
    findminmax f op Rv (List.replicate (r0m * r0n) (0, 0)) A
where
  /-- `fill!(similar(A, T, ri), v)`. -/
  initArrayShape (ty : Ty) (rm rn : Nat) (v : Val) : R Arr := do
    let w ← ty.convert v
    pure { ty, m := rm, n := rn, data := List.replicate (rm * rn) w }

end JuliaLean.Reduce


namespace JuliaLean.ReduceCov.Dims

/-- `_check_valid_region`, `base/reducedim.jl:30-35`, for one integer
dimension. The source converts to `Int` before comparing with one. -/
def checkValidRegion (d : Int) : RJ Unit :=
  match JInt.convert (IntTy.i64.name) .i64 d with
  | .error _ => .error (.jl (.inexactError "convert"))
  | .ok i => if i.val < 1 then .error (argErr s!"region dimension(s) must be ≥ 1, got {d}") else .ok ()

/-- The effective scalar behavior of `findmax!` at `base/reducedim.jl:1164-1167`:
`rind` is filled with zero, so the first input replaces `rval` even with
`init=false`; the remaining inputs are compared normally. -/
def findMaxInplace (_init : Bool) (old : Int) : List Int → Int
  | [] => old
  | x :: xs => xs.foldl max x

/-- The symmetric `findmin!` wrapper, `base/reducedim.jl:1091-1094`. -/
def findMinInplace (_init : Bool) (old : Int) : List Int → Int
  | [] => old
  | x :: xs => xs.foldl min x

/-- `initarray!` for min, max and extrema, `base/reducedim.jl:45-46`, calls
`mapfirst!`; its first-slice read throws `BoundsError` for an empty reduced axis. -/
def initExtremaInplace (init : Bool) (src : List Int) : RJ Unit :=
  if !init then .ok ()
  else match src with
    | [] => .error boundsErr
    | _ :: _ => .ok ()

/-- `mapfirst!` as reached by extrema initialization, `base/reducedim.jl:241-245`. -/
def mapfirstForInit (src : List Int) : RJ Unit := initExtremaInplace true src

/-- The generated in-place min/max/extrema wrapper, `base/reducedim.jl:1020-1021`. -/
def inplaceExtrema (init : Bool) (src : List Int) : RJ Unit :=
  if init then mapfirstForInit src else .ok ()

end JuliaLean.ReduceCov.Dims


/-! Method-specific models for `base/reducedim.jl` on master `bbfa0ce4150`. -/

namespace JuliaLean.ReduceCov.ReducedimRows

open JuliaLean.Reduce
open JuliaLean.ReduceCov

/-! Reduced axes, lines 6-35. -/

def m6 (one : α → α) (T : α) : α := one T
def m7 (first : α → β) (singleton : α → β → α) (i : α) : α := singleton i (first i)
def m8 (α : Type) : RJ α := .error (argErr "No method is implemented for reducing index range")
def m15 (axes : α → β) (reduced : β → γ → δ) (a : α) (region : γ) : δ := reduced (axes a) region
def m18 (axes : α → β) (reduced : β → γ → δ) (a : α) (region : γ) : δ := reduced (axes a) region
def m20 (check : List Int → RJ Unit) (reduceIndex : α → α) (axes : List α)
    (region : List Int) : RJ (List α) := do
  check region
  pure (axes.zipIdx 1 |>.map fun p => if p.2 ∈ region then reduceIndex p.1 else p.1)
def m25 (check : List Int → RJ Unit) (reduceIndex : α → α) (empty : α → Bool)
    (axes : List α) (region : List Int) : RJ (List α) := do
  check region
  pure (axes.zipIdx 1 |>.map fun p => if p.2 ∈ region && !empty p.1 then reduceIndex p.1 else p.1)

/-! Initialization, lines 42-203. -/

def m42 (fill : List α → α → List α) (identity : α) (init : Bool) (a : List α) : List α :=
  if init then fill a identity else a
def m45 (init : Bool) (src : List Int) : RJ Unit := Dims.initExtremaInplace init src
def m49 (fill : List α → α → List α) (identity : α) (init : Bool) (a : List α) : List α :=
  if init then fill a identity else a
def m52 (similar : α → β → List Int → γ) (fill : γ → δ → ε)
    (indices : α → ζ → List Int) (A : α) (region : ζ) (init : δ) (R : β) : ε :=
  fill (similar A R (indices A region)) init
def m53 (call : α → β → γ → τ → δ) (A : α) (region : β) (init : γ) (T : τ) : δ := call A region init T
def m59 (promote : α → α → α) (a b : α) : α := promote a b
def m60 (T : α) : α := T
def m62 (real : α) : α := real
def m63 (T : α) : α := T
def m64 (T : α) : α := T
def m65 (realtype : α → β) (T : α) : β := realtype T
def m66 (T : α) : α := T
def m68 (call : α → β → γ → δ → ε → ζ → η) (f : α) (op : β) (A : ε) (region : ζ) : γ → δ → η :=
  fun zero sum => call f op zero sum A region
def m71 (call : α → β → γ → δ → ε → ζ → η) (f : α) (op : β) (A : ε) (region : ζ) : γ → δ → η :=
  fun one prod => call f op one prod A region
def m74 (impl : α → β → γ → δ → ε) (f : α) (op : β) (A : γ) (region : δ) : ε :=
  impl f op A region
def m89 (f : Val → R Val) (isMax : Bool) (eltype realty : Ty)
    (A : JuliaLean.Reduce.Mat Val) (d : Nat) :=
  JuliaLean.Reduce.initMinMax f isMax eltype realty A d
def m131 (call : α → β → γ → δ → ε) (f : α) (op : β) (A : γ) (region : δ) : ε := call f op A region
def m172 (call : α → β → γ → δ → ε) (A : α) (region : β) (zero : γ) (R : δ) : ε := call A region zero R
def m175 (call : α → β → Bool → γ) (A : α) (region : β) : γ := call A region true
def m176 (call : α → β → Bool → γ) (A : α) (region : β) : γ := call A region false
def m179 := @m175
def m180 := @m176
def m190 (call : α → β → γ → δ) (A : α) (region : β) (z : γ) : δ := call A region z
def m194 := @m190
def m202 (style : α → Bool) (a : α) : Bool := style a
def m203 (_ : α) : Bool := true

/-! Reduction kernels and first-slice helpers, lines 205-358. -/

def m205 (shape : List Nat) (reduced : List Nat) : Nat :=
  JuliaLean.Reduce.lsiz (shape.getD 0 0) (shape.getD 1 0)
    (if reduced.getD 0 0 = 1 then 1 else if reduced.getD 1 0 = 1 then 2 else 0)
def m239 (mapfirst : (α → α) → List α → List α → List α) (R A : List α) : List α := mapfirst id R A
def m241 (check : List α → List α → Unit) (slice : List α → List α → List α)
    (map : (α → β) → List β → List α → List β) (f : α → β) (R : List β) (A : List α) : List β :=
  let _ := check [] A
  map f R (slice [] A)
def m248 : List α := []
def m249 : List α := []
def m250 (firstSlice : α → β) : List α → List β
  | [] => []
  | x :: xs => firstSlice x :: m250 firstSlice xs
def m251 (firstSlice : α → α) : List α → List α → List α
  | _, [] => []
  | [], a :: as => firstSlice a :: m251 firstSlice [] as
  | r :: rs, a :: as => (if true then firstSlice a else r) :: m251 firstSlice rs as
def m252 (one : α) (_i : α) : α := one
def m253 (firstSlice : α → α) (i : α) : α := firstSlice i
def m254 (slice : α → α) (i : α) : α := slice i
def m295 (kernel : α → β → γ → δ → ε) (f : α) (op : β) (R : γ) (A : δ) : ε := kernel f op R A
def m298 (mapreduce : (α → α) → β → γ → δ → ε) (op : β) (R : γ) (A : δ) : ε := mapreduce id op R A
def m328 (route : α → β → γ → δ → ε) (f : α) (op : β) (A : γ) (dims : δ) : ε := route f op A dims
def m330 (map : α → List β → γ) (reduce : δ → γ → ε) (f : α) (op : δ) (arrays : List β) : ε := reduce op (map f arrays)
def m333 (f : α → β) (op : γ → β → γ) (init : γ) (A : List α) : γ := A.foldl (fun v x => op v (f x)) init
def m345 (route : α → β → γ → δ) (f : α) (op : β) (A : γ) : δ := route f op A
def m348 (init : α → β → γ) (kernel : δ → ε → γ → α → ζ)
    (A : α) (dims : β) (nt : γ) (f : δ) (op : ε) : ζ := kernel f op (init A dims) A
def m351 (init : δ → ε → α → β → γ) (kernel : δ → ε → γ → α → ζ)
    (f : δ) (op : ε) (A : α) (dims : β) : ζ := kernel f op (init f op A dims) A
def m354 (parent : α → β) (route : γ → δ → ε → β → ζ) (f : γ) (op : δ) (nt : ε) (R : α) : ζ :=
  route f op nt (parent R)
def m357 := @m354

/-! Count and generated reduction wrappers, lines 392-1025. -/

def call2 (f : α → β → γ) (a : α) (b : β) := f a b
def call3 (f : α → β → γ → δ) (a : α) (b : β) (c : γ) := f a b c
def call4 (f : α → β → γ → δ → ε) (a : α) (b : β) (c : γ) (d : δ) := f a b c d
def m392 := @call2
def m425 := @call3
def m426 := @call4
def m428 := @call3
def m429 := @call4
def m459 := @call3
def m460 := @call4
def m996 := @call3
def m997 := @call4
def m1000 := @call3
def m1001 := @call4
def m1003 := @call2
def m1007 := @call2
def m1008 := @call3
def m1009 := @call2
def m1010 := @call3
def m1020 (mapreduce : α → β → γ → δ → ε) (initarray : γ → α → β → Bool → δ → γ)
    (f : α) (op : β) (r : γ) (A : δ) (init : Bool) : ε := mapreduce f op (initarray r f op init A) A
def m1022 := @call3
def m1024 := @call3
def m1025 := @call4

/-! Find-min/max routes, lines 1091-1238. -/

def m1116 := @call2
def m1117 := @call2
def m1139 := @call3
def m1141 (empty : Bool) (emptySlices : Bool) (emptyResult : α) (nonemptyResult : α) : RJ α :=
  if empty then if emptySlices then .error (argErr "collection slices must be non-empty") else .ok emptyResult
  else .ok nonemptyResult
def m1189 := @call2
def m1190 := @call2
def m1212 := @call3
def m1214 := @m1141
def m1228 (isSuper : α → β → Bool) (hasMissing : Bool) (unionMissing : β → α)
    (T : α) (v0 : β) : α := if isSuper T v0 then T else if hasMissing then unionMissing v0 else unionMissing v0
def m1238 (axisLength : α → Nat) (R : α) : Bool := axisLength R = 1

end JuliaLean.ReduceCov.ReducedimRows
