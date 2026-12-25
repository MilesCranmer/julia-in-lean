import JuliaLean.Core
import JuliaLean.Reasonable
import JuliaLean.Reasonable.Array

/-!
# Refuted contracts: Arrays, Collections, and LinearAlgebra

Source-faithful Lean 4 models and formal refutations (full and reasonable-input tiers)
for ordinary 1-based Julia Base / stdlib bugs against pinned Julia master
`f755f49a9e41380d7da126b3c1db9fe7f83dd027`.
-/

namespace JuliaLean.Proofs.Bugs.ArraysAndCollections

open JuliaLean JuliaLean.Reasonable

/-!
## 1. `cumsum!`: `_cumsum!` on `AbstractVector` with `dims > 1` skips shape validation

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `base/accumulate.jl:44-52`: `cumsum!(B, A; dims::Integer)` delegates to
  `accumulate!(add_sum, B, A, dims=dims)`.
- `base/accumulate.jl:54-67`: `cumsum!(out::AbstractArray, v::AbstractVector; dims::Integer=1)`
  dispatches to `_cumsum!`, which executes `copyto!(out, v)` whenever `dim != 1`,
  skipping the `axes(B) == axes(A)` check enforced by `_accumulate!`
  (`base/accumulate.jl:374-379`) and `accumulate_pairwise!` (`base/accumulate.jl:25-29`).
- Note: PR JuliaLang/julia#64350 later added `dims > 0` validation at `base/accumulate.jl:55`,
  but did not add the `axes(out) == axes(v)` check for `dims > 1`.
-/
namespace CumsumVectorDimsShape

/-- A 1-based dense `Array{Int}` modelled by its dimension lengths (`shape`) and flat
column-major storage (`data`, with `data.length = shapeTotalLength shape`). -/
structure DenseIntArray where
  shape : List Int
  data : List Int
  deriving DecidableEq, Repr

/-- Outcome of an in-place cumulative sum into `out`. -/
inductive CumsumOutcome where
  | ok (result : DenseIntArray)
  | dimensionMismatch (msg : String)
  | argumentError (msg : String)
  | boundsError (msg : String)
  deriving DecidableEq, Repr

/-- Exact prefix sums of a list of integers (`accumulate!(+, out, v)` along dim 1). -/
def prefixSumsAux (acc : Int) : List Int → List Int
  | [] => []
  | x :: xs =>
      let acc' := acc + x
      acc' :: prefixSumsAux acc' xs

def prefixSums (xs : List Int) : List Int :=
  prefixSumsAux 0 xs

-- Source: base/abstractarray.jl:1066-1071 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- Linear `copyto!(dest::AbstractArray, src::AbstractArray)` copies `length(src)` elements
-- into the leading linear positions of `dest`, throwing `BoundsError` if `length(dest) < length(src)`
-- and succeeding without checking `axes(dest) == axes(src)` whenever `length(dest) ≥ length(src)`.
def copytoLinear (dest src : DenseIntArray) : CumsumOutcome :=
  if src.data.length ≤ dest.data.length then
    .ok { shape := dest.shape, data := src.data ++ dest.data.drop src.data.length }
  else
    .boundsError "BoundsError: attempt to access dest at index beyond length"

-- Source: base/accumulate.jl:54-67 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- function cumsum!(out::AbstractArray, v::AbstractVector; dims::Integer=1)
--     # we dispatch on the possibility of numerical stability issues
--     _cumsum!(out, v, dims, ArithmeticStyle(eltype(out)))
-- end
-- function _cumsum!(out::AbstractArray{T}, v, dim, ::ArithmeticStyle) where {T}
--     dim == 1 ? accumulate!(add_sum, out, v) : copyto!(out, v)
-- end
/-- Source-faithful model of `cumsum!(out, v; dims=dim)` for a 1-based `AbstractArray{Int}`
destination `out` and 1-based `Vector{Int}` source `v` (`dim ≥ 1`).
When `dim == 1`, `accumulate!(add_sum, out, v)` checks `LinearIndices` / axes equality
and throws `DimensionMismatch` on mismatch. When `dim != 1`, `_cumsum!` calls
`copyto!(out, v)` directly without validating `axes(out) == axes(v)`. -/
def cumsumBangVector (out v : DenseIntArray) (dim : Int) : CumsumOutcome :=
  if dim == 1 then
    if out.shape == v.shape then
      .ok { shape := out.shape, data := prefixSums v.data }
    else
      .dimensionMismatch "LinearIndices of A and B don't match"
  else
    copytoLinear out v

-- Source: base/accumulate.jl:374-386 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- function _accumulate!(op, B, A, dims::Integer, init::Union{Nothing, Some})
--     dims > 0 || throw(ArgumentError("dims must be a positive integer"))
--     axes(B) == axes(A) || throw(DimensionMismatch("shape of B must match A"))
--     ...
/-- Documented specification matching `accumulate!(add_sum, out, v; dims=dim)` and
`cumprod!(out, v; dims=dim)`: for any positive `dim`, `out` must have the exact same
axes/shape as `v` (throwing `DimensionMismatch` otherwise). When `axes(out) == axes(v)`,
`dim == 1` writes prefix sums and `dim > 1` copies `v`. -/
def cumsumBangSpec (out v : DenseIntArray) (dim : Int) : CumsumOutcome :=
  if dim ≤ 0 then
    .argumentError "dims must be a positive integer"
  else if out.shape != v.shape then
    .dimensionMismatch "shape of B must match A"
  else if dim == 1 then
    .ok { shape := out.shape, data := prefixSums v.data }
  else
    .ok { shape := out.shape, data := v.data }

/-- Public-API contract: for every 1-based array `out`, 1-based vector `v`, and positive
dimension `dim ≥ 1`, `cumsum!(out, v; dims=dim)` agrees with `accumulate!(add_sum, out, v; dims=dim)`
in rejecting mismatched shapes (whether throwing `DimensionMismatch` or succeeding). -/
def CumsumVectorDimsMatchesAccumulate : Prop :=
  ∀ (out v : DenseIntArray) (dim : Int),
    dim ≥ 1 →
    v.shape.length = 1 →
    out.data.length = shapeTotalLength out.shape →
    v.data.length = shapeTotalLength v.shape →
    (match cumsumBangVector out v dim, cumsumBangSpec out v dim with
     | .ok a, .ok b => a = b
     | .dimensionMismatch _, .dimensionMismatch _ => True
     | _, _ => False)

/-- Reasonable-input tier of `CumsumVectorDimsMatchesAccumulate`: both `out` and `v` have
1-based `ReasonableShape`s, `ReasonableInt` entries, and `ReasonableInt dim`. -/
def CumsumVectorDimsMatchesAccumulateReasonable : Prop :=
  ∀ (out v : DenseIntArray) (dim : Int),
    dim ≥ 1 →
    ReasonableInt dim →
    v.shape.length = 1 →
    ReasonableShape out.shape →
    ReasonableShape v.shape →
    out.data.length = shapeTotalLength out.shape →
    v.data.length = shapeTotalLength v.shape →
    (∀ x ∈ out.data, ReasonableInt x) →
    (∀ x ∈ v.data, ReasonableInt x) →
    (match cumsumBangVector out v dim, cumsumBangSpec out v dim with
     | .ok a, .ok b => a = b
     | .dimensionMismatch _, .dimensionMismatch _ => True
     | _, _ => False)

theorem cumsumVectorDimsMatchesAccumulate_weaken :
    CumsumVectorDimsMatchesAccumulate → CumsumVectorDimsMatchesAccumulateReasonable :=
  fun h out v dim hdim _ hvlen _ _ hdl hvl _ _ => h out v dim hdim hvlen hdl hvl

/-- Witness 1: `out = zeros(Int, 2, 2)`, `v = [1, 2, 3]`, `dims = 2`.
`cumsum!(out, v; dims=2)` silently mutates the 2×2 matrix to `[1 3; 2 0]`
(column-major `[1, 2, 3, 0]`) instead of throwing `DimensionMismatch`. -/
def witnessOut2x2 : DenseIntArray := { shape := [2, 2], data := [0, 0, 0, 0] }
def witnessVec3 : DenseIntArray := { shape := [3], data := [1, 2, 3] }

/-- Witness 2: `out = zeros(Int, 5)`, `v = [1, 2, 3]`, `dims = 2`.
`cumsum!(out, v; dims=2)` silently overwrites only the first 3 entries of a 5-element vector
instead of throwing `DimensionMismatch`. -/
def witnessOut5 : DenseIntArray := { shape := [5], data := [0, 0, 0, 0, 0] }

/-- Witness 3: `out = zeros(Int, 2)`, `v = [1, 2, 3]`, `dims = 2`.
`cumsum!(out, v; dims=2)` throws `BoundsError` from `copyto!` instead of `DimensionMismatch`. -/
def witnessOut2 : DenseIntArray := { shape := [2], data := [0, 0] }

theorem cumsum_2x2_dims2_silent_mutation :
    cumsumBangVector witnessOut2x2 witnessVec3 2 =
      .ok { shape := [2, 2], data := [1, 2, 3, 0] } ∧
    cumsumBangSpec witnessOut2x2 witnessVec3 2 =
      .dimensionMismatch "shape of B must match A" := by
  decide

theorem cumsum_vec5_dims2_silent_mutation :
    cumsumBangVector witnessOut5 witnessVec3 2 =
      .ok { shape := [5], data := [1, 2, 3, 0, 0] } ∧
    cumsumBangSpec witnessOut5 witnessVec3 2 =
      .dimensionMismatch "shape of B must match A" := by
  decide

theorem cumsum_vec2_dims2_boundserror :
    cumsumBangVector witnessOut2 witnessVec3 2 =
      .boundsError "BoundsError: attempt to access dest at index beyond length" ∧
    cumsumBangSpec witnessOut2 witnessVec3 2 =
      .dimensionMismatch "shape of B must match A" := by
  decide

theorem cumsumVectorDimsMatchesAccumulate_reasonable_refuted :
    ¬ CumsumVectorDimsMatchesAccumulateReasonable := by
  intro h
  have hBad := h witnessOut2x2 witnessVec3 2
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have ⟨hActual, hSpec⟩ := cumsum_2x2_dims2_silent_mutation
  rw [hActual, hSpec] at hBad
  exact hBad

theorem cumsumVectorDimsMatchesAccumulate_refuted :
    ¬ CumsumVectorDimsMatchesAccumulate :=
  fun h => cumsumVectorDimsMatchesAccumulate_reasonable_refuted
    (cumsumVectorDimsMatchesAccumulate_weaken h)

end CumsumVectorDimsShape

/-!
## 2. `rot180`: 1-arg `similar(A)` breaks `rot180(A)` and `rotl90(A, 2)` on structured matrices

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `base/arraymath.jl:154-162`: `rotl90(A::AbstractMatrix)` allocates `B = similar(A, (ind2, ind1))`.
- `base/arraymath.jl:182-190`: `rotr90(A::AbstractMatrix)` allocates `B = similar(A, (ind2, ind1))`.
- `base/arraymath.jl:209-217`: `rot180(A::AbstractMatrix)` allocates `B = similar(A)` (without axes),
  then writes `B[m-i, n-j] = A[i, j]` for all `i, j`.
- `base/arraymath.jl:252-257`: `rotl90(A, 2)` dispatches to `rot180(A)`.
- `stdlib/LinearAlgebra/src/triangular.jl`: 1-arg `similar(A::UpperTriangular)` returns an
  `UpperTriangular`, whose `setindex!(B, x, i, j)` throws `ArgumentError` whenever `i > j` and
  `x ≠ 0`, whereas `similar(A, (ind1, ind2))` allocates a dense `Matrix`.
-/
namespace Rot180StructuredMatrix

/-- Outcome of rotating a square matrix into a dense or structured output matrix. -/
inductive RotOutcome where
  | ok (rows : List (List Int))
  | argumentError (msg : String)
  deriving DecidableEq, Repr

/-- Read entry `(i, j)` (0-based) of an `n × n` `UpperTriangular` matrix backed by `data`. -/
def upperTriGet (data : List (List Int)) (i j : Nat) : Int :=
  if i ≤ j then (data.getD i []).getD j 0 else 0

/-- Read entry `(i, j)` (0-based) of a dense matrix. -/
def denseGet (data : List (List Int)) (i j : Nat) : Int :=
  (data.getD i []).getD j 0

/-- Dense `Matrix(UpperTriangular(data))` of size `n × n`. -/
def upperTriToDense (n : Nat) (data : List (List Int)) : List (List Int) :=
  (List.range n).map fun i => (List.range n).map fun j => upperTriGet data i j

/-- Set entry `(i, j)` (0-based) in a row-major `n × n` grid. -/
def gridSet (grid : List (List Int)) (i j : Nat) (v : Int) : List (List Int) :=
  grid.set i ((grid.getD i []).set j v)

/-- Output container kinds produced by `similar` on an `UpperTriangular` matrix:
- `similar(A)` (1-arg) returns `.upperTriangular`
- `similar(A, (ind1, ind2))` (2-arg with axes tuple) returns `.dense`. -/
inductive MatrixKind where
  | dense
  | upperTriangular
  deriving DecidableEq, Repr

/-- `setindex!(B, v, i, j)` for 0-based indices `(i, j)` on `.dense` vs `.upperTriangular`.
Matches `stdlib/LinearAlgebra/src/triangular.jl` (`setindex!(A::UpperTriangular, x, i, j)`):
writing a nonzero value below the diagonal (`i > j`) throws `ArgumentError`. -/
def matrixSet (kind : MatrixKind) (grid : List (List Int)) (i j : Nat) (v : Int) :
    Except String (List (List Int)) :=
  match kind with
  | .dense => .ok (gridSet grid i j v)
  | .upperTriangular =>
      if i ≤ j then
        .ok (gridSet grid i j v)
      else if v == 0 then
        .ok grid
      else
        .error "ArgumentError: cannot set index in the lower triangular part of an UpperTriangular matrix to a nonzero value"

def zeroGrid (n : Nat) : List (List Int) :=
  List.replicate n (List.replicate n 0)

/-- Fold over all `(j, i)` pairs in column-major order matching `for j = ind2, i = ind1`. -/
def colMajorPairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun j => (List.range n).map fun i => (i, j)

-- Source: base/arraymath.jl:154-162 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- function rotl90(A::AbstractMatrix)
--     ind1, ind2 = axes(A)
--     B = similar(A, (ind2,ind1))
--     n = first(ind2)+last(ind2)
--     for i=axes(A,1), j=ind2
--         B[n-j,i] = A[i,j]
--     end
--     return B
-- end
/-- Source-faithful model of `rotl90` on an `n × n` `UpperTriangular` (or dense) matrix:
`similar(A, (ind2, ind1))` returns a dense `Matrix`, so all writes succeed. -/
def rotl90From (getFn : Nat → Nat → Int) (n : Nat) : List (List Int) :=
  let init := zeroGrid n
  (colMajorPairs n).foldl
    (fun g p => gridSet g (n - 1 - p.2) p.1 (getFn p.1 p.2))
    init

-- Source: base/arraymath.jl:209-217 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- function rot180(A::AbstractMatrix)
--     B = similar(A)
--     ind1, ind2 = axes(A,1), axes(A,2)
--     m, n = first(ind1)+last(ind1), first(ind2)+last(ind2)
--     for j=ind2, i=ind1
--         B[m-i,n-j] = A[i,j]
--     end
--     return B
-- end
/-- Source-faithful model of `rot180` parameterized by the output container kind chosen by
`similar`: for `UpperTriangular`, 1-arg `similar(A)` returns `.upperTriangular`. -/
def rot180WithKind (outKind : MatrixKind) (getFn : Nat → Nat → Int) (n : Nat) : RotOutcome :=
  let res := (colMajorPairs n).foldlM
    (fun g p => matrixSet outKind g (n - 1 - p.1) (n - 1 - p.2) (getFn p.1 p.2))
    (zeroGrid n)
  match res with
  | .ok g => .ok g
  | .error msg => .argumentError msg

/-- Actual `rot180(UpperTriangular(data))` (uses 1-arg `similar(A)` → `.upperTriangular`). -/
def rot180UpperTri (n : Nat) (data : List (List Int)) : RotOutcome :=
  rot180WithKind .upperTriangular (upperTriGet data) n

/-- Specification: `rot180(A)` equals `rotl90(rotl90(A))` (and `rot180(Matrix(A))`). -/
def rot180SpecUpperTri (n : Nat) (data : List (List Int)) : RotOutcome :=
  let once := rotl90From (upperTriGet data) n
  .ok (rotl90From (denseGet once) n)

/-- Public-API contract: for every 1-based `n × n` `UpperTriangular{Int}` matrix `A`,
`rot180(A)` succeeds and matches `rotl90(rotl90(A))` (equivalently `rot180(Matrix(A))`). -/
def Rot180UpperTriMatchesRotl90Twice : Prop :=
  ∀ (n : Nat) (data : List (List Int)),
    data.length = n →
    (∀ r ∈ data, r.length = n) →
    rot180UpperTri n data = rot180SpecUpperTri n data

/-- Reasonable-input tier of `Rot180UpperTriMatchesRotl90Twice`: 1-based `ReasonableArray`
with `ReasonableInt` entries. -/
def Rot180UpperTriMatchesRotl90TwiceReasonable : Prop :=
  ∀ (n : Nat) (data : List (List Int)),
    data.length = n →
    (∀ r ∈ data, r.length = n) →
    ReasonableArray [(1, Int.ofNat n), (1, Int.ofNat n)] (n * n) →
    (∀ r ∈ data, ∀ x ∈ r, ReasonableInt x) →
    rot180UpperTri n data = rot180SpecUpperTri n data

theorem rot180UpperTriMatchesRotl90Twice_weaken :
    Rot180UpperTriMatchesRotl90Twice → Rot180UpperTriMatchesRotl90TwiceReasonable :=
  fun h n data hl hrl _ _ => h n data hl hrl

/-- Witness: `UpperTriangular([1 2; 0 3])`.
`rotl90(rotl90(A))` returns `[3 0; 2 1]`, while `rot180(A)` throws `ArgumentError`
when writing `A[1, 2] = 2` into `B[2, 1]` of the `UpperTriangular` allocated by `similar(A)`. -/
def witnessUpperTri2x2 : List (List Int) := [[1, 2], [0, 3]]

theorem rot180_upperTri_2x2_fails :
    rot180UpperTri 2 witnessUpperTri2x2 =
      .argumentError "ArgumentError: cannot set index in the lower triangular part of an UpperTriangular matrix to a nonzero value" ∧
    rot180SpecUpperTri 2 witnessUpperTri2x2 = .ok [[3, 0], [2, 1]] ∧
    rot180WithKind .dense (upperTriGet witnessUpperTri2x2) 2 = .ok [[3, 0], [2, 1]] := by
  decide

theorem rot180UpperTriMatchesRotl90Twice_reasonable_refuted :
    ¬ Rot180UpperTriMatchesRotl90TwiceReasonable := by
  intro h
  have hEq := h 2 witnessUpperTri2x2
    (by decide) (by decide) (by decide) (by decide)
  have ⟨hActual, hSpec, _⟩ := rot180_upperTri_2x2_fails
  rw [hActual, hSpec] at hEq
  cases hEq

theorem rot180UpperTriMatchesRotl90Twice_refuted :
    ¬ Rot180UpperTriMatchesRotl90Twice :=
  fun h => rot180UpperTriMatchesRotl90Twice_reasonable_refuted
    (rot180UpperTriMatchesRotl90Twice_weaken h)

end Rot180StructuredMatrix

/-!
## 3. `LinearAlgebra.sqrt`: `sqrt(::UnitUpperTriangular)` and `sqrt(::UnitLowerTriangular)` throw `BoundsError` on `0×0` matrices

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `stdlib/LinearAlgebra/src/triangular.jl:2659-2677`:
  `sqrt(A::UnitUpperTriangular{T}; check=true)` initializes `R = Matrix{t}(I, size(A))`
  and unconditionally indexes `R[1, 1]` at line 2664 (`half = inv(R[1,1]+R[1,1])`),
  throwing `BoundsError` on any `0×0` `UnitUpperTriangular` (and via line 2677, on any
  `0×0` `UnitLowerTriangular`), whereas `sqrt(Matrix(A))` returns a `0×0` matrix.
-/
namespace UnitTriangularEmptySqrt

/-- Exact unreduced rational number `num / den` (`den > 0`) for exact unit-triangular
square-root recursion (every entry of `sqrt(UnitUpperTriangular(B))` is a dyadic rational
when `B` has integer entries). -/
structure QVal where
  num : Int
  den : Nat
  deriving DecidableEq, Repr

def qInt (x : Int) : QVal := { num := x, den := 1 }
def qHalf : QVal := { num := 1, den := 2 }
def qSub (a b : QVal) : QVal :=
  { num := a.num * Int.ofNat b.den - b.num * Int.ofNat a.den, den := a.den * b.den }
def qMul (a b : QVal) : QVal :=
  { num := a.num * b.num, den := a.den * b.den }
def qIsZero (a : QVal) : Bool := a.num == 0

/-- Outcome of `sqrt(A)` on an `n × n` `UnitUpperTriangular` matrix. -/
inductive SqrtOutcome where
  | ok (n : Nat) (entries : List (List QVal))
  | boundsError (msg : String)
  deriving DecidableEq, Repr

/-- `n × n` identity matrix `Matrix{t}(I, (n, n))`. -/
def identityGrid (n : Nat) : List (List QVal) :=
  (List.range n).map fun i => (List.range n).map fun j =>
    if i == j then qInt 1 else qInt 0

def qGridGet (g : List (List QVal)) (i j : Nat) : QVal :=
  (g.getD i []).getD j (qInt 0)

def qGridSet (g : List (List QVal)) (i j : Nat) (v : QVal) : List (List QVal) :=
  g.set i ((g.getD i []).set j v)

/-- Inner Björck–Hammarling loop of `sqrt(::UnitUpperTriangular)` at `triangular.jl:2665-2673`:
for `j = 0..n-1`, for `i = j-1` down to `0`, sets
`R[i, j] = half * (B[i, j] - ∑_{k=i+1}^{j-1} R[i, k] * R[k, j])`. -/
def unitUpperSqrtLoop (n : Nat) (bData : List (List Int)) (half : QVal) : List (List QVal) :=
  (List.range n).foldl (fun R j =>
    let isDesc := (List.range j).reverse
    isDesc.foldl (fun R' i =>
      let bij := qInt ((bData.getD i []).getD j 0)
      let ks := (List.range (j - (i + 1))).map (· + (i + 1))
      let r := ks.foldl (fun acc k => qSub acc (qMul (qGridGet R' i k) (qGridGet R' k j))) bij
      if qIsZero r then R' else qGridSet R' i j (qMul half r)
    ) R
  ) (identityGrid n)

-- Source: stdlib/LinearAlgebra/src/triangular.jl:2659-2675 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- function sqrt(A::UnitUpperTriangular{T}; check=true) where T
--     B = A.data
--     t = typeof(sqrt(zero(T)))
--     R = Matrix{t}(I, size(A))
--     tt = typeof(oneunit(t)*oneunit(t))
--     half = inv(R[1,1]+R[1,1]) # for general, algebraic cases. PR#20214
--     @inbounds for j in axes(B,2)
--         for i in j-1:-1:firstindex(B)
--             r::tt = B[i,j]
--             @simd for k in i+1:j-1
--                 r -= R[i,k]*R[k,j]
--             end
--             iszero(r) || (R[i,j] = half*r)
--         end
--     end
--     return UnitUpperTriangular(R)
-- end
/-- Source-faithful model of `sqrt(UnitUpperTriangular(B))` for an `n × n` matrix `B`:
line 2664 unconditionally reads `R[1, 1]` before entering the column loop, throwing
`BoundsError` when `n = 0`. -/
def sqrtUnitUpperTri (n : Nat) (bData : List (List Int)) : SqrtOutcome :=
  if n == 0 then
    .boundsError "BoundsError: attempt to access 0×0 Matrix at index [1, 1]"
  else
    .ok n (unitUpperSqrtLoop n bData qHalf)

/-- Specification (matching `sqrt(Matrix(A))`): for every `n ≥ 0`, `sqrt(UnitUpperTriangular(B))`
succeeds and returns the `n × n` unit upper triangular square root (in particular, the `0×0`
matrix when `n = 0`). -/
def sqrtUnitUpperTriSpec (n : Nat) (bData : List (List Int)) : SqrtOutcome :=
  .ok n (unitUpperSqrtLoop n bData qHalf)

/-- Public-API contract: for every 1-based `n × n` `UnitUpperTriangular{Int}` matrix (including
the valid `0×0` matrix), `sqrt(A)` succeeds and returns a matrix of size `(n, n)` matching
`sqrt(Matrix(A))`. -/
def SqrtUnitUpperTriTotal : Prop :=
  ∀ (n : Nat) (bData : List (List Int)),
    bData.length = n →
    (∀ r ∈ bData, r.length = n) →
    sqrtUnitUpperTri n bData = sqrtUnitUpperTriSpec n bData

/-- Reasonable-input tier of `SqrtUnitUpperTriTotal`: 1-based `ReasonableArray`
with `ReasonableInt` entries (`0×0` is a valid reasonable 1-based matrix). -/
def SqrtUnitUpperTriTotalReasonable : Prop :=
  ∀ (n : Nat) (bData : List (List Int)),
    bData.length = n →
    (∀ r ∈ bData, r.length = n) →
    ReasonableArray [(1, Int.ofNat n), (1, Int.ofNat n)] (n * n) →
    (∀ r ∈ bData, ∀ x ∈ r, ReasonableInt x) →
    sqrtUnitUpperTri n bData = sqrtUnitUpperTriSpec n bData

theorem sqrtUnitUpperTriTotal_weaken :
    SqrtUnitUpperTriTotal → SqrtUnitUpperTriTotalReasonable :=
  fun h n bData hl hrl _ _ => h n bData hl hrl

/-- Sanity check on `n = 2`: `sqrt(UnitUpperTriangular([1 2; 0 1]))` computes `R[1, 2] = 2/2 = 1`. -/
theorem sqrtUnitUpperTri_2x2_ok :
    sqrtUnitUpperTri 2 [[1, 2], [0, 1]] =
      .ok 2 [[qInt 1, { num := 2, den := 2 }], [qInt 0, qInt 1]] := by
  decide

/-- Witness on `n = 0`: `UnitUpperTriangular(zeros(0, 0))` throws `BoundsError` at `R[1, 1]`
while the spec (and `sqrt(zeros(0, 0))`) returns the `0×0` matrix. -/
theorem sqrtUnitUpperTri_0x0_boundserror :
    sqrtUnitUpperTri 0 [] =
      .boundsError "BoundsError: attempt to access 0×0 Matrix at index [1, 1]" ∧
    sqrtUnitUpperTriSpec 0 [] = .ok 0 [] := by
  decide

theorem sqrtUnitUpperTriTotal_reasonable_refuted :
    ¬ SqrtUnitUpperTriTotalReasonable := by
  intro h
  have hEq := h 0 [] (by decide) (by decide) (by decide) (by decide)
  have ⟨hActual, hSpec⟩ := sqrtUnitUpperTri_0x0_boundserror
  rw [hActual, hSpec] at hEq
  cases hEq

theorem sqrtUnitUpperTriTotal_refuted :
    ¬ SqrtUnitUpperTriTotal :=
  fun h => sqrtUnitUpperTriTotal_reasonable_refuted
    (sqrtUnitUpperTriTotal_weaken h)

end UnitTriangularEmptySqrt

/-!
## 4. `isperm`: `isperm(::Tuple)` returns `missing` instead of `false` on tuples with duplicates or out-of-range elements

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `base/combinatorics.jl:63-66`: documents `isperm(v)::Bool` ("Return `true` if `v` is a valid permutation.").
- `base/combinatorics.jl:77-85`: `_isperm(A)` checks `0 < a <= n` and tracks duplicates via
  `used[a] ⊻= true`, returning `false` immediately for `[1, 1, missing]` and `[1, 4, missing]`.
- `base/combinatorics.jl:90-99`: `isperm(P::Tuple)` (for `length(P) < 32`) computes
  `_foldoneto(true, valn) do b, i; s = _foldoneto(false, valn) do s, j; s || P[j] == i end; b & s end`.
  Because `==` and `&` propagate `missing` and duplicates/bounds are never checked,
  `isperm((1, 1, missing))` and `isperm((1, 4, missing))` return `missing` (not `Bool` and not `false`),
  disagreeing with `isperm([1, 1, missing]) === false`, `isperm([1, 4, missing]) === false`,
  and `isperm(::Any32)` (line 101) for 32-element tuples.
-/
namespace IspermTupleMissing

/-- Three-valued result of `Bool`/`Missing` operations in Julia. -/
inductive Bool3 where
  | t
  | f
  | m
  deriving DecidableEq, Repr

/-- Outcome of `isperm` on a collection of `Union{Int, Missing}` elements (`Option Int`). -/
inductive IspermOutcome where
  | ok (val : Bool3)
  | typeError (msg : String)
  deriving DecidableEq, Repr

/-- Julia `a == b` for `a :: Union{Int, Missing}` and `b :: Int`. -/
def eqMissingInt (a : Option Int) (b : Int) : Bool3 :=
  match a with
  | none => .m
  | some x => if x == b then .t else .f

/-- Julia short-circuiting `s || rhs` where `s, rhs :: Union{Bool, Missing}`:
`true || _ = true`, `false || rhs = rhs`, `missing || _ = TypeError`. -/
def shortOr (lhs : Bool3) (rhs : Bool3) : IspermOutcome :=
  match lhs with
  | .t => .ok .t
  | .f => .ok rhs
  | .m => .typeError "TypeError: non-boolean (Missing) used in boolean context"

/-- Julia `&` for `Union{Bool, Missing}` (`base/missing.jl`): `false & _ = false`,
`true & x = x`, `missing & false = false`, `missing & _ = missing`. -/
def and3 (a b : Bool3) : Bool3 :=
  match a, b with
  | .f, _ => .f
  | _, .f => .f
  | .t, x => x
  | x, .t => x
  | .m, .m => .m

-- Source: base/combinatorics.jl:77-85 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- function _isperm(A)
--     n = length(A)
--     used = falses(n)
--     for a in A
--         (0 < a <= n) && (used[a] ⊻= true) || return false
--     end
--     true
-- end
/-- Source-faithful model of `_isperm(A)` on a `Vector{Union{Int, Missing}}` (also used by
`isperm(P::Any32)` for tuples of length ≥ 32). -/
def ispermVecAux (n : Nat) : List (Option Int) → List Bool → IspermOutcome
  | [], _ => .ok .t
  | none :: _, _ => .typeError "TypeError: non-boolean (Missing) used in boolean context"
  | some a :: rest, used =>
      if 0 < a ∧ a ≤ Int.ofNat n then
        let idx := (a - 1).toNat
        if used.getD idx false then
          .ok .f
        else
          ispermVecAux n rest (used.set idx true)
      else
        .ok .f

def ispermVec (xs : List (Option Int)) : IspermOutcome :=
  ispermVecAux xs.length xs (List.replicate xs.length false)

-- Source: base/combinatorics.jl:90-99 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- function isperm(P::Tuple)
--     valn = Val(length(P))
--     _foldoneto(true, valn) do b,i
--         s = _foldoneto(false, valn) do s, j
--             s || P[j]==i
--         end
--         b&s
--     end
-- end
/-- Inner `_foldoneto(false, valn)` loop: folds `s || P[j] == i` across `j = 1..n`. -/
def tupleHasTarget (target : Int) : List (Option Int) → Bool3 → IspermOutcome
  | [], s => .ok s
  | x :: rest, s =>
      match shortOr s (eqMissingInt x target) with
      | .typeError msg => .typeError msg
      | .ok s' => tupleHasTarget target rest s'

/-- Outer `_foldoneto(true, valn)` loop of `isperm(P::Tuple)` for `3 ≤ length(P) < 32`
(also covers length 2 when not `Tuple{Int, Int}`, e.g. `Tuple{Int, Missing}`). -/
def ispermTupleLoop (xs : List (Option Int)) (n : Nat) : Nat → Bool3 → IspermOutcome
  | 0, b => .ok b
  | Nat.succ k, b =>
      let i : Int := Int.ofNat (n - k)
      match tupleHasTarget i xs .f with
      | .typeError msg => .typeError msg
      | .ok s => ispermTupleLoop xs n k (and3 b s)

def ispermTuple (xs : List (Option Int)) : IspermOutcome :=
  if xs.length ≥ 32 then
    ispermVec xs
  else
    ispermTupleLoop xs xs.length xs.length .t

/-- Public-API contract: for every tuple `P` of `Union{Int, Missing}` elements,
`isperm(P)` agrees with `isperm(collect(P))` whenever `isperm(collect(P))` definitively
returns `false` (and never returns `missing` in violation of `isperm(v)::Bool`). -/
def IspermTupleAgreesWithVecFalse : Prop :=
  ∀ (xs : List (Option Int)),
    ispermVec xs = .ok .f →
    ispermTuple xs = .ok .f

/-- Reasonable-input tier of `IspermTupleAgreesWithVecFalse`: bounded length (`ReasonableShape`)
and `ReasonableInt` entries. -/
def IspermTupleAgreesWithVecFalseReasonable : Prop :=
  ∀ (xs : List (Option Int)),
    ReasonableShape [Int.ofNat xs.length] →
    (∀ x ∈ xs, match x with | some z => ReasonableInt z | none => True) →
    ispermVec xs = .ok .f →
    ispermTuple xs = .ok .f

theorem ispermTupleAgreesWithVecFalse_weaken :
    IspermTupleAgreesWithVecFalse → IspermTupleAgreesWithVecFalseReasonable :=
  fun h xs _ _ hf => h xs hf

/-- Witness 1: `(1, 1, missing)` has duplicate `1`.
`isperm([1, 1, missing])` returns `false`, while `isperm((1, 1, missing))` returns `missing`. -/
def witnessDupMissing : List (Option Int) := [some 1, some 1, none]

/-- Witness 2: `(1, 4, missing)` has out-of-range `4 > 3`.
`isperm([1, 4, missing])` returns `false`, while `isperm((1, 4, missing))` returns `missing`. -/
def witnessOobMissing : List (Option Int) := [some 1, some 4, none]

theorem isperm_dup_missing_wrong :
    ispermVec witnessDupMissing = .ok .f ∧
    ispermTuple witnessDupMissing = .ok .m := by
  decide

theorem isperm_oob_missing_wrong :
    ispermVec witnessOobMissing = .ok .f ∧
    ispermTuple witnessOobMissing = .ok .m := by
  decide

theorem ispermTupleAgreesWithVecFalse_reasonable_refuted :
    ¬ IspermTupleAgreesWithVecFalseReasonable := by
  intro h
  have ⟨hVec, hTup⟩ := isperm_dup_missing_wrong
  have hReas : ∀ x ∈ witnessDupMissing, match x with | some z => ReasonableInt z | none => True := by
    intro x hx
    simp only [witnessDupMissing, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · trivial
  have hEq := h witnessDupMissing (by decide) hReas hVec
  rw [hTup] at hEq
  cases hEq

theorem ispermTupleAgreesWithVecFalse_refuted :
    ¬ IspermTupleAgreesWithVecFalse :=
  fun h => ispermTupleAgreesWithVecFalse_reasonable_refuted
    (ispermTupleAgreesWithVecFalse_weaken h)

end IspermTupleMissing

/-!
## 5. `LinearAlgebra.logabsdet`: `logabsdet` throws `ArgumentError` on empty `Diagonal`, `Symmetric`, `Hermitian`, and `SymTridiagonal`

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `stdlib/LinearAlgebra/src/diagonal.jl:1286-1289`:
  `logabsdet(A::Diagonal)` calls `mapreduce(x -> (log(abs(x)), sign(x)), ((d1, s1), (d2, s2)) -> (d1 + d2, s1 * s2), A.diag)`
  without an `init` keyword argument.
- `base/reduce.jl:318-320`: `mapreduce_empty` throws
  `ArgumentError("reducing over an empty collection is not allowed; consider supplying \`init\` to the reducer")`.
- `stdlib/LinearAlgebra/src/symmetric.jl:824-826`: `logabsdet` on `0×0` `Symmetric` and
  `Hermitian` delegates through `_factorize(A; check=false)` to `Diagonal(A)` and hits the
  same `ArgumentError`; `SymTridiagonal` (`tridiag.jl:490`) hits the same empty-reduction error via `ldlt`.
- By contrast, `logabsdet(zeros(0, 0))` (`generic.jl:2000-2004`) returns `(0.0, 1.0)`.
-/
namespace DiagonalEmptyLogabsdet

/-- Outcome of `logabsdet(A)` returning `(log|det(A)|, sign(det(A)))` or an exception. -/
inductive LogabsdetOutcome (L : Type) where
  | ok (logAbs : L) (detSign : Int)
  | argumentError (msg : String)
  deriving DecidableEq, Repr

/-- Sign of an integer (`-1`, `0`, or `1`). -/
def signInt (x : Int) : Int :=
  if x < 0 then -1 else if x > 0 then 1 else 0

-- Source: base/reduce.jl:318-320 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- _empty_reduce_error() = throw(ArgumentError("reducing over an empty collection is not allowed; consider supplying `init` to the reducer"))
-- mapreduce_empty(f, op, T) = _empty_reduce_error()
/-- Source-faithful model of `mapreduce(f, op, xs)` without `init` for a custom reducer `op`
(which has no `mapreduce_empty` specialization and therefore throws `ArgumentError` on `[]`). -/
def mapreduceNoInit {α β : Type} (f : α → β) (op : β → β → β) (xs : List α) :
    Except String β :=
  match xs with
  | [] => .error "ArgumentError: reducing over an empty collection is not allowed; consider supplying `init` to the reducer"
  | x :: rest => .ok (rest.foldl (fun acc y => op acc (f y)) (f x))

-- Source: stdlib/LinearAlgebra/src/diagonal.jl:1286-1289 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- function logabsdet(A::Diagonal)
--      mapreduce(x -> (log(abs(x)), sign(x)), ((d1, s1), (d2, s2)) -> (d1 + d2, s1 * s2),
--                A.diag)
-- end
/-- Source-faithful model of `logabsdet(Diagonal(diag))` parameterized by `logAbs : Int → Int`
(e.g. `log|±1| = 0`, representing the additive log-magnitude monoid `(Int, +, 0)`). -/
def logabsdetDiagonal (logAbs : Int → Int) (diag : List Int) : LogabsdetOutcome Int :=
  match mapreduceNoInit (fun x => (logAbs x, signInt x))
      (fun p1 p2 => (p1.1 + p2.1, p1.2 * p2.2)) diag with
  | .ok (l, s) => .ok l s
  | .error msg => .argumentError msg

/-- Specification matching `logabsdet(Matrix(Diagonal(diag)))` (`generic.jl:2000-2004`):
uses the monoid identity `(0, 1)` so `diag = []` returns `(0, 1)` (`log|det(I_0)| = 0`, `sign = 1`). -/
def logabsdetDiagonalSpec (logAbs : Int → Int) (diag : List Int) : LogabsdetOutcome Int :=
  let (l, s) := diag.foldl (fun acc x => (acc.1 + logAbs x, acc.2 * signInt x)) (0, 1)
  .ok l s

/-- Public-API contract: for every 1-based `n × n` `Diagonal` matrix (including `0 × 0`),
`logabsdet(Diagonal(diag))` agrees with `logabsdet(Matrix(Diagonal(diag)))`. -/
def LogabsdetDiagonalMatchesDense : Prop :=
  ∀ (diag : List Int) (logAbs : Int → Int),
    logabsdetDiagonal logAbs diag = logabsdetDiagonalSpec logAbs diag

/-- Reasonable-input tier of `LogabsdetDiagonalMatchesDense`: 1-based `ReasonableArray`
square matrix with `ReasonableInt` diagonal entries (`0×0` is valid). -/
def LogabsdetDiagonalMatchesDenseReasonable : Prop :=
  ∀ (diag : List Int) (logAbs : Int → Int),
    ReasonableArray [(1, Int.ofNat diag.length), (1, Int.ofNat diag.length)]
      (diag.length * diag.length) →
    (∀ x ∈ diag, ReasonableInt x) →
    logabsdetDiagonal logAbs diag = logabsdetDiagonalSpec logAbs diag

theorem logabsdetDiagonalMatchesDense_weaken :
    LogabsdetDiagonalMatchesDense → LogabsdetDiagonalMatchesDenseReasonable :=
  fun h diag logAbs _ _ => h diag logAbs

/-- Sanity check on nonempty `Diagonal([-1, 1])`: both return `(0, -1)`. -/
theorem logabsdetDiagonal_nonempty_ok :
    logabsdetDiagonal (fun _ => 0) [-1, 1] = .ok 0 (-1) ∧
    logabsdetDiagonalSpec (fun _ => 0) [-1, 1] = .ok 0 (-1) := by
  decide

/-- Witness on `0×0` `Diagonal(Float64[])`: `logabsdet` throws `ArgumentError` while
`logabsdet(zeros(0, 0))` returns `(0.0, 1.0)`. -/
theorem logabsdetDiagonal_empty_fails :
    logabsdetDiagonal (fun _ => 0) [] =
      .argumentError "ArgumentError: reducing over an empty collection is not allowed; consider supplying `init` to the reducer" ∧
    logabsdetDiagonalSpec (fun _ => 0) [] = .ok 0 1 := by
  decide

theorem logabsdetDiagonalMatchesDense_reasonable_refuted :
    ¬ LogabsdetDiagonalMatchesDenseReasonable := by
  intro h
  have hEq := h [] (fun _ => 0) (by decide) (by decide)
  have ⟨hActual, hSpec⟩ := logabsdetDiagonal_empty_fails
  rw [hActual, hSpec] at hEq
  cases hEq

theorem logabsdetDiagonalMatchesDense_refuted :
    ¬ LogabsdetDiagonalMatchesDense :=
  fun h => logabsdetDiagonalMatchesDense_reasonable_refuted
    (logabsdetDiagonalMatchesDense_weaken h)

end DiagonalEmptyLogabsdet

/-!
## 6. `intersect`: `intersect(::Vector{Int}, ::Vector{UInt})` throws `InexactError` on negative elements outside the intersection

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `base/array.jl:3198-3202`:
  `intersect(itr, itrs...)` computes `T = promote_eltype(itr, itrs...)` (`UInt` for
  `Vector{Int}` and `Vector{UInt}`), then eagerly constructs `Set{T}(itr)` BEFORE
  filtering against `itrs...`.
- Any negative element in the first argument (such as `-5` in `intersect([-5, 0, 1], UInt[0, 1, 2])`
  or even disjoint `intersect([-5, -4], UInt[0, 1])`) cannot be converted to `UInt` and
  throws `InexactError`, even though negative elements can never belong to the intersection.
- By contrast, swapping the arguments (`intersect(UInt[0, 1, 2], [-5, 0, 1])`), using `Set`s
  (`intersect(Set([-5, 0, 1]), Set(UInt[0, 1, 2]))`), or intersecting a `Vector{Int}` with a
  `UnitRange{UInt}` (`base/array.jl:3210-3215`, which filters BEFORE constructing `Set{T}`)
  all succeed and return `UInt[0, 1]` (or `UInt[]` for disjoint inputs).
-/
namespace ArrayIntersectSignedUnsigned

/-- Outcome of `intersect(a, b)` with promoted unsigned element type `UInt64`. -/
inductive IntersectOutcome where
  | ok (elems : List Nat)
  | inexactError (msg : String)
  deriving DecidableEq, Repr

/-- Exact `convert(UInt64, x)` for `x :: Int`: fails with `InexactError` when `x < 0`
or `x ≥ 2^64`. -/
def convertUInt64 (x : Int) : Except String Nat :=
  if 0 ≤ x ∧ x < (2 ^ 64 : Int) then
    .ok x.toNat
  else
    .error "InexactError: convert(UInt64, x)"

/-- Deduplicate a list preserving first-occurrence order (`_shrink_filter!`). -/
def dedupOrderAux {α : Type} [DecidableEq α] (seen : List α) : List α → List α
  | [] => []
  | x :: xs =>
      if x ∈ seen then dedupOrderAux seen xs
      else x :: dedupOrderAux (x :: seen) xs

def dedupOrder {α : Type} [DecidableEq α] (xs : List α) : List α :=
  dedupOrderAux [] xs

-- Source: base/array.jl:3198-3202 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- function intersect(itr, itrs...)
--     T = promote_eltype(itr, itrs...)
--     keep = intersect!(Set{T}(itr), itrs...)
--     vectorfilter(T, _shrink_filter!(keep), itr)
-- end
/-- Source-faithful model of `intersect(a::Vector{Int}, b::Vector{UInt})`:
`promote_eltype` yields `T = UInt64`, so `Set{T}(a)` converts EVERY element of `a` to
`UInt64` before intersecting with `b`, throwing `InexactError` on any negative entry in `a`. -/
def intersectSignedUnsigned (a : List Int) (b : List Nat) : IntersectOutcome :=
  match a.mapM convertUInt64 with
  | .error msg => .inexactError msg
  | .ok convertedA =>
      let keep := convertedA.filter (fun u => u ∈ b)
      .ok (dedupOrder keep)

/-- Source-faithful model of `intersect(b::Vector{UInt}, a::Vector{Int})` (swapped arguments):
`Set{UInt64}(b)` converts only the unsigned elements of `b` (always succeeding), and
`intersect!(keep, a)` compares `u == x` (`Int64 == UInt64`, which returns `false` for `x < 0`
without converting `x` to `UInt64`). -/
def intersectUnsignedSigned (b : List Nat) (a : List Int) : IntersectOutcome :=
  let keep := b.filter (fun u => Int.ofNat u ∈ a)
  .ok (dedupOrder keep)

/-- Documented specification (also matched by `intersect(Set(a), Set(b))` and
`intersect(a::Vector{Int}, r::UnitRange{UInt})` at `base/array.jl:3210-3215`):
keep the unique elements of `a` that also appear in `b` (all of which are nonnegative since
they equal elements of `b :: Vector{UInt}`), converted to `UInt64` in the order of `a`. -/
def intersectSignedUnsignedSpec (a : List Int) (b : List Nat) : IntersectOutcome :=
  let common := a.filter (fun x => 0 ≤ x ∧ x.toNat ∈ b)
  .ok (dedupOrder (common.map Int.toNat))

/-- Public-API contract: for every `a :: Vector{Int}` and `b :: Vector{UInt}` (`y < 2^64`),
`intersect(a, b)` succeeds and returns the exact deduplicated common elements in order of `a`
(matching `intersect(Set(a), Set(b))`, `intersect(a, r)`, and having the same element set
as `intersect(b, a)`). -/
def IntersectSignedUnsignedMatchesSpec : Prop :=
  ∀ (a : List Int) (b : List Nat),
    (∀ y ∈ b, y < 2 ^ 64) →
    intersectSignedUnsigned a b = intersectSignedUnsignedSpec a b

/-- Reasonable-input tier of `IntersectSignedUnsignedMatchesSpec`: 1-based `ReasonableShape`
vectors with `ReasonableInt` elements. -/
def IntersectSignedUnsignedMatchesSpecReasonable : Prop :=
  ∀ (a : List Int) (b : List Nat),
    ReasonableShape [Int.ofNat a.length] →
    ReasonableShape [Int.ofNat b.length] →
    (∀ x ∈ a, ReasonableInt x) →
    (∀ y ∈ b, ReasonableInt (Int.ofNat y)) →
    (∀ y ∈ b, y < 2 ^ 64) →
    intersectSignedUnsigned a b = intersectSignedUnsignedSpec a b

theorem intersectSignedUnsignedMatchesSpec_weaken :
    IntersectSignedUnsignedMatchesSpec → IntersectSignedUnsignedMatchesSpecReasonable :=
  fun h a b _ _ _ _ hb => h a b hb

/-- Witness 1: `a = [-5, 0, 1]`, `b = UInt[0, 1, 2]`.
`intersect(a, b)` throws `InexactError` on `-5`, while `intersect(b, a)` and the spec
return `UInt[0, 1]`. -/
def witnessSigned : List Int := [-5, 0, 1]
def witnessUnsigned : List Nat := [0, 1, 2]

/-- Witness 2 (disjoint): `a = [-5, -4]`, `b = UInt[0, 1]`.
`intersect(a, b)` throws `InexactError` even though the intersection is empty. -/
def witnessDisjointSigned : List Int := [-5, -4]
def witnessDisjointUnsigned : List Nat := [0, 1]

theorem intersect_signed_unsigned_inexact :
    intersectSignedUnsigned witnessSigned witnessUnsigned =
      .inexactError "InexactError: convert(UInt64, x)" ∧
    intersectSignedUnsignedSpec witnessSigned witnessUnsigned = .ok [0, 1] ∧
    intersectUnsignedSigned witnessUnsigned witnessSigned = .ok [0, 1] := by
  decide

theorem intersect_disjoint_signed_unsigned_inexact :
    intersectSignedUnsigned witnessDisjointSigned witnessDisjointUnsigned =
      .inexactError "InexactError: convert(UInt64, x)" ∧
    intersectSignedUnsignedSpec witnessDisjointSigned witnessDisjointUnsigned = .ok [] ∧
    intersectUnsignedSigned witnessDisjointUnsigned witnessDisjointSigned = .ok [] := by
  decide

theorem intersectSignedUnsignedMatchesSpec_reasonable_refuted :
    ¬ IntersectSignedUnsignedMatchesSpecReasonable := by
  intro h
  have hReasB : ∀ y ∈ witnessUnsigned, ReasonableInt (Int.ofNat y) := by
    intro y hy
    simp only [witnessUnsigned, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> decide
  have hBoundB : ∀ y ∈ witnessUnsigned, y < 2 ^ 64 := by
    intro y hy
    simp only [witnessUnsigned, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> decide
  have hEq := h witnessSigned witnessUnsigned
    (by decide) (by decide) (by decide) hReasB hBoundB
  have ⟨hActual, hSpec, _⟩ := intersect_signed_unsigned_inexact
  rw [hActual, hSpec] at hEq
  cases hEq

theorem intersectSignedUnsignedMatchesSpec_refuted :
    ¬ IntersectSignedUnsignedMatchesSpec :=
  fun h => intersectSignedUnsignedMatchesSpec_reasonable_refuted
    (intersectSignedUnsignedMatchesSpec_weaken h)

end ArrayIntersectSignedUnsigned

end JuliaLean.Proofs.Bugs.ArraysAndCollections
