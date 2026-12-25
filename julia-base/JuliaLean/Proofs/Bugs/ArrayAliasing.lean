import JuliaLean.Core
import JuliaLean.Reasonable
import JuliaLean.Reasonable.Array

/-!
# Refuted contracts: Base Arrays, Views, Mutation, and Aliasing

Source-faithful Lean 4 models and formal refutations (full and reasonable-input tiers)
for ordinary 1-based Julia Base array bugs against pinned Julia master
`f755f49a9e41380d7da126b3c1db9fe7f83dd027`.
-/

namespace JuliaLean.Proofs.Bugs.ArrayAliasing

open JuliaLean JuliaLean.Reasonable

/-!
## 1. `mapslices`: `_inner_mapslices!` reuses a slice buffer resized by `f`

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `base/abstractarray.jl:3382-3383`:
  "The function `f` may mutate values in the slice without affecting `A`."
- `base/abstractarray.jl:3385-3475`: `mapslices`, `_inner_mapslices!`
- `base/multidimensional.jl:1015-1041`: `_generate_unsafe_getindex!_body`, `_unsafe_getindex!`
-/
namespace MapslicesReuseResized

/-- Outcome of mutating a 1D slice buffer: either an exception or `(result, mutatedSlice)`. -/
inductive SliceOutcome (Val : Type) where
  | ok (result : Val) (sliceAfter : List Val)
  | error (msg : String)
  deriving DecidableEq, Repr

/-- Result of copying a column slice into `Aslice` via `_unsafe_getindex!(Aslice, A, :, j)`.
`oob = true` records that `@inbounds dest[idx] = src[j]` wrote past `length(Aslice)`. -/
structure CopyResult (Val : Type) where
  buf : List Val
  oob : Bool
  deriving DecidableEq, Repr

-- Source: base/multidimensional.jl:1015-1027 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- function _generate_unsafe_getindex!_body(N::Int)
--     quote
--         @inline
--         D = eachindex(dest)
--         Dy = _prechecked_iterate(D)
--         @inbounds @nloops $N j d->I[d] begin
--             (idx, state) = Dy::NTuple{2,Any}
--             dest[idx] = @ncall $N getindex src j
--             Dy = _prechecked_iterate(D, state)
--         end
--         return dest
--     end
-- end
/-- Source-faithful model of `_unsafe_getindex!(dest, A, :, j)` for a 1-based column vector
`col` copied into mutable vector buffer `dest` using `_prechecked_iterate(1:length(dest))`.
Because `_prechecked_iterate` increments `idx` without checking `idx ≤ length(dest)`:
- When `col.length ≤ dest.length`, positions `0..col.length-1` are overwritten and any
  trailing elements `dest.drop col.length` remain stale in `dest`.
- When `col.length > dest.length`, positions `dest.length..col.length-1` perform
  out-of-bounds `@inbounds` writes (`oob = true`) while `dest.length` stays unchanged. -/
def unsafeGetindexCol {Val : Type} (dest col : List Val) : CopyResult Val :=
  if col.length ≤ dest.length then
    { buf := col ++ dest.drop col.length, oob := false }
  else
    { buf := col.take dest.length, oob := true }

/-- Observed outcome of `mapslices(f, A; dims=1)` on a non-empty 2D column-major matrix
returning scalar results: either an error, or `(rowResults, hadOobWrite)`. -/
inductive MapslicesResult (Val : Type) where
  | ok (results : List Val) (hadOob : Bool)
  | error (msg : String)
  deriving DecidableEq, Repr

-- Source: base/abstractarray.jl:3450-3475 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- @noinline function _inner_mapslices!(R, indices, f, A, dim_mask, Aslice, safe_for_reuse)
--     must_extend = any(dim_mask .& size(R) .> 1)
--     if safe_for_reuse
--         for I in indices
--             idx = ifelse.(dim_mask, Slice.(axes(A)), Tuple(I))
--             _unsafe_getindex!(Aslice, A, idx...)
--             r = f(Aslice)
--             ...
--         end
--     else
--         for I in indices
--             idx = ifelse.(dim_mask, Slice.(axes(A)), Tuple(I))
--             ridx = ifelse.(dim_mask, Slice.(axes(R)), Tuple(I))
--             concatenate_setindex!(R, f(A[idx...]), ridx...)
--         end
--     end
-- end
/-- Loop in `_inner_mapslices!` with `safe_for_reuse = true`: reuses `Aslice` across
remaining columns via `unsafeGetindexCol`. -/
def innerMapslicesReuse {Val : Type}
    (f : List Val → SliceOutcome Val)
    (restCols : List (List Val))
    (aslice : List Val)
    (accRev : List Val)
    (hadOob : Bool) : MapslicesResult Val :=
  match restCols with
  | [] => .ok accRev.reverse hadOob
  | col :: more =>
      let cp := unsafeGetindexCol aslice col
      match f cp.buf with
      | .error msg => .error msg
      | .ok r nextSlice =>
          innerMapslicesReuse f more nextSlice (r :: accRev) (hadOob || cp.oob)

/-- Loop in `_inner_mapslices!` with `safe_for_reuse = false` (fresh slice per column). -/
def innerMapslicesFresh {Val : Type}
    (f : List Val → SliceOutcome Val)
    (restCols : List (List Val))
    (accRev : List Val) : MapslicesResult Val :=
  match restCols with
  | [] => .ok accRev.reverse false
  | col :: more =>
      match f col with
      | .error msg => .error msg
      | .ok r _ => innerMapslicesFresh f more (r :: accRev)

-- Source: base/abstractarray.jl:3398-3447 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
--     idx1 = ntuple(d -> d in dims ? (:) : firstindex(A,d), ndims(A))
--     Aslice = A[idx1...]
--     r1 = f(Aslice)
--     ...
--     safe_for_reuse = isa(Aslice, StridedArray) &&
--                      (isa(r1, Number) || (isa(r1, AbstractArray) && eltype(r1) <: Number))
--     _inner_mapslices!(R, indices, f, A, dim_mask, Aslice, safe_for_reuse)
--     return R
/-- Source-faithful model of `mapslices(f, A; dims=1)` on a column-major 2D `Matrix`
(represented as a non-empty list of equal-length columns) returning scalar results,
parameterized by `isNumberResult` (`isa(r1, Number)`). -/
def mapslicesDims1 {Val : Type}
    (isNumberResult : Bool)
    (f : List Val → SliceOutcome Val)
    (cols : List (List Val)) : MapslicesResult Val :=
  match cols with
  | [] => .error "BoundsError"
  | c1 :: rest =>
      match f c1 with
      | .error msg => .error msg
      | .ok r1 aslice1 =>
          if isNumberResult then
            innerMapslicesReuse f rest aslice1 [r1] false
          else
            innerMapslicesFresh f rest [r1]

/-- Documented fresh-slice specification: `mapslices(f, A; dims=1)` applies `f` to an
independent slice copy of each column `A[:, j]`, never performing out-of-bounds writes
and returning the same results regardless of whether the scalar result type is numeric. -/
def mapslicesSpec {Val : Type}
    (f : List Val → SliceOutcome Val)
    (cols : List (List Val)) : MapslicesResult Val :=
  mapslicesDims1 false f cols

/-- Public-API contract: for every 1-based non-empty 2D `Matrix{Int}` and every
slice-mutating function `f` that returns a scalar `Int`, `mapslices(f, A; dims=1)`
matches fresh-slice evaluation (with no out-of-bounds write). -/
def MapslicesNumericMatchesFresh : Prop :=
  ∀ (nrows ncols : Nat) (cols : List (List Int)) (f : List Int → SliceOutcome Int),
    nrows ≥ 1 →
    ncols ≥ 1 →
    cols.length = ncols →
    (∀ c ∈ cols, c.length = nrows) →
    mapslicesDims1 true f cols = mapslicesSpec f cols

/-- Reasonable-input tier of `MapslicesNumericMatchesFresh`: 1-based `ReasonableArray`
with `ReasonableInt` entries. -/
def MapslicesNumericMatchesFreshReasonable : Prop :=
  ∀ (nrows ncols : Nat) (cols : List (List Int)) (f : List Int → SliceOutcome Int),
    nrows ≥ 1 →
    ncols ≥ 1 →
    cols.length = ncols →
    (∀ c ∈ cols, c.length = nrows) →
    ReasonableArray [(1, Int.ofNat nrows), (1, Int.ofNat ncols)] (nrows * ncols) →
    (∀ c ∈ cols, ∀ x ∈ c, ReasonableInt x) →
    mapslicesDims1 true f cols = mapslicesSpec f cols

theorem mapslicesNumericMatchesFresh_weaken :
    MapslicesNumericMatchesFresh → MapslicesNumericMatchesFreshReasonable :=
  fun h nrows ncols cols f hr hc hl hcl _ _ => h nrows ncols cols f hr hc hl hcl

/-- Witness 1 (memory-safe, zero OOB): `f(x) = (push!(x, 100); sum(x))` on `[1 2; 3 4]`.
Fresh slices give `[104, 106]`; `mapslices` with `safe_for_reuse = true` retains the
appended `100` from column 1 and returns `[104, 206]`. -/
def pushSumSlice (xs : List Int) : SliceOutcome Int :=
  let grown := xs ++ [100]
  .ok (grown.foldl (· + ·) 0) grown

/-- Witness 2 (OOB write + wrong result): `pop!` on `[1 2; 3 4]`.
Fresh slices give `[3, 4]`; `mapslices` with `safe_for_reuse = true` overwrites column 2
past the truncated length-1 buffer (`hadOob = true`) and returns `[3, 2]`. -/
def popSlice (xs : List Int) : SliceOutcome Int :=
  match xs.reverse with
  | [] => .error "ArgumentError: array must be non-empty"
  | last :: restRev => .ok last restRev.reverse

/-- Concrete 2×2 matrix `[1 2; 3 4]` stored in column-major order. -/
def witnessMatrix : List (List Int) := [[1, 3], [2, 4]]

theorem mapslices_pushSum_wrong :
    mapslicesDims1 true pushSumSlice witnessMatrix = .ok [104, 206] false ∧
    mapslicesSpec pushSumSlice witnessMatrix = .ok [104, 106] false := by
  decide

theorem mapslices_pop_oob_and_wrong :
    mapslicesDims1 true popSlice witnessMatrix = .ok [3, 2] true ∧
    mapslicesSpec popSlice witnessMatrix = .ok [3, 4] false := by
  decide

theorem mapslices_pop_3cols_crashes :
    mapslicesDims1 true popSlice [[1, 4], [2, 5], [3, 6]] =
      .error "ArgumentError: array must be non-empty" ∧
    mapslicesSpec popSlice [[1, 4], [2, 5], [3, 6]] = .ok [4, 5, 6] false := by
  decide

theorem mapslicesNumericMatchesFresh_reasonable_refuted :
    ¬ MapslicesNumericMatchesFreshReasonable := by
  intro h
  have hEq := h 2 2 witnessMatrix pushSumSlice
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have ⟨hActual, hSpec⟩ := mapslices_pushSum_wrong
  rw [hActual, hSpec] at hEq
  cases hEq

theorem mapslicesNumericMatchesFresh_refuted :
    ¬ MapslicesNumericMatchesFresh :=
  fun h => mapslicesNumericMatchesFresh_reasonable_refuted
    (mapslicesNumericMatchesFresh_weaken h)

end MapslicesReuseResized

/-!
## 2. `BitArray`: `_unsafe_setindex!(B::BitArray, X::AbstractArray, I::BitArray)` misses `unalias(B, X)`

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `base/bitarray.jl:703-735`: `setindex!(B::BitArray, X::AbstractArray, I::BitArray)` and `_unsafe_setindex!`
- `base/multidimensional.jl:1053-1067`: generic `_unsafe_setindex!` calls `x′ = unalias(A, x)`
-/
namespace BitArraySetindexMaskAlias

/-- Low-level bit helpers from `base/bitarray.jl:114-122`. -/
def mod64 (l : Nat) : Nat := l &&& 63
def div64 (l : Nat) : Nat := l >>> 6
def numBitChunks (n : Nat) : Nat := div64 n + (if mod64 n != 0 then 1 else 0)

def getChunk (chunks : List UInt64) (k : Nat) : UInt64 :=
  chunks.getD k 0

def getBit (chunks : List UInt64) (idx0 : Nat) : Bool :=
  let k := div64 idx0
  let j := mod64 idx0
  (getChunk chunks k &&& (UInt64.ofNat 1 <<< UInt64.ofNat j)) != 0

/-- Error values raised by `setindex!(B::BitArray, X, I::BitArray)`. -/
inductive BitSetErr where
  | boundsError
  | dimensionMismatch
  deriving DecidableEq, Repr

/-- Source-faithful inner bit loop of `_unsafe_setindex!(B::BitArray, X, I::BitArray)`
over `bitCount` bits of one 64-bit chunk `C` with mask `Imsk`, reading `X[c]` via `readX`. -/
def bitSetChunkLoop
    (readX : List UInt64 → Nat → Bool)
    (liveBc : List UInt64)
    (Imsk : UInt64)
    (lx : Nat)
    (bitIdx : Nat)
    (remaining : Nat)
    (C : UInt64)
    (c : Nat) : Except BitSetErr (UInt64 × Nat) :=
  match remaining with
  | 0 => .ok (C, c)
  | rem + 1 =>
      let u : UInt64 := UInt64.ofNat 1 <<< UInt64.ofNat bitIdx
      if (Imsk &&& u) != 0 then
        if c == lx then
          .error .dimensionMismatch
        else
          let x := readX liveBc c
          let C' := if x then (C ||| u) else (C &&& (~~~u))
          bitSetChunkLoop readX liveBc Imsk lx (bitIdx + 1) rem C' (c + 1)
      else
        bitSetChunkLoop readX liveBc Imsk lx (bitIdx + 1) rem C c

/-- Outer chunk loop of `_unsafe_setindex!` over chunks `chunkIdx .. lc - 1`. -/
def bitSetOuterLoop
    (readX : List UInt64 → Nat → Bool)
    (Bc Ic : List UInt64)
    (lc lastChunkLen lx : Nat)
    (chunkIdx : Nat)
    (remaining : Nat)
    (c : Nat) : Except BitSetErr (List UInt64 × Nat) :=
  match remaining with
  | 0 => .ok (Bc, c)
  | rem + 1 =>
      let Imsk := getChunk Ic chunkIdx
      let C0 := getChunk Bc chunkIdx
      let bitCount := if chunkIdx + 1 < lc then 64 else lastChunkLen
      match bitSetChunkLoop readX Bc Imsk lx 0 bitCount C0 c with
      | .error e => .error e
      | .ok (C1, c1) =>
          let Bc' := Bc.set chunkIdx C1
          bitSetOuterLoop readX Bc' Ic lc lastChunkLen lx (chunkIdx + 1) rem c1

-- Source: base/bitarray.jl:707-735 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- function _unsafe_setindex!(B::BitArray, X::AbstractArray, I::BitArray)
--     Bc = B.chunks
--     Ic = I.chunks
--     length(Bc) == length(Ic) || throw_boundserror(B, I)
--     lc = length(Bc)
--     last_chunk_len = _mod64(length(B)-1)+1
--
--     lx = length(X)
--     c = 0
--     Xi = first(eachindex(X))
--     for i = 1:lc
--         @inbounds Imsk = Ic[i]
--         @inbounds C = Bc[i]
--         u = UInt64(1)
--         for _ = 1:(i < lc ? 64 : last_chunk_len)
--             if Imsk & u != 0
--                 c == lx && throw_setindex_mismatch(X, count(I))
--                 @inbounds x = convert(Bool, X[Xi])
--                 C = ifelse(x, C | u, C & ~u)
--                 Xi = nextind(X, Xi)
--                 c += 1
--             end
--             u <<= 1
--         end
--         @inbounds Bc[i] = C
--     end
--     c == lx || throw_setindex_mismatch(X, count(I))
--     return B
-- end
/-- Source-faithful model of `_unsafe_setindex!(B::BitArray, X, I::BitArray)` when `X` is a
view `view(B, idxMap)` aliasing `B` (`idxMap` stores 0-based parent positions). Because
`base/bitarray.jl:707-735` does not call `unalias(B, X)`, chunk `i` reads `X` from the
already-mutated `Bc` written by chunks `1..i-1`. -/
def bitArraySetindexMaskAliased
    (len : Nat) (Bc Ic : List UInt64) (idxMap : List Nat) : Except BitSetErr (List UInt64) :=
  if Bc.length != Ic.length then
    .error .boundsError
  else
    let lc := Bc.length
    let lastChunkLen := mod64 (len - 1) + 1
    let readLive : List UInt64 → Nat → Bool := fun curBc xi =>
      getBit curBc (idxMap.getD xi 0)
    match bitSetOuterLoop readLive Bc Ic lc lastChunkLen idxMap.length 0 lc 0 with
    | .error e => .error e
    | .ok (Bc', c) =>
        if c == idxMap.length then .ok Bc' else .error .dimensionMismatch

/-- Unaliased reference specification (matching generic `_unsafe_setindex!` in
`base/multidimensional.jl:1055`, which calls `x′ = unalias(A, x)` before mutating `A`):
reads every element of `X = view(B, idxMap)` from the initial snapshot `Bc`. -/
def bitArraySetindexMaskUnaliased
    (len : Nat) (Bc Ic : List UInt64) (idxMap : List Nat) : Except BitSetErr (List UInt64) :=
  if Bc.length != Ic.length then
    .error .boundsError
  else
    let lc := Bc.length
    let lastChunkLen := mod64 (len - 1) + 1
    let readSnapshot : List UInt64 → Nat → Bool := fun _ xi =>
      getBit Bc (idxMap.getD xi 0)
    match bitSetOuterLoop readSnapshot Bc Ic lc lastChunkLen idxMap.length 0 lc 0 with
    | .error e => .error e
    | .ok (Bc', c) =>
        if c == idxMap.length then .ok Bc' else .error .dimensionMismatch

/-- Public-API contract: logical-mask assignment `B[I] = view(B, idxMap)` on a 1-based
`BitVector` must match unaliased assignment `B[I] = copy(view(B, idxMap))` (and `Array{Bool}`). -/
def BitArraySetindexMaskAliasSafe : Prop :=
  ∀ (len : Nat) (Bc Ic : List UInt64) (idxMap : List Nat),
    len ≥ 1 →
    Bc.length = numBitChunks len →
    Ic.length = numBitChunks len →
    (∀ k ∈ idxMap, k < len) →
    bitArraySetindexMaskAliased len Bc Ic idxMap =
      bitArraySetindexMaskUnaliased len Bc Ic idxMap

/-- Reasonable-input tier of `BitArraySetindexMaskAliasSafe` using `ReasonableArray`. -/
def BitArraySetindexMaskAliasSafeReasonable : Prop :=
  ∀ (len : Nat) (Bc Ic : List UInt64) (idxMap : List Nat),
    len ≥ 1 →
    ReasonableArray [(1, Int.ofNat len)] len →
    ReasonableArray [(1, Int.ofNat idxMap.length)] idxMap.length →
    Bc.length = numBitChunks len →
    Ic.length = numBitChunks len →
    (∀ k ∈ idxMap, k < len) →
    bitArraySetindexMaskAliased len Bc Ic idxMap =
      bitArraySetindexMaskUnaliased len Bc Ic idxMap

theorem bitArraySetindexMaskAliasSafe_weaken :
    BitArraySetindexMaskAliasSafe → BitArraySetindexMaskAliasSafeReasonable :=
  fun h len Bc Ic idxMap hlen _ _ hBc hIc hIn => h len Bc Ic idxMap hlen hBc hIc hIn

/-- Witness 1: `B = falses(65); B[1] = true`, `I = falses(65); I[1] = I[65] = true`,
`X = view(B, [65, 1])` (0-based `[64, 0]`). Unaliased swaps `B[1]` and `B[65]` giving
`chunks = [0, 1]`; aliased clobbers `B[1]` in chunk 1 before chunk 2 reads it, giving `[0, 0]`. -/
theorem bitarray_mask_swap_alias_corrupts :
    bitArraySetindexMaskAliased 65 [1, 0] [1, 1] [64, 0] = .ok [0, 0] ∧
    bitArraySetindexMaskUnaliased 65 [1, 0] [1, 1] [64, 0] = .ok [0, 1] := by
  decide

/-- Witness 2: `B = falses(65); B[1] = true`, `I = trues(65)`, `X = view(B, 65:-1:1)`. -/
def rev65 : List Nat := (List.range 65).reverse

theorem bitarray_mask_reverse_alias_corrupts :
    bitArraySetindexMaskAliased 65 [1, 0] [UInt64.ofNat (2^64 - 1), 1] rev65 = .ok [0, 0] ∧
    bitArraySetindexMaskUnaliased 65 [1, 0] [UInt64.ofNat (2^64 - 1), 1] rev65 = .ok [0, 1] := by
  decide

theorem bitArraySetindexMaskAliasSafe_reasonable_refuted :
    ¬ BitArraySetindexMaskAliasSafeReasonable := by
  intro h
  have hEq := h 65 [1, 0] [1, 1] [64, 0]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ⟨hActual, hSpec⟩ := bitarray_mask_swap_alias_corrupts
  rw [hActual, hSpec] at hEq
  cases hEq

theorem bitArraySetindexMaskAliasSafe_refuted :
    ¬ BitArraySetindexMaskAliasSafe :=
  fun h => bitArraySetindexMaskAliasSafe_reasonable_refuted
    (bitArraySetindexMaskAliasSafe_weaken h)

end BitArraySetindexMaskAlias

/-!
## 3. `BitVector`: `prepend!(::BitVector, items)` infinitely recurses on any `N ≠ 1` array

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `base/bitarray.jl:498`: `BitArray(A::AbstractArray{<:Any,N}) where {N} = BitArray{N}(A)`
- `base/bitarray.jl:536`: `BitArray(x::BitArray) = copy(x)`
- `base/bitarray.jl:777-795`:
  `function prepend!(B::BitVector, items::BitVector) ... end`
  `prepend!(B::BitVector, items) = prepend!(B, BitArray(items))`
-/
namespace BitArrayPrependMultidim

/-- Representation of an N-dimensional boolean array: either a plain `Array{Bool, N}`
(`isBit = false`) or a `BitArray{N}` (`isBit = true`), with shape `dims` and linear
column-major elements `data`. -/
structure BoolArray where
  isBit : Bool
  dims : List Nat
  data : List Bool
  deriving DecidableEq, Repr

-- Source: base/bitarray.jl:498, 536 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- BitArray(A::AbstractArray{<:Any,N}) where {N} = BitArray{N}(A)
-- BitArray(x::BitArray) = copy(x)
/-- `BitArray(items)` preserves dimensionality `N = items.dims.length` (`BitArray{N}`). -/
def bitArrayConstructor (items : BoolArray) : BoolArray :=
  { isBit := true, dims := items.dims, data := items.data }

/-- Call-depth-bounded evaluation outcome of `prepend!(B::BitVector, items)`. -/
inductive PrependOutcome where
  | ok (result : List Bool)
  | stackOverflow
  deriving DecidableEq, Repr

-- Source: base/bitarray.jl:777-795 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- function prepend!(B::BitVector, items::BitVector)
--     ...
--     copy_chunks!(Bc, 1 + n1, Bc, 1, n0)
--     copy_chunks!(Bc, 1, items.chunks, 1, n1)
--     return B
-- end
-- prepend!(B::BitVector, items) = prepend!(B, BitArray(items))
/-- Source-faithful dispatch model of `prepend!(B::BitVector, items)` for any call-stack
depth bound `fuel`. Dispatches to the `BitVector` specialization iff `items` is a
1-dimensional `BitArray` (`isBit = true ∧ dims.length = 1`); otherwise calls
`prepend!(B, BitArray(items))`. -/
def prependBitVector (fuel : Nat) (B : List Bool) (items : BoolArray) : PrependOutcome :=
  match fuel with
  | 0 => .stackOverflow
  | fuel' + 1 =>
      if items.isBit && items.dims.length == 1 then
        .ok (items.data ++ B)
      else
        prependBitVector fuel' B (bitArrayConstructor items)

/-- Exact divergence proof for ALL finite stack depths `fuel`: whenever `items` has rank
`N ≠ 1` (e.g. a `Matrix{Bool}` or `BitMatrix`), `BitArray(items)` preserves rank `N ≠ 1`,
so dispatch loops in `prepend!(::BitVector, items)` forever. -/
theorem prependBitVector_diverges_all_fuel
    (B : List Bool) (items : BoolArray) (hRank : items.dims.length ≠ 1) :
    ∀ fuel : Nat, prependBitVector fuel B items = .stackOverflow := by
  intro fuel
  induction fuel generalizing items with
  | zero => rfl
  | succ k ih =>
      unfold prependBitVector
      have hCond : (items.isBit && items.dims.length == 1) = false := by
        cases hlen : (items.dims.length == 1) with
        | true =>
            exfalso
            exact hRank (beq_iff_eq.mp hlen)
        | false =>
            simp
      simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      exact ih (bitArrayConstructor items) hRank

/-- Public-API contract (matching `prepend!(::Vector{Bool}, items)` in `base/array.jl:1455-1520`):
for every 1-based `BitVector` `B` and finite 1-based boolean array `items`, `prepend!(B, items)`
terminates at some finite call depth and returns `items.data ++ B`. -/
def BitVectorPrependTerminatesWithElements : Prop :=
  ∀ (B : List Bool) (items : BoolArray),
    items.data.length = items.dims.foldl (· * ·) 1 →
    ∃ fuel : Nat, prependBitVector fuel B items = .ok (items.data ++ B)

/-- Reasonable-input tier using `ReasonableArray` and `ReasonableShape`. -/
def BitVectorPrependTerminatesWithElementsReasonable : Prop :=
  ∀ (B : List Bool) (items : BoolArray),
    ReasonableArray [(1, Int.ofNat B.length)] B.length →
    ReasonableArray (items.dims.map fun d => (1, Int.ofNat d)) items.data.length →
    items.data.length = items.dims.foldl (· * ·) 1 →
    ∃ fuel : Nat, prependBitVector fuel B items = .ok (items.data ++ B)

theorem bitVectorPrependTerminates_weaken :
    BitVectorPrependTerminatesWithElements → BitVectorPrependTerminatesWithElementsReasonable :=
  fun h B items _ _ hlen => h B items hlen

/-- Concrete 2×2 `Matrix{Bool}` `[true false; false true]` in column-major order. -/
def witnessBoolMatrix : BoolArray :=
  { isBit := false, dims := [2, 2], data := [true, false, false, true] }

theorem bitVectorPrependTerminates_reasonable_refuted :
    ¬ BitVectorPrependTerminatesWithElementsReasonable := by
  intro h
  obtain ⟨fuel, hOk⟩ := h [false] witnessBoolMatrix
    (by decide) (by decide) (by decide)
  have hDiv := prependBitVector_diverges_all_fuel [false] witnessBoolMatrix (by decide) fuel
  rw [hDiv] at hOk
  cases hOk

theorem bitVectorPrependTerminates_refuted :
    ¬ BitVectorPrependTerminatesWithElements :=
  fun h => bitVectorPrependTerminates_reasonable_refuted
    (bitVectorPrependTerminates_weaken h)

end BitArrayPrependMultidim

/-!
## 4. `replace`: `_replace!(new, res, A, count)` indexes `similar(A)` with `eachindex(A)`, crashing on `ReshapedReinterpretArray`

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `base/reinterpretarray.jl:231`: `similar(a::ReinterpretArray, T::Type, d::Dims) = similar(a.parent, T, d)`
- `base/reinterpretarray.jl:263-269`: `IndexStyle(::Type{ReinterpretArray{T,N,S,A,true}})` returns `IndexSCartesian2{K}()`
  when `aligned_sizeof(T) < aligned_sizeof(S)` and `IndexStyle(A) === IndexLinear()`
- `base/reinterpretarray.jl:287`: `eachindex(::IndexSCartesian2{K}, A::ReshapedReinterpretArray)` returns `SCartesianIndices2{K}`
- `base/set.jl:842-851, 895-896, 947-976`: `replace` / `_replace!` loops `for i in eachindex(A); res[i] = y; end`
-/
namespace SetReplaceReinterpret

/-- IndexStyle values relevant to `Array` and `ReshapedReinterpretArray`. -/
inductive IdxStyle where
  | indexLinear
  | indexCartesian
  | indexSCartesian2 (K : Nat)
  deriving DecidableEq, Repr

/-- Index tokens yielded by `eachindex`. -/
inductive IdxToken where
  | lin (i : Nat)
  | cart (r c : Nat)
  | scart2 (K i j : Nat)
  deriving DecidableEq, Repr

/-- Source 2D array: either a plain `Matrix{Int}` or a `ReshapedReinterpretArray` whose
parent is a 1D `Vector` (`IndexLinear`) with element byte size ratio `sizeofS / sizeofT`. -/
structure SrcMatrix where
  nrows : Nat
  ncols : Nat
  isReshapedReinterpret : Bool
  sizeofT : Nat
  sizeofS : Nat
  data : List Int -- column-major, length = nrows * ncols
  deriving DecidableEq, Repr

-- Source: base/reinterpretarray.jl:263-269 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- function IndexStyle(::Type{ReinterpretArray{T,N,S,A,true}}) where {T,N,S,A<:AbstractArray{S}}
--     if aligned_sizeof(T) < aligned_sizeof(S)
--         IndexStyle(A) === IndexLinear() && return IndexSCartesian2{aligned_sizeof(S) ÷ aligned_sizeof(T)}()
--         return IndexCartesian()
--     end
--     return IndexStyle(A)
-- end
def indexStyleOf (A : SrcMatrix) : IdxStyle :=
  if A.isReshapedReinterpret then
    if A.sizeofT < A.sizeofS then
      .indexSCartesian2 (A.sizeofS / A.sizeofT)
    else
      .indexLinear
  else
    .indexLinear

-- Source: base/reinterpretarray.jl:287 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- eachindex(::IndexSCartesian2{K}, A::ReshapedReinterpretArray) where {K} =
--     SCartesianIndices2{K}(eachindex(IndexLinear(), parent(A)))
/-- Index sequence returned by `eachindex(A)`. -/
def eachindexOf (A : SrcMatrix) : List IdxToken :=
  match indexStyleOf A with
  | .indexLinear =>
      (List.range (A.nrows * A.ncols)).map fun k => .lin (k + 1)
  | .indexCartesian =>
      (List.range A.ncols).flatMap fun c =>
        (List.range A.nrows).map fun r => .cart (r + 1) (c + 1)
  | .indexSCartesian2 K =>
      (List.range A.ncols).flatMap fun j =>
        (List.range K).map fun i => .scart2 K (i + 1) (j + 1)

/-- Reading `A[tok]` for any token returned by `eachindex(A)`. -/
def getindexSrc (A : SrcMatrix) (tok : IdxToken) : Option Int :=
  match tok with
  | .lin k =>
      if 1 ≤ k ∧ k ≤ A.data.length then A.data[k - 1]? else none
  | .cart r c =>
      if 1 ≤ r ∧ r ≤ A.nrows ∧ 1 ≤ c ∧ c ≤ A.ncols then
        A.data[(c - 1) * A.nrows + (r - 1)]?
      else none
  | .scart2 K i j =>
      if A.isReshapedReinterpret ∧ A.nrows = K ∧ 1 ≤ i ∧ i ≤ K ∧ 1 ≤ j ∧ j ≤ A.ncols then
        A.data[(j - 1) * K + (i - 1)]?
      else none

/-- Writing `res[tok] = y` on `res = similar(A)` (`Matrix{Int}`).
`Matrix{Int}` does not implement `setindex!` for `SCartesianIndex2`, throwing
`ErrorException("setindex! for Matrix with types Tuple{SCartesianIndex2} is not supported")`. -/
def setindexDenseMatrix (nrows ncols : Nat) (buf : List Int) (tok : IdxToken) (y : Int) :
    Except String (List Int) :=
  match tok with
  | .lin k =>
      if 1 ≤ k ∧ k ≤ buf.length then .ok (buf.set (k - 1) y) else .error "BoundsError"
  | .cart r c =>
      if 1 ≤ r ∧ r ≤ nrows ∧ 1 ≤ c ∧ c ≤ ncols then
        .ok (buf.set ((c - 1) * nrows + (r - 1)) y)
      else .error "BoundsError"
  | .scart2 _ _ _ =>
      .error "setindex! for Matrix with types Tuple{SCartesianIndex2} is not supported"

-- Source: base/set.jl:947-976 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- function _replace!(new::Callable, res::AbstractArray, A::AbstractArray, count::Int)
--     c = 0
--     if count >= length(A) # simpler loop allows for SIMD
--         if res === A # for optimization only
--             ...
--         else
--             for i in eachindex(A)
--                 @inbounds Ai = A[i]
--                 y = new(Ai)
--                 @inbounds res[i] = y
--             end
--         end
--     else
--         ...
--     end
--     res
-- end
/-- Loop in `_replace!(new, res, A, count)` with `res !== A` and `count ≥ length(A)`:
iterates `i in eachindex(A)` and stores `res[i] = new(A[i])`. -/
def replaceLoop (new : Int → Int) (A : SrcMatrix) (toks : List IdxToken) (buf : List Int) :
    Except String (List Int) :=
  match toks with
  | [] => .ok buf
  | tok :: rest =>
      match getindexSrc A tok with
      | none => .error "BoundsError"
      | some ai =>
          match setindexDenseMatrix A.nrows A.ncols buf tok (new ai) with
          | .error e => .error e
          | .ok buf' => replaceLoop new A rest buf'

/-- Source-faithful model of `replace(new, A)` on a 2D `AbstractArray` (`base/set.jl:895-896`
allocating `res = similar(A)` via `base/reinterpretarray.jl:231` and calling `_replace!`). -/
def replaceOutOfPlace (new : Int → Int) (A : SrcMatrix) : Except String (List Int) :=
  let res0 := List.replicate (A.nrows * A.ncols) 0
  replaceLoop new A (eachindexOf A) res0

/-- Public-API contract of `replace(new, A)`: for every well-formed 1-based 2D array `A`
(including `ReshapedReinterpretArray`), `replace(new, A)` succeeds and returns a copy of
`A` with each element `x` replaced by `new(x)`. -/
def ReplaceMatchesElementwiseMap : Prop :=
  ∀ (A : SrcMatrix) (new : Int → Int),
    A.data.length = A.nrows * A.ncols →
    (A.isReshapedReinterpret = true →
      A.sizeofT > 0 ∧ A.sizeofT < A.sizeofS ∧
      A.sizeofS % A.sizeofT = 0 ∧ A.nrows = A.sizeofS / A.sizeofT) →
    replaceOutOfPlace new A = .ok (A.data.map new)

/-- Reasonable-input tier using `ReasonableArray` and `ReasonableInt`. -/
def ReplaceMatchesElementwiseMapReasonable : Prop :=
  ∀ (A : SrcMatrix) (new : Int → Int),
    ReasonableArray [(1, Int.ofNat A.nrows), (1, Int.ofNat A.ncols)] A.data.length →
    (∀ x ∈ A.data, ReasonableInt x) →
    A.data.length = A.nrows * A.ncols →
    (A.isReshapedReinterpret = true →
      A.sizeofT > 0 ∧ A.sizeofT < A.sizeofS ∧
      A.sizeofS % A.sizeofT = 0 ∧ A.nrows = A.sizeofS / A.sizeofT) →
    replaceOutOfPlace new A = .ok (A.data.map new)

theorem replaceMatchesElementwiseMap_weaken :
    ReplaceMatchesElementwiseMap → ReplaceMatchesElementwiseMapReasonable :=
  fun h A new _ _ hlen hre => h A new hlen hre

/-- Concrete witness: `A = reinterpret(reshape, Int32, Int64[1, 2])` (2×2 little-endian
elements `[1, 0, 2, 0]`, `sizeof(Int32) = 4 < sizeof(Int64) = 8`, `K = 2`). -/
def witnessReinterpret : SrcMatrix :=
  { nrows := 2
    ncols := 2
    isReshapedReinterpret := true
    sizeofT := 4
    sizeofS := 8
    data := [1, 0, 2, 0] }

def replaceOneWithNine (x : Int) : Int := if x == 1 then 9 else x

theorem replace_reshaped_reinterpret_fails :
    replaceOutOfPlace replaceOneWithNine witnessReinterpret =
      .error "setindex! for Matrix with types Tuple{SCartesianIndex2} is not supported" ∧
    witnessReinterpret.data.map replaceOneWithNine = [9, 0, 2, 0] := by
  decide

theorem replaceMatchesElementwiseMap_reasonable_refuted :
    ¬ ReplaceMatchesElementwiseMapReasonable := by
  intro h
  have hEq := h witnessReinterpret replaceOneWithNine
    (by decide) (by decide) (by decide) (by decide)
  have ⟨hErr, _⟩ := replace_reshaped_reinterpret_fails
  rw [hErr] at hEq
  cases hEq

theorem replaceMatchesElementwiseMap_refuted :
    ¬ ReplaceMatchesElementwiseMap :=
  fun h => replaceMatchesElementwiseMap_reasonable_refuted
    (replaceMatchesElementwiseMap_weaken h)

end SetReplaceReinterpret

/-!
## 5. `SubArray`: `Base.unaliascopy` throws `InexactError` on small-integer index vectors longer than `typemax(eltype(idx))`

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `base/subarray.jl:119-131`: `unaliascopy(V::SubArray{T,N,A,I,LD})`
- `base/subarray.jl:136`: `_trimmedshape(i::AbstractArray{<:ScalarIndex}, rest...) = (length(i), _trimmedshape(rest...)...)`
- `base/subarray.jl:153`: `_trimmedindex(i::AbstractArray{<:ScalarIndex}) = oftype(i, reshape(eachindex(IndexLinear(), i), axes(i)))`
-/
namespace SubArrayUnaliasCopyUInt8

/-- A 1D `SubArray` `view(parent, idx)` backed by a 1-based `Vector{Int}` `parent` and a
1-based integer index vector `idx : List (JInt t)` (`Vector{T}` for `T <: BitInteger`). -/
structure VecSubArray (t : IntTy) where
  parent : List Int
  idx : List (JInt t)
  deriving DecidableEq, Repr

/-- Elementwise values `collect(V)` of `view(parent, idx)`. -/
def collectViewAux {t : IntTy} (parent : List Int) : List (JInt t) → Jl (List Int)
  | [] => .ok []
  | j :: rest =>
      if (1 : Int) ≤ j.val ∧ j.val ≤ Int.ofNat parent.length then
        match parent[(j.val - 1).toNat]? with
        | some v =>
            match collectViewAux parent rest with
            | .error e => .error e
            | .ok vs => .ok (v :: vs)
        | none => .error .boundsError
      else
        .error .boundsError

def collectView {t : IntTy} (V : VecSubArray t) : Jl (List Int) :=
  collectViewAux V.parent V.idx

/-- Convert a list of 1-based `Int` indices elementwise to `Vector{T}` (`oftype(i, ...)`). -/
def convertIndices (fn : String) (t : IntTy) : List Int → Jl (List (JInt t))
  | [] => .ok []
  | x :: rest =>
      match JInt.convert fn t x with
      | .error e => .error e
      | .ok v =>
          match convertIndices fn t rest with
          | .error e => .error e
          | .ok vs => .ok (v :: vs)

-- Source: base/subarray.jl:153 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- _trimmedindex(i::AbstractArray{<:ScalarIndex}) = oftype(i, reshape(eachindex(IndexLinear(), i), axes(i)))
/-- Source-faithful model of `_trimmedindex(i)` for `Vector{JInt t}`: converts
`1:length(i)` (`eachindex(IndexLinear(), i)`) elementwise via `convert(T, k)` (`oftype`). -/
def trimmedIndex (t : IntTy) (len : Nat) : Jl (List (JInt t)) :=
  convertIndices "trunc" t ((List.range len).map fun k => Int.ofNat (k + 1))

-- Source: base/subarray.jl:119-131 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- function unaliascopy(V::SubArray{T,N,A,I,LD}) where {T,N,A<:Array,I<:Tuple{Vararg{Union{ScalarIndex,AbstractRange{<:ScalarIndex},Array{<:Union{ScalarIndex,AbstractCartesianIndex}}}}},LD}
--     dest = Array{T}(undef, _trimmedshape(V.indices...))
--     trimmedpind = _trimmedpind(V.indices...)
--     vdest = trimmedpind isa Tuple{Vararg{Union{Slice,Colon}}} ? dest : view(dest, trimmedpind...)
--     copyto!(vdest, view(V, _trimmedvind(V.indices...)...))
--     indices = map(_trimmedindex, V.indices)
--     ...
--     SubArray{T,N,A,I,LD}(dest, indices, offset1, stride1)
-- end
/-- Source-faithful model of `Base.unaliascopy(view(parent, idx))` for 1D `SubArray`
with `Vector{JInt t}` indices. -/
def unaliascopyVecSubArray {t : IntTy} (V : VecSubArray t) : Jl (VecSubArray t) :=
  match collectView V with
  | .error e => .error e
  | .ok dest =>
      match trimmedIndex t V.idx.length with
      | .error e => .error e
      | .ok newIdx => .ok { parent := dest, idx := newIdx }

/-- Helper: `convertIndices fn t xs` returns `.error (.inexactError fn)` whenever any
element of `xs` lies outside `[t.min, t.max]`. -/
private theorem convertIndices_fails_of_oob (fn : String) (t : IntTy) (xs : List Int)
    (x : Int) (hx : x ∈ xs) (hoob : ¬ (t.min ≤ x ∧ x ≤ t.max)) :
    convertIndices fn t xs = .error (.inexactError fn) := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
      unfold convertIndices
      cases hx with
      | head =>
          simp only [JInt.convert, hoob, ↓reduceDIte]
      | tail _ hmem =>
          have hrest := ih hmem
          cases hconv : JInt.convert fn t a with
          | error e =>
              unfold JInt.convert at hconv
              split at hconv <;> cases hconv
              rfl
          | ok v =>
              simp only [hrest]

theorem trimmedIndex_inexact_of_gt_max (t : IntTy) (len : Nat)
    (hgt : t.max < Int.ofNat len) (hpos : 1 ≤ len) :
    trimmedIndex t len = .error (.inexactError "trunc") := by
  unfold trimmedIndex
  have hmem : Int.ofNat len ∈ (List.range len).map (fun k => Int.ofNat (k + 1)) := by
    refine List.mem_map.mpr ⟨len - 1, List.mem_range.mpr (by omega), ?_⟩
    exact congrArg Int.ofNat (by omega)
  have hoob : ¬ (t.min ≤ Int.ofNat len ∧ Int.ofNat len ≤ t.max) := by omega
  exact convertIndices_fails_of_oob "trunc" t _ (Int.ofNat len) hmem hoob

/-- Public-API contract (`base/abstractarray.jl:1582`): for every valid in-bounds 1-based
`SubArray` `V = view(parent, idx)` (where `collect(V)` succeeds), `Base.unaliascopy(V)`
must succeed and preserve all logical elements `collect(unaliascopy(V)) == collect(V)`. -/
def SubArrayUnaliasCopySucceeds : Prop :=
  ∀ (t : IntTy) (V : VecSubArray t),
    (∀ j ∈ V.idx, (1 : Int) ≤ j.val ∧ j.val ≤ Int.ofNat V.parent.length) →
    ∃ V', unaliascopyVecSubArray V = .ok V' ∧ collectView V' = collectView V

/-- Reasonable-input tier using `ReasonableArray` and `ReasonableInt` / `ReasonableJInt`. -/
def SubArrayUnaliasCopySucceedsReasonable : Prop :=
  ∀ (t : IntTy) (V : VecSubArray t),
    ReasonableArray [(1, Int.ofNat V.parent.length)] V.parent.length →
    ReasonableArray [(1, Int.ofNat V.idx.length)] V.idx.length →
    (∀ x ∈ V.parent, ReasonableInt x) →
    (∀ j ∈ V.idx, ReasonableJInt j) →
    (∀ j ∈ V.idx, (1 : Int) ≤ j.val ∧ j.val ≤ Int.ofNat V.parent.length) →
    ∃ V', unaliascopyVecSubArray V = .ok V' ∧ collectView V' = collectView V

theorem subArrayUnaliasCopySucceeds_weaken :
    SubArrayUnaliasCopySucceeds → SubArrayUnaliasCopySucceedsReasonable :=
  fun h t V _ _ _ _ hin => h t V hin

/-- Concrete witness: `parent = [10, 20]` (2 elements!), `idx = fill(UInt8(1), 256)`.
Every index is `1` (in bounds for `[10, 20]`), yet `unaliascopy` throws `InexactError`. -/
def witnessUInt8SubArray : VecSubArray .u8 :=
  { parent := [10, 20], idx := List.replicate 256 (JInt.lit .u8 1) }

private theorem collectViewAux_replicate_one (v0 : Int) (rest : List Int) (n : Nat) :
    collectViewAux (v0 :: rest) (List.replicate n (JInt.lit .u8 1)) =
      .ok (List.replicate n v0) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      have h1 : (JInt.lit .u8 1).val = 1 := by decide
      have hbounds : (1 : Int) ≤ 1 ∧ (1 : Int) ≤ Int.ofNat (rest.length + 1) :=
        ⟨Int.le_refl 1, Int.ofNat_le.mpr (Nat.succ_pos _)⟩
      simp only [List.replicate_succ, collectViewAux, h1, List.length_cons, hbounds, and_self,
        ↓reduceIte, Int.sub_self, Int.toNat_zero, List.getElem?_cons_zero, ih]

theorem witnessUInt8SubArray_unaliascopy_inexact :
    unaliascopyVecSubArray witnessUInt8SubArray = .error (.inexactError "trunc") := by
  unfold unaliascopyVecSubArray collectView witnessUInt8SubArray
  rw [collectViewAux_replicate_one 10 [20] 256]
  simp only [List.length_replicate]
  rw [trimmedIndex_inexact_of_gt_max .u8 256 (by decide) (by decide)]

theorem subArrayUnaliasCopySucceeds_reasonable_refuted :
    ¬ SubArrayUnaliasCopySucceedsReasonable := by
  intro h
  have hParentAx : ReasonableArray [(1, Int.ofNat witnessUInt8SubArray.parent.length)]
      witnessUInt8SubArray.parent.length := by
    change ReasonableArray [(1, 2)] 2; decide
  have hIdxAx : ReasonableArray [(1, Int.ofNat witnessUInt8SubArray.idx.length)]
      witnessUInt8SubArray.idx.length := by
    change ReasonableArray [(1, Int.ofNat (List.replicate 256 (JInt.lit .u8 1)).length)]
      (List.replicate 256 (JInt.lit .u8 1)).length
    simp only [List.length_replicate]
    decide
  have hParentVals : ∀ x ∈ witnessUInt8SubArray.parent, ReasonableInt x := by decide
  have hIdxVals : ∀ j ∈ witnessUInt8SubArray.idx, ReasonableJInt j := by
    intro j hj
    have hEq := List.eq_of_mem_replicate hj
    subst hEq
    decide
  have hInBounds : ∀ j ∈ witnessUInt8SubArray.idx,
      (1 : Int) ≤ j.val ∧ j.val ≤ Int.ofNat witnessUInt8SubArray.parent.length := by
    intro j hj
    have hEq := List.eq_of_mem_replicate hj
    subst hEq
    decide
  obtain ⟨V', hOk, _⟩ := h .u8 witnessUInt8SubArray hParentAx hIdxAx hParentVals hIdxVals hInBounds
  rw [witnessUInt8SubArray_unaliascopy_inexact] at hOk
  cases hOk

theorem subArrayUnaliasCopySucceeds_refuted :
    ¬ SubArrayUnaliasCopySucceeds :=
  fun h => subArrayUnaliasCopySucceeds_reasonable_refuted
    (subArrayUnaliasCopySucceeds_weaken h)

end SubArrayUnaliasCopyUInt8

/-!
## 6. `prepend!`: `_prepend!(a::Vector, ::HasShape, iter)` skips `unalias`, silently corrupting `prepend!(a, Iterators.reverse(a))`

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `base/array.jl:1455-1493`: `prepend!` docstring (no aliasing warning) and
  `prepend!(a::Vector{T}, items::Union{AbstractVector{<:T},Tuple})` which explicitly
  unaliases `items` from `a` ("growing at the front moves the data of `a`, which a view of
  `a` would then misread")
- `base/array.jl:1499-1511`: `_prepend!(a::Vector, ::Union{HasLength,HasShape}, iter)`
  omits unaliasing and mutates `a` via `pushfirst!` while iterating `iter`
- `base/iterators.jl:136-141`: `iterate(A::Reverse{<:AbstractArray}, ...)` indexes live `A.itr[idx]`
-/
namespace ArrayPrependReverseAlias

-- Source: base/array.jl:2317-2333 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
/-- `reverse!(a, 1, n)` on a 1-based vector `a` with `0 ≤ n ≤ a.length`. -/
def reversePrefix {α : Type} (a : List α) (n : Nat) : List α :=
  (a.take n).reverse ++ a.drop n

-- Source: base/iterators.jl:136-141 & base/array.jl:1499-1511 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- @propagate_inbounds function iterate(A::Reverse{<:AbstractArray}, state=(reverse(eachindex(A.itr)),))
--     y = iterate(state...)
--     y === nothing && return y
--     idx, itrs = y
--     (A.itr[idx], (state[1], itrs))
-- end
-- function _prepend!(a::Vector, ::Union{HasLength,HasShape}, iter)
--     @_terminates_locally_meta
--     require_one_based_indexing(a)
--     n = Int(length(iter))::Int
--     sizehint!(a, length(a) + n; first=true, shrink=false)
--     n = 0
--     for item in iter
--         n += 1
--         pushfirst!(a, item)
--     end
--     reverse!(a, 1, n)
--     a
-- end
/-- Loop in `_prepend!(a, HasShape{1}(), Iterators.reverse(a))` iterating over the
precomputed reversed 1-based indices `idxs = [len, len-1, ..., 1]` while reading from the
live vector `a` and calling `pushfirst!(a, item)`. -/
def prependReverseLoop (idxs : List Nat) (a : List Int) (n : Nat) : Jl (List Int) :=
  match idxs with
  | [] => .ok (reversePrefix a n)
  | idx :: rest =>
      if 1 ≤ idx ∧ idx ≤ a.length then
        match a[idx - 1]? with
        | some item => prependReverseLoop rest (item :: a) (n + 1)
        | none => .error .boundsError
      else
        .error .boundsError

/-- Source-faithful model of `prepend!(a, Iterators.reverse(a))` for a 1-based `Vector{Int}`. -/
def prependSelfReverse (a : List Int) : Jl (List Int) :=
  let revIndices := (List.range a.length).reverse.map (· + 1)
  prependReverseLoop revIndices a 0

/-- Public-API specification: `prepend!(a, Iterators.reverse(a))` inserts the elements of
`Iterators.reverse(a)` (i.e. `a.reverse`) at the front of `a`, matching
`prepend!(copy(a), collect(Iterators.reverse(a)))` and `prepend!(copy(a), view(a, end:-1:1))`. -/
def PrependSelfReverseMatchesCollect : Prop :=
  ∀ a : List Int,
    prependSelfReverse a = .ok (a.reverse ++ a)

/-- Reasonable-input tier using `ReasonableArray` and `ReasonableInt`. -/
def PrependSelfReverseMatchesCollectReasonable : Prop :=
  ∀ a : List Int,
    ReasonableArray [(1, Int.ofNat a.length)] a.length →
    (∀ x ∈ a, ReasonableInt x) →
    prependSelfReverse a = .ok (a.reverse ++ a)

theorem prependSelfReverseMatchesCollect_weaken :
    PrependSelfReverseMatchesCollect → PrependSelfReverseMatchesCollectReasonable :=
  fun h a _ _ => h a

/-- Concrete witness: `a = [1, 2, 3]`.
Actual `prepend!(a, Iterators.reverse(a))` yields `[3, 1, 1, 1, 2, 3]`,
whereas expected `a.reverse ++ a` is `[3, 2, 1, 1, 2, 3]`. -/
theorem prependSelfReverse_123_wrong :
    prependSelfReverse [1, 2, 3] = .ok [3, 1, 1, 1, 2, 3] ∧
    ([1, 2, 3] : List Int).reverse ++ [1, 2, 3] = [3, 2, 1, 1, 2, 3] := by
  decide

theorem prependSelfReverseMatchesCollect_reasonable_refuted :
    ¬ PrependSelfReverseMatchesCollectReasonable := by
  intro h
  have hEq := h [1, 2, 3] (by decide) (by decide)
  have ⟨hActual, hSpec⟩ := prependSelfReverse_123_wrong
  rw [hActual, hSpec] at hEq
  cases hEq

theorem prependSelfReverseMatchesCollect_refuted :
    ¬ PrependSelfReverseMatchesCollect :=
  fun h => prependSelfReverseMatchesCollect_reasonable_refuted
    (prependSelfReverseMatchesCollect_weaken h)

end ArrayPrependReverseAlias

end JuliaLean.Proofs.Bugs.ArrayAliasing
