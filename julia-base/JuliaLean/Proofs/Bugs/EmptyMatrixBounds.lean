import JuliaLean.Core
import JuliaLean.Reasonable
import JuliaLean.Reasonable.Array

/-!
# Refuted contracts: Memory Safety and Stdlib

Source-faithful Lean 4 models and formal refutations (full and reasonable-input tiers)
for ordinary 1-based Julia Base / stdlib bugs against pinned Julia master
`f755f49a9e41380d7da126b3c1db9fe7f83dd027`.
-/

namespace JuliaLean.Proofs.Bugs.EmptyMatrixBounds

open JuliaLean JuliaLean.Reasonable

/-!
## 1. `Sort.make_scratch` / `partialsort!`: floor division `div` undersizes `scratch`, causing `@inbounds` OOB write

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `base/sort.jl:97-108`:
  ```julia
  function partialsort!(v::AbstractVector, k::Union{Integer,OrdinalRange}, o::Ordering; scratch::Union{Nothing, Vector} = nothing)
      _sort!(v, BoolOptimization(Small{12}(BracketedSort(k))), o, (; scratch))
      maybeview(v, k)
  end
  ```
- `base/sort.jl:494-516`:
  ```julia
  """
      make_scratch(scratch::Union{Nothing, Vector}, T::Type, len::Integer)

  Return `(s, t)` where `t` is an `AbstractVector` of type `T` with length at least `len`
  that is backed by the `Vector` `s`. If `scratch !== nothing`, then `s === scratch`.
  """
  function make_scratch(scratch::Vector, T::Type, len::Integer)
      len_bytes = len * sizeof(T)
      len_scratch = div(len_bytes, sizeof(eltype(scratch)))
      len_scratch > length(scratch) && resize!(scratch, len_scratch)
      scratch, reinterpret(T, scratch)
  end
  ```
- `base/sort.jl:1088-1111, 1125-1136`:
  `ScratchQuickSort` allocates `scratch, t = make_scratch(scratch, eltype(v), hi-lo+1)` and then
  calls `partition!(t, lo, hi, -offset, o, v, rev, v, -offset)` which executes
  `@inbounds t[(fx ? hi : lo) - offset] = x` across `1:(hi-lo+1)`.

Because `make_scratch` uses floor division `div(len_bytes, sizeof(eltype(scratch)))` instead of
ceiling division `cld(len_bytes, sizeof(eltype(scratch)))`, whenever `len * sizeof(T)` is not a
multiple of `sizeof(eltype(scratch))` (for example `T = Float32` or `Int8`, `eltype(scratch) = Int64`,
`len = 25`), `scratch` is resized to `len_scratch = 12` (96 bytes) or `3` (24 bytes), so
`reinterpret(T, scratch)` has length `24 < 25`. `ScratchQuickSort`'s `partition!` then writes
`@inbounds t[25] = x` past the end of the backing heap buffer (up to 7 bytes out of bounds for
`Int8` with `Int64[]` scratch).
-/
namespace SortMakeScratchDivOob

/-- Concrete `isbits` element types used in sorting scratch buffers. -/
inductive BitsElemTy where
  | int8
  | int16
  | int32
  | float32
  | int64
  | float64
  | bytes3
  deriving DecidableEq, Repr

/-- Exact `sizeof(T)` in bytes for `BitsElemTy`. -/
def elemSizeof : BitsElemTy → Nat
  | .int8 => 1
  | .int16 => 2
  | .int32 => 4
  | .float32 => 4
  | .int64 => 8
  | .float64 => 8
  | .bytes3 => 3

/-- Outcome of `make_scratch(scratch, T, len)` followed by a `ScratchQuickSort` `partition!`
write to `t[1..len]` (`@inbounds t[idx] = x`). -/
inductive ScratchOutcome where
  | ok (tLen : Nat)
  | reinterpretError (msg : String)
  | oobWrite (tLen : Nat) (writeIdx : Nat)
  deriving DecidableEq, Repr

-- Source: base/sort.jl:507-516 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- function make_scratch(scratch::Vector{T}, ::Type{T}, len::Integer) where T
--     len > length(scratch) && resize!(scratch, len)
--     scratch, scratch
-- end
-- function make_scratch(scratch::Vector, T::Type, len::Integer)
--     len_bytes = len * sizeof(T)
--     len_scratch = div(len_bytes, sizeof(eltype(scratch)))
--     len_scratch > length(scratch) && resize!(scratch, len_scratch)
--     scratch, reinterpret(T, scratch)
-- end
/-- Source-faithful model of `Base.Sort.make_scratch(scratch, T, len)` for a backing
`Vector{scratchTy}` of initial length `initScratchLen` requesting `len` elements of type `T`. -/
def makeScratchActual (scratchTy T : BitsElemTy) (initScratchLen len : Nat) : ScratchOutcome :=
  if scratchTy == T then
    let newLen := if len > initScratchLen then len else initScratchLen
    .ok newLen
  else
    let lenBytes := len * elemSizeof T
    let lenScratch := lenBytes / elemSizeof scratchTy
    let newScratchLen := if lenScratch > initScratchLen then lenScratch else initScratchLen
    let totalBytes := newScratchLen * elemSizeof scratchTy
    if totalBytes % elemSizeof T != 0 then
      .reinterpretError "ArgumentError: cannot reinterpret an array with incompatible byte size"
    else
      .ok (totalBytes / elemSizeof T)

-- Source: base/sort.jl:1093-1111, 1125-1136 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- scratch, t = make_scratch(scratch, eltype(v), hi-lo+1)
-- ...
-- @inbounds t[(fx ? hi : lo) - offset] = x   # accesses index `len` when `fx = true` at `lo = 1, hi = len, offset = 0`
/-- Source-faithful model of `ScratchQuickSort` allocating scratch via `make_scratch` and then
performing an `@inbounds` write to `t[len]` during `partition!` (which occurs on the first element
ordered after the pivot when `lo = 1`, `hi = len`, `offset = 0`, `len > 20`). -/
def scratchQuickSortPartitionWrite (scratchTy T : BitsElemTy) (initScratchLen len : Nat) : ScratchOutcome :=
  match makeScratchActual scratchTy T initScratchLen len with
  | .reinterpretError msg => .reinterpretError msg
  | .oobWrite tLen idx => .oobWrite tLen idx
  | .ok tLen =>
      if len > 0 ∧ len > tLen then
        .oobWrite tLen len
      else
        .ok tLen

/-- Public contract (`base/sort.jl:497-501` and memory-safety invariant of `partialsort!` /
`ScratchQuickSort`): for any concrete `isbits` scratch element type `scratchTy`, target element
type `T`, initial scratch length `initScratchLen`, and requested length `len > 0` where
`elemSizeof T` divides `elemSizeof scratchTy` (so `reinterpret(T, ::Vector{scratchTy})` is always
valid), `make_scratch` returns a `t` of length at least `len` and `partition!` never performs an
`@inbounds` out-of-bounds write. -/
def MakeScratchSufficientAndInbounds : Prop :=
  ∀ (scratchTy T : BitsElemTy) (initScratchLen len : Nat),
    len > 0 →
    elemSizeof scratchTy % elemSizeof T = 0 →
    ∃ tLen,
      makeScratchActual scratchTy T initScratchLen len = .ok tLen ∧
      len ≤ tLen ∧
      scratchQuickSortPartitionWrite scratchTy T initScratchLen len = .ok tLen

/-- Reasonable-input tier of `MakeScratchSufficientAndInbounds` (1-based `ReasonableShape`
for both the input vector and initial scratch vector). -/
def MakeScratchSufficientAndInboundsReasonable : Prop :=
  ∀ (scratchTy T : BitsElemTy) (initScratchLen len : Nat),
    ReasonableShape [Int.ofNat initScratchLen] →
    ReasonableShape [Int.ofNat len] →
    len > 0 →
    elemSizeof scratchTy % elemSizeof T = 0 →
    ∃ tLen,
      makeScratchActual scratchTy T initScratchLen len = .ok tLen ∧
      len ≤ tLen ∧
      scratchQuickSortPartitionWrite scratchTy T initScratchLen len = .ok tLen

theorem makeScratchSufficientAndInbounds_weaken :
    MakeScratchSufficientAndInbounds → MakeScratchSufficientAndInboundsReasonable :=
  fun h st T islen len _ _ hpos hdiv => h st T islen len hpos hdiv

/-- Witness 1: `partialsort!(Float32.(25:-1:1), 10; scratch=Int64[])`:
`len = 25`, `sizeof(Float32) = 4`, `sizeof(Int64) = 8`, `div(100, 8) = 12` `Int64`s = 24 `Float32`s,
so `partition!` writes `@inbounds t[25]` out of bounds on a 24-element buffer. -/
theorem make_scratch_float32_int64_25_oob :
    makeScratchActual .int64 .float32 0 25 = .ok 24 ∧
    scratchQuickSortPartitionWrite .int64 .float32 0 25 = .oobWrite 24 25 := by
  decide

/-- Witness 2: `partialsort!(Int8.(25:-1:1), 10; scratch=Int64[])`:
`len = 25`, `sizeof(Int8) = 1`, `sizeof(Int64) = 8`, `div(25, 8) = 3` `Int64`s = 24 `Int8`s,
so `partition!` writes `@inbounds t[25]` out of bounds. -/
theorem make_scratch_int8_int64_25_oob :
    makeScratchActual .int64 .int8 0 25 = .ok 24 ∧
    scratchQuickSortPartitionWrite .int64 .int8 0 25 = .oobWrite 24 25 := by
  decide

/-- Witness 3: `partialsort!(Int8.(31:-1:1), 10; scratch=Int64[])`:
`len = 31`, `div(31, 8) = 3` `Int64`s = 24 `Int8`s, writing up to 7 bytes past the end of the buffer. -/
theorem make_scratch_int8_int64_31_oob :
    makeScratchActual .int64 .int8 0 31 = .ok 24 ∧
    scratchQuickSortPartitionWrite .int64 .int8 0 31 = .oobWrite 24 31 := by
  decide

theorem makeScratchSufficientAndInbounds_reasonable_refuted :
    ¬ MakeScratchSufficientAndInboundsReasonable := by
  intro h
  have ⟨tLen, hmk, hle, _⟩ := h .int64 .float32 0 25 (by decide) (by decide) (by decide) (by decide)
  have hact : makeScratchActual .int64 .float32 0 25 = .ok 24 := make_scratch_float32_int64_25_oob.1
  rw [hact] at hmk
  injection hmk with ht
  subst ht
  omega

theorem makeScratchSufficientAndInbounds_refuted :
    ¬ MakeScratchSufficientAndInbounds :=
  fun h => makeScratchSufficientAndInbounds_reasonable_refuted
    (makeScratchSufficientAndInbounds_weaken h)

end SortMakeScratchDivOob

/-!
## 2. `Broadcast`: `B[mask] .= true` on `BitArray` leaks internal `BitMaskedBitArray`, crashing chained `.=`

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `base/broadcast.jl:1258-1285`:
  ```julia
  struct BitMaskedBitArray{N,M}
      parent::BitArray{N}
      mask::BitArray{M}
      BitMaskedBitArray{N,M}(parent, mask) where {N,M} = new(parent, mask)
  end
  Base.@propagate_inbounds dotview(B::BitArray, i::BitArray) = BitMaskedBitArray(B, i)
  # Override materialize! to prevent the BitMaskedBitArray from escaping to an overridable method
  @inline materialize!(B::BitMaskedBitArray, bc::Broadcasted{<:Any,<:Any,typeof(identity),Tuple{Bool}}) = fill!(B, bc.args[1])
  @inline materialize!(B::BitMaskedBitArray, bc::Broadcasted{<:Any}) = materialize!(@inbounds(view(B.parent, B.mask)), bc)
  function Base.fill!(B::BitMaskedBitArray, b::Bool)
      Bc = B.parent.chunks
      Ic = B.mask.chunks
      @inbounds if b
          for i = 1:length(Bc)
              Bc[i] |= Ic[i]
          end
      else
          for i = 1:length(Bc)
              Bc[i] &= ~Ic[i]
          end
      end
      return B
  end
  ```

Although the comment at `base/broadcast.jl:1269` explicitly intends to prevent `BitMaskedBitArray`
from escaping, `materialize!(B::BitMaskedBitArray, bc::Broadcasted{...,typeof(identity),Tuple{Bool}})`
returns `fill!(B, bc.args[1])`, which returns `B::BitMaskedBitArray` directly to the caller!
Because `BitMaskedBitArray` is neither an `AbstractArray` nor iterable (no `length`, `size`, `axes`,
`getindex`, or `iterate`), any user code that uses the return value of `b[m] .= true` — most
notably ordinary chained broadcasted assignment `a[m] .= b[m] .= true` — crashes with
`MethodError: no method matching length(::Base.Broadcast.BitMaskedBitArray{1, 1})`, whereas
`Vector{Bool}` and non-`Bool`-scalar broadcasts (`b[m] .= [true, true]`) return `view(b, m)`
(`SubArray`) and succeed.
-/
namespace BroadcastBitMaskedBitArrayEscape

/-- Kind of target array and logical mask in `dest[mask] .= rhs`. -/
inductive ArrayKind where
  | bitArray
  | vectorBool
  deriving DecidableEq, Repr

/-- Broadcast RHS in `dest[mask] .= rhs`. -/
inductive BroadcastRhs where
  | boolScalar (b : Bool)
  | boolVector (xs : List Bool)
  deriving DecidableEq, Repr

/-- Value returned by `materialize!(dotview(dest, mask), bc)`. -/
inductive DotAssignReturn where
  | subArrayView (elems : List Bool)
  | bitMaskedBitArray (parentLen : Nat) (maskCount : Nat)
  deriving DecidableEq, Repr

/-- Outcome of chained broadcasted assignment `a[m] .= (b[m] .= rhs)`. -/
inductive ChainedOutcome where
  | ok (aAfter : List Bool) (bAfter : List Bool)
  | methodError (msg : String)
  | dimensionMismatch
  deriving DecidableEq, Repr

/-- Apply logical-mask fill to a boolean vector. -/
def maskFill (dest mask : List Bool) (b : Bool) : List Bool :=
  (dest.zip mask).map (fun (d, m) => if m then b else d)

/-- Apply logical-mask elementwise assignment from `xs` to `dest`. -/
def maskAssignVec : List Bool → List Bool → List Bool → Option (List Bool)
  | [], [], [] => some []
  | _ :: ds, true :: ms, x :: xs =>
      (maskAssignVec ds ms xs).map (x :: ·)
  | d :: ds, false :: ms, xs =>
      (maskAssignVec ds ms xs).map (d :: ·)
  | _, _, _ => none

/-- Extract the view elements `dest[mask]` as a list. -/
def viewElems (dest mask : List Bool) : List Bool :=
  ((dest.zip mask).filter (·.2)).map (·.1)

-- Source: base/broadcast.jl:1267-1285 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- Base.@propagate_inbounds dotview(B::BitArray, i::BitArray) = BitMaskedBitArray(B, i)
-- @inline materialize!(B::BitMaskedBitArray, bc::Broadcasted{<:Any,<:Any,typeof(identity),Tuple{Bool}}) = fill!(B, bc.args[1])
-- @inline materialize!(B::BitMaskedBitArray, bc::Broadcasted{<:Any}) = materialize!(@inbounds(view(B.parent, B.mask)), bc)
-- function Base.fill!(B::BitMaskedBitArray, b::Bool) ... return B end
/-- Source-faithful model of `b[m] .= rhs` returning `(updated_b, return_value)`. -/
def dotAssignActual (destKind maskKind : ArrayKind) (b m : List Bool) (rhs : BroadcastRhs) :
    Option (List Bool × DotAssignReturn) :=
  if b.length != m.length then none
  else
    match destKind, maskKind, rhs with
    | .bitArray, .bitArray, .boolScalar val =>
        let b' := maskFill b m val
        some (b', .bitMaskedBitArray b'.length (m.count true))
    | _, _, .boolScalar val =>
        let b' := maskFill b m val
        some (b', .subArrayView (viewElems b' m))
    | _, _, .boolVector xs =>
        match maskAssignVec b m xs with
        | none => none
        | some b' => some (b', .subArrayView (viewElems b' m))

/-- Source-faithful model of chained `a[m] .= b[m] .= rhs`: the outer broadcast requires
`length`/`axes` on the inner return value, which succeeds for `SubArray` (`AbstractArray`)
but throws `MethodError` on `Base.Broadcast.BitMaskedBitArray`. -/
def chainedDotAssignActual (destKind maskKind : ArrayKind) (a b m : List Bool) (rhs : BroadcastRhs) :
    ChainedOutcome :=
  if a.length != m.length || b.length != m.length then .dimensionMismatch
  else
    match dotAssignActual destKind maskKind b m rhs with
    | none => .dimensionMismatch
    | some (_, .bitMaskedBitArray _ _) =>
        .methodError "MethodError: no method matching length(::Base.Broadcast.BitMaskedBitArray{1, 1})"
    | some (b', .subArrayView elems) =>
        match maskAssignVec a m elems with
        | none => .dimensionMismatch
        | some a' => .ok a' b'

/-- Specification: `a[m] .= b[m] .= val` on equal-length boolean vectors `a, b, m` assigns
`val` to the masked positions of both `b` and `a`, matching `Vector{Bool}` semantics. -/
def chainedDotAssignSpec (a b m : List Bool) (val : Bool) : ChainedOutcome :=
  if a.length != m.length || b.length != m.length then .dimensionMismatch
  else .ok (maskFill a m val) (maskFill b m val)

/-- Public-API contract: for any equal-length `a, b, m` (`BitVector` or `Vector{Bool}`) and
scalar `val : Bool`, chained broadcasted assignment `a[m] .= b[m] .= val` must succeed and match
`Vector{Bool}` semantics without leaking an unusable internal `BitMaskedBitArray` wrapper. -/
def ChainedBitMaskedBroadcastMatchesVectorBool : Prop :=
  ∀ (destKind maskKind : ArrayKind) (a b m : List Bool) (val : Bool),
    a.length = m.length →
    b.length = m.length →
    chainedDotAssignActual destKind maskKind a b m (.boolScalar val) =
      chainedDotAssignSpec a b m val

/-- Reasonable-input tier of `ChainedBitMaskedBroadcastMatchesVectorBool`. -/
def ChainedBitMaskedBroadcastMatchesVectorBoolReasonable : Prop :=
  ∀ (destKind maskKind : ArrayKind) (a b m : List Bool) (val : Bool),
    ReasonableShape [Int.ofNat a.length] →
    ReasonableShape [Int.ofNat b.length] →
    ReasonableShape [Int.ofNat m.length] →
    a.length = m.length →
    b.length = m.length →
    chainedDotAssignActual destKind maskKind a b m (.boolScalar val) =
      chainedDotAssignSpec a b m val

theorem chainedBitMaskedBroadcastMatchesVectorBool_weaken :
    ChainedBitMaskedBroadcastMatchesVectorBool →
    ChainedBitMaskedBroadcastMatchesVectorBoolReasonable :=
  fun h dk mk a b m val _ _ _ ha hb => h dk mk a b m val ha hb

def witnessA : List Bool := [false, false, false, false]
def witnessB : List Bool := [false, false, false, false]
def witnessM : List Bool := [true, false, true, false]

/-- Witness: `a = falses(4); b = falses(4); m = BitVector([true, false, true, false]); a[m] .= b[m] .= true`
throws `MethodError` on `BitMaskedBitArray`, whereas `Vector{Bool}` succeeds with `[true, false, true, false]`. -/
theorem bitmasked_chained_assign_crashes :
    chainedDotAssignActual .bitArray .bitArray witnessA witnessB witnessM (.boolScalar true) =
      .methodError "MethodError: no method matching length(::Base.Broadcast.BitMaskedBitArray{1, 1})" ∧
    chainedDotAssignActual .vectorBool .bitArray witnessA witnessB witnessM (.boolScalar true) =
      .ok [true, false, true, false] [true, false, true, false] ∧
    chainedDotAssignSpec witnessA witnessB witnessM true =
      .ok [true, false, true, false] [true, false, true, false] := by
  decide

theorem chainedBitMaskedBroadcastMatchesVectorBool_reasonable_refuted :
    ¬ ChainedBitMaskedBroadcastMatchesVectorBoolReasonable := by
  intro h
  have hEq := h .bitArray .bitArray witnessA witnessB witnessM true
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have ⟨hAct, _, hSpec⟩ := bitmasked_chained_assign_crashes
  rw [hAct, hSpec] at hEq
  cases hEq

theorem chainedBitMaskedBroadcastMatchesVectorBool_refuted :
    ¬ ChainedBitMaskedBroadcastMatchesVectorBool :=
  fun h => chainedBitMaskedBroadcastMatchesVectorBool_reasonable_refuted
    (chainedBitMaskedBroadcastMatchesVectorBool_weaken h)

end BroadcastBitMaskedBitArrayEscape

/-!
## 3. `Statistics.cor`: `cor(x, x)` and `cor(X)` unconditionally return `1.0` on `NaN`, `Inf`, constant, and empty inputs

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`, `Statistics.jl` `59c5fece0f64`):
- `stdlib/Statistics/src/Statistics.jl:644-658`:
  ```julia
  function cov2cor!(C::AbstractMatrix{T}, xsd::AbstractArray=sqrt.(view(C, diagind(C)))) where T
      ...
      for j = 1:nx
          for i = 1:j-1
              C[i,j] = adjoint(C[j,i])
          end
          C[j,j] = oneunit(T)
          for i = j+1:nx
              C[i,j] = clampcor(C[i,j] / (xsd[i] * xsd[j]))
          end
      end
      return C
  end
  ```
- `stdlib/Statistics/src/Statistics.jl:746-780`:
  ```julia
  cor(x::AbstractVector{T}) where {T} =
      T === Missing ? missing : one(float(nonmissingtype(T)))
  cor(X::AbstractMatrix; dims::Int=1) = corm(X, _vmean(X, dims), dims)
  function cor(x::AbstractVector, y::AbstractVector)
      if x === y
          cor(x)
      else
          corm(x, mean(x), y, mean(y))
      end
  end
  function cor(x::AbstractVecOrMat, y::AbstractVecOrMat; dims::Int=1)
      if x === y
          cor(x; dims=dims)
      else
          corm(x, _vmean(x, dims), y, _vmean(y, dims), dims)
      end
  end
  ```

Because `cor(x, y)` short-circuits `if x === y; cor(x)` (which unconditionally returns `1.0`!) and
`cov2cor!(C)` unconditionally sets `C[j, j] = oneunit(T)` (ignoring whether column `j` has `NaN`,
`Inf`, zero variance, or `< 2` observations):
- `x = [NaN, 1.0, 2.0]`: `cor(x, x) === 1.0`, while `cor(x, copy(x)) === NaN`!
- `x = [1.0, 1.0, 1.0]`: `cor(x, x) === 1.0`, while `cor(x, copy(x)) === NaN`!
- `x = Float64[]`: `cor(x, x) === 1.0`, while `cor(x, copy(x))` throws `ArgumentError`!
- `X = [NaN 1.0; 2.0 3.0]`: `cor(X)[1, 1] === 1.0` and `cor(X, X)[1, 1] === 1.0`, while
  `cor(X, copy(X))[1, 1] === NaN`!
- `X = ones(3, 2)`: `cor(X) == [1.0 NaN; NaN 1.0]`, while `cor(X, copy(X)) == [NaN NaN; NaN NaN]`!
-/
namespace StatisticsCorSelfAliasDiagonalOne

/-- Extended float values needed to faithfully model `cor` on small exact integers plus `±Inf`/`NaN`. -/
inductive ExtVal where
  | finite (n : Int)
  | posInf
  | negInf
  | nan
  deriving DecidableEq, Repr

def reasonableExtVal : ExtVal → Prop
  | .finite n => ReasonableInt n
  | .posInf => True
  | .negInf => True
  | .nan => True

instance (v : ExtVal) : Decidable (reasonableExtVal v) := by
  cases v with
  | finite n => exact inferInstanceAs (Decidable (ReasonableInt n))
  | posInf => exact inferInstanceAs (Decidable True)
  | negInf => exact inferInstanceAs (Decidable True)
  | nan => exact inferInstanceAs (Decidable True)

/-- Whether a vector has well-defined nonzero finite sample variance (so its Pearson self-correlation
is `1.0`, as opposed to `NaN` or an empty-vector `ArgumentError`). -/
def hasDefinedSelfCor (xs : List ExtVal) : Bool :=
  match xs with
  | [] => false
  | x0 :: rest =>
      let allFinite := xs.all (fun v => match v with | .finite _ => true | _ => false)
      let hasDistinct := rest.any (fun v => v != x0)
      allFinite && hasDistinct

/-- Outcome of `cor(x, y)` on two `Float64` vectors. -/
inductive CorVecOutcome where
  | one
  | nan
  | argError (msg : String)
  deriving DecidableEq, Repr

/-- Source-faithful model of `corm(x, mean(x), y, mean(y))` when `x` and `y` have identical
element values (`x == y`), corresponding to `cor(x, copy(x))` (`Statistics.jl:714-736`).
Throws `ArgumentError` on empty vectors, returns `NaN` when any element is non-finite or all
elements are equal (`0.0 / 0.0` or `NaN / NaN`), and returns `1.0` otherwise. -/
def cormSameValues (xs : List ExtVal) : CorVecOutcome :=
  if xs.isEmpty then
    .argError "ArgumentError: correlation only defined for non-empty vectors"
  else if hasDefinedSelfCor xs then
    .one
  else
    .nan

-- Source: stdlib/Statistics/src/Statistics.jl:746-747, 761-767 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- cor(x::AbstractVector{T}) where {T} = T === Missing ? missing : one(float(nonmissingtype(T)))
-- function cor(x::AbstractVector, y::AbstractVector)
--     if x === y
--         cor(x)
--     else
--         corm(x, mean(x), y, mean(y))
--     end
-- end
/-- Source-faithful model of `cor(x, y)` parameterized by `sameObject : Bool` (`x === y`) for
two vectors with identical element values `xs`. -/
def corPairActual (sameObject : Bool) (xs : List ExtVal) : CorVecOutcome :=
  if sameObject then .one else cormSameValues xs

-- Source: stdlib/Statistics/src/Statistics.jl:644-658, 698-701, 754 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- C[j, j] = oneunit(T)
/-- Source-faithful model of the diagonal entry `cor(X)[j, j]` for a matrix column `col` (`Statistics.jl:652`):
`cov2cor!` unconditionally writes `oneunit(T)` (`1.0`). -/
def corMatrixDiagActual (_col : List ExtVal) : CorVecOutcome := .one

/-- Source-faithful model of `cor(X, copy(X))[j, j]` (`Statistics.jl:681-691, 706-707`):
divides `C[j, j] / (xsd[j] * xsd[j])`, yielding `1.0` iff column `j` has finite nonzero variance,
and `NaN` otherwise (for `NaN`, `Inf`, constant, or `< 2`-row columns). -/
def corMatrixPairDiagActual (col : List ExtVal) : CorVecOutcome :=
  if hasDefinedSelfCor col then .one else .nan

/-- Public-API referential-transparency contract: `cor(x, x)` must agree with `cor(x, copy(x))`
for every `Vector{Float64}` `x` (object identity `===` must not change observable results), and
for every matrix column `col`, `cor(X)[j, j]` must agree with `cor(X, copy(X))[j, j]`. -/
def CorAliasAndDiagConsistent : Prop :=
  (∀ (xs : List ExtVal), corPairActual true xs = corPairActual false xs) ∧
  (∀ (col : List ExtVal), corMatrixDiagActual col = corMatrixPairDiagActual col)

/-- Reasonable-input tier of `CorAliasAndDiagConsistent`. -/
def CorAliasAndDiagConsistentReasonable : Prop :=
  (∀ (xs : List ExtVal),
    ReasonableShape [Int.ofNat xs.length] →
    (∀ v ∈ xs, reasonableExtVal v) →
    corPairActual true xs = corPairActual false xs) ∧
  (∀ (col : List ExtVal),
    ReasonableShape [Int.ofNat col.length] →
    (∀ v ∈ col, reasonableExtVal v) →
    corMatrixDiagActual col = corMatrixPairDiagActual col)

theorem corAliasAndDiagConsistent_weaken :
    CorAliasAndDiagConsistent → CorAliasAndDiagConsistentReasonable :=
  fun ⟨h1, h2⟩ => ⟨fun xs _ _ => h1 xs, fun col _ _ => h2 col⟩

def witnessNanVec : List ExtVal := [.nan, .finite 1, .finite 2]
def witnessConstVec : List ExtVal := [.finite 1, .finite 1, .finite 1]
def witnessInfVec : List ExtVal := [.posInf, .finite 1, .finite 2]
def witnessEmptyVec : List ExtVal := []

/-- Witness 1: `x = [NaN, 1.0, 2.0]`: `cor(x, x) === 1.0` while `cor(x, copy(x)) === NaN`,
and `cor([NaN 1.0; 2.0 3.0])[1, 1] === 1.0` while `cor(X, copy(X))[1, 1] === NaN`. -/
theorem cor_nan_self_alias_returns_one :
    corPairActual true witnessNanVec = .one ∧
    corPairActual false witnessNanVec = .nan ∧
    corMatrixDiagActual witnessNanVec = .one ∧
    corMatrixPairDiagActual witnessNanVec = .nan := by
  decide

/-- Witness 2: `x = [1.0, 1.0, 1.0]` (zero variance): `cor(x, x) === 1.0` while `cor(x, copy(x)) === NaN`. -/
theorem cor_const_self_alias_returns_one :
    corPairActual true witnessConstVec = .one ∧
    corPairActual false witnessConstVec = .nan := by
  decide

/-- Witness 3: `x = Float64[]`: `cor(x, x) === 1.0` while `cor(x, copy(x))` throws `ArgumentError`. -/
theorem cor_empty_self_alias_returns_one :
    corPairActual true witnessEmptyVec = .one ∧
    corPairActual false witnessEmptyVec =
      .argError "ArgumentError: correlation only defined for non-empty vectors" := by
  decide

theorem corAliasAndDiagConsistent_reasonable_refuted :
    ¬ CorAliasAndDiagConsistentReasonable := by
  intro ⟨hvec, _⟩
  have hReas : ∀ v ∈ witnessNanVec, reasonableExtVal v := by
    intro v hv
    simp only [witnessNanVec, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> decide
  have hEq := hvec witnessNanVec (by decide) hReas
  have ⟨hT, hF, _, _⟩ := cor_nan_self_alias_returns_one
  rw [hT, hF] at hEq
  cases hEq

theorem corAliasAndDiagConsistent_refuted :
    ¬ CorAliasAndDiagConsistent :=
  fun h => corAliasAndDiagConsistent_reasonable_refuted
    (corAliasAndDiagConsistent_weaken h)

end StatisticsCorSelfAliasDiagonalOne

/-!
## 4. `LinearAlgebra._rdiv!`: `rdiv!(A, B)` / `A / B` on `0×0` `Bidiagonal` executes `@inbounds` OOB reads & writes (and segfaults)

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `stdlib/LinearAlgebra/src/bidiag.jl:1359-1397`:
  ```julia
  function _rdiv!(C::AbstractMatrix, A::AbstractMatrix, B::Bidiagonal)
      require_one_based_indexing(C, A, B)
      m, n = size(A)
      if size(B, 1) != n
          throw(DimensionMismatch(lazy"right hand side B needs first dimension of size $n, has size $(size(B,1))"))
      end
      mc, nc = size(C)
      if mc != m || nc != n
          throw(DimensionMismatch(lazy"expect output to have size ($m, $n), but got ($mc, $nc)"))
      end

      zi = findfirst(iszero, B.dv)
      isnothing(zi) || throw(SingularException(zi))

      if B.uplo == 'L'
          diagB = @inbounds B.dv[n]
          for i in axes(A,1)
              @inbounds C[i,n] = A[i,n] / diagB
          end
          ...
      else
          diagB = @inbounds B.dv[1]
          for i in axes(A,1)
              @inbounds C[i,1] = A[i,1] / diagB
          end
          ...
      end
      C
  end
  ```

When `B = Bidiagonal(Float64[], Float64[], :U)` (or `:L`) is `0×0` and `A` and `C` have valid
matching shape `(m, 0)`, all dimension checks pass and `findfirst(iszero, B.dv)` is `nothing`.
Because `_rdiv!` has no `n == 0` guard, it unconditionally executes:
- For `uplo == 'U'`: `@inbounds B.dv[1]` (OOB read of index `1` on 0-element vector), followed by
  `m` `@inbounds` OOB reads `A[i, 1]` and `m` `@inbounds` OOB heap writes `C[i, 1]` past the end
  of `C`'s 0-byte buffer (causing heap corruption / `SIGSEGV`).
- For `uplo == 'L'`: `@inbounds B.dv[0]` (OOB read of index `0` on 0-element vector), followed by
  `m` `@inbounds` OOB reads `A[i, 0]` and `m` `@inbounds` OOB heap writes `C[i, 0]` before `C`'s
  0-byte buffer.
-/
namespace LinearAlgebraBidiagonalRdivEmptyOob

/-- Bidiagonal triangle kind (`:U` vs `:L`). -/
inductive BidiagUplo where
  | upper
  | lower
  deriving DecidableEq, Repr

/-- Checked memory-access outcome of `_rdiv!(C, A, B)` for `C::Matrix (m×n)`, `A::Matrix (m×n)`,
`B::Bidiagonal (n×n)` (modeling exact `--check-bounds=yes` bounds checks on every `@inbounds` access). -/
inductive RdivMemOutcome where
  | ok
  | singular (idx : Nat)
  | oobDvRead (dvLen : Nat) (idx : Int)
  | oobMatrixWrite (m n : Nat) (row col : Int) (numOobWrites : Nat)
  deriving DecidableEq, Repr

/-- Exact 1-based bounds check for a vector of length `len` at 1-based index `idx`. -/
def inBoundsVec (len : Nat) (idx : Int) : Bool :=
  1 ≤ idx && idx ≤ Int.ofNat len

-- Source: stdlib/LinearAlgebra/src/bidiag.jl:1359-1397 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- if B.uplo == 'L'
--     diagB = @inbounds B.dv[n]
--     for i in axes(A,1); @inbounds C[i,n] = A[i,n] / diagB; end
--     for j in reverse(axes(A,2)[1:end-1]) ...
-- else
--     diagB = @inbounds B.dv[1]
--     for i in axes(A,1); @inbounds C[i,1] = A[i,1] / diagB; end
--     for j in axes(A,2)[2:end] ...
-- end
/-- Source-faithful memory-safety trace of `LinearAlgebra._rdiv!(C, A, B)` on conforming
`m × n` matrices `C, A` and non-singular `n × n` `Bidiagonal` `B` (`dvHasZero = false`).
Reports the first `@inbounds` out-of-bounds access executed by `_rdiv!`. -/
def bidiagRdivMemCheck (_m n : Nat) (uplo : BidiagUplo) : RdivMemOutcome :=
  match uplo with
  | .lower =>
      let colIdx : Int := Int.ofNat n
      if !inBoundsVec n colIdx then
        .oobDvRead n colIdx
      else
        .ok
  | .upper =>
      let colIdx : Int := 1
      if !inBoundsVec n colIdx then
        .oobDvRead n colIdx
      else
        .ok

/-- Number of out-of-bounds `@inbounds C[i, col] = A[i, col] / diagB` heap writes executed by
`_rdiv!` under default bounds checking (where `@inbounds` elides the `B.dv` and `C`/`A` checks). -/
def bidiagRdivOobWriteCount (m n : Nat) (uplo : BidiagUplo) : Nat :=
  let colIdx : Int := match uplo with | .lower => Int.ofNat n | .upper => 1
  if !inBoundsVec n colIdx then m else 0

/-- Public-API memory-safety contract: for every conforming shape `(m, n)` (`A, C` of size `m × n`,
non-singular `n × n` `Bidiagonal` `B` with either `:U` or `:L`), `_rdiv!(C, A, B)` must execute
every `@inbounds` access in bounds (`bidiagRdivMemCheck m n uplo = .ok`) and perform zero
out-of-bounds writes (`bidiagRdivOobWriteCount m n uplo = 0`). -/
def BidiagRdivAlwaysInbounds : Prop :=
  ∀ (m n : Nat) (uplo : BidiagUplo),
    bidiagRdivMemCheck m n uplo = .ok ∧
    bidiagRdivOobWriteCount m n uplo = 0

/-- Reasonable-input tier of `BidiagRdivAlwaysInbounds` (`ReasonableShape [m, n]` and `[n, n]`). -/
def BidiagRdivAlwaysInboundsReasonable : Prop :=
  ∀ (m n : Nat) (uplo : BidiagUplo),
    ReasonableShape [Int.ofNat m, Int.ofNat n] →
    ReasonableShape [Int.ofNat n, Int.ofNat n] →
    bidiagRdivMemCheck m n uplo = .ok ∧
    bidiagRdivOobWriteCount m n uplo = 0

theorem bidiagRdivAlwaysInbounds_weaken :
    BidiagRdivAlwaysInbounds → BidiagRdivAlwaysInboundsReasonable :=
  fun h m n uplo _ _ => h m n uplo

/-- Witness 1 (`:U`, `3×0 / 0×0`): `@inbounds B.dv[1]` is OOB on length 0 and `_rdiv!` writes
3 elements (`C[1,1]..C[3,1]`) past the end of `C`'s 0-byte buffer. -/
theorem bidiag_rdiv_upper_3x0_oob :
    bidiagRdivMemCheck 3 0 .upper = .oobDvRead 0 1 ∧
    bidiagRdivOobWriteCount 3 0 .upper = 3 := by
  decide

/-- Witness 2 (`:L`, `3×0 / 0×0`): `@inbounds B.dv[0]` is OOB on length 0 and `_rdiv!` writes
3 elements (`C[1,0]..C[3,0]`) before `C`'s 0-byte buffer. -/
theorem bidiag_rdiv_lower_3x0_oob :
    bidiagRdivMemCheck 3 0 .lower = .oobDvRead 0 0 ∧
    bidiagRdivOobWriteCount 3 0 .lower = 3 := by
  decide

/-- Witness 3 (`:U`, `0×0 / 0×0`): `@inbounds B.dv[1]` is still OOB even when `m = 0`. -/
theorem bidiag_rdiv_upper_0x0_oob :
    bidiagRdivMemCheck 0 0 .upper = .oobDvRead 0 1 := by
  decide

theorem bidiagRdivAlwaysInbounds_reasonable_refuted :
    ¬ BidiagRdivAlwaysInboundsReasonable := by
  intro h
  have ⟨hmem, _⟩ := h 3 0 .upper (by decide) (by decide)
  have hact : bidiagRdivMemCheck 3 0 .upper = .oobDvRead 0 1 := bidiag_rdiv_upper_3x0_oob.1
  rw [hact] at hmem
  cases hmem

theorem bidiagRdivAlwaysInbounds_refuted :
    ¬ BidiagRdivAlwaysInbounds :=
  fun h => bidiagRdivAlwaysInbounds_reasonable_refuted (bidiagRdivAlwaysInbounds_weaken h)

end LinearAlgebraBidiagonalRdivEmptyOob

/-!
## 5. `LinearAlgebra.ldiv!(::Tridiagonal, B)`: `0×0` `Tridiagonal` executes `@inbounds` OOB read `d[0]` and OOB writes `B[0, j]`

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `stdlib/LinearAlgebra/src/tridiag.jl:1111-1170`:
  ```julia
  function ldiv!(A::Tridiagonal, B::AbstractVecOrMat)
      LinearAlgebra.require_one_based_indexing(B)
      n = size(A, 1)
      if n != size(B,1)
          throw(DimensionMismatch(lazy"matrix has dimensions ($n,$n) but right hand side has $(size(B,1)) rows"))
      end
      nrhs = size(B, 2)
      dl = A.dl; d = A.d; du = A.du
      @inbounds begin
          for i in 1:n-1
              ...
          end
          iszero(d[n]) && checknonsingular(n)
          # backward substitution
          for j in 1:nrhs
              B[n,j] /= d[n]
              ...
          end
      end
      return B
  end
  ```

When `A = Tridiagonal(Float64[], Float64[], Float64[])` is `0×0` and `B` is any conforming `0 × nrhs`
matrix or `0`-element vector (`nrhs = 1`), the dimension check `n == size(B, 1)` passes and `1:n-1`
is empty, so execution falls directly into `@inbounds`:
1. `iszero(d[0])` performs an out-of-bounds read at index `0` of 0-element `A.d`.
2. For every `j in 1:nrhs`, `B[0, j] /= d[0]` performs an out-of-bounds read and write before `B`'s
   buffer! When `B = view(X, 2:1, 1:3)`, this silently corrupts live adjacent row `X[1, :]` under
   default bounds checking.
-/
namespace LinearAlgebraTridiagonalLdivEmptyOob

/-- Memory-safety check result for `ldiv!(A::Tridiagonal, B)` on `n × n` `A` and `n × nrhs` `B`. -/
inductive TridiagLdivMemOutcome where
  | ok
  | oobDiagRead (dLen : Nat) (idx : Int)
  | oobRhsWrite (n nrhs : Nat) (row : Int) (numOobWrites : Nat)
  deriving DecidableEq, Repr

def inBounds1 (len : Nat) (idx : Int) : Bool :=
  1 ≤ idx && idx ≤ Int.ofNat len

-- Source: stdlib/LinearAlgebra/src/tridiag.jl:1157-1160 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- iszero(d[n]) && checknonsingular(n)
-- for j in 1:nrhs
--     B[n,j] /= d[n]
/-- Source-faithful memory-safety trace of `ldiv!(A::Tridiagonal, B)` for conforming `n × n`
non-singular `A` and `n × nrhs` `B` (checking `--check-bounds=yes` validity of the `@inbounds` block). -/
def tridiagLdivMemCheck (n nrhs : Nat) : TridiagLdivMemOutcome :=
  let idx : Int := Int.ofNat n
  if !inBounds1 n idx then
    .oobDiagRead n idx
  else if nrhs > 0 && !inBounds1 n idx then
    .oobRhsWrite n nrhs idx nrhs
  else
    .ok

/-- Number of out-of-bounds `@inbounds B[n, j] /= d[n]` writes executed under default bounds
checking (for example overwriting `X[1, 1:nrhs]` when `B = view(X, 2:1, 1:nrhs)`). -/
def tridiagLdivOobWriteCount (n nrhs : Nat) : Nat :=
  if !inBounds1 n (Int.ofNat n) then nrhs else 0

/-- Public-API memory-safety contract: for every conforming `n × n` `Tridiagonal` `A` and `n × nrhs`
`B`, `ldiv!(A, B)` executes all `@inbounds` accesses in bounds and performs zero OOB writes. -/
def TridiagLdivAlwaysInbounds : Prop :=
  ∀ (n nrhs : Nat),
    tridiagLdivMemCheck n nrhs = .ok ∧
    tridiagLdivOobWriteCount n nrhs = 0

/-- Reasonable-input tier of `TridiagLdivAlwaysInbounds`. -/
def TridiagLdivAlwaysInboundsReasonable : Prop :=
  ∀ (n nrhs : Nat),
    ReasonableShape [Int.ofNat n, Int.ofNat n] →
    ReasonableShape [Int.ofNat n, Int.ofNat nrhs] →
    tridiagLdivMemCheck n nrhs = .ok ∧
    tridiagLdivOobWriteCount n nrhs = 0

theorem tridiagLdivAlwaysInbounds_weaken :
    TridiagLdivAlwaysInbounds → TridiagLdivAlwaysInboundsReasonable :=
  fun h n nrhs _ _ => h n nrhs

/-- Witness 1 (`0×0 \ 0×3`): `@inbounds d[0]` is OOB and `B[0, 1..3]` executes 3 OOB writes
(corrupting `X[1, 1:3]` for `B = view(X, 2:1, 1:3)`). -/
theorem tridiag_ldiv_0x0_0x3_oob :
    tridiagLdivMemCheck 0 3 = .oobDiagRead 0 0 ∧
    tridiagLdivOobWriteCount 0 3 = 3 := by
  decide

/-- Witness 2 (`0×0 \ 0-vec`, `nrhs = 1`): `@inbounds d[0]` is OOB and `B[0, 1]` executes 1 OOB write. -/
theorem tridiag_ldiv_0x0_vec_oob :
    tridiagLdivMemCheck 0 1 = .oobDiagRead 0 0 ∧
    tridiagLdivOobWriteCount 0 1 = 1 := by
  decide

theorem tridiagLdivAlwaysInbounds_reasonable_refuted :
    ¬ TridiagLdivAlwaysInboundsReasonable := by
  intro h
  have ⟨hmem, _⟩ := h 0 3 (by decide) (by decide)
  have hact : tridiagLdivMemCheck 0 3 = .oobDiagRead 0 0 := tridiag_ldiv_0x0_0x3_oob.1
  rw [hact] at hmem
  cases hmem

theorem tridiagLdivAlwaysInbounds_refuted :
    ¬ TridiagLdivAlwaysInbounds :=
  fun h => tridiagLdivAlwaysInbounds_reasonable_refuted (tridiagLdivAlwaysInbounds_weaken h)

end LinearAlgebraTridiagonalLdivEmptyOob

/-!
## 6. `LinearAlgebra.ldiv!(::LDLt{<:Any,<:SymTridiagonal}, B)`: `0×0` `SymTridiagonal` / `LDLt` executes `@inbounds` OOB read `d[0]` and OOB writes `B[0, j]`

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `stdlib/LinearAlgebra/src/tridiag.jl:279-280`:
  ```julia
  ldiv!(A::SymTridiagonal, B::AbstractVecOrMat; shift::Number=false) = ldiv!(ldlt(A, shift=shift), B)
  rdiv!(B::AbstractVecOrMat, A::SymTridiagonal; shift::Number=false) = rdiv!(B, ldlt(A, shift=shift))
  ```
- `stdlib/LinearAlgebra/src/ldlt.jl:175-207`:
  ```julia
  function ldiv!(S::LDLt{<:Any,<:SymTridiagonal}, B::AbstractVecOrMat)
      require_one_based_indexing(B)
      n, nrhs = size(B, 1), size(B, 2)
      if size(S,1) != n
          throw(DimensionMismatch(lazy"Matrix has dimensions $(size(S)) but right hand side has first dimension $n"))
      end
      d = S.data.dv
      l = S.data.ev
      @inbounds begin
          for i = 2:n
              ...
          end
          dn = d[n]
          @simd for j = 1:nrhs
              B[n,j] /= dn
          end
          for i = n-1:-1:1
              ...
          end
      end
      return B
  end
  rdiv!(B::AbstractVecOrMat, S::LDLt{<:Any,<:SymTridiagonal}) =
      transpose(ldiv!(S, transpose(B)))
  ```

When `S` is `0×0` (`SymTridiagonal(Float64[], Float64[])` or its `ldlt(S)` factorization), `n == 0`:
`dn = @inbounds d[0]` reads out of bounds on 0-element `d`, and `@simd for j = 1:nrhs; B[0, j] /= dn`
executes `nrhs` out-of-bounds reads and writes before `B`'s buffer! This affects `ldiv!(S, B)`,
`S \ B`, `ldiv!(ldlt(S), B)`, `rdiv!(B, S)`, and `rdiv!(B, ldlt(S))`. When `B = view(X, 2:1, 1:3)`,
`ldiv!(S, B)` silently corrupts live adjacent row `X[1, :]` under default bounds checking.
-/
namespace LinearAlgebraLdltSymTridiagonalLdivEmptyOob

inductive LdltMemOutcome where
  | ok
  | oobDiagRead (dLen : Nat) (idx : Int)
  deriving DecidableEq, Repr

def inBounds1 (len : Nat) (idx : Int) : Bool :=
  1 ≤ idx && idx ≤ Int.ofNat len

-- Source: stdlib/LinearAlgebra/src/ldlt.jl:183-193 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- dn = d[n]
-- @simd for j = 1:nrhs
--     B[n,j] /= dn
-- end
/-- Source-faithful memory-safety trace of `ldiv!(S::LDLt{<:Any,<:SymTridiagonal}, B)` for
conforming `n × n` `S` and `n × nrhs` `B`. -/
def ldltLdivMemCheck (n : Nat) : LdltMemOutcome :=
  let idx : Int := Int.ofNat n
  if !inBounds1 n idx then .oobDiagRead n idx else .ok

/-- Number of out-of-bounds `@inbounds B[n, j] /= dn` writes executed under default bounds checking. -/
def ldltLdivOobWriteCount (n nrhs : Nat) : Nat :=
  if !inBounds1 n (Int.ofNat n) then nrhs else 0

/-- Public-API memory-safety contract: for every conforming `n × n` `LDLt{SymTridiagonal}` `S` and
`n × nrhs` `B`, `ldiv!(S, B)` executes all `@inbounds` accesses in bounds with zero OOB writes. -/
def LdltSymTridiagLdivAlwaysInbounds : Prop :=
  ∀ (n nrhs : Nat),
    ldltLdivMemCheck n = .ok ∧
    ldltLdivOobWriteCount n nrhs = 0

/-- Reasonable-input tier of `LdltSymTridiagLdivAlwaysInbounds`. -/
def LdltSymTridiagLdivAlwaysInboundsReasonable : Prop :=
  ∀ (n nrhs : Nat),
    ReasonableShape [Int.ofNat n, Int.ofNat n] →
    ReasonableShape [Int.ofNat n, Int.ofNat nrhs] →
    ldltLdivMemCheck n = .ok ∧
    ldltLdivOobWriteCount n nrhs = 0

theorem ldltSymTridiagLdivAlwaysInbounds_weaken :
    LdltSymTridiagLdivAlwaysInbounds → LdltSymTridiagLdivAlwaysInboundsReasonable :=
  fun h n nrhs _ _ => h n nrhs

/-- Witness (`0×0` `SymTridiagonal` / `LDLt` with `0×3` RHS): `@inbounds d[0]` is OOB and
`B[0, 1..3]` executes 3 OOB writes (corrupting `X[1, 1:3]` for `B = view(X, 2:1, 1:3)`). -/
theorem ldlt_ldiv_0x0_0x3_oob :
    ldltLdivMemCheck 0 = .oobDiagRead 0 0 ∧
    ldltLdivOobWriteCount 0 3 = 3 := by
  decide

theorem ldltSymTridiagLdivAlwaysInbounds_reasonable_refuted :
    ¬ LdltSymTridiagLdivAlwaysInboundsReasonable := by
  intro h
  have ⟨hmem, _⟩ := h 0 3 (by decide) (by decide)
  have hact : ldltLdivMemCheck 0 = .oobDiagRead 0 0 := ldlt_ldiv_0x0_0x3_oob.1
  rw [hact] at hmem
  cases hmem

theorem ldltSymTridiagLdivAlwaysInbounds_refuted :
    ¬ LdltSymTridiagLdivAlwaysInbounds :=
  fun h => ldltSymTridiagLdivAlwaysInbounds_reasonable_refuted
    (ldltSymTridiagLdivAlwaysInbounds_weaken h)

end LinearAlgebraLdltSymTridiagonalLdivEmptyOob

/-!
## 7. `LinearAlgebra.ldiv!(::LU{T,Tridiagonal}, B)` (+ `Transpose`/`Adjoint`/`rdiv!`): `0×0` LU solve executes `@inbounds` OOB reads & writes

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `stdlib/LinearAlgebra/src/lu.jl:742-772` (`LU{T,Tridiagonal}`):
  ```julia
  @inbounds begin
      for j = 1:nrhs
          for i = 1:n-1 ... end
          B[n,j] /= d[n]
          ...
      end
  end
  ```
- `stdlib/LinearAlgebra/src/lu.jl:774-808` (`TransposeFactorization{<:Any,<:LU{T,Tridiagonal}}`):
  ```julia
  @inbounds begin
      for j = 1:nrhs
          B[1,j] /= d[1]
          ...
      end
  end
  ```
- `stdlib/LinearAlgebra/src/lu.jl:811-847` (`AdjointFactorization{<:Any,<:LU{T,Tridiagonal}}` & `rdiv!`):
  ```julia
  @inbounds begin
      for j = 1:nrhs
          B[1,j] /= conj(d[1])
          ...
      end
  end
  rdiv!(B::AbstractMatrix, A::LU{T,Tridiagonal{T,V}}) where {T,V} = transpose(ldiv!(transpose(A), transpose(B)))
  ```

For `F = lu(Tridiagonal(Float64[], Float64[], Float64[]))` (`n == 0`) and any conforming `0 × nrhs`
matrix or `0`-element vector `B` with `nrhs ≥ 1`:
- `ldiv!(F, B)` accesses `@inbounds B[0, j]` and `@inbounds d[0]` (corrupting `X[1, :]` when `B = view(X, 2:1, 1:nrhs)`).
- `ldiv!(transpose(F), B)`, `ldiv!(adjoint(F), B)`, and `rdiv!(B_m0, F)` access `@inbounds B[1, j]`
  and `@inbounds d[1]` (corrupting `X[1, :]` when `B = view(X, 1:0, 1:nrhs)` or `X[:, 1]` for `rdiv!`).
-/
namespace LinearAlgebraLuTridiagonalLdivEmptyOob

inductive LuTransMode where
  | plain
  | transpose
  | adjoint
  deriving DecidableEq, Repr

inductive LuTridiagMemOutcome where
  | ok
  | oobRhsAndDiag (n nrhs : Nat) (rowIdx : Int) (numOobWrites : Nat)
  deriving DecidableEq, Repr

def inBounds1 (len : Nat) (idx : Int) : Bool :=
  1 ≤ idx && idx ≤ Int.ofNat len

-- Source: stdlib/LinearAlgebra/src/lu.jl:762, 789, 826 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- plain:     for j = 1:nrhs; ...; B[n,j] /= d[n]; ... end
-- transpose: for j = 1:nrhs; B[1,j] /= d[1]; ... end
-- adjoint:   for j = 1:nrhs; B[1,j] /= conj(d[1]); ... end
/-- Source-faithful memory-safety trace of `ldiv!` on `LU{T, Tridiagonal}` (plain, `transpose`,
and `adjoint`) for conforming `n × n` `F` and `n × nrhs` `B`. -/
def luTridiagLdivMemCheck (mode : LuTransMode) (n nrhs : Nat) : LuTridiagMemOutcome :=
  if nrhs == 0 then
    .ok
  else
    let rowIdx : Int := match mode with | .plain => Int.ofNat n | .transpose => 1 | .adjoint => 1
    if !inBounds1 n rowIdx then
      .oobRhsAndDiag n nrhs rowIdx nrhs
    else
      .ok

/-- Public-API memory-safety contract: for every mode (`plain`, `transpose`, `adjoint`) and
conforming dimensions `(n, nrhs)`, `ldiv!` on `LU{T, Tridiagonal}` executes all `@inbounds`
accesses in bounds. -/
def LuTridiagLdivAlwaysInbounds : Prop :=
  ∀ (mode : LuTransMode) (n nrhs : Nat),
    luTridiagLdivMemCheck mode n nrhs = .ok

/-- Reasonable-input tier of `LuTridiagLdivAlwaysInbounds`. -/
def LuTridiagLdivAlwaysInboundsReasonable : Prop :=
  ∀ (mode : LuTransMode) (n nrhs : Nat),
    ReasonableShape [Int.ofNat n, Int.ofNat n] →
    ReasonableShape [Int.ofNat n, Int.ofNat nrhs] →
    luTridiagLdivMemCheck mode n nrhs = .ok

theorem luTridiagLdivAlwaysInbounds_weaken :
    LuTridiagLdivAlwaysInbounds → LuTridiagLdivAlwaysInboundsReasonable :=
  fun h mode n nrhs _ _ => h mode n nrhs

/-- Witness 1 (`plain`, `0×0 \ 0×3`): `@inbounds B[0, j] /= d[0]` executes 3 OOB writes at row 0. -/
theorem lu_tridiag_plain_0x0_0x3_oob :
    luTridiagLdivMemCheck .plain 0 3 = .oobRhsAndDiag 0 3 0 3 := by
  decide

/-- Witness 2 (`transpose` / `rdiv!`, `0×0 \ 0×3`): `@inbounds B[1, j] /= d[1]` executes 3 OOB writes at row 1. -/
theorem lu_tridiag_transpose_0x0_0x3_oob :
    luTridiagLdivMemCheck .transpose 0 3 = .oobRhsAndDiag 0 3 1 3 := by
  decide

/-- Witness 3 (`adjoint`, `0×0 \ 0×3`): `@inbounds B[1, j] /= conj(d[1])` executes 3 OOB writes at row 1. -/
theorem lu_tridiag_adjoint_0x0_0x3_oob :
    luTridiagLdivMemCheck .adjoint 0 3 = .oobRhsAndDiag 0 3 1 3 := by
  decide

theorem luTridiagLdivAlwaysInbounds_reasonable_refuted :
    ¬ LuTridiagLdivAlwaysInboundsReasonable := by
  intro h
  have hmem := h .plain 0 3 (by decide) (by decide)
  rw [lu_tridiag_plain_0x0_0x3_oob] at hmem
  cases hmem

theorem luTridiagLdivAlwaysInbounds_refuted :
    ¬ LuTridiagLdivAlwaysInbounds :=
  fun h => luTridiagLdivAlwaysInbounds_reasonable_refuted
    (luTridiagLdivAlwaysInbounds_weaken h)

end LinearAlgebraLuTridiagonalLdivEmptyOob

/-!
## 8. `LinearAlgebra.sqrt(::UpperTriangular)` / `sqrt(::LowerTriangular)` (nightly regression): `0×0` crashes in `generic_normInf`

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `stdlib/LinearAlgebra/src/generic.jl:563-566`:
  ```julia
  # special cases of norm; note that they don't need to handle isempty(x)
  generic_normMinusInf(x) = float(mapreduce(norm, min, x))

  generic_normInf(x) = float(mapreduce(norm, max, x))
  ```
- `stdlib/LinearAlgebra/src/triangular.jl:2713-2723` (`sqrt_quasitriu`):
  ```julia
  # check that the algorithm worked
  if check
      atol = eps(generic_normInf(evals)) * size(A, 1) # should work for any numeric data type
      zero_eig = count(x -> abs(x) <= atol, evals) # count eigenvalues ≈ 0
      ...
  end
  ```

`generic_normInf` explicitly documents that it does NOT handle `isempty(x)`, because `norm(x, Inf)`
handles the empty case before calling it. On nightly `f755f49a`, `sqrt_quasitriu` calls
`generic_normInf(evals)` directly (bypassing `norm(evals, Inf)`) without checking `isempty(evals)`
or `n == 0`. As a result, `sqrt(UpperTriangular(zeros(0, 0)))` and `sqrt(LowerTriangular(zeros(0, 0)))`
crash with `ArgumentError: reducing over an empty collection is not allowed; consider supplying init to the reducer`,
regressing from Julia 1.13.2 (where both succeed) and diverging from `sqrt(zeros(0, 0))` and
`sqrt(UpperTriangular(zeros(0, 0)); check=false)`.
-/
namespace LinearAlgebraTriangularSqrtEmptyNormInf

inductive TriSide where
  | upper
  | lower
  deriving DecidableEq, Repr

inductive SqrtTriOutcome where
  | ok (n : Nat)
  | emptyReduceArgError
  deriving DecidableEq, Repr

-- Source: stdlib/LinearAlgebra/src/generic.jl:566 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- generic_normInf(x) = float(mapreduce(norm, max, x))
/-- Source-faithful model of `generic_normInf(evals)` (returns `none` / throws `ArgumentError` on empty input). -/
def genericNormInfActual (evalsLen : Nat) : Option Nat :=
  if evalsLen == 0 then none else some evalsLen

-- Source: stdlib/LinearAlgebra/src/triangular.jl:2714-2723 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- if check
--     atol = eps(generic_normInf(evals)) * size(A, 1)
-- ...
/-- Source-faithful model of `sqrt(UpperTriangular(zeros(n, n)); check=check)` and
`sqrt(LowerTriangular(zeros(n, n)); check=check)` on non-singular/zero-diagonal triangular matrices
of size `n × n`. -/
def sqrtTriangularActual (_side : TriSide) (n : Nat) (check : Bool) : SqrtTriOutcome :=
  if check then
    match genericNormInfActual n with
    | none => .emptyReduceArgError
    | some _ => .ok n
  else
    .ok n

/-- Public-API contract: `sqrt(UpperTriangular(zeros(n, n)))` and `sqrt(LowerTriangular(zeros(n, n)))`
must succeed for every `n ≥ 0` (including `n = 0`, matching `sqrt(zeros(0, 0))`, `check=false`, and
Julia 1.13.2). -/
def SqrtTriangularTotalOnEmpty : Prop :=
  ∀ (side : TriSide) (n : Nat) (check : Bool),
    sqrtTriangularActual side n check = .ok n

/-- Reasonable-input tier of `SqrtTriangularTotalOnEmpty`. -/
def SqrtTriangularTotalOnEmptyReasonable : Prop :=
  ∀ (side : TriSide) (n : Nat) (check : Bool),
    ReasonableShape [Int.ofNat n, Int.ofNat n] →
    sqrtTriangularActual side n check = .ok n

theorem sqrtTriangularTotalOnEmpty_weaken :
    SqrtTriangularTotalOnEmpty → SqrtTriangularTotalOnEmptyReasonable :=
  fun h side n check _ => h side n check

/-- Witness: `sqrt(UpperTriangular(zeros(0, 0)))` and `sqrt(LowerTriangular(zeros(0, 0)))` fail
with empty-collection `ArgumentError`, whereas `check=false` succeeds. -/
theorem sqrt_triangular_0x0_crashes :
    sqrtTriangularActual .upper 0 true = .emptyReduceArgError ∧
    sqrtTriangularActual .lower 0 true = .emptyReduceArgError ∧
    sqrtTriangularActual .upper 0 false = .ok 0 := by
  decide

theorem sqrtTriangularTotalOnEmpty_reasonable_refuted :
    ¬ SqrtTriangularTotalOnEmptyReasonable := by
  intro h
  have hEq := h .upper 0 true (by decide)
  rw [sqrt_triangular_0x0_crashes.1] at hEq
  cases hEq

theorem sqrtTriangularTotalOnEmpty_refuted :
    ¬ SqrtTriangularTotalOnEmpty :=
  fun h => sqrtTriangularTotalOnEmpty_reasonable_refuted (sqrtTriangularTotalOnEmpty_weaken h)

end LinearAlgebraTriangularSqrtEmptyNormInf

/-!
## 9. `LinearAlgebra.lmul!(::Bidiagonal, B)`: `0×0` `Bidiagonal` crashes with `BoundsError` on `0×n` matrices and `0`-element vectors

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `stdlib/LinearAlgebra/src/bidiag.jl:523-542`:
  ```julia
  function lmul!(A::Bidiagonal, B::AbstractVecOrMat)
      matmul_size_check(size(A), size(B))
      (; dv, ev) = A
      if A.uplo == 'U'
          for k in axes(B,2)
              for i in axes(ev,1)
                  B[i,k] = dv[i] * B[i,k] + ev[i] * B[i+1,k]
              end
              B[end,k] = dv[end] * B[end,k]
          end
      else
          for k in axes(B,2)
              for i in reverse(axes(dv,1)[2:end])
                  B[i,k] = dv[i] * B[i,k] + ev[i-1] * B[i-1,k]
              end
              B[1,k] = dv[1] * B[1,k]
          end
      end
      return B
  end
  ```

Unlike the neighbouring `lmul!(D::Diagonal, B::Bidiagonal)` at line 548 (which guards
`iszero(size(D, 1)) && return B`), `lmul!(A::Bidiagonal, B::AbstractVecOrMat)` omits the
`isempty(dv)` / `iszero(size(A, 1))` guard. Whenever `A` is `0×0` and `B` has `size(B, 2) ≥ 1`
(including EVERY `0`-element vector `Float64[]`, since `axes(Float64[], 2) == OneTo(1)`, and any
`0 × nrhs` matrix `zeros(0, 3)`), the outer loop executes and unconditionally indexes `dv[end]`
(`index [0]` for `:U`) or `dv[1]` (`index [1]` for `:L`), throwing `BoundsError`!
-/
namespace LinearAlgebraBidiagonalLmulEmptyBoundsError

inductive BidiagSide where
  | upper
  | lower
  deriving DecidableEq, Repr

inductive LmulOutcome where
  | ok
  | boundsError (dvLen : Nat) (idx : Int)
  deriving DecidableEq, Repr

def inBounds1 (len : Nat) (idx : Int) : Bool :=
  1 ≤ idx && idx ≤ Int.ofNat len

-- Source: stdlib/LinearAlgebra/src/bidiag.jl:523-542 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- U: for k in axes(B,2); ...; B[end,k] = dv[end] * B[end,k]; end
-- L: for k in axes(B,2); ...; B[1,k] = dv[1] * B[1,k]; end
/-- Source-faithful model of `lmul!(A::Bidiagonal, B)` for conforming `n × n` `A` and `n × nrhs` `B`
(`nrhs = 1` for a `Vector` of length `n`). -/
def bidiagLmulActual (uplo : BidiagSide) (n nrhs : Nat) : LmulOutcome :=
  if nrhs == 0 then
    .ok
  else
    let idx : Int := match uplo with | .upper => Int.ofNat n | .lower => 1
    if !inBounds1 n idx then .boundsError n idx else .ok

/-- Public-API contract: for every conforming `n × n` `Bidiagonal` `A` and `n × nrhs` `B` (including
`0`-element vectors where `n = 0, nrhs = 1` and `0 × nrhs` matrices), `lmul!(A, B)` must succeed
without throwing `BoundsError`, matching `A * B` and `lmul!(Diagonal(Float64[]), B)`. -/
def BidiagLmulTotalOnConforming : Prop :=
  ∀ (uplo : BidiagSide) (n nrhs : Nat),
    bidiagLmulActual uplo n nrhs = .ok

/-- Reasonable-input tier of `BidiagLmulTotalOnConforming`. -/
def BidiagLmulTotalOnConformingReasonable : Prop :=
  ∀ (uplo : BidiagSide) (n nrhs : Nat),
    ReasonableShape [Int.ofNat n, Int.ofNat n] →
    ReasonableShape [Int.ofNat n, Int.ofNat nrhs] →
    bidiagLmulActual uplo n nrhs = .ok

theorem bidiagLmulTotalOnConforming_weaken :
    BidiagLmulTotalOnConforming → BidiagLmulTotalOnConformingReasonable :=
  fun h uplo n nrhs _ _ => h uplo n nrhs

/-- Witness 1 (`:U`, `0×0` * `0`-vector / `0×3`): throws `BoundsError` at index `[0]`. -/
theorem bidiag_lmul_upper_empty_boundserror :
    bidiagLmulActual .upper 0 1 = .boundsError 0 0 ∧
    bidiagLmulActual .upper 0 3 = .boundsError 0 0 := by
  decide

/-- Witness 2 (`:L`, `0×0` * `0`-vector / `0×3`): throws `BoundsError` at index `[1]`. -/
theorem bidiag_lmul_lower_empty_boundserror :
    bidiagLmulActual .lower 0 1 = .boundsError 0 1 ∧
    bidiagLmulActual .lower 0 3 = .boundsError 0 1 := by
  decide

theorem bidiagLmulTotalOnConforming_reasonable_refuted :
    ¬ BidiagLmulTotalOnConformingReasonable := by
  intro h
  have hEq := h .upper 0 1 (by decide) (by decide)
  rw [bidiag_lmul_upper_empty_boundserror.1] at hEq
  cases hEq

theorem bidiagLmulTotalOnConforming_refuted :
    ¬ BidiagLmulTotalOnConforming :=
  fun h => bidiagLmulTotalOnConforming_reasonable_refuted
    (bidiagLmulTotalOnConforming_weaken h)

end LinearAlgebraBidiagonalLmulEmptyBoundsError

end JuliaLean.Proofs.Bugs.EmptyMatrixBounds
