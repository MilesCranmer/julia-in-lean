import JuliaLean.Core
import JuliaLean.Reasonable
import JuliaLean.Reasonable.Array

/-!
# Refuted contracts: Core Runtime & Stdlib

Source-faithful Lean 4 models and formal refutations (full and reasonable-input tiers)
for ordinary everyday-input Julia Base / stdlib bugs against pinned Julia master
`f755f49a9e41380d7da126b3c1db9fe7f83dd027` (and release `1.13.2`).
-/

namespace JuliaLean.Proofs.Bugs.RangesAndDims

open JuliaLean JuliaLean.Reasonable

/-! ## Bug 1: `intersect` on unsigned integer `UnitRange`/`StepRange` silently returns wrong elements
and huge non-empty ranges for disjoint small `UInt` inputs due to unsigned subtraction underflow. -/

namespace RangesIntersectUnsignedUnderflow

/-- An unsigned 64-bit `UnitRange{UInt64}` `lo:hi` (empty iff `hi < lo`). -/
structure UUnitRange64 where
  lo : UInt64
  hi : UInt64
  deriving DecidableEq, Repr

/-- An unsigned 64-bit `StepRange{UInt64, UInt64}` `start:step:stop` with positive `step`.
Empty iff `stop < start`. -/
structure UStepRange64 where
  start : UInt64
  step : UInt64
  stop : UInt64
  deriving DecidableEq, Repr

/-- Membership in `UUnitRange64` (`base/range.jl`: `lo <= x <= hi`). -/
def UUnitRange64.mem (x : UInt64) (r : UUnitRange64) : Bool :=
  decide (r.lo ≤ x ∧ x ≤ r.hi)

/-- Emptiness of `UStepRange64` (for `step > 0`, empty iff `stop < start`). -/
def UStepRange64.isEmpty (s : UStepRange64) : Bool :=
  decide (s.stop < s.start)

/-- Exact mathematical `steprange_last` for `UInt64` with `step > 0` (`base/range.jl:345-365`):
if `stop < start`, empty (we leave `stop` as given since `stop < start`);
otherwise `stop - (stop - start) % step`. -/
def uStepRangeMake (start step stop : UInt64) : UStepRange64 :=
  if stop < start then
    { start := start, step := step, stop := stop }
  else
    { start := start, step := step, stop := stop - (stop - start) % step }

/-- Membership in `UStepRange64` for `step > 0`: `start ≤ x ≤ stop` and `(x - start) % step == 0`. -/
def UStepRange64.mem (x : UInt64) (s : UStepRange64) : Bool :=
  decide (s.step > 0 ∧ s.start ≤ x ∧ x ≤ s.stop ∧ (x.toNat - s.start.toNat) % s.step.toNat = 0)

/-- Number of elements in `UStepRange64` (`step > 0`). -/
def UStepRange64.lengthNat (s : UStepRange64) : Nat :=
  if s.stop < s.start || s.step == 0 then 0
  else (s.stop.toNat - s.start.toNat) / s.step.toNat + 1

/-!
Julia source: `base/range.jl:1205-1217` @ `f755f49a9e41380d7da126b3c1db9fe7f83dd027`
```julia
function intersect(r::AbstractUnitRange{<:Integer}, s::StepRange{<:Integer})
    T = promote_type(eltype(r), eltype(s))
    if isempty(s)
        StepRange{T}(first(r), +step(s), first(r)-step(s))
    else
        sta, ste, sto = first_step_last_ascending(s)
        lo = first(r)
        hi = last(r)
        i0 = max(sta, lo + mod(sta - lo, ste))
        i1 = min(sto, hi - mod(hi - sta, ste))
        StepRange{T}(i0, ste, i1)
    end
end
```
For `Unsigned` `T = UInt64`, `mod(a, b)` is `a % b` (unsigned remainder) and `-` wraps modulo `2^64`.
-/
def intersectUnitStepActual (r : UUnitRange64) (s : UStepRange64) : UStepRange64 :=
  if s.isEmpty then
    uStepRangeMake r.lo s.step (r.lo - s.step)
  else
    let sta := s.start
    let ste := s.step
    let sto := s.stop
    let lo := r.lo
    let hi := r.hi
    let cand0 := lo + (sta - lo) % ste
    let i0 := if sta ≥ cand0 then sta else cand0
    let cand1 := hi - (hi - sta) % ste
    let i1 := if sto ≤ cand1 then sto else cand1
    uStepRangeMake i0 ste i1

/-!
Julia source: `base/range.jl:1235-1265` @ `f755f49a9e41380d7da126b3c1db9fe7f83dd027`
```julia
function intersect(r::StepRange, s::StepRange)
    T = promote_type(eltype(r), eltype(s))
    S = promote_type(typeof(step(r)), typeof(step(s)))
    if isempty(r) || isempty(s)
        return StepRange{T,S}(first(r), step(r), first(r)-step(r))
    end

    start1, step1, stop1 = first_step_last_ascending(r)
    start2, step2, stop2 = first_step_last_ascending(s)
    a = lcm(step1, step2)

    g, x, _ = gcdx(step1, step2)

    if !iszero(rem(start1 - start2, g))
        # Unaligned, no overlap possible.
        if  step(r) < zero(step(r))
            return StepRange{T,S}(stop1, -a, stop1+a)
        else
            return StepRange{T,S}(start1, a, start1-a)
        end
    end

    z = div(start1 - start2, g)
    b = start1 - x * z * step1
    m = max(start1 + mod(b - start1, a), start2 + mod(b - start2, a))
    n = min(stop1 - mod(stop1 - b, a), stop2 - mod(stop2 - b, a))
    step(r) < zero(step(r)) ? StepRange{T,S}(n, -a, m) : StepRange{T,S}(m, a, n)
end
```
We model the exact `UInt64` execution for positive-step `UStepRange64` inputs (including
unsigned `gcdx`, `lcm`, `rem`, `div`, and wrapping subtraction `-`).
-/
/-- Fuel-bounded structural extended GCD over `Int` returning `(g, x, y)` with `a * x + b * y = g`
(mirrors `Base.gcdx`). With `fuel = a + 1` this always reaches the base case `a = 0`, and being
structurally recursive on `fuel` it reduces directly in the Lean kernel. -/
def egcdIntAux : Nat → Nat → Nat → Nat × Int × Int
  | 0, _, b => (b, 0, 1)
  | _ + 1, 0, b => (b, 0, 1)
  | fuel + 1, a + 1, b =>
      let q : Int := Int.ofNat (b / (a + 1))
      let (g, x1, y1) := egcdIntAux fuel (b % (a + 1)) (a + 1)
      (g, y1 - q * x1, x1)

def egcdInt (a b : Nat) : Nat × Int × Int :=
  egcdIntAux (a + 1) a b

def intToUInt64 (z : Int) : UInt64 :=
  if z ≥ 0 then UInt64.ofNat z.toNat
  else (0 : UInt64) - UInt64.ofNat (-z).toNat

def intersectStepStepActual (r s : UStepRange64) : UStepRange64 :=
  if r.isEmpty || s.isEmpty then
    uStepRangeMake r.start r.step (r.start - r.step)
  else
    let start1 := r.start
    let step1 := r.step
    let stop1 := r.stop
    let start2 := s.start
    let step2 := s.step
    let stop2 := s.stop
    let (gNat, xInt, _) := egcdInt step1.toNat step2.toNat
    let g := UInt64.ofNat gNat
    let x := intToUInt64 xInt
    let a := UInt64.ofNat ((step1.toNat / gNat) * step2.toNat)
    if (start1 - start2) % g != 0 then
      uStepRangeMake start1 a (start1 - a)
    else
      let z := (start1 - start2) / g
      let b := start1 - x * z * step1
      let m1 := start1 + (b - start1) % a
      let m2 := start2 + (b - start2) % a
      let m := if m1 ≥ m2 then m1 else m2
      let n1 := stop1 - (stop1 - b) % a
      let n2 := stop2 - (stop2 - b) % a
      let n := if n1 ≤ n2 then n1 else n2
      uStepRangeMake m a n

/-- General public-API soundness/completeness property for `intersect(::AbstractUnitRange{UInt64}, ::StepRange{UInt64})`:
every `UInt64` value belongs to the returned range iff it belongs to both input ranges. -/
def UnitStepUnsignedIntersectExact : Prop :=
  ∀ (r : UUnitRange64) (s : UStepRange64),
    s.step > 0 →
    s.stop = (uStepRangeMake s.start s.step s.stop).stop →
    ∀ x : UInt64,
      (intersectUnitStepActual r s).mem x = (r.mem x && s.mem x)

/-- Reasonable-input tier: all endpoints and steps are small positive/nonnegative integers
fitting `ReasonableInt` (≤ 2^31). -/
def UnitStepUnsignedIntersectExactReasonable : Prop :=
  ∀ (r : UUnitRange64) (s : UStepRange64),
    ReasonableInt (Int.ofNat r.lo.toNat) →
    ReasonableInt (Int.ofNat r.hi.toNat) →
    ReasonableInt (Int.ofNat s.start.toNat) →
    ReasonableInt (Int.ofNat s.step.toNat) →
    ReasonableInt (Int.ofNat s.stop.toNat) →
    s.step > 0 →
    s.stop = (uStepRangeMake s.start s.step s.stop).stop →
    ∀ x : UInt64,
      (intersectUnitStepActual r s).mem x = (r.mem x && s.mem x)

/-- General public-API property for `intersect(::StepRange{UInt64}, ::StepRange{UInt64})`. -/
def StepStepUnsignedIntersectExact : Prop :=
  ∀ (r s : UStepRange64),
    r.step > 0 →
    s.step > 0 →
    r.stop = (uStepRangeMake r.start r.step r.stop).stop →
    s.stop = (uStepRangeMake s.start s.step s.stop).stop →
    ∀ x : UInt64,
      (intersectStepStepActual r s).mem x = (r.mem x && s.mem x)

/-- Reasonable-input tier for `intersect(::StepRange{UInt64}, ::StepRange{UInt64})`. -/
def StepStepUnsignedIntersectReasonable : Prop :=
  ∀ (r s : UStepRange64),
    ReasonableInt (Int.ofNat r.start.toNat) →
    ReasonableInt (Int.ofNat r.step.toNat) →
    ReasonableInt (Int.ofNat r.stop.toNat) →
    ReasonableInt (Int.ofNat s.start.toNat) →
    ReasonableInt (Int.ofNat s.step.toNat) →
    ReasonableInt (Int.ofNat s.stop.toNat) →
    r.step > 0 →
    s.step > 0 →
    r.stop = (uStepRangeMake r.start r.step r.stop).stop →
    s.stop = (uStepRangeMake s.start s.step s.stop).stop →
    ∀ x : UInt64,
      (intersectStepStepActual r s).mem x = (r.mem x && s.mem x)

/-- Control theorem: when `lo ≤ sta` and `sta ≤ hi`, `intersect(UInt(2):UInt(10), UInt(2):UInt(3):UInt(11))`
returns `UInt(2):UInt(3):UInt(8)`. -/
theorem control_unit_step_aligned :
    intersectUnitStepActual ⟨2, 10⟩ ⟨2, 3, 11⟩ = ⟨2, 3, 8⟩ := by
  decide

/-- Witness 1: `intersect(UInt(5):UInt(10), UInt(2):UInt(3):UInt(11))` returns `6:3:6`
(containing `6 ∉ 2:3:11` and omitting `5` and `8`). -/
theorem witness_unit_step_wrong_alignment :
    intersectUnitStepActual ⟨5, 10⟩ ⟨2, 3, 11⟩ = ⟨6, 3, 6⟩ := by
  decide

/-- Witness 2: `intersect(UInt(0):UInt(0), UInt(2):UInt(3):UInt(8))` returns `2:3:8`
for two disjoint ranges `{0}` and `{2, 5, 8}`! -/
theorem witness_unit_step_disjoint_nonempty :
    intersectUnitStepActual ⟨0, 0⟩ ⟨2, 3, 8⟩ = ⟨2, 3, 8⟩ := by
  decide

/-- Witness 3: `intersect(UInt(1):UInt(2):UInt(5), UInt(2):UInt(2):UInt(6))` returns
`1:2:0xffffffffffffffff` of length `2^63` for two disjoint ranges `{1,3,5}` and `{2,4,6}`! -/
theorem witness_step_step_unaligned_huge :
    let res := intersectStepStepActual ⟨1, 2, 5⟩ ⟨2, 2, 6⟩
    res = ⟨1, 2, 0xffffffffffffffff⟩ ∧ res.lengthNat = 9223372036854775808 := by
  decide

/-- Witness 4: `intersect(UInt(0):UInt(3):UInt(9), UInt(1):UInt(3):UInt(10))` returns
`1:3:7` for two disjoint ranges because `(0 - 1) % 3 == (2^64 - 1) % 3 == 0`! -/
theorem witness_step_step_disjoint_mod3 :
    intersectStepStepActual ⟨0, 3, 9⟩ ⟨1, 3, 10⟩ = ⟨1, 3, 7⟩ := by
  decide

theorem unitStepUnsignedIntersectExactReasonable_refuted :
    ¬ UnitStepUnsignedIntersectExactReasonable := by
  intro h
  have h5 : ReasonableInt (Int.ofNat (5 : UInt64).toNat) := by
    unfold ReasonableInt; decide
  have h10 : ReasonableInt (Int.ofNat (10 : UInt64).toNat) := by
    unfold ReasonableInt; decide
  have h2 : ReasonableInt (Int.ofNat (2 : UInt64).toNat) := by
    unfold ReasonableInt; decide
  have h3 : ReasonableInt (Int.ofNat (3 : UInt64).toNat) := by
    unfold ReasonableInt; decide
  have h11 : ReasonableInt (Int.ofNat (11 : UInt64).toNat) := by
    unfold ReasonableInt; decide
  have hstep : (3 : UInt64) > 0 := by decide
  have hstop : (11 : UInt64) = (uStepRangeMake 2 3 11).stop := by decide
  have hmem := h ⟨5, 10⟩ ⟨2, 3, 11⟩ h5 h10 h2 h3 h11 hstep hstop 6
  have h1 : (intersectUnitStepActual ⟨5, 10⟩ ⟨2, 3, 11⟩).mem 6 = true := by decide
  have h2 : ((UUnitRange64.mk 5 10).mem 6 && (UStepRange64.mk 2 3 11).mem 6) = false := by decide
  rw [h1, h2] at hmem
  exact Bool.noConfusion hmem

theorem unitStepUnsignedIntersectExact_refuted :
    ¬ UnitStepUnsignedIntersectExact := by
  intro h
  apply unitStepUnsignedIntersectExactReasonable_refuted
  intro r s _ _ _ _ _ hstep hstop x
  exact h r s hstep hstop x

theorem stepStepUnsignedIntersectReasonable_refuted :
    ¬ StepStepUnsignedIntersectReasonable := by
  intro h
  have h1 : ReasonableInt (Int.ofNat (1 : UInt64).toNat) := by unfold ReasonableInt; decide
  have h2 : ReasonableInt (Int.ofNat (2 : UInt64).toNat) := by unfold ReasonableInt; decide
  have h5 : ReasonableInt (Int.ofNat (5 : UInt64).toNat) := by unfold ReasonableInt; decide
  have h6 : ReasonableInt (Int.ofNat (6 : UInt64).toNat) := by unfold ReasonableInt; decide
  have hstep : (2 : UInt64) > 0 := by decide
  have hs1 : (5 : UInt64) = (uStepRangeMake 1 2 5).stop := by decide
  have hs2 : (6 : UInt64) = (uStepRangeMake 2 2 6).stop := by decide
  have hmem := h ⟨1, 2, 5⟩ ⟨2, 2, 6⟩ h1 h2 h5 h2 h2 h6 hstep hstep hs1 hs2 1
  have hl : (intersectStepStepActual ⟨1, 2, 5⟩ ⟨2, 2, 6⟩).mem 1 = true := by decide
  have hr : ((UStepRange64.mk 1 2 5).mem 1 && (UStepRange64.mk 2 2 6).mem 1) = false := by decide
  rw [hl, hr] at hmem
  exact Bool.noConfusion hmem

theorem stepStepUnsignedIntersectExact_refuted :
    ¬ StepStepUnsignedIntersectExact := by
  intro h
  apply stepStepUnsignedIntersectReasonable_refuted
  intro r s _ _ _ _ _ _ hr hs hsr hss x
  exact h r s hr hs hsr hss x

end RangesIntersectUnsignedUnderflow

/-! ## Bug 2: `_typed_hvncat(::Type{T}, ::Val{N}, as...)` skips validation of trailing dimensions `d > N`,
returning arrays with uninitialized memory (`#undef`) for trailing size `0` and throwing `BoundsError`
instead of `DimensionMismatch` for trailing size `> 1`. -/

namespace HvncatValMissingTrailingDimCheck

/-- An argument to `hvncat(N, as...)` represented by its shape (`[]` for a scalar, `size(a)` for an array). -/
structure CatArg where
  dims : List Nat
  deriving DecidableEq, Repr

/-- `cat_size(a, d)` (`base/abstractarray.jl`): 1-based dimension `d`, returning `1` beyond `ndims(a)`. -/
def CatArg.catSize (a : CatArg) (d : Nat) : Nat :=
  if d = 0 then 1 else a.dims.getD (d - 1) 1

/-- `cat_ndims(a)`: number of dimensions (`0` for a scalar). -/
def CatArg.catNdims (a : CatArg) : Nat :=
  a.dims.length

/-- Number of elements of `a` (`1` for a scalar, product of `dims` for an array). -/
def CatArg.elemCount (a : CatArg) : Nat :=
  a.dims.foldl (· * ·) 1

/-- Outcome of executing `_typed_hvncat(::Type{T}, ::Val{N}, as...)`. -/
inductive HvncatValOutcome where
  | ok (outShape : List Nat) (writtenSlots : Nat) (totalSlots : Nat)
  | argumentError
  | dimensionMismatch
  | boundsError (attemptedIdx : Nat) (totalSlots : Nat)
  deriving DecidableEq, Repr

/-- Check `cat_size(a, d) == 1` for all `d ∈ {1, ..., limit}`. -/
def checkDimsUpTo (a : CatArg) : Nat → Bool
  | 0 => true
  | d + 1 => (a.catSize (d + 1) == 1) && checkDimsUpTo a d

/-- Check `cat_size(a, d) == 1` for all `d ∈ {1, ..., nd}` with `d ≠ N`. -/
def checkAllOtherDims (a : CatArg) (N : Nat) : Nat → Bool
  | 0 => true
  | d + 1 => ((d + 1 == N) || (a.catSize (d + 1) == 1)) && checkAllOtherDims a N d

/-- Execute the copy loop of `_typed_hvncat` (`base/abstractarray.jl:2476-2486`) into a buffer of
length `total`, tracking how many linear slots are written and detecting out-of-bounds writes. -/
def copyLoop (total : Nat) (k : Nat) : List CatArg → HvncatValOutcome
  | [] => .ok [] k total
  | a :: rest =>
      let lena := a.elemCount
      if k + lena > total then
        .boundsError (k + lena) total
      else
        copyLoop total (k + lena) rest

/-!
Julia source: `base/abstractarray.jl:2458-2488` @ `f755f49a9e41380d7da126b3c1db9fe7f83dd027`
```julia
function _typed_hvncat(::Type{T}, ::Val{N}, as...) where {T, N}
    length(as) > 0 ||
        throw(ArgumentError("must have at least one element"))
    N < 0 &&
        throw(ArgumentError("concatenation dimension must be non-negative"))
    nd = N
    Ndim = 0
    for i ∈ eachindex(as)
        Ndim += cat_size(as[i], N)
        nd = max(nd, cat_ndims(as[i]))
        for d ∈ 1:N-1
            cat_size(as[i], d) == 1 ||
                throw(DimensionMismatch("all dimensions of element $i other than $N must be of length 1"))
        end
    end

    A = Array{T, nd}(undef, ntuple(Returns(1), Val(N - 1))..., Ndim, ntuple(Returns(1), nd - N)...)

    k = 1
    for a ∈ as
        if a isa AbstractArray
            lena = length(a)
            copyto!(A, k, a, 1, lena)
            k += lena
        else
            A[k] = a
            k += 1
        end
    end
    return A
end
```
Notice lines 2468-2471 check ONLY `d ∈ 1:N-1`, omitting `d ∈ (N+1):nd`, while line 2474 allocates
every trailing dimension `(N+1):nd` with length `1`.
-/
def typedHvncatValActual (N : Nat) (as : List CatArg) : HvncatValOutcome :=
  if as.isEmpty then
    .argumentError
  else if N == 0 then
    .argumentError
  else
    let nd := as.foldl (fun acc a => max acc a.catNdims) N
    let Ndim := as.foldl (fun acc a => acc + a.catSize N) 0
    let prefixOk := as.all (fun a => checkDimsUpTo a (N - 1))
    if !prefixOk then
      .dimensionMismatch
    else
      let outShape := List.replicate (N - 1) 1 ++ [Ndim] ++ List.replicate (nd - N) 1
      match copyLoop Ndim 0 as with
      | .ok _ written total => .ok outShape written total
      | err => err

/-- General public-API soundness property for `_typed_hvncat(::Type{T}, ::Val{N}, as...)`:
1. If any argument has a non-unit dimension `d ≠ N`, it must throw `DimensionMismatch`
   (never `BoundsError` and never succeed with uninitialized elements).
2. Whenever it succeeds (`.ok outShape written total`), every allocated slot is initialized
   (`written = total`). -/
def HvncatValSound : Prop :=
  ∀ (N : Nat) (as : List CatArg),
    N ≥ 1 →
    as ≠ [] →
    let nd := as.foldl (fun acc a => max acc a.catNdims) N
    let allValid := as.all (fun a => checkAllOtherDims a N nd)
    (allValid = false → typedHvncatValActual N as = .dimensionMismatch) ∧
    (∀ shape written total,
      typedHvncatValActual N as = .ok shape written total → written = total)

/-- Reasonable-input tier: `N`, argument count, ranks, and every dimension size satisfy `ReasonableInt`. -/
def HvncatValSoundReasonable : Prop :=
  ∀ (N : Nat) (as : List CatArg),
    N ≥ 1 →
    as ≠ [] →
    ReasonableInt (Int.ofNat N) →
    ReasonableInt (Int.ofNat as.length) →
    (∀ a ∈ as, ReasonableInt (Int.ofNat a.dims.length) ∧ ∀ d ∈ a.dims, ReasonableInt (Int.ofNat d)) →
    let nd := as.foldl (fun acc a => max acc a.catNdims) N
    let allValid := as.all (fun a => checkAllOtherDims a N nd)
    (allValid = false → typedHvncatValActual N as = .dimensionMismatch) ∧
    (∀ shape written total,
      typedHvncatValActual N as = .ok shape written total → written = total)

/-- Control theorem: compatible shapes (`[ones(1, 1) ;;; 3]`) initialize every slot cleanly. -/
theorem control_hvncat_val_compatible :
    typedHvncatValActual 3 [⟨[1, 1]⟩, ⟨[]⟩] = .ok [1, 1, 2] 2 2 := by
  decide

/-- Witness 1: `[Array{String}(undef, 1, 1, 1, 0) ;;; "hi"]` returns a 2-slot array with only 1 slot written (`#undef` at slot 2). -/
theorem witness_hvncat_val_4d_zero_uninit :
    typedHvncatValActual 3 [⟨[1, 1, 1, 0]⟩, ⟨[]⟩] = .ok [1, 1, 2, 1] 1 2 := by
  decide

/-- Witness 2: `hvncat(1, Array{String}(undef, 1, 0), "hi")` returns a 2-slot array with only 1 slot written (`#undef` at slot 2). -/
theorem witness_hvncat_val_2d_zero_uninit :
    typedHvncatValActual 1 [⟨[1, 0]⟩, ⟨[]⟩] = .ok [2, 1] 1 2 := by
  decide

/-- Witness 3: `[zeros(Int, 1, 1, 1, 2) ;;; 3]` crashes with `BoundsError` at index 3 of a 2-slot array instead of `DimensionMismatch`. -/
theorem witness_hvncat_val_4d_two_boundserror :
    typedHvncatValActual 3 [⟨[1, 1, 1, 2]⟩, ⟨[]⟩] = .boundsError 3 2 := by
  decide

/-- Witness 4: `hvncat(1, [1 2], 3)` crashes with `BoundsError` at index 3 of a 2-slot array instead of `DimensionMismatch`. -/
theorem witness_hvncat_val_2d_two_boundserror :
    typedHvncatValActual 1 [⟨[1, 2]⟩, ⟨[]⟩] = .boundsError 3 2 := by
  decide

theorem hvncatValSoundReasonable_refuted : ¬ HvncatValSoundReasonable := by
  intro h
  have hN : (3 : Nat) ≥ 1 := by decide
  have hne : ([⟨[1, 1, 1, 0]⟩, ⟨[]⟩] : List CatArg) ≠ [] := by decide
  have hRN : ReasonableInt (Int.ofNat 3) := by unfold ReasonableInt; decide
  have hRlen : ReasonableInt (Int.ofNat ([⟨[1, 1, 1, 0]⟩, ⟨[]⟩] : List CatArg).length) := by
    unfold ReasonableInt; decide
  have hRargs : ∀ a ∈ ([⟨[1, 1, 1, 0]⟩, ⟨[]⟩] : List CatArg),
      ReasonableInt (Int.ofNat a.dims.length) ∧ ∀ d ∈ a.dims, ReasonableInt (Int.ofNat d) := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha'
    · refine ⟨by unfold ReasonableInt; decide, ?_⟩
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> (unfold ReasonableInt; decide)
    · rcases List.mem_cons.mp ha' with rfl | hnil
      · refine ⟨by unfold ReasonableInt; decide, ?_⟩
        intro d hd; cases hd
      · cases hnil
  have hres := (h 3 [⟨[1, 1, 1, 0]⟩, ⟨[]⟩] hN hne hRN hRlen hRargs).2
    [1, 1, 2, 1] 1 2 witness_hvncat_val_4d_zero_uninit
  cases hres

theorem hvncatValSound_refuted : ¬ HvncatValSound := by
  intro h
  apply hvncatValSoundReasonable_refuted
  intro N as hN hne _ _ _
  exact h N as hN hne

end HvncatValMissingTrailingDimCheck

/-! ## Bug 3: `WeakKeyDict` and `WeakValueIdDict` throw `KeyError(nothing)` in `get(d, nothing, default)`
and `get(f, d, nothing)` instead of returning `default`/`f()`, breaking `nothing in keys(d)` and `(nothing => v) in d`. -/

namespace WeakDictGetNothingKeyError

/-- Key values in a `WeakKeyDict` / `WeakValueIdDict` lookup: either `nothing` or a live non-`nothing` key. -/
inductive WeakKeyVal where
  | nothing
  | live (id : Int)
  deriving DecidableEq, Repr

/-- Outcome of `get(d, key, default)` or `in(key, keys(d))`. -/
inductive DictLookupOutcome (α : Type) where
  | ok (val : α)
  | keyError
  deriving DecidableEq, Repr

/-- Backing hash table of a `WeakKeyDict` (stores only non-`nothing` live keys). -/
abbrev BackingTable := List (Int × Int)

def backingLookup : BackingTable → Int → Option Int
  | [], _ => none
  | (k, v) :: rest, q => if k == q then some v else backingLookup rest q

/-!
Julia source: `base/weakdict.jl:140-182` @ `f755f49a9e41380d7da126b3c1db9fe7f83dd027`
```julia
function get(wkh::WeakKeyDict{K}, key, default) where {K}
    key === nothing && throw(KeyError(nothing))
    lock(wkh) do
        return get(wkh.ht, key, default)
    end
end
function get(default::Callable, wkh::WeakKeyDict{K}, key) where {K}
    key === nothing && throw(KeyError(nothing))
    lock(wkh) do
        return get(default, wkh.ht, key)
    end
end
function pop!(wkh::WeakKeyDict{K}, key, default) where {K}
    key === nothing && return default
    ...
end
function haskey(wkh::WeakKeyDict{K}, key) where {K}
    key === nothing && return false
    ...
end
```
And `base/abstractdict.jl:21-27, 73` @ `f755f49a9e41380d7da126b3c1db9fe7f83dd027`:
```julia
function in(p::Pair, a::AbstractDict, valcmp=(==))
    v = get(a, p.first, secret_table_token)
    if v !== secret_table_token
        return valcmp(v, p.second)
    end
    return false
end
in(k, v::KeySet) = get(v.dict, k, secret_table_token) !== secret_table_token
```
Identical `key === nothing && throw(KeyError(nothing))` bug also appears in
`WeakValueIdDict` at `base/weakdict.jl:324-337`.
-/
def weakDictHaskeyActual (ht : BackingTable) : WeakKeyVal → Bool
  | .nothing => false
  | .live k => (backingLookup ht k).isSome

def weakDictGetActual (ht : BackingTable) (key : WeakKeyVal) (default : Int) : DictLookupOutcome Int :=
  match key with
  | .nothing => .keyError
  | .live k =>
      match backingLookup ht k with
      | some v => .ok v
      | none => .ok default

/-- `in(key, keys(wkh))` (`base/abstractdict.jl:73`) delegates to `get(wkh, key, secret_table_token)`. -/
def weakDictInKeysActual (ht : BackingTable) (key : WeakKeyVal) : DictLookupOutcome Bool :=
  match key with
  | .nothing => .keyError
  | .live k => .ok (backingLookup ht k).isSome

/-- `in(key => val, wkh)` (`base/abstractdict.jl:21-27`) delegates to `get(wkh, key, secret_table_token)`. -/
def weakDictInPairActual (ht : BackingTable) (key : WeakKeyVal) (val : Int) : DictLookupOutcome Bool :=
  match key with
  | .nothing => .keyError
  | .live k =>
      match backingLookup ht k with
      | some v => .ok (v == val)
      | none => .ok false

/-- Documented `AbstractDict` specification for `get(d, key, default)`:
returns the stored value if `haskey(d, key)`, otherwise returns `default` without throwing `KeyError`. -/
def weakDictGetSpec (ht : BackingTable) (key : WeakKeyVal) (default : Int) : DictLookupOutcome Int :=
  match key with
  | .nothing => .ok default
  | .live k =>
      match backingLookup ht k with
      | some v => .ok v
      | none => .ok default

/-- General public-API property: `get(d, key, default)` matches the `AbstractDict` contract
(returns `default` when absent, never throws `KeyError`) and `key in keys(d)` agrees with `haskey(d, key)`. -/
def WeakDictGetAndInKeysConsistent : Prop :=
  ∀ (ht : BackingTable) (key : WeakKeyVal) (default : Int),
    weakDictGetActual ht key default = weakDictGetSpec ht key default ∧
    weakDictInKeysActual ht key = .ok (weakDictHaskeyActual ht key)

/-- Reasonable-input tier: table length and all integer payloads satisfy `ReasonableInt`. -/
def WeakDictGetAndInKeysConsistentReasonable : Prop :=
  ∀ (ht : BackingTable) (key : WeakKeyVal) (default : Int),
    ReasonableInt (Int.ofNat ht.length) →
    ReasonableInt default →
    (∀ kv ∈ ht, ReasonableInt kv.1 ∧ ReasonableInt kv.2) →
    (match key with | .nothing => True | .live k => ReasonableInt k) →
    weakDictGetActual ht key default = weakDictGetSpec ht key default ∧
    weakDictInKeysActual ht key = .ok (weakDictHaskeyActual ht key)

/-- Control theorem: for a missing live key, `get` returns `default` and `in keys` returns `false`. -/
theorem control_weakdict_live_key_absent :
    weakDictGetActual [(1, 10)] (.live 2) 99 = .ok 99 ∧
    weakDictInKeysActual [(1, 10)] (.live 2) = .ok false := by
  decide

/-- Witness 1: `get(WeakKeyDict(), nothing, 99)` throws `KeyError` instead of returning `99`. -/
theorem witness_weakdict_get_nothing_keyerror :
    weakDictGetActual [] .nothing 99 = .keyError ∧
    weakDictGetSpec [] .nothing 99 = .ok 99 := by
  decide

/-- Witness 2: `nothing in keys(WeakKeyDict())` throws `KeyError` while `haskey` returns `false`. -/
theorem witness_weakdict_in_keys_nothing_keyerror :
    weakDictInKeysActual [] .nothing = .keyError ∧
    weakDictHaskeyActual [] .nothing = false := by
  decide

/-- Witness 3: `(nothing => 1) in WeakKeyDict()` throws `KeyError` instead of returning `false`. -/
theorem witness_weakdict_in_pair_nothing_keyerror :
    weakDictInPairActual [] .nothing 1 = .keyError := by
  decide

theorem weakDictGetAndInKeysConsistentReasonable_refuted :
    ¬ WeakDictGetAndInKeysConsistentReasonable := by
  intro h
  have hlen : ReasonableInt (Int.ofNat ([] : BackingTable).length) := by unfold ReasonableInt; decide
  have hdef : ReasonableInt 99 := by unfold ReasonableInt; decide
  have htbl : ∀ kv ∈ ([] : BackingTable), ReasonableInt kv.1 ∧ ReasonableInt kv.2 := by
    intro _ hk; cases hk
  have hres := (h [] .nothing 99 hlen hdef htbl trivial).1
  rw [witness_weakdict_get_nothing_keyerror.1, witness_weakdict_get_nothing_keyerror.2] at hres
  cases hres

theorem weakDictGetAndInKeysConsistent_refuted :
    ¬ WeakDictGetAndInKeysConsistent := by
  intro h
  apply weakDictGetAndInKeysConsistentReasonable_refuted
  intro ht key default _ _ _ _
  exact h ht key default

end WeakDictGetNothingKeyError

/-! ## Bug 4: `sortperm(v::Vector{<:Integer}; ...)` silently swallows arbitrary invalid keyword
arguments (such as `reverse=true` or `dims=2`) whenever the `sortperm_int_range` fast path triggers. -/

namespace SortpermIntRangeSwallowsKwargs

/-- Outcome of `sortperm(v::Vector{Int}; extraKwargs...)` with default ordering `Forward`. -/
inductive SortpermOutcome where
  | ok (perm : List Nat)
  | methodError (kw : String)
  deriving DecidableEq, Repr

/-- Compute `(min, max)` of a non-empty `List Int`. -/
def listExtremaAux (mn mx : Int) : List Int → Int × Int
  | [] => (mn, mx)
  | x :: xs => listExtremaAux (if x < mn then x else mn) (if x > mx then x else mx) xs

def listExtrema : List Int → Option (Int × Int)
  | [] => none
  | x :: xs => some (listExtremaAux x x xs)

/-- Exact stable 1-based sort permutation of a `List Int` (ascending by value, preserving
original 1-based index order on ties), matching both `sortperm_int_range` and `sort!`. -/
def insertByVal (p : Int × Nat) : List (Int × Nat) → List (Int × Nat)
  | [] => [p]
  | q :: qs => if p.1 ≤ q.1 then p :: q :: qs else q :: insertByVal p qs

def sortPairsStable : List (Int × Nat) → List (Int × Nat)
  | [] => []
  | p :: ps => insertByVal p (sortPairsStable ps)

def indexed1Aux (i : Nat) : List Int → List (Int × Nat)
  | [] => []
  | x :: xs => (x, i) :: indexed1Aux (i + 1) xs

def stableSortPerm (v : List Int) : List Nat :=
  (sortPairsStable (indexed1Aux 1 v)).map Prod.snd

/-!
Julia source: `base/sort.jl:1966-1994` @ `f755f49a9e41380d7da126b3c1db9fe7f83dd027`
```julia
function sortperm(A::AbstractArray;
                  alg::Algorithm=DEFAULT_UNSTABLE,
                  lt=isless,
                  by=identity,
                  rev::Union{Bool,Nothing}=nothing,
                  order::Ordering=Forward,
                  scratch::Union{Vector{<:Integer}, Nothing}=nothing,
                  dims...) #to optionally specify dims argument
    if rev === true
        _sortperm(A; alg, order=ord(lt, by, true, order), scratch, dims...)
    else
        _sortperm(A; alg, order=ord(lt, by, nothing, order), scratch, dims...)
    end
end
function _sortperm(A::AbstractArray; alg, order, scratch, dims...)
    if order === Forward && isa(A,Vector) && eltype(A)<:Integer
        n = length(A)
        if n > 1
            min, max = extrema(A)
            (diff, o1) = sub_with_overflow(max, min)
            (rangelen, o2) = add_with_overflow(diff, oneunit(diff))
            if !(o1 || o2)::Bool && rangelen < div(n,2)
                return sortperm_int_range(A, rangelen, min)
            end
        end
    end
    ix = copymutable(LinearIndices(A))
    sort!(ix; alg, order = Perm(order, vec(A)), scratch, dims...)
end
```
Notice `sortperm` slurps all unrecognized keyword arguments into `dims...`. When the
`sortperm_int_range` condition `n > 1 && rangelen < div(n, 2)` holds, `_sortperm` returns
immediately at line 1988 without ever forwarding or validating `dims...`, whereas on all other
vectors line 1993 forwards `dims...` to `sort!(::Vector; ...)` which rejects any extra keyword
argument (including `dims` itself on a 1D vector) with `MethodError`.
-/
def sortpermVectorActual (v : List Int) (extraKwargs : List String) : SortpermOutcome :=
  let n := v.length
  let hitIntRange : Bool :=
    if n > 1 then
      match listExtrema v with
      | none => false
      | some (mn, mx) =>
          let rangelen : Int := (mx - mn) + 1
          decide (rangelen < Int.ofNat (n / 2))
    else
      false
  if hitIntRange then
    .ok (stableSortPerm v)
  else
    match extraKwargs with
    | kw :: _ => .methodError kw
    | [] => .ok (stableSortPerm v)

/-- General public-API property: calling `sortperm(v::Vector{Int}; extraKw...)` with any
unsupported keyword argument (such as `reverse=true`, `dims=2`, or `bogus=99`) must raise
`MethodError` regardless of the element range of `v`. -/
def SortpermRejectsUnsupportedKwargs : Prop :=
  ∀ (v : List Int) (kw : String) (rest : List String),
    sortpermVectorActual v (kw :: rest) = .methodError kw

/-- Reasonable-input tier: vector length and every element satisfy `ReasonableInt`. -/
def SortpermRejectsUnsupportedKwargsReasonable : Prop :=
  ∀ (v : List Int) (kw : String) (rest : List String),
    ReasonableInt (Int.ofNat v.length) →
    (∀ x ∈ v, ReasonableInt x) →
    sortpermVectorActual v (kw :: rest) = .methodError kw

/-- Control 1: `sortperm([1, 2, 3]; reverse=true)` rejects the unknown keyword with `MethodError`. -/
theorem control_sortperm_rejects_reverse :
    sortpermVectorActual [1, 2, 3] ["reverse"] = .methodError "reverse" := by
  decide

/-- Control 2: `sortperm([1, 0, 1, 0, 1, 0])` with no extra kwargs returns `[2, 4, 6, 1, 3, 5]`. -/
theorem control_sortperm_valid_no_extra_kwargs :
    sortpermVectorActual [1, 0, 1, 0, 1, 0] [] = .ok [2, 4, 6, 1, 3, 5] := by
  decide

/-- Witness 1: `sortperm([1, 0, 1, 0, 1, 0]; reverse=true)` silently ignores `reverse=true`
and returns the ascending permutation `[2, 4, 6, 1, 3, 5]`. -/
theorem witness_sortperm_swallows_reverse :
    sortpermVectorActual [1, 0, 1, 0, 1, 0] ["reverse"] = .ok [2, 4, 6, 1, 3, 5] := by
  decide

/-- Witness 2: `sortperm([1, 0, 1, 0, 1, 0]; dims=2)` silently ignores `dims=2`. -/
theorem witness_sortperm_swallows_dims :
    sortpermVectorActual [1, 0, 1, 0, 1, 0] ["dims"] = .ok [2, 4, 6, 1, 3, 5] := by
  decide

theorem sortpermRejectsUnsupportedKwargsReasonable_refuted :
    ¬ SortpermRejectsUnsupportedKwargsReasonable := by
  intro h
  have hlen : ReasonableInt (Int.ofNat ([1, 0, 1, 0, 1, 0] : List Int).length) := by
    unfold ReasonableInt; decide
  have helms : ∀ x ∈ ([1, 0, 1, 0, 1, 0] : List Int), ReasonableInt x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold ReasonableInt; decide)
  have hres := h [1, 0, 1, 0, 1, 0] "reverse" [] hlen helms
  rw [witness_sortperm_swallows_reverse] at hres
  cases hres

theorem sortpermRejectsUnsupportedKwargs_refuted :
    ¬ SortpermRejectsUnsupportedKwargs := by
  intro h
  apply sortpermRejectsUnsupportedKwargsReasonable_refuted
  intro v kw rest _ _
  exact h v kw rest

end SortpermIntRangeSwallowsKwargs

/-! ## Bug 5: `dropdims(fill(42); dims=())` and `insertdims(fill(42); dims=())` crash with internal
`AssertionError: N must be positive` in `Base._foldoneto(..., Val(0))`. -/

namespace DropdimsInsertdims0dEmptyDims

/-- Outcome of `_dropdims` / `_insertdims` returning the reshaped axes. -/
inductive DimOpOutcome where
  | ok (newShape : List Nat)
  | argumentError (msg : String)
  | assertionError (msg : String)
  deriving DecidableEq, Repr

/-- `hasDuplicates` check matching `for j = 1:i-1; dims[j] == dims[i]`. -/
def hasDuplicates : List Nat → Bool
  | [] => false
  | x :: xs => xs.contains x || hasDuplicates xs

/-!
Julia source: `base/combinatorics.jl:46-60` @ `f755f49a9e41380d7da126b3c1db9fe7f83dd027`
```julia
@inline function _foldoneto(op, acc, ::Val{N}) where N
    @assert N::Integer > 0 "N must be positive"
    ...
    for i in 1:N
        acc = op(acc, i)
    end
    return acc
end
```
And `base/abstractarraymath.jl:85-103, 146-165` @ `f755f49a9e41380d7da126b3c1db9fe7f83dd027`:
```julia
function _dropdims(A::AbstractArray, dims::Dims)
    for i in eachindex(dims)
        1 <= dims[i] <= ndims(A) || throw(ArgumentError("dropped dims must be in range 1:ndims(A)"))
        length(axes(A, dims[i])) == 1 || throw(ArgumentError("dropped dims must all be size 1"))
        for j = 1:i-1
            dims[j] == dims[i] && throw(ArgumentError("dropped dims must be unique"))
        end
    end
    ox = axes(A)
    ax = _foldoneto((ds, d) -> d in dims ? ds : (ds..., axes(A,d)), (), Val(ndims(A)))
    ...
end
function _insertdims(A::AbstractArray{T, N}, dims::NTuple{M, Int}) where {T, N, M}
    for i in eachindex(dims)
        1 ≤ dims[i] || throw(ArgumentError("the smallest entry in dims must be ≥ 1."))
        dims[i] ≤ N+M || throw(ArgumentError("the largest entry in dims must be not larger than the dimension of the array and the length of dims added"))
        for j = 1:i-1
            dims[j] == dims[i] && throw(ArgumentError("inserted dims must be unique"))
        end
    end
    inds = Base._foldoneto((acc, i) ->
                            i ∈ dims
                                ? ((acc[1]..., Base.OneTo(1)), acc[2])
                                : ((acc[1]..., axes(A, acc[2])), acc[2] + 1),
                            ((), 1), Val(N+M))
    new_shape = inds[1]
    return reshape(A, new_shape)
end
```
-/
def foldOneToLoop (op : α → Nat → α) (acc : α) (cur : Nat) : Nat → α
  | 0 => acc
  | k + 1 => foldOneToLoop op (op acc cur) (cur + 1) k

def foldOneToActual (op : α → Nat → α) (acc : α) (N : Nat) : Option α :=
  if N == 0 then none
  else some (foldOneToLoop op acc 1 N)

def dropdimsValid (shape dims : List Nat) : Bool :=
  let N := shape.length
  dims.all (fun d => decide (1 ≤ d ∧ d ≤ N) && (shape.getD (d - 1) 0 == 1)) &&
  !hasDuplicates dims

def insertdimsValid (shape dims : List Nat) : Bool :=
  let total := shape.length + dims.length
  dims.all (fun d => decide (1 ≤ d ∧ d ≤ total)) &&
  !hasDuplicates dims

def dropdimsSpec (shape dims : List Nat) : List Nat :=
  foldOneToLoop (fun ds d => if dims.contains d then ds else ds ++ [shape.getD (d - 1) 1]) [] 1 shape.length

def insertdimsSpec (shape dims : List Nat) : List Nat :=
  (foldOneToLoop
    (fun (acc : List Nat × Nat) i =>
      if dims.contains i then (acc.1 ++ [1], acc.2)
      else (acc.1 ++ [shape.getD (acc.2 - 1) 1], acc.2 + 1))
    ([], 1) 1 (shape.length + dims.length)).1

def dropdimsActual (shape dims : List Nat) : DimOpOutcome :=
  if !dropdimsValid shape dims then
    .argumentError "invalid dims"
  else
    match foldOneToActual (fun ds d => if dims.contains d then ds else ds ++ [shape.getD (d - 1) 1]) [] shape.length with
    | none => .assertionError "N must be positive"
    | some ax => .ok ax

def insertdimsActual (shape dims : List Nat) : DimOpOutcome :=
  if !insertdimsValid shape dims then
    .argumentError "invalid dims"
  else
    let total := shape.length + dims.length
    match foldOneToActual
        (fun (acc : List Nat × Nat) i =>
          if dims.contains i then (acc.1 ++ [1], acc.2)
          else (acc.1 ++ [shape.getD (acc.2 - 1) 1], acc.2 + 1))
        ([], 1) total with
    | none => .assertionError "N must be positive"
    | some res => .ok res.1

/-- General public-API property: whenever `dims` satisfies the documented preconditions of
`dropdims` (resp. `insertdims`), the call succeeds with the reshaped axes and never crashes
with an internal `AssertionError`. -/
def DropdimsInsertdimsValidSucceed : Prop :=
  ∀ (shape dims : List Nat),
    (dropdimsValid shape dims = true → dropdimsActual shape dims = .ok (dropdimsSpec shape dims)) ∧
    (insertdimsValid shape dims = true → insertdimsActual shape dims = .ok (insertdimsSpec shape dims))

/-- Reasonable-input tier: ranks, dims length, and dimension sizes satisfy `ReasonableInt`. -/
def DropdimsInsertdimsValidSucceedReasonable : Prop :=
  ∀ (shape dims : List Nat),
    ReasonableInt (Int.ofNat shape.length) →
    ReasonableInt (Int.ofNat dims.length) →
    (∀ s ∈ shape, ReasonableInt (Int.ofNat s)) →
    (∀ d ∈ dims, ReasonableInt (Int.ofNat d)) →
    (dropdimsValid shape dims = true → dropdimsActual shape dims = .ok (dropdimsSpec shape dims)) ∧
    (insertdimsValid shape dims = true → insertdimsActual shape dims = .ok (insertdimsSpec shape dims))

/-- Control theorem: for a 1D vector with `dims=()`, both `dropdims` and `insertdims` succeed as no-ops. -/
theorem control_1d_empty_dims :
    dropdimsActual [2] [] = .ok [2] ∧ insertdimsActual [2] [] = .ok [2] := by
  decide

/-- Witness 1: `dropdims(fill(42); dims=())` (`shape = []`, `dims = []`) crashes with `AssertionError`. -/
theorem witness_dropdims_0d_empty_dims :
    dropdimsValid [] [] = true ∧
    dropdimsActual [] [] = .assertionError "N must be positive" := by
  decide

/-- Witness 2: `insertdims(fill(42); dims=())` (`shape = []`, `dims = []`) crashes with `AssertionError`. -/
theorem witness_insertdims_0d_empty_dims :
    insertdimsValid [] [] = true ∧
    insertdimsActual [] [] = .assertionError "N must be positive" := by
  decide

theorem dropdimsInsertdimsValidSucceedReasonable_refuted :
    ¬ DropdimsInsertdimsValidSucceedReasonable := by
  intro h
  have h0 : ReasonableInt (Int.ofNat ([] : List Nat).length) := by unfold ReasonableInt; decide
  have hall : ∀ s ∈ ([] : List Nat), ReasonableInt (Int.ofNat s) := by intro _ hs; cases hs
  have hres := (h [] [] h0 h0 hall hall).1 witness_dropdims_0d_empty_dims.1
  rw [witness_dropdims_0d_empty_dims.2] at hres
  cases hres

theorem dropdimsInsertdimsValidSucceed_refuted :
    ¬ DropdimsInsertdimsValidSucceed := by
  intro h
  apply dropdimsInsertdimsValidSucceedReasonable_refuted
  intro shape dims _ _ _ _
  exact h shape dims

end DropdimsInsertdims0dEmptyDims

end JuliaLean.Proofs.Bugs.RangesAndDims
