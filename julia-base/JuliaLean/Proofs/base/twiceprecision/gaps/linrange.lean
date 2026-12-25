import JuliaLean.base.twiceprecision
import JuliaLean.Registry.Types
import JuliaLean.Proofs.base.twiceprecision.gaps.common
import JuliaLean.Proofs.base.int
import JuliaLean.Proofs.base.float
import JuliaLean.Proofs.RemainingGaps.Arithmetic.RoundTrip
import JuliaLean.Proofs.RemainingGaps.Arithmetic.DivisionZero
import JuliaLean.Proofs.RemainingGaps.Arithmetic.DivisionArguments
import JuliaLean.Proofs.RemainingGaps.Arithmetic.RatFinite
import JuliaLean.Reasonable

/-!
# Concrete IEEE LinRange contracts

The supplied dispatch-parametric range model is instantiated for Float16,
Float32 and Float64 with Int64 lengths. `lerpi` promotes its Int64 quotient and
both products to Float64, even for the two narrow element types.

Every numerical operation below uses the supplied source or intrinsic model.
`make` leaves diagnostic float rendering as an explicit parameter: there
is no concrete Julia float-printing model. The claims concern successful
values and exception classes, never rendered diagnostic text. The empty
renderer used in witnesses cannot affect a successful return.

Exact affine rounding is a diagnostic stronger candidate, not a documented
LinRange guarantee: base/range.jl:571-588 explicitly says that LinRange does
not try to correct floating point errors. Reverse, slice and membership
contracts express consistency of observable container operations.
-/

namespace JuliaLean.Proofs.base.twiceprecision.gaps.LinRange

set_option exponentiation.threshold 2048

open JuliaLean
open JuliaLean.base.range
open JuliaLean.base.float (FTy FV)
open JuliaLean.Promotion (Fl)

abbrev I64 := JInt .i64
abbrev Range (T : FTy) := JuliaLean.base.range.LinRange (FV T) I64
abbrev IndexRange := JuliaLean.base.range.UnitRange I64

def int (n : Int) : I64 := JInt.wrap .i64 n

/-- An exact IEEE literal; this is a specification/test-input constructor. -/
def bits (T : FTy) (n : Nat) : FV T := Fl.ofBits n

/-- Dispatch binding for base/range.jl:597-609. Diagnostic rendering is the
unchanged open printing boundary in the supplied model.
```julia
    function LinRange{T,L}(start::T, stop::T, len::L) where {T,L<:Integer}
        len >= 0 || throw(ArgumentError("range($start, stop=$stop, length=$len): negative length"))
        onelen = oneunit(typeof(len))
        if len == onelen
            start == stop || throw(ArgumentError("range($start, stop=$stop, length=$len): endpoints differ"))
            return new(start, stop, len, len)
        end
        lendiv = max(len - onelen, onelen)
        if T <: Integer && !iszero(mod(stop-start, lendiv))
            throw(ArgumentError("LinRange{<:Integer} cannot have non-integer step"))
        end
        return new(start, stop, len, lendiv)
    end
```
-/
def make (T : FTy) (render : FV T → String) (a b : FV T) (n : I64) : JlX (Range T) :=
  letI : JPrint (FV T) := ⟨render⟩
  letI : JPrint I64 := ⟨fun x => toString x.val⟩
  letI : JEq I64 I64 := ⟨JuliaLean.base.int.eq⟩
  letI : JEq (FV T) (FV T) := ⟨JuliaLean.base.float.eq_IEEEFloat⟩
  letI : JMax I64 I64 I64 := ⟨fun x y => pure (JuliaLean.base.int.jmax x y)⟩
  letI : JType (FV T) := {
    isBool := false, isSigned := false, isInteger := false,
    isAbstractFloat := true, bool_eq := by intro h; cases h }
  letI : HSub (FV T) (FV T) (FV T) := ⟨JuliaLean.base.float.sub_IEEEFloat⟩
  letI : JMod (FV T) I64 (FV T) :=
    ⟨fun x y => pure (JuliaLean.base.float.mod_AbstractFloat x
      (JuliaLean.base.float.floatOfInt T y))⟩
  letI : JIszero (FV T) := ⟨JuliaLean.base.float.iszero_float⟩
  letI : JConvert I64 I64 := ⟨fun x => pure x⟩
  JuliaLean.base.range.Models1Group7.linRangeNew a b n

/-- Concrete dispatch for base/range.jl:992-996. The quotient of two Int64
values is Float64 (base/int.jl:102); multiplying it by Float16 or Float32
promotes to Float64, and only the final constructor narrows the result.
```julia
function lerpi(j::Integer, d::Integer, a::T, b::T) where T
    t = j/d # ∈ [0,1]
    # compute approximately fma(t, b, -fma(t, a, a))
    return T((1-t)*a + t*b)
end
```
-/
def lerp (T : FTy) (j d : I64) (a b : FV T) : JlX (FV T) :=
  letI : HDiv I64 I64 (FV .f64) :=
    ⟨JuliaLean.base.int.fdiv_BitInteger
      (JuliaLean.base.float.floatOfInt .f64)
      (JuliaLean.base.float.floatOfInt .f64)
      JuliaLean.base.float.div_IEEEFloat⟩
  letI : HSub I64 (FV .f64) (FV .f64) :=
    ⟨fun x y => JuliaLean.base.float.sub_IEEEFloat
      (JuliaLean.base.float.floatOfInt .f64 x) y⟩
  letI : HMul (FV .f64) (FV T) (FV .f64) :=
    ⟨fun x y => JuliaLean.base.float.mul_IEEEFloat x
      (JuliaLean.base.float.convertFloat .f64 y)⟩
  letI : HAdd (FV .f64) (FV .f64) (FV .f64) :=
    ⟨JuliaLean.base.float.add_IEEEFloat⟩
  letI : JCtor (FV T) (FV .f64) :=
    ⟨fun x => pure (JuliaLean.base.float.convertFloat T x)⟩
  JuliaLean.base.range.lerpi j d a b

/-- Dispatch binding for base/range.jl:990.
```julia
unsafe_getindex(r::LinRange, i::Integer) = lerpi(i-oneunit(i), r.lendiv, r.start, r.stop)
```
-/
def valueAt (T : FTy) (r : Range T) (i : I64) : JlX (FV T) :=
  letI : JLerpi I64 I64 (FV T) := ⟨lerp T⟩
  JuliaLean.base.range.unsafe_getindex_LinRange r i

/-- Closed Int64 bounds and dispatch for base/range.jl:952-955.
```julia
function _getindex(v::AbstractRange, i::Integer)
    @boundscheck checkbounds(v, i)
    unsafe_getindex(v, i)
end
```
-/
def get (T : FTy) (r : Range T) (i : I64) : JlX (FV T) :=
  letI : JCheckbounds (Range T) I64 := ⟨fun r i =>
    if JuliaLean.base.int.leSame (int 1) i && JuliaLean.base.int.leSame i r.len
    then pure () else .error (.jl .boundsError)⟩
  letI : JUnsafeGetindex (Range T) I64 (FV T) := ⟨valueAt T⟩
  JuliaLean.base.range._getindex_AbstractRange r i

/-- Dispatch binding for base/range.jl:1453.
```julia
_reverse(r::LinRange{T}, ::Colon) where {T} = typeof(r)(r.stop, r.start, length(r))
```
-/
def reverse (T : FTy) (render : FV T → String) (r : Range T) : JlX (Range T) :=
  letI : JLength (Range T) I64 := ⟨fun r => pure (JuliaLean.base.range.length_LinRange r)⟩
  letI : JSameType3 (Range T) (FV T) (FV T) I64 := ⟨make T render⟩
  JuliaLean.base.range._reverse_LinRange r ⟨⟩

/-- Closed UnitRange length dispatch, base/range.jl:794-804.
```julia
function length(r::AbstractUnitRange{T}) where T
    @inline
    start, stop = first(r), last(r)
    a = oneunit(zero(stop) - zero(start))
    if a isa Signed || stop >= start
        a += stop - start # Signed are allowed to go negative
    else
        a = zero(a) # Unsigned don't necessarily underflow
    end
    return Integer(a)
end
```
-/
def indexLength (s : IndexRange) : JlX I64 :=
  letI : JFirst IndexRange I64 := ⟨fun r => pure r.start⟩
  letI : JLast IndexRange I64 := ⟨fun r => pure r.stop⟩
  letI : JZero I64 := ⟨int 0⟩
  letI : JType I64 := JuliaLean.base.range.Models1Group7.oneToBitIntegerType .i64
  letI : JInteger I64 I64 := ⟨fun x => pure x⟩
  JuliaLean.base.range.length_AbstractUnitRange s

/-- The concrete non-Bool unit-index dispatch of base/range.jl:1110-1134.
The supplied method retains all Bool branches, whose type test is false here.
```julia
function getindex(r::LinRange{T}, s::OrdinalRange{S}) where {T, S<:Integer}
    @inline
    @boundscheck checkbounds(r, s)

    len = length(s)
    L = typeof(len)
    if S === Bool
        if len == 0
            return LinRange{T}(first(r), first(r), len)
        elseif len == 1
            if first(s)
                return LinRange{T}(first(r), first(r), len)
            else
                return LinRange{T}(first(r), first(r), zero(L))
            end
        else # length(s) == 2
            return LinRange{T}(last(r), last(r), oneunit(L))
        end
    else
        vfirst = unsafe_getindex(r, first(s))
        vlast  = unsafe_getindex(r, last(s))
        return LinRange{T}(vfirst, vlast, len)
    end
end
```
-/
def slice (T : FTy) (render : FV T → String) (r : Range T) (s : IndexRange) :
    JlX (Range T) :=
  letI : JType I64 := JuliaLean.base.range.Models1Group7.oneToBitIntegerType .i64
  letI : JCheckbounds (Range T) IndexRange := ⟨fun r s =>
    if JuliaLean.base.int.ltSame s.stop s.start ||
        (JuliaLean.base.int.leSame (int 1) s.start &&
         JuliaLean.base.int.leSame s.start r.len &&
         JuliaLean.base.int.leSame (int 1) s.stop &&
         JuliaLean.base.int.leSame s.stop r.len)
    then pure () else .error (.jl .boundsError)⟩
  letI : JLength IndexRange I64 := ⟨indexLength⟩
  letI : JEq I64 I64 := ⟨JuliaLean.base.int.eq⟩
  letI : JZero I64 := ⟨int 0⟩
  letI : JFirst (Range T) (FV T) := ⟨fun r => pure (JuliaLean.base.range.first_LinRange r)⟩
  letI : JLast (Range T) (FV T) := ⟨fun r => pure (JuliaLean.base.range.last_LinRange r)⟩
  letI : JFirst IndexRange I64 := ⟨fun r => pure r.start⟩
  letI : JLast IndexRange I64 := ⟨fun r => pure r.stop⟩
  letI : JLinRangeT (FV T) (FV T) (FV T) I64 (Range T) := ⟨make T render⟩
  letI : JUnsafeGetindex (Range T) I64 (FV T) := ⟨valueAt T⟩
  JuliaLean.base.range.getindex_LinRange_OrdinalRange r s

/-- Concrete dispatch for base/range.jl:740.
```julia
step(r::LinRange) = (last(r)-first(r))/r.lendiv
```
-/
def step (T : FTy) (r : Range T) : JlX (FV T) :=
  letI : JFirst (Range T) (FV T) := ⟨fun r => pure (JuliaLean.base.range.first_LinRange r)⟩
  letI : JLast (Range T) (FV T) := ⟨fun r => pure (JuliaLean.base.range.last_LinRange r)⟩
  letI : HSub (FV T) (FV T) (FV T) := ⟨JuliaLean.base.float.sub_IEEEFloat⟩
  letI : HDiv (FV T) I64 (FV T) := ⟨fun x y =>
    JuliaLean.base.float.div_IEEEFloat x (JuliaLean.base.float.floatOfInt T y)⟩
  JuliaLean.base.range.step_LinRange r

/-- Concrete dispatch for base/range.jl:1475-1483.
```julia
function _in_range(x, r::AbstractRange)
    isempty(r) && return false
    f, l = first(r), last(r)
    # check for NaN, Inf, and large x that may overflow in the next calculation
    f <= x <= l || l <= x <= f || return false
    iszero(step(r)) && return true
    n = round(Integer, (x - f) / step(r)) + 1
    n >= 1 && n <= length(r) && r[n] == x
end
```
-/
def contains (T : FTy) (x : FV T) (r : Range T) : JlX Bool :=
  letI : JLength (Range T) I64 := ⟨fun r => pure (JuliaLean.base.range.length_LinRange r)⟩
  letI : JEq I64 I64 := ⟨JuliaLean.base.int.eq⟩
  letI : JIsempty (Range T) := ⟨JuliaLean.base.range.isempty_LinRange⟩
  letI : JFirst (Range T) (FV T) := ⟨fun r => pure (JuliaLean.base.range.first_LinRange r)⟩
  letI : JLast (Range T) (FV T) := ⟨fun r => pure (JuliaLean.base.range.last_LinRange r)⟩
  letI : JLe (FV T) (FV T) := ⟨JuliaLean.base.float.le_IEEEFloat⟩
  letI : JStep (Range T) (FV T) := ⟨step T⟩
  letI : JIszero (FV T) := ⟨JuliaLean.base.float.iszero_float⟩
  letI : HSub (FV T) (FV T) (FV T) := ⟨JuliaLean.base.float.sub_IEEEFloat⟩
  letI : HDiv (FV T) (FV T) (FV T) := ⟨JuliaLean.base.float.div_IEEEFloat⟩
  letI : JRoundInteger (FV T) I64 := ⟨fun x =>
    JuliaLean.base.twiceprecision.liftJl
      (JuliaLean.base.float.intOfFloat .i64 (JuliaLean.base.float.round_Nearest_llvm x))⟩
  letI : JGetindex (Range T) I64 (FV T) := ⟨get T⟩
  letI : JEq (FV T) (FV T) := ⟨JuliaLean.base.float.eq_IEEEFloat⟩
  JuliaLean.base.range._in_range x r

/-- Concrete dispatch for base/range.jl:928-933.
```julia
function iterate(r::Union{StepRangeLen,LinRange}, i::Integer=zero(length(r)))
    @inline
    i += oneunit(i)
    length(r) < i && return nothing
    unsafe_getindex(r, i), i
end
```
-/
def iterate (T : FTy) (r : Range T) (i : I64) : JlX (Option (FV T × I64)) :=
  letI : JLength (Range T) I64 := ⟨fun r => pure (JuliaLean.base.range.length_LinRange r)⟩
  letI : JLt I64 I64 := ⟨JuliaLean.base.int.lt⟩
  letI : JUnsafeGetindex (Range T) I64 (FV T) := ⟨valueAt T⟩
  JuliaLean.base.range.iterate_StepRangeLen_LinRange r i

/-- Iterator-value projection using the supplied `collectIter` loop and the
same iteration protocol as base/range.jl:1434-1443. Fuel exceeds the intended
finite output length. This projection does not instantiate the Array
allocator, initialized storage, or separate write-index loop. Refinement
from those allocation/store operations to this value list remains unproved.
```julia
function Array{T,1}(r::AbstractRange{T}) where {T}
    a = Vector{T}(undef, length(r))
    i = 1
    for x in r
        @inbounds a[i] = x
        i += 1
    end
    return a
end
collect(r::AbstractRange) = Array(r)
```
-/
def collect (T : FTy) (r : Range T) : JlX (List (FV T)) :=
  letI : JIterate1 (Range T) (FV T) I64 := ⟨fun r => iterate T r (int 0)⟩
  letI : JIterate2 (Range T) I64 (FV T) := ⟨iterate T⟩
  JuliaLean.base.range.collectIter r pure (r.len.val.toNat + 1)

/-- Numeric comparison, deliberately identifying the two signs of zero. -/
def sameValue (T : FTy) (x y : JlX (FV T)) : Bool :=
  match x, y with
  | .ok a, .ok b => JuliaLean.base.float.eq_IEEEFloat a b
  | _, _ => false

/-- Exact mathematical interpolation of the stored binary endpoints. All
arithmetic here is specification arithmetic on arbitrary-size integers. -/
def exactAffine (T : FTy) (r : Range T) (i : I64) : Int × Nat :=
  let a := r.start.toRat
  let b := r.stop.toRat
  let d := r.lendiv.val
  let j := i.val - 1
  ((d-j) * a.1 * (b.2 : Int) + j * b.1 * (a.2 : Int),
    d.toNat * a.2 * b.2)

def roundedAffine (T : FTy) (r : Range T) (i : I64) : FV T :=
  let q := exactAffine T r i
  Fl.roundRat q.1 q.2 false

/-- Source/documentation metadata of every successful constructor. -/
def ConstructorMetadata : Prop :=
  ∀ T render a b n r, make T render a b n = .ok r →
    JuliaLean.base.range.first_LinRange r = a ∧
    JuliaLean.base.range.last_LinRange r = b ∧
    JuliaLean.base.range.length_LinRange r = n

def ReverseMetadata : Prop :=
  ∀ T render (r s : Range T), reverse T render r = .ok s →
    JuliaLean.base.range.length_LinRange s = JuliaLean.base.range.length_LinRange r ∧
    JuliaLean.base.range.first_LinRange s = JuliaLean.base.range.last_LinRange r ∧
    JuliaLean.base.range.last_LinRange s = JuliaLean.base.range.first_LinRange r

/-- Finite indexed endpoints, compared numerically. -/
def IndexedEndpoints : Prop :=
  ∀ T render a b n r, make T render a b n = .ok r →
    a.isfinite = true → b.isfinite = true → 1 ≤ n.val →
    sameValue T (get T r (int 1)) (.ok a) = true ∧
    sameValue T (get T r n) (.ok b) = true

open JuliaLean.Reasonable

def IndexedEndpointsReasonable : Prop :=
  ∀ T render a b n r,
    ReasonableFl a → ReasonableFl b → ReasonableJInt n →
    make T render a b n = .ok r →
    a.isfinite = true → b.isfinite = true → 1 ≤ n.val →
    sameValue T (get T r (int 1)) (.ok a) = true ∧
    sameValue T (get T r n) (.ok b) = true

theorem IndexedEndpointsReasonable_weaken : IndexedEndpoints → IndexedEndpointsReasonable := by
  intro h T render a b n r _ _ _ hm ha hb hn
  apply h T render a b n r hm ha hb hn

section EndpointProof

open JuliaLean.base.float
open JuliaLean.Proofs.base.float
open JuliaLean.Proofs.RemainingGaps

private theorem make_endpoints_structure (T : FTy) (render : FV T → String)
    (a b : FV T) (n : I64) (r : Range T) (hn : 1 ≤ n.val)
    (h : make T render a b n = .ok r) :
    r.start = a ∧ r.stop = b ∧ r.len = n ∧
      ((n = int 1 ∧ r.lendiv = int 1 ∧ eq_IEEEFloat a b = true) ∨
       (2 ≤ n.val ∧ r.lendiv = n - int 1 ∧ 1 ≤ r.lendiv.val)) := by
  unfold make JuliaLean.base.range.Models1Group7.linRangeNew at h
  dsimp only [pure, bind, Functor.map, MonadExceptOf.throw, Except.pure, Except.bind, Except.map] at h
  have honeVal : (int 1).val = 1 := by decide
  split at h
  · split at h
    · rename_i hlen
      split at h
      · rename_i hab
        have hr := Except.ok.inj h
        subst hr
        have hn1 : n = int 1 := by
          change JuliaLean.base.int.eq n (int 1) = true at hlen
          rw [JuliaLean.Proofs.base.int.eq_eq, decide_eq_true_eq] at hlen
          exact Subtype.ext hlen
        exact ⟨rfl, rfl, rfl, Or.inl ⟨hn1, hn1, hab⟩⟩
      · cases h
    · rename_i hlen
      have hne1 : n.val ≠ 1 := by
        intro h1
        apply hlen
        change JuliaLean.base.int.eq n (int 1) = true
        rw [JuliaLean.Proofs.base.int.eq_eq, decide_eq_true_eq, honeVal]
        exact h1
      have hge2 : 2 ≤ n.val := by omega
      have hmax := n.property.2
      change n.val ≤ 9223372036854775807 at hmax
      have hsubVal : (n - int 1).val = n.val - 1 := by
        change wrapInt .i64 (n.val - (int 1).val) = n.val - 1
        rw [honeVal]
        exact wrapInt_of_inRange .i64 (n.val - 1) (by
          change -9223372036854775808 ≤ n.val - 1 ∧ n.val - 1 ≤ 9223372036854775807; omega)
      have hjmax : JuliaLean.base.int.jmax (n - int 1) (int 1) = n - int 1 := by
        apply Subtype.ext
        rw [JuliaLean.Proofs.base.int.jmax_val, hsubVal, honeVal]
        omega
      simp only [Bool.false_eq_true, ite_false] at h
      have hr := Except.ok.inj h
      subst hr
      have hldEq : JuliaLean.base.int.jmax (n - (JOneunit.oneunit : I64)) (JOneunit.oneunit : I64) =
          n - int 1 := hjmax
      refine ⟨rfl, rfl, rfl, Or.inr ⟨hge2, hldEq, ?_⟩⟩
      change (JuliaLean.base.int.jmax (n - (JOneunit.oneunit : I64)) (JOneunit.oneunit : I64)).val ≥ 1
      rw [hldEq, hsubVal]
      omega
  · cases h

private theorem f64_of_pos_i64 (d : I64) (hd : 1 ≤ d.val) :
    let x := floatOfInt .f64 d
    x.isfinite = true ∧ x.iszero = false ∧ x.signbit = false := by
  let x := floatOfInt .f64 d
  have hxEq : x = Fl.roundRat d.val 1 false := floatOfInt_roundRat .f64 d
  have hdmax := d.property.2
  change d.val ≤ 9223372036854775807 at hdmax
  have hna : 0 < d.val.natAbs := by omega
  have hlog : d.val.natAbs.log2 < 63 := by
    have hlt : d.val.natAbs < 2 ^ 63 := by omega
    exact (Nat.log2_lt (by omega)).mpr hlt
  have hehi : Fl.floorLog2Rat d.val.natAbs 1 < 63 := by
    have hl := RationalScale.floorLog2Rat_le d.val.natAbs 1
    have h1 : Nat.log2 1 = 0 := rfl
    rw [h1] at hl
    omega
  have helo : 0 ≤ Fl.floorLog2Rat d.val.natAbs 1 := by
    have h := RoundTrip.exponent_ge_of_scaled d.val.natAbs 1 0 0 (by decide) (by
      simpa only [Int.toNat_zero, Int.neg_zero, Nat.pow_zero, Nat.mul_one] using
        (show 1 ≤ d.val.natAbs by omega))
    omega
  have hxf : x.isfinite = true := by
    rw [hxEq]
    apply RationalRounding.roundRat_finite_of_exponent .f64 d.val 1 false (by decide)
    change Fl.floorLog2Rat d.val.natAbs 1 + 1 < (1024 : Int)
    omega
  have hpos : 0 < x.toRat.1 := by
    let e := Fl.floorLog2Rat d.val.natAbs 1
    let k := max (e - 52) (-1074 : Int)
    let q := RationalError.roundedPayload d.val.natAbs 1 k
    have hq : q ≤ 2 ^ 53 :=
      RationalScale.scaled_roundQuotient_bound d.val.natAbs 1 52 k (by decide) (by dsimp [k]; omega)
    have hnorm : 2 ^ 52 ≤ q ∨ k = -1074 :=
      RationalError.roundedPayload_normalized d.val.natAbs 1 52 (-1074) hna (by decide)
    have hqpos : 0 < q := by
      rcases hnorm with h1 | h2
      · omega
      · dsimp [k] at h2
        omega
    have hklo : -1074 ≤ k := by dsimp [k]; omega
    have hkhi : k + 1 + 1023 + 52 < 2047 := by dsimp [k]; omega
    have hxpack : x = Fl.packRounded false q k := by
      rw [hxEq]
      have hd0 : d.val ≠ 0 := by omega
      have hneg : decide (d.val < 0) = false := decide_eq_false (by omega)
      have hsb : FTy.f64.fmt.sb = 52 := rfl
      have hbias : FTy.f64.fmt.bias = 1023 := rfl
      have hemax : FTy.f64.fmt.emax = 2047 := rfl
      simp only [Fl.roundRat, beq_iff_eq, show (1 : Nat) ≠ 0 by decide, hd0, ite_false,
        hsb, hbias, hemax, hneg]
      change (if e ≥ (2047 : Int) - 1023 then _ else
        if e < -((1023 : Int) + 52) - 1 then _ else _) = _
      rw [if_neg (by dsimp [e]; omega), if_neg (by dsimp [e]; omega)]
      rfl
    have hval := DecodedPacking.packRounded_value (f := FTy.f64.fmt) false q k hq hklo hkhi hnorm
    rw [← hxpack] at hval
    have hmulpos : (0 : Int) <
        DecodedPacking.signedMantissa false q * (2 ^ k.toNat : Nat) * x.toRat.2 := by
      have h1 : (0 : Int) < DecodedPacking.signedMantissa false q := by
        simp only [DecodedPacking.signedMantissa, Bool.false_eq_true, ite_false]
        omega
      have h2 : (0 : Int) < (2 ^ k.toNat : Nat) := Int.natCast_pos.mpr (Nat.pow_pos (by decide))
      have h3 : (0 : Int) < x.toRat.2 :=
        Int.natCast_pos.mpr (finite_denominator_positive x hxf)
      exact Int.mul_pos (Int.mul_pos h1 h2) h3
    have hleftpos : (0 : Int) < x.toRat.1 * (2 ^ (-k).toNat : Nat) := by
      rw [hval]; exact hmulpos
    have hpow : (0 : Int) < (2 ^ (-k).toNat : Nat) := Int.natCast_pos.mpr (Nat.pow_pos (by decide))
    by_cases hp : 0 < x.toRat.1
    · exact hp
    · have hle : x.toRat.1 * (2 ^ (-k).toNat : Nat) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hpow)
      omega
  have hxz : x.iszero = false := by
    cases hz : x.iszero
    · rfl
    · have h0 := DivisionZero.numerator_of_iszero .f64 x hz
      omega
  have hxs : x.signbit = false := by
    cases hs : x.signbit
    · rfl
    · have hle := (finite_numerator_sign x hxf).2 hs
      omega
  exact ⟨hxf, hxz, hxs⟩

private def oneF64 : FV .f64 := Fl.roundRat 1 1 false

private theorem div_self_one (x : FV .f64) (hx : x.isfinite = true) (hz : x.iszero = false) :
    div_IEEEFloat x x = oneF64 := by
  rw [DivisionArguments.div_eq_roundRat .f64 x x hx hx hz]
  have hxd : 0 < x.toRat.2 := finite_denominator_positive x hx
  have hxn : x.toRat.1 ≠ 0 := finite_nonzero_numerator x hx hz
  have hc : 0 < x.toRat.2 * x.toRat.1.natAbs := Nat.mul_pos hxd (by omega)
  have hnum : DivisionArguments.normalizedNumerator x x =
      (1 : Int) * ((x.toRat.2 * x.toRat.1.natAbs : Nat) : Int) := by
    unfold DivisionArguments.normalizedNumerator
    by_cases hneg : x.toRat.1 < 0
    · rw [if_pos hneg, Int.one_mul, Int.natCast_mul,
        Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hneg), Int.mul_neg,
        Int.mul_comm x.toRat.1]
    · rw [if_neg hneg, Int.one_mul, Int.natCast_mul,
        Int.ofNat_natAbs_of_nonneg (by omega), Int.mul_comm x.toRat.1]
  have hden : DivisionArguments.normalizedDenominator x x =
      1 * (x.toRat.2 * x.toRat.1.natAbs) := by
    unfold DivisionArguments.normalizedDenominator
    rw [Nat.one_mul]
  have hsign : (x.signbit != x.signbit) = false := by cases x.signbit <;> rfl
  rw [hnum, hden, hsign]
  exact RoundTrip.roundRat_common_factor 1 1 _ false (by decide) hc

private theorem mul_one_left (y : FV .f64) (hy : y.isfinite = true) :
    mul_IEEEFloat oneF64 y = y := by
  have hnan : oneF64.isnan = false := by decide +kernel
  have hinf : oneF64.isinf = false := by decide +kernel
  have hzero : oneF64.iszero = false := by decide +kernel
  have hsign : oneF64.signbit = false := by decide +kernel
  have hrat : oneF64.toRat.1 = (oneF64.toRat.2 : Int) := by decide +kernel
  have hd : 0 < oneF64.toRat.2 := by decide +kernel
  simp only [mul_IEEEFloat, mul_float, JuliaLean.C.jlMulFloat, DivisionZero.finish_ieee,
    JuliaLean.C.floatMul, hnan, hinf, hzero, hsign, hrat,
    DivisionZero.finite_not_nan y hy, DivisionZero.finite_not_inf y hy,
    Bool.false_eq_true, Bool.false_and, Bool.false_or, ite_false, Bool.false_bne]
  rw [Int.mul_comm (oneF64.toRat.2 : Int), Nat.mul_comm oneF64.toRat.2]
  rw [RoundTrip.roundRat_common_factor _ _ _ _ (finite_denominator_positive y hy) hd]
  exact RoundTrip.roundRat_toRat .f64 y hy

private theorem mul_zero_left (y : FV .f64) (hy : y.isfinite = true) :
    mul_IEEEFloat (Fl.zero false : FV .f64) y = Fl.zero (false != y.signbit) := by
  have hd : 0 < (Fl.zero false : FV .f64).toRat.2 * y.toRat.2 :=
    Nat.mul_pos (by decide +kernel) (finite_denominator_positive y hy)
  simp only [mul_IEEEFloat, mul_float, JuliaLean.C.jlMulFloat, DivisionZero.finish_ieee,
    JuliaLean.C.floatMul, DivisionZero.zero_not_nan .f64 false,
    DivisionZero.zero_not_inf .f64 false, DivisionZero.zero_sign .f64 false,
    DivisionZero.finite_not_nan y hy, DivisionZero.finite_not_inf y hy,
    Bool.false_eq_true, Bool.false_and, Bool.false_or, ite_false,
    DivisionZero.zero_rat_numerator .f64 false, Int.zero_mul, Fl.roundRat,
    beq_iff_eq, Nat.ne_of_gt hd, ite_true]

private theorem add_zero_right (y : FV .f64) (hy : y.isfinite = true) (s : Bool) :
    add_IEEEFloat y (Fl.zero s : FV .f64) =
      Fl.roundRat y.toRat.1 y.toRat.2 (y.signbit && s) := by
  have hd : 0 < (Fl.zero s : FV .f64).toRat.2 := by cases s <;> decide +kernel
  simp only [add_IEEEFloat, add_float, JuliaLean.C.jlAddFloat, DivisionZero.finish_ieee,
    JuliaLean.C.floatAdd, DivisionZero.finite_not_nan y hy, DivisionZero.finite_not_inf y hy,
    DivisionZero.zero_not_nan .f64 s, DivisionZero.zero_not_inf .f64 s,
    DivisionZero.zero_sign .f64 s, DivisionZero.zero_rat_numerator .f64 s,
    Bool.false_eq_true, ite_false, Int.zero_mul, Int.add_zero]
  exact RoundTrip.roundRat_common_factor _ _ _ _
    (finite_denominator_positive y hy) hd

private theorem add_zero_left (y : FV .f64) (hy : y.isfinite = true) (s : Bool) :
    add_IEEEFloat (Fl.zero s : FV .f64) y =
      Fl.roundRat y.toRat.1 y.toRat.2 (s && y.signbit) := by
  have hd : 0 < (Fl.zero s : FV .f64).toRat.2 := by cases s <;> decide +kernel
  simp only [add_IEEEFloat, add_float, JuliaLean.C.jlAddFloat, DivisionZero.finish_ieee,
    JuliaLean.C.floatAdd, DivisionZero.finite_not_nan y hy, DivisionZero.finite_not_inf y hy,
    DivisionZero.zero_not_nan .f64 s, DivisionZero.zero_not_inf .f64 s,
    DivisionZero.zero_sign .f64 s, DivisionZero.zero_rat_numerator .f64 s,
    Bool.false_eq_true, ite_false, Int.zero_mul, Int.zero_add]
  rw [Nat.mul_comm]
  exact RoundTrip.roundRat_common_factor _ _ _ _
    (finite_denominator_positive y hy) hd

private theorem widen_finite (T : FTy) (a : FV T) (ha : a.isfinite = true) :
    (convertFloat .f64 a).isfinite = true := by
  rw [convertFloat_eq]
  cases T with
  | f16 =>
    exact (Fl.convert_widen_key JuliaLean.Promotion.good_half JuliaLean.Promotion.good_double
      (by decide) (by decide) (by decide) a).2.2.1.trans ha
  | f32 =>
    exact (Fl.convert_widen_key JuliaLean.Promotion.good_single JuliaLean.Promotion.good_double
      (by decide) (by decide) (by decide) a).2.2.1.trans ha
  | f64 =>
    have he : (Fl.convert a : FV .f64) = a := by
      rw [← convertFloat_eq]; rfl
    rwa [he]

private theorem widen_narrow_eq (T : FTy) (a : FV T) (ha : a.isfinite = true) :
    convertFloat T (convertFloat .f64 a) = a := by
  cases T with
  | f64 => rfl
  | f16 =>
    rw [convertFloat_eq, convertFloat_eq]
    let y : FV .f64 := Fl.convert a
    have hw := Fl.convert_widen_key JuliaLean.Promotion.good_half JuliaLean.Promotion.good_double
      (by decide) (by decide) (by decide) a
    have hy : y.isfinite = true := hw.2.2.1.trans ha
    have hdy := (Fl.toRat_key JuliaLean.Promotion.good_double y hy).1
    have hda := (Fl.toRat_key JuliaLean.Promotion.good_half a ha).1
    have hda' : (a.toRat.2 : Int) ≠ 0 := Int.ne_of_gt (Int.natCast_pos.mpr hda)
    have hdy' : (y.toRat.2 : Int) ≠ 0 := Int.ne_of_gt (Int.natCast_pos.mpr hdy)
    have ha0 : (a.toRat.2 == 0) ≠ true := fun h => Nat.ne_of_gt hda (eq_of_beq h)
    have hy0 : (y.toRat.2 == 0) ≠ true := fun h => Nat.ne_of_gt hdy (eq_of_beq h)
    have hc : y.toRat.1 * (a.toRat.2 : Int) = a.toRat.1 * (y.toRat.2 : Int) := (hw.2.2.2.2 ha).2
    have hconv₁ : y = Fl.roundRat a.toRat.1 a.toRat.2 a.signbit := by
      change Fl.convert a = _
      simp only [Fl.convert, show (FTy.f64.fmt == FTy.f16.fmt) = false by decide,
        DivisionZero.finite_not_nan a ha, DivisionZero.finite_not_inf a ha,
        Bool.false_eq_true, ite_false]
    have hconv₂ : (Fl.convert y : FV .f16) = Fl.roundRat y.toRat.1 y.toRat.2 y.signbit := by
      simp only [Fl.convert, show (FTy.f16.fmt == FTy.f64.fmt) = false by decide,
        DivisionZero.finite_not_nan y hy, DivisionZero.finite_not_inf y hy,
        Bool.false_eq_true, ite_false]
    change (Fl.convert y : FV .f16) = a
    rw [hconv₂]
    by_cases hz : a.toRat.1 = 0
    · have hn : y.toRat.1 = 0 := by
        rw [hz, Int.zero_mul] at hc
        exact (Int.mul_eq_zero.mp hc).resolve_right hda'
      have hyz : y = Fl.zero a.signbit := by
        rw [hconv₁, Fl.roundRat, if_neg ha0]
        simp only [hz, beq_self_eq_true, ite_true]
      have hs : y.signbit = a.signbit := by rw [hyz]; exact DivisionZero.zero_sign .f64 _
      rw [hs, Fl.roundRat, if_neg hy0]
      simp only [hn, beq_self_eq_true, ite_true]
      have he : (Fl.roundRat a.toRat.1 a.toRat.2 a.signbit : FV .f16) = a :=
        RoundTrip.roundRat_toRat .f16 a ha
      rw [Fl.roundRat, if_neg ha0] at he
      simpa only [hz, beq_self_eq_true, ite_true] using he
    · have hn : y.toRat.1 ≠ 0 := by
        intro he
        rw [he, Int.zero_mul] at hc
        exact hz ((Int.mul_eq_zero.mp hc.symm).resolve_right hdy')
      have hs : (Fl.roundRat y.toRat.1 y.toRat.2 y.signbit : FV .f16) =
          Fl.roundRat y.toRat.1 y.toRat.2 a.signbit := by
        simp only [Fl.roundRat, beq_iff_eq, hn, ite_false]
      calc
        _ = Fl.roundRat y.toRat.1 y.toRat.2 a.signbit := hs
        _ = (Fl.roundRat (y.toRat.1 * (a.toRat.2 : Int)) (y.toRat.2 * a.toRat.2)
            a.signbit : FV .f16) :=
          (RoundTrip.roundRat_common_factor y.toRat.1 y.toRat.2 a.toRat.2 _ hdy hda).symm
        _ = (Fl.roundRat (a.toRat.1 * (y.toRat.2 : Int)) (a.toRat.2 * y.toRat.2)
            a.signbit : FV .f16) := by rw [hc, Nat.mul_comm]
        _ = Fl.roundRat a.toRat.1 a.toRat.2 a.signbit :=
          RoundTrip.roundRat_common_factor a.toRat.1 a.toRat.2 y.toRat.2 _ hda hdy
        _ = a := RoundTrip.roundRat_toRat .f16 a ha
  | f32 =>
    rw [convertFloat_eq, convertFloat_eq]
    let y : FV .f64 := Fl.convert a
    have hw := Fl.convert_widen_key JuliaLean.Promotion.good_single JuliaLean.Promotion.good_double
      (by decide) (by decide) (by decide) a
    have hy : y.isfinite = true := hw.2.2.1.trans ha
    have hdy := (Fl.toRat_key JuliaLean.Promotion.good_double y hy).1
    have hda := (Fl.toRat_key JuliaLean.Promotion.good_single a ha).1
    have hda' : (a.toRat.2 : Int) ≠ 0 := Int.ne_of_gt (Int.natCast_pos.mpr hda)
    have hdy' : (y.toRat.2 : Int) ≠ 0 := Int.ne_of_gt (Int.natCast_pos.mpr hdy)
    have ha0 : (a.toRat.2 == 0) ≠ true := fun h => Nat.ne_of_gt hda (eq_of_beq h)
    have hy0 : (y.toRat.2 == 0) ≠ true := fun h => Nat.ne_of_gt hdy (eq_of_beq h)
    have hc : y.toRat.1 * (a.toRat.2 : Int) = a.toRat.1 * (y.toRat.2 : Int) := (hw.2.2.2.2 ha).2
    have hconv₁ : y = Fl.roundRat a.toRat.1 a.toRat.2 a.signbit := by
      change Fl.convert a = _
      simp only [Fl.convert, show (FTy.f64.fmt == FTy.f32.fmt) = false by decide,
        DivisionZero.finite_not_nan a ha, DivisionZero.finite_not_inf a ha,
        Bool.false_eq_true, ite_false]
    have hconv₂ : (Fl.convert y : FV .f32) = Fl.roundRat y.toRat.1 y.toRat.2 y.signbit := by
      simp only [Fl.convert, show (FTy.f32.fmt == FTy.f64.fmt) = false by decide,
        DivisionZero.finite_not_nan y hy, DivisionZero.finite_not_inf y hy,
        Bool.false_eq_true, ite_false]
    change (Fl.convert y : FV .f32) = a
    rw [hconv₂]
    by_cases hz : a.toRat.1 = 0
    · have hn : y.toRat.1 = 0 := by
        rw [hz, Int.zero_mul] at hc
        exact (Int.mul_eq_zero.mp hc).resolve_right hda'
      have hyz : y = Fl.zero a.signbit := by
        rw [hconv₁, Fl.roundRat, if_neg ha0]
        simp only [hz, beq_self_eq_true, ite_true]
      have hs : y.signbit = a.signbit := by rw [hyz]; exact DivisionZero.zero_sign .f64 _
      rw [hs, Fl.roundRat, if_neg hy0]
      simp only [hn, beq_self_eq_true, ite_true]
      have he : (Fl.roundRat a.toRat.1 a.toRat.2 a.signbit : FV .f32) = a :=
        RoundTrip.roundRat_toRat .f32 a ha
      rw [Fl.roundRat, if_neg ha0] at he
      simpa only [hz, beq_self_eq_true, ite_true] using he
    · have hn : y.toRat.1 ≠ 0 := by
        intro he
        rw [he, Int.zero_mul] at hc
        exact hz ((Int.mul_eq_zero.mp hc.symm).resolve_right hdy')
      have hs : (Fl.roundRat y.toRat.1 y.toRat.2 y.signbit : FV .f32) =
          Fl.roundRat y.toRat.1 y.toRat.2 a.signbit := by
        simp only [Fl.roundRat, beq_iff_eq, hn, ite_false]
      calc
        _ = Fl.roundRat y.toRat.1 y.toRat.2 a.signbit := hs
        _ = (Fl.roundRat (y.toRat.1 * (a.toRat.2 : Int)) (y.toRat.2 * a.toRat.2)
            a.signbit : FV .f32) :=
          (RoundTrip.roundRat_common_factor y.toRat.1 y.toRat.2 a.toRat.2 _ hdy hda).symm
        _ = (Fl.roundRat (a.toRat.1 * (y.toRat.2 : Int)) (a.toRat.2 * y.toRat.2)
            a.signbit : FV .f32) := by rw [hc, Nat.mul_comm]
        _ = Fl.roundRat a.toRat.1 a.toRat.2 a.signbit :=
          RoundTrip.roundRat_common_factor a.toRat.1 a.toRat.2 y.toRat.2 _ hda hdy
        _ = a := RoundTrip.roundRat_toRat .f32 a ha

private theorem convert_roundRat_numEq (T : FTy) (a : FV T) (ha : a.isfinite = true) (s : Bool) :
    eq_IEEEFloat (convertFloat T
      (Fl.roundRat (convertFloat .f64 a).toRat.1 (convertFloat .f64 a).toRat.2 s : FV .f64)) a =
      true := by
  let y : FV .f64 := convertFloat .f64 a
  have hy : y.isfinite = true := widen_finite T a ha
  have hdy : y.toRat.2 ≠ 0 := Nat.ne_of_gt (finite_denominator_positive y hy)
  change eq_IEEEFloat (convertFloat T (Fl.roundRat y.toRat.1 y.toRat.2 s : FV .f64)) a = true
  by_cases hz : y.toRat.1 = 0
  · have hrz (t : Bool) : (Fl.roundRat y.toRat.1 y.toRat.2 t : FV .f64) = Fl.zero t := by
      simp only [Fl.roundRat, beq_iff_eq, hdy, hz, ite_false, ite_true]
    have hyz : y = Fl.zero y.signbit := (RoundTrip.roundRat_toRat .f64 y hy).symm.trans (hrz y.signbit)
    have hwn := widen_narrow_eq T a ha
    change convertFloat T y = a at hwn
    rw [hrz s, ← hwn, hyz]
    generalize y.signbit = t
    cases T <;> cases s <;> cases t <;> decide +kernel
  · have hr : (Fl.roundRat y.toRat.1 y.toRat.2 s : FV .f64) = y := by
      calc
        _ = Fl.roundRat y.toRat.1 y.toRat.2 y.signbit := by
          simp only [Fl.roundRat, beq_iff_eq, hz, ite_false]
        _ = y := RoundTrip.roundRat_toRat .f64 y hy
    rw [hr, widen_narrow_eq T a ha]
    have hnan : a.isnan = false := DivisionZero.finite_not_nan a ha
    simp [eq_IEEEFloat, eq_float, JuliaLean.C.jlEqFloat, Fl.eq, hnan]

private theorem lerp_zero (T : FTy) (d : I64) (a b : FV T)
    (hd : 1 ≤ d.val) (ha : a.isfinite = true) (hb : b.isfinite = true) :
    sameValue T (lerp T (int 0) d a b) (.ok a) = true := by
  obtain ⟨hdf, hdz, hds⟩ := f64_of_pos_i64 d hd
  have hf0 : floatOfInt .f64 (int 0) = (Fl.zero false : FV .f64) := by decide +kernel
  have ht : div_IEEEFloat (floatOfInt .f64 (int 0)) (floatOfInt .f64 d) =
      (Fl.zero false : FV .f64) := by
    rw [hf0, DivisionZero.divide_zero .f64 false _ hdf hdz, hds]
    rfl
  have h1mt : sub_IEEEFloat (floatOfInt .f64 (int 1)) (Fl.zero false : FV .f64) = oneF64 := by
    decide +kernel
  have hya : (convertFloat .f64 a).isfinite = true := widen_finite T a ha
  have hyb : (convertFloat .f64 b).isfinite = true := widen_finite T b hb
  change eq_IEEEFloat (convertFloat T
    (add_IEEEFloat
      (mul_IEEEFloat
        (sub_IEEEFloat (floatOfInt .f64 (int 1))
          (div_IEEEFloat (floatOfInt .f64 (int 0)) (floatOfInt .f64 d)))
        (convertFloat .f64 a))
      (mul_IEEEFloat
        (div_IEEEFloat (floatOfInt .f64 (int 0)) (floatOfInt .f64 d))
        (convertFloat .f64 b)))) a = true
  rw [ht, h1mt, mul_one_left _ hya, mul_zero_left _ hyb, add_zero_right _ hya]
  exact convert_roundRat_numEq T a ha _

private theorem lerp_self (T : FTy) (d : I64) (a b : FV T)
    (hd : 1 ≤ d.val) (ha : a.isfinite = true) (hb : b.isfinite = true) :
    sameValue T (lerp T d d a b) (.ok b) = true := by
  obtain ⟨hdf, hdz, _⟩ := f64_of_pos_i64 d hd
  have ht : div_IEEEFloat (floatOfInt .f64 d) (floatOfInt .f64 d) = oneF64 :=
    div_self_one _ hdf hdz
  have h1mt : sub_IEEEFloat (floatOfInt .f64 (int 1)) oneF64 = (Fl.zero false : FV .f64) := by
    decide +kernel
  have hya : (convertFloat .f64 a).isfinite = true := widen_finite T a ha
  have hyb : (convertFloat .f64 b).isfinite = true := widen_finite T b hb
  change eq_IEEEFloat (convertFloat T
    (add_IEEEFloat
      (mul_IEEEFloat
        (sub_IEEEFloat (floatOfInt .f64 (int 1))
          (div_IEEEFloat (floatOfInt .f64 d) (floatOfInt .f64 d)))
        (convertFloat .f64 a))
      (mul_IEEEFloat
        (div_IEEEFloat (floatOfInt .f64 d) (floatOfInt .f64 d))
        (convertFloat .f64 b)))) b = true
  rw [ht, h1mt, mul_zero_left _ hya, mul_one_left _ hyb, add_zero_left _ hyb]
  exact convert_roundRat_numEq T b hb _

private theorem eq_IEEEFloat_trans (T : FTy) (x y z : FV T)
    (hxy : eq_IEEEFloat x y = true) (hyz : eq_IEEEFloat y z = true) :
    eq_IEEEFloat x z = true := by
  have notNaN (u v : FV T) (h : eq_IEEEFloat u v = true) : u.isnan = false ∧ v.isnan = false := by
    cases hu : u.isnan <;> cases hv : v.isnan <;>
      simp only [eq_IEEEFloat, eq_float, JuliaLean.C.jlEqFloat, Fl.eq, hu, hv,
        Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_false, Bool.false_eq_true] at h
    exact ⟨rfl, rfl⟩
  have ⟨hx, hy⟩ := notNaN x y hxy
  have ⟨_, hz⟩ := notNaN y z hyz
  change Fl.eq x y = true at hxy
  change Fl.eq y z = true at hyz
  change Fl.eq x z = true
  rw [Fl.eq_key hx hy, decide_eq_true_eq] at hxy
  rw [Fl.eq_key hy hz, decide_eq_true_eq] at hyz
  rw [Fl.eq_key hx hz, decide_eq_true_eq]
  exact hxy.trans hyz

theorem indexed_endpoints : IndexedEndpoints := by
  intro T render a b n r hmake ha hb hn
  obtain ⟨hstart, hstop, hlen, hcases⟩ := make_endpoints_structure T render a b n r hn hmake
  have honeVal : (int 1).val = 1 := by decide
  have h1le1 : JuliaLean.base.int.leSame (int 1) (int 1) = true := by decide
  have h1len : JuliaLean.base.int.leSame (int 1) r.len = true := by
    rw [hlen, JuliaLean.Proofs.base.int.leSame_eq, honeVal]
    exact decide_eq_true hn
  have hnlen : JuliaLean.base.int.leSame n r.len = true := by
    rw [hlen, JuliaLean.Proofs.base.int.leSame_eq]
    exact decide_eq_true (Int.le_refl _)
  have hget1 : get T r (int 1) = lerp T (int 0) r.lendiv a b := by
    have h1sub : int 1 - int 1 = int 0 := by decide
    have hg : get T r (int 1) = valueAt T r (int 1) := by
      simp [get, JuliaLean.base.range._getindex_AbstractRange, h1le1, h1len,
        pure, Except.pure, bind, Except.bind]
    rw [hg]
    change lerp T (int 1 - int 1) r.lendiv r.start r.stop = _
    rw [h1sub, hstart, hstop]
  have hgetn : get T r n = lerp T (n - int 1) r.lendiv a b := by
    have h1n : JuliaLean.base.int.leSame (int 1) n = true := by rwa [hlen] at h1len
    have hg : get T r n = valueAt T r n := by
      simp [get, JuliaLean.base.range._getindex_AbstractRange, h1n, hnlen,
        pure, Except.pure, bind, Except.bind]
    rw [hg]
    change lerp T (n - int 1) r.lendiv r.start r.stop = _
    rw [hstart, hstop]
  rcases hcases with ⟨hn1, hld, hab⟩ | ⟨_, hld, hldPos⟩
  · have hldPos : 1 ≤ r.lendiv.val := by rw [hld, honeVal]; omega
    have hfirst := lerp_zero T r.lendiv a b hldPos ha hb
    constructor
    · rw [hget1]; exact hfirst
    · rw [hn1, hget1]
      cases hval : lerp T (int 0) r.lendiv a b with
      | error e => rw [hval] at hfirst; cases hfirst
      | ok v =>
        rw [hval] at hfirst
        exact eq_IEEEFloat_trans T v a b hfirst hab
  · constructor
    · rw [hget1]; exact lerp_zero T r.lendiv a b hldPos ha hb
    · rw [hgetn, hld]; exact lerp_self T (n - int 1) a b (by rwa [← hld]) ha hb

theorem indexed_endpoints_reasonable : IndexedEndpointsReasonable :=
  IndexedEndpointsReasonable_weaken indexed_endpoints

end EndpointProof


/-- Reverse should permute the values of a finite valid range. -/
def ReverseConsistent (T : FTy) : Prop :=
  ∀ render a b n r, make T render a b n = .ok r →
    a.isfinite = true → b.isfinite = true →
    ∀ i : I64, 1 ≤ i.val → i.val ≤ n.val →
      sameValue T ((reverse T render r).bind (fun s => get T s i))
        (get T r (n - i + int 1)) = true

/-- Unit-range slicing should preserve each selected indexed value. The empty
case has no selected index; successful empty slices are included in SliceLength. -/
def SliceConsistent (T : FTy) : Prop :=
  ∀ render a b n r, make T render a b n = .ok r →
    a.isfinite = true → b.isfinite = true →
    ∀ lo hi i : I64, 1 ≤ lo.val → lo.val ≤ hi.val → hi.val ≤ n.val →
      1 ≤ i.val → i.val ≤ hi.val-lo.val+1 →
      sameValue T ((slice T render r ⟨lo, hi⟩).bind (fun s => get T s i))
        (get T r (lo+i-int 1)) = true

/-- Stronger diagnostic candidate, intentionally distinguished from the
unquantified floating-error disclaimer in the LinRange docstring. -/
def CorrectRounding (T : FTy) : Prop :=
  ∀ render a b n r, make T render a b n = .ok r →
    a.isfinite = true → b.isfinite = true →
    ∀ i : I64, 1 ≤ i.val → i.val ≤ n.val →
      sameValue T (get T r i) (.ok (roundedAffine T r i)) = true

def IndexedMembership (T : FTy) : Prop :=
  ∀ render a b n r, make T render a b n = .ok r →
    a.isfinite = true → b.isfinite = true →
    ∀ i : I64, 1 ≤ i.val → i.val ≤ n.val →
      ((get T r i).bind (fun x => contains T x r)) = .ok true

def ConstantValues (T : FTy) : Prop :=
  ∀ render a n r, make T render a a n = .ok r → a.isfinite = true →
    ∀ i : I64, 1 ≤ i.val → i.val ≤ n.val →
      sameValue T (get T r i) (.ok a) = true

/-- Successful iteration/collection agrees with cardinality and scalar indexing. -/
def CollectConsistent : Prop :=
  ∀ T render a b n r xs, make T render a b n = .ok r →
    collect T r = .ok xs →
    xs.length = n.val.toNat ∧
      ∀ k (h : k < xs.length), get T r (int (Int.ofNat k + 1)) = .ok xs[k]

/-- Slicing a valid unit-index range preserves its selected cardinality,
including an empty range; the endpoints supplied here are normalized UnitRange fields. -/
def SliceLength : Prop :=
  ∀ T render a b n r (lo hi : I64) s,
    make T render a b n = .ok r → hi.val ≥ lo.val - 1 →
    slice T render r ⟨lo, hi⟩ = .ok s →
    s.len.val = max 0 (hi.val - lo.val + 1)

-- Concrete witnesses use the exact bit patterns of ordinary Julia literals.
def rReverse64 : Range .f64 := ⟨bits .f64 0, bits .f64 0x3fb999999999999a, int 4, int 3⟩
def rReverse32 : Range .f32 := ⟨bits .f32 0x3dcccccd, bits .f32 0xbf800000, int 4, int 3⟩
def rReverse16 : Range .f16 := ⟨bits .f16 0x34cd, bits .f16 0xbc00, int 4, int 3⟩
def rSlice64 : Range .f64 := ⟨bits .f64 0, bits .f64 0x3fb999999999999a, int 5, int 4⟩
def rSlice32 : Range .f32 := ⟨bits .f32 0, bits .f32 0x3dcccccd, int 6, int 5⟩
def rSlice16 : Range .f16 := ⟨bits .f16 0, bits .f16 0x2e66, int 5, int 4⟩
def rRound64 : Range .f64 := ⟨bits .f64 0, bits .f64 0x3fb999999999999a, int 6, int 5⟩
def rRound32 : Range .f32 := ⟨bits .f32 0x3f800000, bits .f32 0xbdcccccd, int 4, int 3⟩
def rRound16 : Range .f16 := ⟨bits .f16 0x3c00, bits .f16 0xb4cd, int 4, int 3⟩
def rConstant64 : Range .f64 :=
  ⟨bits .f64 0x3fb999999999999a, bits .f64 0x3fb999999999999a, int 6, int 5⟩

def Reverse64 : Prop := ReverseConsistent .f64
def Reverse32 : Prop := ReverseConsistent .f32
def Reverse16 : Prop := ReverseConsistent .f16
def Slice64 : Prop := SliceConsistent .f64
def Slice32 : Prop := SliceConsistent .f32
def Slice16 : Prop := SliceConsistent .f16
def Rounding64 : Prop := CorrectRounding .f64
def Rounding32 : Prop := CorrectRounding .f32
def Rounding16 : Prop := CorrectRounding .f16
def Membership64 : Prop := IndexedMembership .f64
def Membership32 : Prop := IndexedMembership .f32
def Membership16 : Prop := IndexedMembership .f16
def Constant64 : Prop := ConstantValues .f64

theorem constructor_metadata : ConstructorMetadata := by
  intro T render a b n r h
  unfold make JuliaLean.base.range.Models1Group7.linRangeNew at h
  dsimp only [pure, bind, Functor.map, MonadExceptOf.throw, Except.pure, Except.bind, Except.map] at h
  split at h
  · split at h
    · split at h <;> simp_all [first_LinRange, last_LinRange, length_LinRange] <;>
        cases h <;> exact ⟨rfl, rfl, rfl⟩
    · simp_all [first_LinRange, last_LinRange, length_LinRange]
      cases h
      exact ⟨rfl, rfl, rfl⟩
  · cases h

theorem reverse_metadata : ReverseMetadata := by
  intro T render r s h
  have hm : make T render r.stop r.start r.len = .ok s := h
  have q := constructor_metadata T render r.stop r.start r.len s hm
  exact ⟨q.2.2, q.1, q.2.1⟩

private theorem bindOk {A B : Type} (x : JlX A) (f : A → JlX B) (b : B)
    (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- The specialized supplied length method performs these two wrapping
integer operations, independent of all floating-point values.
-/
theorem indexLength_formula (lo hi : I64) :
    indexLength ⟨lo, hi⟩ = .ok (int 1 + (hi - lo)) := by rfl

/-- A normalized integer interval whose count fits Int64 has its mathematical
cardinality, including the normalized empty interval.
-/
theorem indexLength_cardinality (lo hi : I64)
    (hnorm : lo.val - 1 ≤ hi.val)
    (hcount : hi.val - lo.val + 1 ≤ IntTy.i64.max) :
    (int 1 + (hi - lo)).val = max 0 (hi.val - lo.val + 1) := by
  have hd : IntTy.i64.min ≤ hi.val - lo.val ∧
      hi.val - lo.val ≤ IntTy.i64.max := by
    change -9223372036854775808 ≤ hi.val - lo.val ∧
      hi.val - lo.val ≤ 9223372036854775807
    change hi.val - lo.val + 1 ≤ 9223372036854775807 at hcount
    omega
  have hc : IntTy.i64.min ≤ 1 + (hi.val - lo.val) ∧
      1 + (hi.val - lo.val) ≤ IntTy.i64.max := by
    constructor
    · change -9223372036854775808 ≤ 1 + (hi.val - lo.val)
      omega
    · omega
  change wrapInt .i64 (1 + wrapInt .i64 (hi.val - lo.val)) = _
  rw [wrapInt_of_inRange .i64 _ hd, wrapInt_of_inRange .i64 _ hc,
    Int.max_eq_right (by omega)]
  omega

/-- Successful slicing retains the integer count passed to the LinRange
constructor, and supplies the original checked-index condition.
-/
theorem slice_shape (T : FTy) (render : FV T → String) (r s : Range T) (lo hi : I64)
    (h : slice T render r ⟨lo, hi⟩ = .ok s) :
    (JuliaLean.base.int.ltSame hi lo ||
      (JuliaLean.base.int.leSame (int 1) lo && JuliaLean.base.int.leSame lo r.len &&
       JuliaLean.base.int.leSame (int 1) hi && JuliaLean.base.int.leSame hi r.len)) = true ∧
    ∃ k, indexLength ⟨lo, hi⟩ = .ok k ∧ s.len = k := by
  change ((if JuliaLean.base.int.ltSame hi lo ||
      (JuliaLean.base.int.leSame (int 1) lo && JuliaLean.base.int.leSame lo r.len &&
       JuliaLean.base.int.leSame (int 1) hi && JuliaLean.base.int.leSame hi r.len)
      then .ok () else .error (.jl .boundsError)) >>= fun _ => do
        let k ← indexLength ⟨lo, hi⟩
        let firstValue ← valueAt T r lo
        let lastValue ← valueAt T r hi
        make T render firstValue lastValue k) = .ok s at h
  rcases bindOk _ _ _ h with ⟨_, hb, h⟩
  have checked : (JuliaLean.base.int.ltSame hi lo ||
      (JuliaLean.base.int.leSame (int 1) lo && JuliaLean.base.int.leSame lo r.len &&
       JuliaLean.base.int.leSame (int 1) hi && JuliaLean.base.int.leSame hi r.len)) = true := by
    split at hb
    · assumption
    · cases hb
  rcases bindOk _ _ _ h with ⟨k, hk, h⟩
  rcases bindOk _ _ _ h with ⟨firstValue, _, h⟩
  rcases bindOk _ _ _ h with ⟨lastValue, _, h⟩
  exact ⟨checked, k, hk, (constructor_metadata T render firstValue lastValue k s h).2.2⟩

theorem slice_length : SliceLength := by
  intro T render a b n r lo hi s _ hnorm h
  obtain ⟨checked, k, hk, hlen⟩ := slice_shape T render r s lo hi h
  rw [indexLength_formula] at hk
  cases hk
  rw [hlen]
  apply indexLength_cardinality lo hi hnorm
  have hrmax := r.len.property.2
  change r.len.val ≤ 9223372036854775807 at hrmax
  change hi.val - lo.val + 1 ≤ 9223372036854775807
  simp only [Spec.ltI64, Spec.leI64, show (int 1).val = 1 by decide,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at checked
  omega

set_option maxRecDepth 10000 in
theorem reverse64_refuted : ¬ Reverse64 := by
  intro h
  have q := h (fun _ => "") rReverse64.start rReverse64.stop rReverse64.len rReverse64
    (by decide) (by decide) (by decide) (int 2) (by decide) (by decide)
  have bad : sameValue .f64
      ((reverse .f64 (fun _ => "") rReverse64).bind (fun s => get .f64 s (int 2)))
      (get .f64 rReverse64 (rReverse64.len - int 2 + int 1)) ≠ true := by decide
  exact bad q

set_option maxRecDepth 10000 in
theorem reverse32_refuted : ¬ Reverse32 := by
  intro h
  have q := h (fun _ => "") rReverse32.start rReverse32.stop rReverse32.len rReverse32
    (by decide) (by decide) (by decide) (int 3) (by decide) (by decide)
  have bad : sameValue .f32
      ((reverse .f32 (fun _ => "") rReverse32).bind (fun s => get .f32 s (int 3)))
      (get .f32 rReverse32 (rReverse32.len - int 3 + int 1)) ≠ true := by decide
  exact bad q

set_option maxRecDepth 10000 in
theorem reverse16_refuted : ¬ Reverse16 := by
  intro h
  have q := h (fun _ => "") rReverse16.start rReverse16.stop rReverse16.len rReverse16
    (by decide) (by decide) (by decide) (int 2) (by decide) (by decide)
  have bad : sameValue .f16
      ((reverse .f16 (fun _ => "") rReverse16).bind (fun s => get .f16 s (int 2)))
      (get .f16 rReverse16 (rReverse16.len - int 2 + int 1)) ≠ true := by decide
  exact bad q

set_option maxRecDepth 10000 in
theorem slice64_refuted : ¬ Slice64 := by
  intro h
  have q := h (fun _ => "") rSlice64.start rSlice64.stop rSlice64.len rSlice64
    (by decide) (by decide) (by decide) (int 2) (int 5) (int 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have bad : sameValue .f64
      ((slice .f64 (fun _ => "") rSlice64 ⟨int 2, int 5⟩).bind
        (fun s => get .f64 s (int 3)))
      (get .f64 rSlice64 (int 2+int 3-int 1)) ≠ true := by decide
  exact bad q

set_option maxRecDepth 10000 in
theorem slice32_refuted : ¬ Slice32 := by
  intro h
  have q := h (fun _ => "") rSlice32.start rSlice32.stop rSlice32.len rSlice32
    (by decide) (by decide) (by decide) (int 1) (int 4) (int 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have bad : sameValue .f32
      ((slice .f32 (fun _ => "") rSlice32 ⟨int 1, int 4⟩).bind
        (fun s => get .f32 s (int 2)))
      (get .f32 rSlice32 (int 1+int 2-int 1)) ≠ true := by decide
  exact bad q

set_option maxRecDepth 10000 in
theorem slice16_refuted : ¬ Slice16 := by
  intro h
  have q := h (fun _ => "") rSlice16.start rSlice16.stop rSlice16.len rSlice16
    (by decide) (by decide) (by decide) (int 1) (int 4) (int 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have bad : sameValue .f16
      ((slice .f16 (fun _ => "") rSlice16 ⟨int 1, int 4⟩).bind
        (fun s => get .f16 s (int 2)))
      (get .f16 rSlice16 (int 1+int 2-int 1)) ≠ true := by decide
  exact bad q

set_option maxRecDepth 10000 in
theorem rounding64_refuted : ¬ Rounding64 := by
  intro h
  have q := h (fun _ => "") rRound64.start rRound64.stop rRound64.len rRound64
    (by decide) (by decide) (by decide) (int 2) (by decide) (by decide)
  have bad : sameValue .f64 (get .f64 rRound64 (int 2))
      (.ok (roundedAffine .f64 rRound64 (int 2))) ≠ true := by decide
  exact bad q

set_option maxRecDepth 10000 in
theorem rounding32_refuted : ¬ Rounding32 := by
  intro h
  have q := h (fun _ => "") rRound32.start rRound32.stop rRound32.len rRound32
    (by decide) (by decide) (by decide) (int 3) (by decide) (by decide)
  have bad : sameValue .f32 (get .f32 rRound32 (int 3))
      (.ok (roundedAffine .f32 rRound32 (int 3))) ≠ true := by decide
  exact bad q

set_option maxRecDepth 10000 in
theorem rounding16_refuted : ¬ Rounding16 := by
  intro h
  have q := h (fun _ => "") rRound16.start rRound16.stop rRound16.len rRound16
    (by decide) (by decide) (by decide) (int 2) (by decide) (by decide)
  have bad : sameValue .f16 (get .f16 rRound16 (int 2))
      (.ok (roundedAffine .f16 rRound16 (int 2))) ≠ true := by decide
  exact bad q

set_option maxRecDepth 10000 in
theorem membership64_refuted : ¬ Membership64 := by
  intro h
  have q := h (fun _ => "") rConstant64.start rConstant64.stop rConstant64.len rConstant64
    (by decide) (by decide) (by decide) (int 2) (by decide) (by decide)
  have bad : ((get .f64 rConstant64 (int 2)).bind
      (fun x => contains .f64 x rConstant64)) ≠ .ok true := by decide
  exact bad q

set_option maxRecDepth 10000 in
theorem constant64_refuted : ¬ Constant64 := by
  intro h
  have q := h (fun _ => "") rConstant64.start rConstant64.len rConstant64
    (by decide) (by decide) (int 2) (by decide) (by decide)
  have bad : sameValue .f64 (get .f64 rConstant64 (int 2))
      (.ok rConstant64.start) ≠ true := by decide
  exact bad q

/-- Representation-level endpoint permutation used only in the proof. -/
def exchangeEndpoints (T : FTy) (r : Range T) : Range T :=
  ⟨r.stop, r.start, r.len, r.lendiv⟩

theorem float_eq_symmetric (T : FTy) (a b : FV T) :
    JuliaLean.base.float.eq_IEEEFloat a b = JuliaLean.base.float.eq_IEEEFloat b a := by
  simp [JuliaLean.base.float.eq_IEEEFloat, JuliaLean.base.float.eq_float,
    JuliaLean.C.jlEqFloat, Fl.eq, Bool.and_comm,
    Bool.and_assoc, Bool.beq_comm]

theorem make_exchanges (T : FTy) (render : FV T → String) (a b : FV T) (n : I64)
    (r : Range T) (h : make T render a b n = .ok r) :
    make T render b a n = .ok (exchangeEndpoints T r) := by
  unfold make JuliaLean.base.range.Models1Group7.linRangeNew at h ⊢
  dsimp only [pure, bind, Functor.map, MonadExceptOf.throw, Except.pure, Except.bind, Except.map] at h ⊢
  split at h
  · rename_i hn
    simp only [hn, ↓reduceIte]
    split at h
    · rename_i hlen
      simp only [hlen]
      split at h
      · rename_i hab
        have hba : JuliaLean.base.float.eq_IEEEFloat b a = true := by
          rw [float_eq_symmetric]
          exact hab
        simp only [hba, ↓reduceIte]
        cases Except.ok.inj h
        rfl
      · cases h
    · rename_i hlen
      simp only [hlen]
      cases Except.ok.inj h
      rfl
  · cases h

def ReverseInvolution : Prop :=
  ∀ T render a b n r, make T render a b n = .ok r →
    (reverse T render r).bind (reverse T render) = .ok r

theorem reverse_involution : ReverseInvolution := by
  intro T render a b n r h
  have hm := constructor_metadata T render a b n r h
  have hr : reverse T render r = .ok (exchangeEndpoints T r) := by
    change make T render r.stop r.start r.len = _
    change r.start = a ∧ r.stop = b ∧ r.len = n at hm
    rw [hm.1, hm.2.1, hm.2.2]
    exact make_exchanges T render a b n r h
  rw [hr]
  change make T render r.start r.stop r.len = .ok r
  change r.start = a ∧ r.stop = b ∧ r.len = n at hm
  rw [hm.1, hm.2.1, hm.2.2]
  exact h

/-! ## Scalar broadcast dispatch
The following six source methods were obtained from base/broadcast.jl at the
same pinned commit f755f49a9e41380d7da126b3c1db9fe7f83dd027. The domain includes
all nine IEEE element/scalar type pairs. Other Julia Number subtypes are not
claimed by these closed dispatch bindings.
-/

/-- Closed type-promotion dispatch using base/float.jl:477-479.
```julia
promote_rule(::Type{Float32}, ::Type{Float16}) = Float32
promote_rule(::Type{Float64}, ::Type{Float16}) = Float64
promote_rule(::Type{Float64}, ::Type{Float32}) = Float64
```
-/
def promoted (T S : FTy) : FTy :=
  match JuliaLean.base.float.promote_rule_float T S with
  | some U => U
  | none => (JuliaLean.base.float.promote_rule_float S T).getD T

inductive ScalarOp where
  | add | sub | mul
  deriving DecidableEq, Repr

/-- Closed scalar arithmetic dispatch: promotion followed by the supplied
IEEE addition, subtraction, or multiplication primitive; `left` specifies
whether the scalar is the first operand. -/
def scalarValue (T S : FTy) (op : ScalarOp) (left : Bool) (a : FV T) (x : FV S) :
    FV (promoted T S) :=
  let a' := JuliaLean.base.float.convertFloat (promoted T S) a
  let x' := JuliaLean.base.float.convertFloat (promoted T S) x
  let (u,v) := if left then (x',a') else (a',x')
  match op with
  | .add => JuliaLean.base.float.add_IEEEFloat u v
  | .sub => JuliaLean.base.float.sub_IEEEFloat u v
  | .mul => JuliaLean.base.float.mul_IEEEFloat u v

/-- Closed dispatch for all six scalar LinRange specializations. Each branch
preserves the operand order of the method selected in Julia.
Julia source: base/broadcast.jl:1196-1197,1210-1211,1218,1225.
```julia
broadcasted(::DefaultArrayStyle{1}, ::typeof(+), r::LinRange, x::Number) = LinRange(r.start + x, r.stop + x, length(r))
broadcasted(::DefaultArrayStyle{1}, ::typeof(+), x::Number, r::LinRange) = LinRange(x + r.start, x + r.stop, length(r))
broadcasted(::DefaultArrayStyle{1}, ::typeof(-), r::LinRange, x::Number) = LinRange(r.start - x, r.stop - x, length(r))
broadcasted(::DefaultArrayStyle{1}, ::typeof(-), x::Number, r::LinRange) = LinRange(x - r.start, x - r.stop, length(r))
broadcasted(::DefaultArrayStyle{1}, ::typeof(*), x::Number, r::LinRange) = LinRange(x * r.start, x * r.stop, r.len)
broadcasted(::DefaultArrayStyle{1}, ::typeof(*), r::LinRange, x::Number) = LinRange(r.start * x, r.stop * x, r.len)
```
-/
def scalarRange (T S : FTy) (op : ScalarOp) (left : Bool)
    (render : FV (promoted T S) → String) (r : Range T) (x : FV S) :
    JlX (Range (promoted T S)) :=
  match op with
  | .add => make (promoted T S) render
      (scalarValue T S .add left r.start x) (scalarValue T S .add left r.stop x)
      (JuliaLean.base.range.length_LinRange r)
  | .sub => make (promoted T S) render
      (scalarValue T S .sub left r.start x) (scalarValue T S .sub left r.stop x)
      (JuliaLean.base.range.length_LinRange r)
  | .mul => make (promoted T S) render
      (scalarValue T S .mul left r.start x) (scalarValue T S .mul left r.stop x) r.len

/-- Every selected indexed value should agree with applying the same scalar
operation after indexing; both operand orders and all IEEE scalar formats
are quantified, with no assumption of exact endpoint arithmetic. -/
def ScalarConsistent (T : FTy) (op : ScalarOp) : Prop :=
  ∀ S left render renderOut a b n r x,
    make T render a b n = .ok r → a.isfinite = true → b.isfinite = true →
    x.isfinite = true → ∀ i : I64, 1 ≤ i.val → i.val ≤ n.val →
      sameValue (promoted T S)
        ((scalarRange T S op left renderOut r x).bind (fun s => get (promoted T S) s i))
        ((get T r i).map (fun v => scalarValue T S op left v x)) = true

def ScalarLength : Prop :=
  ∀ T S op left render (r : Range T) x out,
    scalarRange T S op left render r x = .ok out → out.len = r.len

theorem scalar_length : ScalarLength := by
  intro T S op left render r x out h
  cases op <;>
    exact (constructor_metadata _ _ _ _ _ _ h).2.2

def Add64 : Prop := ScalarConsistent .f64 .add
def Add32 : Prop := ScalarConsistent .f32 .add
def Add16 : Prop := ScalarConsistent .f16 .add
def Sub64 : Prop := ScalarConsistent .f64 .sub
def Sub32 : Prop := ScalarConsistent .f32 .sub
def Sub16 : Prop := ScalarConsistent .f16 .sub
def Mul64 : Prop := ScalarConsistent .f64 .mul
def Mul32 : Prop := ScalarConsistent .f32 .mul
def Mul16 : Prop := ScalarConsistent .f16 .mul

/-- Search inputs: the nearest representation of a small exact rational. -/
def rationalInput (T : FTy) (n : Int) (d : Nat) : FV T := Fl.roundRat n d false

def rScalar (T : FTy) (n : Int) : Range T :=
  ⟨bits T 0, rationalInput T 1 10, int n, int (n-1)⟩

set_option maxRecDepth 10000 in
theorem add64_refuted : ¬ Add64 := by
  intro h
  have q := h .f64 false (fun _ => "") (fun _ => "")
    (rScalar .f64 4).start (rScalar .f64 4).stop (int 4) (rScalar .f64 4)
    (rationalInput .f64 1 10) (by decide) (by decide) (by decide)
    (by decide) (int 2) (by decide) (by decide)
  have bad : sameValue (promoted .f64 .f64)
      ((scalarRange .f64 .f64 .add false (fun _ => "") (rScalar .f64 4)
        (rationalInput .f64 1 10)).bind (fun s => get (promoted .f64 .f64) s (int 2)))
      ((get .f64 (rScalar .f64 4) (int 2)).map
        (fun v => scalarValue .f64 .f64 .add false v (rationalInput .f64 1 10))) ≠ true := by decide
  exact bad q

set_option maxRecDepth 10000 in
theorem sub64_refuted : ¬ Sub64 := by
  intro h
  have q := h .f64 false (fun _ => "") (fun _ => "")
    (rScalar .f64 4).start (rScalar .f64 4).stop (int 4) (rScalar .f64 4)
    (rationalInput .f64 3 10) (by decide) (by decide) (by decide)
    (by decide) (int 3) (by decide) (by decide)
  have bad : sameValue (promoted .f64 .f64)
      ((scalarRange .f64 .f64 .sub false (fun _ => "") (rScalar .f64 4)
        (rationalInput .f64 3 10)).bind (fun s => get (promoted .f64 .f64) s (int 3)))
      ((get .f64 (rScalar .f64 4) (int 3)).map
        (fun v => scalarValue .f64 .f64 .sub false v (rationalInput .f64 3 10))) ≠ true := by decide
  exact bad q

set_option maxRecDepth 10000 in
theorem mul64_refuted : ¬ Mul64 := by
  intro h
  have q := h .f64 false (fun _ => "") (fun _ => "")
    (rScalar .f64 4).start (rScalar .f64 4).stop (int 4) (rScalar .f64 4)
    (rationalInput .f64 1 10) (by decide) (by decide) (by decide)
    (by decide) (int 2) (by decide) (by decide)
  have bad : sameValue (promoted .f64 .f64)
      ((scalarRange .f64 .f64 .mul false (fun _ => "") (rScalar .f64 4)
        (rationalInput .f64 1 10)).bind (fun s => get (promoted .f64 .f64) s (int 2)))
      ((get .f64 (rScalar .f64 4) (int 2)).map
        (fun v => scalarValue .f64 .f64 .mul false v (rationalInput .f64 1 10))) ≠ true := by decide
  exact bad q

set_option maxRecDepth 10000 in
theorem add32_refuted : ¬ Add32 := by
  intro h
  have q := h .f32 false (fun _ => "") (fun _ => "")
    (rScalar .f32 3).start (rScalar .f32 3).stop (int 3) (rScalar .f32 3)
    (rationalInput .f32 1 3) (by decide) (by decide) (by decide)
    (by decide) (int 2) (by decide) (by decide)
  have bad : sameValue (promoted .f32 .f32)
      ((scalarRange .f32 .f32 .add false (fun _ => "") (rScalar .f32 3)
        (rationalInput .f32 1 3)).bind (fun s => get (promoted .f32 .f32) s (int 2)))
      ((get .f32 (rScalar .f32 3) (int 2)).map
        (fun v => scalarValue .f32 .f32 .add false v (rationalInput .f32 1 3))) ≠ true := by decide
  exact bad q

set_option maxRecDepth 10000 in
theorem sub32_refuted : ¬ Sub32 := by
  intro h
  have q := h .f32 false (fun _ => "") (fun _ => "")
    (rScalar .f32 3).start (rScalar .f32 3).stop (int 3) (rScalar .f32 3)
    (rationalInput .f32 1 3) (by decide) (by decide) (by decide)
    (by decide) (int 2) (by decide) (by decide)
  have bad : sameValue (promoted .f32 .f32)
      ((scalarRange .f32 .f32 .sub false (fun _ => "") (rScalar .f32 3)
        (rationalInput .f32 1 3)).bind (fun s => get (promoted .f32 .f32) s (int 2)))
      ((get .f32 (rScalar .f32 3) (int 2)).map
        (fun v => scalarValue .f32 .f32 .sub false v (rationalInput .f32 1 3))) ≠ true := by decide
  exact bad q

set_option maxRecDepth 10000 in
theorem mul32_refuted : ¬ Mul32 := by
  intro h
  have q := h .f32 false (fun _ => "") (fun _ => "")
    (rScalar .f32 4).start (rScalar .f32 4).stop (int 4) (rScalar .f32 4)
    (rationalInput .f32 1 3) (by decide) (by decide) (by decide)
    (by decide) (int 2) (by decide) (by decide)
  have bad : sameValue (promoted .f32 .f32)
      ((scalarRange .f32 .f32 .mul false (fun _ => "") (rScalar .f32 4)
        (rationalInput .f32 1 3)).bind (fun s => get (promoted .f32 .f32) s (int 2)))
      ((get .f32 (rScalar .f32 4) (int 2)).map
        (fun v => scalarValue .f32 .f32 .mul false v (rationalInput .f32 1 3))) ≠ true := by decide
  exact bad q

set_option maxRecDepth 10000 in
theorem add16_refuted : ¬ Add16 := by
  intro h
  have q := h .f16 false (fun _ => "") (fun _ => "")
    (rScalar .f16 4).start (rScalar .f16 4).stop (int 4) (rScalar .f16 4)
    (rationalInput .f16 3 10) (by decide) (by decide) (by decide)
    (by decide) (int 2) (by decide) (by decide)
  have bad : sameValue (promoted .f16 .f16)
      ((scalarRange .f16 .f16 .add false (fun _ => "") (rScalar .f16 4)
        (rationalInput .f16 3 10)).bind (fun s => get (promoted .f16 .f16) s (int 2)))
      ((get .f16 (rScalar .f16 4) (int 2)).map
        (fun v => scalarValue .f16 .f16 .add false v (rationalInput .f16 3 10))) ≠ true := by decide
  exact bad q

set_option maxRecDepth 10000 in
theorem sub16_refuted : ¬ Sub16 := by
  intro h
  have q := h .f16 false (fun _ => "") (fun _ => "")
    (rScalar .f16 5).start (rScalar .f16 5).stop (int 5) (rScalar .f16 5)
    (rationalInput .f16 1 10) (by decide) (by decide) (by decide)
    (by decide) (int 4) (by decide) (by decide)
  have bad : sameValue (promoted .f16 .f16)
      ((scalarRange .f16 .f16 .sub false (fun _ => "") (rScalar .f16 5)
        (rationalInput .f16 1 10)).bind (fun s => get (promoted .f16 .f16) s (int 4)))
      ((get .f16 (rScalar .f16 5) (int 4)).map
        (fun v => scalarValue .f16 .f16 .sub false v (rationalInput .f16 1 10))) ≠ true := by decide
  exact bad q

set_option maxRecDepth 10000 in
theorem mul16_refuted : ¬ Mul16 := by
  intro h
  have q := h .f16 false (fun _ => "") (fun _ => "")
    (rScalar .f16 5).start (rScalar .f16 5).stop (int 5) (rScalar .f16 5)
    (rationalInput .f16 1 10) (by decide) (by decide) (by decide)
    (by decide) (int 4) (by decide) (by decide)
  have bad : sameValue (promoted .f16 .f16)
      ((scalarRange .f16 .f16 .mul false (fun _ => "") (rScalar .f16 5)
        (rationalInput .f16 1 10)).bind (fun s => get (promoted .f16 .f16) s (int 4)))
      ((get .f16 (rScalar .f16 5) (int 4)).map
        (fun v => scalarValue .f16 .f16 .mul false v (rationalInput .f16 1 10))) ≠ true := by decide
  exact bad q

def rMembership32 : Range .f32 :=
  ⟨bits .f32 0, bits .f32 0x3dcccccd, int 1000000000, int 999999999⟩
def rMembership16 : Range .f16 :=
  ⟨bits .f16 0, bits .f16 0x3c00, int 1000, int 999⟩

set_option maxRecDepth 10000 in
theorem membership32_refuted : ¬ Membership32 := by
  intro h
  have q := h (fun _ => "") rMembership32.start rMembership32.stop rMembership32.len rMembership32
    (by decide) (by decide) (by decide) rMembership32.len (by decide) (by decide)
  have bad : ((get .f32 rMembership32 rMembership32.len).bind
      (fun x => contains .f32 x rMembership32)) ≠ .ok true := by decide
  exact bad q

set_option maxRecDepth 10000 in
theorem membership16_refuted : ¬ Membership16 := by
  intro h
  have q := h (fun _ => "") rMembership16.start rMembership16.stop rMembership16.len rMembership16
    (by decide) (by decide) (by decide) rMembership16.len (by decide) (by decide)
  have bad : ((get .f16 rMembership16 rMembership16.len).bind
      (fun x => contains .f16 x rMembership16)) ≠ .ok true := by decide
  exact bad q

/-- Furthest shared indexing lemma: a successful scalar bounds check leaves
exactly the supplied interpolation computation. -/
theorem get_of_bounds (T : FTy) (r : Range T) (i : I64)
    (hlo : JuliaLean.base.int.leSame (int 1) i = true)
    (hhi : JuliaLean.base.int.leSame i r.len = true) : get T r i = valueAt T r i := by
  simp [get, JuliaLean.base.range._getindex_AbstractRange, hlo, hhi,
    pure, Except.pure, bind, Except.bind]

/-- The empty branch does not evaluate any floating arithmetic. -/
theorem collect_zero (T : FTy) (a b : FV T) (d : I64) :
    collect T ⟨a,b,int 0,d⟩ = .ok [] := by rfl

/-- One yielded value followed by termination gives precisely scalar indexing. -/
theorem collect_one (T : FTy) (a b : FV T) (d : I64) :
    collect T ⟨a,b,int 1,d⟩ =
      (get T ⟨a,b,int 1,d⟩ (int 1)).map (fun x => [x]) := by rfl

def EmptyCollection : Prop :=
  ∀ T render a b, (make T render a b (int 0)).bind (collect T) = .ok []

theorem empty_collection : EmptyCollection := by
  intro T render a b
  rfl

def SingletonCollection : Prop :=
  ∀ T render a b r, make T render a b (int 1) = .ok r →
    collect T r = (get T r (int 1)).map (fun x => [x])

theorem singleton_collection : SingletonCollection := by
  intro T render a b r h
  have hn := (constructor_metadata T render a b (int 1) r h).2.2
  rcases r with ⟨a',b',n,d⟩
  change n = int 1 at hn
  cases hn
  exact collect_one T a' b' d

private theorem collect_iterate (T : FTy) (r : Range T) (i : I64) :
    iterate T r i =
      let j := i + int 1
      if r.len.val < j.val then .ok none
      else (valueAt T r j).map (fun x => some (x, j)) := by
  unfold iterate iterate_StepRangeLen_LinRange
  change (if JuliaLean.base.int.lt r.len (i + int 1) = true then .ok none
    else (valueAt T r (i + int 1) >>= fun x => .ok (some (x, i + int 1)))) = _
  rw [JuliaLean.Proofs.base.int.lt_eq]
  by_cases h : r.len.val < (i + int 1).val
  · rw [if_pos (decide_eq_true h), if_pos h]
  · simp only [h, decide_false, Bool.false_eq_true, if_false]
    cases valueAt T r (i + int 1) <;> rfl

private theorem collect_next (i : I64) (hi : i.val < IntTy.i64.max) :
    (i + int 1).val = i.val + 1 := by
  change wrapInt .i64 (i.val + 1) = _
  exact wrapInt_of_inRange _ _ ⟨by have := i.property.1; omega, by omega⟩

private abbrev collectLoop (T : FTy) (r : Range T) (fuel : Nat) (i : I64)
    (acc : List (FV T)) : JlX (List (FV T)) :=
  letI : JIterate2 (Range T) I64 (FV T) := ⟨iterate T⟩
  collectIter.go r (pure : FV T → JlX (FV T)) fuel i acc

private theorem collectLoop_max (T : FTy) (r : Range T) (hm : r.len.val = IntTy.i64.max)
    (fuel : Nat) (i : I64) (acc xs : List (FV T)) :
    collectLoop T r fuel i acc ≠ .ok xs := by
  induction fuel generalizing i acc with
  | zero => simp [collectLoop, collectIter.go, throw, throwThe, MonadExceptOf.throw]
  | succ fuel ih =>
    have hnext : ¬ r.len.val < (i + int 1).val := by
      rw [hm]; exact Int.not_lt.mpr (i + int 1).property.2
    simp only [collectLoop, collectIter.go, JIterate2.iterate, collect_iterate, hnext, if_false]
    cases hv : valueAt T r (i + int 1) with
    | error e => simp [hv, Except.map, bind, Except.bind]
    | ok v =>
      simp only [hv, Except.map, bind, Except.bind, pure, Except.pure]
      exact ih (i + int 1) (v :: acc)

private theorem collectLoop_consistent (T : FTy) (r : Range T) (hm : r.len.val < IntTy.i64.max)
    (fuel : Nat) (i : I64) (acc xs : List (FV T))
    (hi : i.val = acc.length) (hr : i.val ≤ r.len.val)
    (ha : ∀ k (hk : k < acc.reverse.length),
      valueAt T r (int (Int.ofNat k + 1)) = .ok acc.reverse[k])
    (h : collectLoop T r fuel i acc = .ok xs) :
    xs.length = r.len.val.toNat ∧
      ∀ k (hk : k < xs.length), valueAt T r (int (Int.ofNat k + 1)) = .ok xs[k] := by
  induction fuel generalizing i acc with
  | zero => simp [collectLoop, collectIter.go, throw, throwThe, MonadExceptOf.throw] at h
  | succ fuel ih =>
    have hn := collect_next i (by omega)
    simp only [collectLoop, collectIter.go, JIterate2.iterate, collect_iterate, hn] at h
    by_cases hend : r.len.val < i.val + 1
    · simp only [hend, if_true, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst xs
      exact ⟨by simp; omega, ha⟩
    · simp only [hend, if_false] at h
      cases hv : valueAt T r (i + int 1) with
      | error e => simp [hv, Except.map, bind, Except.bind] at h
      | ok v =>
        simp only [hv, Except.map, bind, Except.bind, pure, Except.pure] at h
        refine ih (i + int 1) (v :: acc) ?_ (by omega) ?_ h
        · rw [hn, hi, List.length_cons] <;> omega
        intro k hk
        simp only [List.reverse_cons] at hk ⊢
        by_cases hka : k < acc.reverse.length
        · simpa only [List.getElem_append_left hka] using ha k hka
        · have hk' : k = acc.length := by simp at hk hka; omega
          have he : int (Int.ofNat k + 1) = i + int 1 := by
            apply Subtype.ext
            have hfit : IntTy.i64.min ≤ (k : Int) + 1 ∧ (k : Int) + 1 ≤ IntTy.i64.max := by
              have hmin : IntTy.i64.min ≤ 0 := by decide
              omega
            change wrapInt .i64 ((k : Int) + 1) = _
            rw [wrapInt_of_inRange _ _ hfit, hn, hi, hk']
          rw [he, hv]
          simp [List.getElem_append, hka, hk']

theorem collect_consistent : CollectConsistent := by
  intro T render a b n r xs hmake h
  have hlen : r.len = n := (constructor_metadata T render a b n r hmake).2.2
  have hzero : (int 0 + int 1 : I64) = int 1 := by decide
  have hone : (int 1).val = 1 := by decide
  unfold collect collectIter at h
  simp only [JIterate1.iterate, collect_iterate, hzero, hone] at h
  rw [← hlen]
  by_cases hsmall : r.len.val < 1
  · simp only [hsmall, if_true, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst xs
    exact ⟨by simp; omega, fun k hk => by simp at hk⟩
  · simp only [hsmall, if_false] at h
    cases hv : valueAt T r (int 1) with
    | error e => simp [hv, Except.map, bind, Except.bind] at h
    | ok v =>
      simp only [hv, Except.map, bind, Except.bind, pure, Except.pure] at h
      by_cases hm : r.len.val = IntTy.i64.max
      · exact False.elim (collectLoop_max T r hm _ (int 1) [v] xs h)
      · have hmax := r.len.property.2
        obtain ⟨hn, hvAt⟩ := collectLoop_consistent T r (by omega) _ (int 1) [v] xs
          (by simp only [hone, List.length_cons, List.length_nil]; rfl) (by omega) (fun k hk => by
            have hk0 : k = 0 := by simpa using hk
            subst k; exact hv) h
        refine ⟨hn, fun k hk => ?_⟩
        have hfit : IntTy.i64.min ≤ (k : Int) + 1 ∧ (k : Int) + 1 ≤ IntTy.i64.max := by
          have hmin : IntTy.i64.min ≤ 0 := by decide
          omega
        have hi : (int (Int.ofNat k + 1)).val = (k : Int) + 1 := by
          change wrapInt .i64 ((k : Int) + 1) = _
          exact wrapInt_of_inRange .i64 ((k : Int) + 1) hfit
        rw [get_of_bounds _ _ _ (by
          rw [JuliaLean.Proofs.base.int.leSame_eq, hone, hi]; exact decide_eq_true (by omega))
          (by rw [JuliaLean.Proofs.base.int.leSame_eq, hi]; exact decide_eq_true (by omega))]
        exact hvAt k hk



open JuliaLean JuliaLean.Reasonable
open JuliaLean.base.float (FTy FV)

private theorem reasonable_reverse64_failure :
    sameValue .f64
      ((reverse .f64 (fun _ => "") rReverse64).bind (fun s => get .f64 s (int 2)))
      (get .f64 rReverse64 (rReverse64.len - int 2 + int 1)) ≠ true := by
  decide +kernel

private theorem reasonable_reverse32_failure :
    sameValue .f32
      ((reverse .f32 (fun _ => "") rReverse32).bind (fun s => get .f32 s (int 3)))
      (get .f32 rReverse32 (rReverse32.len - int 3 + int 1)) ≠ true := by
  decide +kernel

private theorem reasonable_reverse16_failure :
    sameValue .f16
      ((reverse .f16 (fun _ => "") rReverse16).bind (fun s => get .f16 s (int 2)))
      (get .f16 rReverse16 (rReverse16.len - int 2 + int 1)) ≠ true := by
  decide +kernel

private theorem reasonable_slice64_failure :
    sameValue .f64
      ((slice .f64 (fun _ => "") rSlice64 ⟨int 2, int 5⟩).bind
        (fun s => get .f64 s (int 3)))
      (get .f64 rSlice64 (int 2 + int 3 - int 1)) ≠ true := by
  decide +kernel

private theorem reasonable_slice32_failure :
    sameValue .f32
      ((slice .f32 (fun _ => "") rSlice32 ⟨int 1, int 4⟩).bind
        (fun s => get .f32 s (int 2)))
      (get .f32 rSlice32 (int 1 + int 2 - int 1)) ≠ true := by
  decide +kernel

private theorem reasonable_slice16_failure :
    sameValue .f16
      ((slice .f16 (fun _ => "") rSlice16 ⟨int 1, int 4⟩).bind
        (fun s => get .f16 s (int 2)))
      (get .f16 rSlice16 (int 1 + int 2 - int 1)) ≠ true := by
  decide +kernel

private theorem reasonable_rounding64_failure :
    sameValue .f64 (get .f64 rRound64 (int 2))
      (.ok (roundedAffine .f64 rRound64 (int 2))) ≠ true := by
  decide +kernel

private theorem reasonable_rounding32_failure :
    sameValue .f32 (get .f32 rRound32 (int 3))
      (.ok (roundedAffine .f32 rRound32 (int 3))) ≠ true := by
  decide +kernel

private theorem reasonable_rounding16_failure :
    sameValue .f16 (get .f16 rRound16 (int 2))
      (.ok (roundedAffine .f16 rRound16 (int 2))) ≠ true := by
  decide +kernel

private theorem reasonable_membership64_failure :
    ((get .f64 rConstant64 (int 2)).bind
      (fun x => contains .f64 x rConstant64)) ≠ .ok true := by
  decide +kernel

private theorem reasonable_membership32_failure :
    ((get .f32 rMembership32 (int 1000000000)).bind
      (fun x => contains .f32 x rMembership32)) ≠ .ok true := by
  decide +kernel

private theorem reasonable_membership16_failure :
    ((get .f16 rMembership16 (int 1000)).bind
      (fun x => contains .f16 x rMembership16)) ≠ .ok true := by
  decide +kernel

private theorem reasonable_constant64_failure :
    sameValue .f64 (get .f64 rConstant64 (int 2))
      (.ok rConstant64.start) ≠ true := by
  decide +kernel

private theorem reasonable_add64_failure :
    sameValue (promoted .f64 .f64)
      ((scalarRange .f64 .f64 .add false (fun _ => "") (rScalar .f64 4) (rationalInput .f64 1 10)).bind
        (fun s => get (promoted .f64 .f64) s (int 2)))
      ((get .f64 (rScalar .f64 4) (int 2)).map
        (fun v => scalarValue .f64 .f64 .add false v (rationalInput .f64 1 10))) ≠ true := by
  decide +kernel

private theorem reasonable_sub64_failure :
    sameValue (promoted .f64 .f64)
      ((scalarRange .f64 .f64 .sub false (fun _ => "") (rScalar .f64 4) (rationalInput .f64 3 10)).bind
        (fun s => get (promoted .f64 .f64) s (int 3)))
      ((get .f64 (rScalar .f64 4) (int 3)).map
        (fun v => scalarValue .f64 .f64 .sub false v (rationalInput .f64 3 10))) ≠ true := by
  decide +kernel

private theorem reasonable_mul64_failure :
    sameValue (promoted .f64 .f64)
      ((scalarRange .f64 .f64 .mul false (fun _ => "") (rScalar .f64 4) (rationalInput .f64 1 10)).bind
        (fun s => get (promoted .f64 .f64) s (int 2)))
      ((get .f64 (rScalar .f64 4) (int 2)).map
        (fun v => scalarValue .f64 .f64 .mul false v (rationalInput .f64 1 10))) ≠ true := by
  decide +kernel

private theorem reasonable_add32_failure :
    sameValue (promoted .f32 .f32)
      ((scalarRange .f32 .f32 .add false (fun _ => "") (rScalar .f32 3) (rationalInput .f32 1 3)).bind
        (fun s => get (promoted .f32 .f32) s (int 2)))
      ((get .f32 (rScalar .f32 3) (int 2)).map
        (fun v => scalarValue .f32 .f32 .add false v (rationalInput .f32 1 3))) ≠ true := by
  decide +kernel

private theorem reasonable_sub32_failure :
    sameValue (promoted .f32 .f32)
      ((scalarRange .f32 .f32 .sub false (fun _ => "") (rScalar .f32 3) (rationalInput .f32 1 3)).bind
        (fun s => get (promoted .f32 .f32) s (int 2)))
      ((get .f32 (rScalar .f32 3) (int 2)).map
        (fun v => scalarValue .f32 .f32 .sub false v (rationalInput .f32 1 3))) ≠ true := by
  decide +kernel

private theorem reasonable_mul32_failure :
    sameValue (promoted .f32 .f32)
      ((scalarRange .f32 .f32 .mul false (fun _ => "") (rScalar .f32 4) (rationalInput .f32 1 3)).bind
        (fun s => get (promoted .f32 .f32) s (int 2)))
      ((get .f32 (rScalar .f32 4) (int 2)).map
        (fun v => scalarValue .f32 .f32 .mul false v (rationalInput .f32 1 3))) ≠ true := by
  decide +kernel

private theorem reasonable_add16_failure :
    sameValue (promoted .f16 .f16)
      ((scalarRange .f16 .f16 .add false (fun _ => "") (rScalar .f16 4) (rationalInput .f16 3 10)).bind
        (fun s => get (promoted .f16 .f16) s (int 2)))
      ((get .f16 (rScalar .f16 4) (int 2)).map
        (fun v => scalarValue .f16 .f16 .add false v (rationalInput .f16 3 10))) ≠ true := by
  decide +kernel

private theorem reasonable_sub16_failure :
    sameValue (promoted .f16 .f16)
      ((scalarRange .f16 .f16 .sub false (fun _ => "") (rScalar .f16 5) (rationalInput .f16 1 10)).bind
        (fun s => get (promoted .f16 .f16) s (int 4)))
      ((get .f16 (rScalar .f16 5) (int 4)).map
        (fun v => scalarValue .f16 .f16 .sub false v (rationalInput .f16 1 10))) ≠ true := by
  decide +kernel

private theorem reasonable_mul16_failure :
    sameValue (promoted .f16 .f16)
      ((scalarRange .f16 .f16 .mul false (fun _ => "") (rScalar .f16 5) (rationalInput .f16 1 10)).bind
        (fun s => get (promoted .f16 .f16) s (int 4)))
      ((get .f16 (rScalar .f16 5) (int 4)).map
        (fun v => scalarValue .f16 .f16 .mul false v (rationalInput .f16 1 10))) ≠ true := by
  decide +kernel

private theorem reasonable_indexed_endpoints_reduction
    (T : FTy) (render : FV T → String) (a b : FV T) (n : I64) (r : Range T)
    (hm : make T render a b n = .ok r) (hn : 1 ≤ n.val) :
    (sameValue T (get T r (int 1)) (.ok a) = true ∧
      sameValue T (get T r n) (.ok b) = true) ↔
    (sameValue T (valueAt T r (int 1)) (.ok a) = true ∧
      sameValue T (valueAt T r n) (.ok b) = true) := by
  have hlen : r.len = n := (constructor_metadata T render a b n r hm).2.2
  have hone : (int 1).val = 1 := by decide
  have hfirst : JuliaLean.base.int.leSame (int 1) r.len = true := by
    simpa only [Spec.leI64, hlen, hone, decide_eq_true_eq] using hn
  have hlastlo : JuliaLean.base.int.leSame (int 1) n = true := by
    simpa only [Spec.leI64, hone, decide_eq_true_eq] using hn
  have hlasthi : JuliaLean.base.int.leSame n r.len = true := by
    simp only [Spec.leI64, hlen, Int.le_refl, decide_true]
  rw [get_of_bounds T r (int 1) (by decide) hfirst,
    get_of_bounds T r n hlastlo hlasthi]



open JuliaLean JuliaLean.Reasonable
open JuliaLean.base.float (FTy FV)

def Reverse64Reasonable : Prop :=
  ∀ render a b n r,
    ReasonableFl a → ReasonableFl b → ReasonableJInt n →
    make .f64 render a b n = .ok r → a.isfinite = true → b.isfinite = true →
    ∀ i : I64, ReasonableJInt i → 1 ≤ i.val → i.val ≤ n.val →
      sameValue .f64 ((reverse .f64 render r).bind (fun s => get .f64 s i))
        (get .f64 r (n - i + int 1)) = true

theorem Reverse64Reasonable_weaken : Reverse64 → Reverse64Reasonable := by
  intro h render a b n r _ _ _ hm ha hb i _ hlo hhi
  apply h render a b n r hm ha hb i hlo hhi

theorem Reverse64Reasonable_refuted : ¬ Reverse64Reasonable := by
  intro h
  have q := h (fun _ => "") rReverse64.start rReverse64.stop rReverse64.len rReverse64
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (int 2) (by decide +kernel) (by decide) (by decide)
  exact reasonable_reverse64_failure q

def Reverse32Reasonable : Prop :=
  ∀ render a b n r,
    ReasonableFl a → ReasonableFl b → ReasonableJInt n →
    make .f32 render a b n = .ok r → a.isfinite = true → b.isfinite = true →
    ∀ i : I64, ReasonableJInt i → 1 ≤ i.val → i.val ≤ n.val →
      sameValue .f32 ((reverse .f32 render r).bind (fun s => get .f32 s i))
        (get .f32 r (n - i + int 1)) = true

theorem Reverse32Reasonable_weaken : Reverse32 → Reverse32Reasonable := by
  intro h render a b n r _ _ _ hm ha hb i _ hlo hhi
  apply h render a b n r hm ha hb i hlo hhi

theorem Reverse32Reasonable_refuted : ¬ Reverse32Reasonable := by
  intro h
  have q := h (fun _ => "") rReverse32.start rReverse32.stop rReverse32.len rReverse32
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (int 3) (by decide +kernel) (by decide) (by decide)
  exact reasonable_reverse32_failure q

def Reverse16Reasonable : Prop :=
  ∀ render a b n r,
    ReasonableFl a → ReasonableFl b → ReasonableJInt n →
    make .f16 render a b n = .ok r → a.isfinite = true → b.isfinite = true →
    ∀ i : I64, ReasonableJInt i → 1 ≤ i.val → i.val ≤ n.val →
      sameValue .f16 ((reverse .f16 render r).bind (fun s => get .f16 s i))
        (get .f16 r (n - i + int 1)) = true

theorem Reverse16Reasonable_weaken : Reverse16 → Reverse16Reasonable := by
  intro h render a b n r _ _ _ hm ha hb i _ hlo hhi
  apply h render a b n r hm ha hb i hlo hhi

theorem Reverse16Reasonable_refuted : ¬ Reverse16Reasonable := by
  intro h
  have q := h (fun _ => "") rReverse16.start rReverse16.stop rReverse16.len rReverse16
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (int 2) (by decide +kernel) (by decide) (by decide)
  exact reasonable_reverse16_failure q

def Slice64Reasonable : Prop :=
  ∀ render a b n r,
    ReasonableFl a → ReasonableFl b → ReasonableJInt n →
    make .f64 render a b n = .ok r → a.isfinite = true → b.isfinite = true →
    ∀ lo hi i : I64,
      ReasonableJInt lo → ReasonableJInt hi → ReasonableJInt i →
      1 ≤ lo.val → lo.val ≤ hi.val → hi.val ≤ n.val →
      1 ≤ i.val → i.val ≤ hi.val - lo.val + 1 →
      sameValue .f64
        ((slice .f64 render r ⟨lo, hi⟩).bind (fun s => get .f64 s i))
        (get .f64 r (lo + i - int 1)) = true

theorem Slice64Reasonable_weaken : Slice64 → Slice64Reasonable := by
  intro h render a b n r _ _ _ hm ha hb lo hi i _ _ _ hlo hle hhi hi1 hin
  apply h render a b n r hm ha hb lo hi i hlo hle hhi hi1 hin

theorem Slice64Reasonable_refuted : ¬ Slice64Reasonable := by
  intro h
  have q := h (fun _ => "") rSlice64.start rSlice64.stop rSlice64.len rSlice64
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (int 2) (int 5) (int 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact reasonable_slice64_failure q

def Slice32Reasonable : Prop :=
  ∀ render a b n r,
    ReasonableFl a → ReasonableFl b → ReasonableJInt n →
    make .f32 render a b n = .ok r → a.isfinite = true → b.isfinite = true →
    ∀ lo hi i : I64,
      ReasonableJInt lo → ReasonableJInt hi → ReasonableJInt i →
      1 ≤ lo.val → lo.val ≤ hi.val → hi.val ≤ n.val →
      1 ≤ i.val → i.val ≤ hi.val - lo.val + 1 →
      sameValue .f32
        ((slice .f32 render r ⟨lo, hi⟩).bind (fun s => get .f32 s i))
        (get .f32 r (lo + i - int 1)) = true

theorem Slice32Reasonable_weaken : Slice32 → Slice32Reasonable := by
  intro h render a b n r _ _ _ hm ha hb lo hi i _ _ _ hlo hle hhi hi1 hin
  apply h render a b n r hm ha hb lo hi i hlo hle hhi hi1 hin

theorem Slice32Reasonable_refuted : ¬ Slice32Reasonable := by
  intro h
  have q := h (fun _ => "") rSlice32.start rSlice32.stop rSlice32.len rSlice32
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (int 1) (int 4) (int 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact reasonable_slice32_failure q

def Slice16Reasonable : Prop :=
  ∀ render a b n r,
    ReasonableFl a → ReasonableFl b → ReasonableJInt n →
    make .f16 render a b n = .ok r → a.isfinite = true → b.isfinite = true →
    ∀ lo hi i : I64,
      ReasonableJInt lo → ReasonableJInt hi → ReasonableJInt i →
      1 ≤ lo.val → lo.val ≤ hi.val → hi.val ≤ n.val →
      1 ≤ i.val → i.val ≤ hi.val - lo.val + 1 →
      sameValue .f16
        ((slice .f16 render r ⟨lo, hi⟩).bind (fun s => get .f16 s i))
        (get .f16 r (lo + i - int 1)) = true

theorem Slice16Reasonable_weaken : Slice16 → Slice16Reasonable := by
  intro h render a b n r _ _ _ hm ha hb lo hi i _ _ _ hlo hle hhi hi1 hin
  apply h render a b n r hm ha hb lo hi i hlo hle hhi hi1 hin

theorem Slice16Reasonable_refuted : ¬ Slice16Reasonable := by
  intro h
  have q := h (fun _ => "") rSlice16.start rSlice16.stop rSlice16.len rSlice16
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (int 1) (int 4) (int 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact reasonable_slice16_failure q

def Rounding64Reasonable : Prop :=
  ∀ render a b n r,
    ReasonableFl a → ReasonableFl b → ReasonableJInt n →
    make .f64 render a b n = .ok r → a.isfinite = true → b.isfinite = true →
    ∀ i : I64, ReasonableJInt i → 1 ≤ i.val → i.val ≤ n.val →
      sameValue .f64 (get .f64 r i) (.ok (roundedAffine .f64 r i)) = true

theorem Rounding64Reasonable_weaken : Rounding64 → Rounding64Reasonable := by
  intro h render a b n r _ _ _ hm ha hb i _ hlo hhi
  apply h render a b n r hm ha hb i hlo hhi

theorem Rounding64Reasonable_refuted : ¬ Rounding64Reasonable := by
  intro h
  have q := h (fun _ => "") rRound64.start rRound64.stop rRound64.len rRound64
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (int 2) (by decide +kernel) (by decide) (by decide)
  exact reasonable_rounding64_failure q

def Rounding32Reasonable : Prop :=
  ∀ render a b n r,
    ReasonableFl a → ReasonableFl b → ReasonableJInt n →
    make .f32 render a b n = .ok r → a.isfinite = true → b.isfinite = true →
    ∀ i : I64, ReasonableJInt i → 1 ≤ i.val → i.val ≤ n.val →
      sameValue .f32 (get .f32 r i) (.ok (roundedAffine .f32 r i)) = true

theorem Rounding32Reasonable_weaken : Rounding32 → Rounding32Reasonable := by
  intro h render a b n r _ _ _ hm ha hb i _ hlo hhi
  apply h render a b n r hm ha hb i hlo hhi

theorem Rounding32Reasonable_refuted : ¬ Rounding32Reasonable := by
  intro h
  have q := h (fun _ => "") rRound32.start rRound32.stop rRound32.len rRound32
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (int 3) (by decide +kernel) (by decide) (by decide)
  exact reasonable_rounding32_failure q

def Rounding16Reasonable : Prop :=
  ∀ render a b n r,
    ReasonableFl a → ReasonableFl b → ReasonableJInt n →
    make .f16 render a b n = .ok r → a.isfinite = true → b.isfinite = true →
    ∀ i : I64, ReasonableJInt i → 1 ≤ i.val → i.val ≤ n.val →
      sameValue .f16 (get .f16 r i) (.ok (roundedAffine .f16 r i)) = true

theorem Rounding16Reasonable_weaken : Rounding16 → Rounding16Reasonable := by
  intro h render a b n r _ _ _ hm ha hb i _ hlo hhi
  apply h render a b n r hm ha hb i hlo hhi

theorem Rounding16Reasonable_refuted : ¬ Rounding16Reasonable := by
  intro h
  have q := h (fun _ => "") rRound16.start rRound16.stop rRound16.len rRound16
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (int 2) (by decide +kernel) (by decide) (by decide)
  exact reasonable_rounding16_failure q

def Membership64Reasonable : Prop :=
  ∀ render a b n r,
    ReasonableFl a → ReasonableFl b → ReasonableJInt n →
    make .f64 render a b n = .ok r → a.isfinite = true → b.isfinite = true →
    ∀ i : I64, ReasonableJInt i → 1 ≤ i.val → i.val ≤ n.val →
      ((get .f64 r i).bind (fun x => contains .f64 x r)) = .ok true

theorem Membership64Reasonable_weaken : Membership64 → Membership64Reasonable := by
  intro h render a b n r _ _ _ hm ha hb i _ hlo hhi
  apply h render a b n r hm ha hb i hlo hhi

theorem Membership64Reasonable_refuted : ¬ Membership64Reasonable := by
  intro h
  have q := h (fun _ => "") rConstant64.start rConstant64.stop rConstant64.len rConstant64
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (int 2) (by decide +kernel) (by decide) (by decide)
  exact reasonable_membership64_failure q

def Membership32Reasonable : Prop :=
  ∀ render a b n r,
    ReasonableFl a → ReasonableFl b → ReasonableJInt n →
    make .f32 render a b n = .ok r → a.isfinite = true → b.isfinite = true →
    ∀ i : I64, ReasonableJInt i → 1 ≤ i.val → i.val ≤ n.val →
      ((get .f32 r i).bind (fun x => contains .f32 x r)) = .ok true

theorem Membership32Reasonable_weaken : Membership32 → Membership32Reasonable := by
  intro h render a b n r _ _ _ hm ha hb i _ hlo hhi
  apply h render a b n r hm ha hb i hlo hhi

theorem Membership32Reasonable_refuted : ¬ Membership32Reasonable := by
  intro h
  have q := h (fun _ => "") rMembership32.start rMembership32.stop rMembership32.len rMembership32
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (int 1000000000) (by decide +kernel) (by decide) (by decide)
  exact reasonable_membership32_failure q

def Membership16Reasonable : Prop :=
  ∀ render a b n r,
    ReasonableFl a → ReasonableFl b → ReasonableJInt n →
    make .f16 render a b n = .ok r → a.isfinite = true → b.isfinite = true →
    ∀ i : I64, ReasonableJInt i → 1 ≤ i.val → i.val ≤ n.val →
      ((get .f16 r i).bind (fun x => contains .f16 x r)) = .ok true

theorem Membership16Reasonable_weaken : Membership16 → Membership16Reasonable := by
  intro h render a b n r _ _ _ hm ha hb i _ hlo hhi
  apply h render a b n r hm ha hb i hlo hhi

theorem Membership16Reasonable_refuted : ¬ Membership16Reasonable := by
  intro h
  have q := h (fun _ => "") rMembership16.start rMembership16.stop rMembership16.len rMembership16
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (int 1000) (by decide +kernel) (by decide) (by decide)
  exact reasonable_membership16_failure q

def Constant64Reasonable : Prop :=
  ∀ render a n r,
    ReasonableFl a → ReasonableJInt n →
    make .f64 render a a n = .ok r → a.isfinite = true →
    ∀ i : I64, ReasonableJInt i → 1 ≤ i.val → i.val ≤ n.val →
      sameValue .f64 (get .f64 r i) (.ok a) = true

theorem Constant64Reasonable_weaken : Constant64 → Constant64Reasonable := by
  intro h render a n r _ _ hm ha i _ hlo hhi
  apply h render a n r hm ha i hlo hhi

theorem Constant64Reasonable_refuted : ¬ Constant64Reasonable := by
  intro h
  have q := h (fun _ => "") rConstant64.start rConstant64.len rConstant64
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (int 2) (by decide +kernel) (by decide) (by decide)
  exact reasonable_constant64_failure q

def Add64Reasonable : Prop :=
  ∀ S left render renderOut a b n r x,
    ReasonableFl a → ReasonableFl b → ReasonableJInt n → ReasonableFl x →
    make .f64 render a b n = .ok r → a.isfinite = true → b.isfinite = true →
    x.isfinite = true →
    ∀ i : I64, ReasonableJInt i → 1 ≤ i.val → i.val ≤ n.val →
      sameValue (promoted .f64 S)
        ((scalarRange .f64 S .add left renderOut r x).bind
          (fun s => get (promoted .f64 S) s i))
        ((get .f64 r i).map (fun v => scalarValue .f64 S .add left v x)) = true

theorem Add64Reasonable_weaken : Add64 → Add64Reasonable := by
  intro h S left render renderOut a b n r x _ _ _ _ hm ha hb hx i _ hlo hhi
  apply h S left render renderOut a b n r x hm ha hb hx i hlo hhi

theorem Add64Reasonable_refuted : ¬ Add64Reasonable := by
  intro h
  have q := h .f64 false (fun _ => "") (fun _ => "")
    (rScalar .f64 4).start (rScalar .f64 4).stop (int 4) (rScalar .f64 4) (rationalInput .f64 1 10)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (int 2) (by decide +kernel) (by decide) (by decide)
  exact reasonable_add64_failure q

def Sub64Reasonable : Prop :=
  ∀ S left render renderOut a b n r x,
    ReasonableFl a → ReasonableFl b → ReasonableJInt n → ReasonableFl x →
    make .f64 render a b n = .ok r → a.isfinite = true → b.isfinite = true →
    x.isfinite = true →
    ∀ i : I64, ReasonableJInt i → 1 ≤ i.val → i.val ≤ n.val →
      sameValue (promoted .f64 S)
        ((scalarRange .f64 S .sub left renderOut r x).bind
          (fun s => get (promoted .f64 S) s i))
        ((get .f64 r i).map (fun v => scalarValue .f64 S .sub left v x)) = true

theorem Sub64Reasonable_weaken : Sub64 → Sub64Reasonable := by
  intro h S left render renderOut a b n r x _ _ _ _ hm ha hb hx i _ hlo hhi
  apply h S left render renderOut a b n r x hm ha hb hx i hlo hhi

theorem Sub64Reasonable_refuted : ¬ Sub64Reasonable := by
  intro h
  have q := h .f64 false (fun _ => "") (fun _ => "")
    (rScalar .f64 4).start (rScalar .f64 4).stop (int 4) (rScalar .f64 4) (rationalInput .f64 3 10)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (int 3) (by decide +kernel) (by decide) (by decide)
  exact reasonable_sub64_failure q

def Mul64Reasonable : Prop :=
  ∀ S left render renderOut a b n r x,
    ReasonableFl a → ReasonableFl b → ReasonableJInt n → ReasonableFl x →
    make .f64 render a b n = .ok r → a.isfinite = true → b.isfinite = true →
    x.isfinite = true →
    ∀ i : I64, ReasonableJInt i → 1 ≤ i.val → i.val ≤ n.val →
      sameValue (promoted .f64 S)
        ((scalarRange .f64 S .mul left renderOut r x).bind
          (fun s => get (promoted .f64 S) s i))
        ((get .f64 r i).map (fun v => scalarValue .f64 S .mul left v x)) = true

theorem Mul64Reasonable_weaken : Mul64 → Mul64Reasonable := by
  intro h S left render renderOut a b n r x _ _ _ _ hm ha hb hx i _ hlo hhi
  apply h S left render renderOut a b n r x hm ha hb hx i hlo hhi

theorem Mul64Reasonable_refuted : ¬ Mul64Reasonable := by
  intro h
  have q := h .f64 false (fun _ => "") (fun _ => "")
    (rScalar .f64 4).start (rScalar .f64 4).stop (int 4) (rScalar .f64 4) (rationalInput .f64 1 10)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (int 2) (by decide +kernel) (by decide) (by decide)
  exact reasonable_mul64_failure q

def Add32Reasonable : Prop :=
  ∀ S left render renderOut a b n r x,
    ReasonableFl a → ReasonableFl b → ReasonableJInt n → ReasonableFl x →
    make .f32 render a b n = .ok r → a.isfinite = true → b.isfinite = true →
    x.isfinite = true →
    ∀ i : I64, ReasonableJInt i → 1 ≤ i.val → i.val ≤ n.val →
      sameValue (promoted .f32 S)
        ((scalarRange .f32 S .add left renderOut r x).bind
          (fun s => get (promoted .f32 S) s i))
        ((get .f32 r i).map (fun v => scalarValue .f32 S .add left v x)) = true

theorem Add32Reasonable_weaken : Add32 → Add32Reasonable := by
  intro h S left render renderOut a b n r x _ _ _ _ hm ha hb hx i _ hlo hhi
  apply h S left render renderOut a b n r x hm ha hb hx i hlo hhi

theorem Add32Reasonable_refuted : ¬ Add32Reasonable := by
  intro h
  have q := h .f32 false (fun _ => "") (fun _ => "")
    (rScalar .f32 3).start (rScalar .f32 3).stop (int 3) (rScalar .f32 3) (rationalInput .f32 1 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (int 2) (by decide +kernel) (by decide) (by decide)
  exact reasonable_add32_failure q

def Sub32Reasonable : Prop :=
  ∀ S left render renderOut a b n r x,
    ReasonableFl a → ReasonableFl b → ReasonableJInt n → ReasonableFl x →
    make .f32 render a b n = .ok r → a.isfinite = true → b.isfinite = true →
    x.isfinite = true →
    ∀ i : I64, ReasonableJInt i → 1 ≤ i.val → i.val ≤ n.val →
      sameValue (promoted .f32 S)
        ((scalarRange .f32 S .sub left renderOut r x).bind
          (fun s => get (promoted .f32 S) s i))
        ((get .f32 r i).map (fun v => scalarValue .f32 S .sub left v x)) = true

theorem Sub32Reasonable_weaken : Sub32 → Sub32Reasonable := by
  intro h S left render renderOut a b n r x _ _ _ _ hm ha hb hx i _ hlo hhi
  apply h S left render renderOut a b n r x hm ha hb hx i hlo hhi

theorem Sub32Reasonable_refuted : ¬ Sub32Reasonable := by
  intro h
  have q := h .f32 false (fun _ => "") (fun _ => "")
    (rScalar .f32 3).start (rScalar .f32 3).stop (int 3) (rScalar .f32 3) (rationalInput .f32 1 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (int 2) (by decide +kernel) (by decide) (by decide)
  exact reasonable_sub32_failure q

def Mul32Reasonable : Prop :=
  ∀ S left render renderOut a b n r x,
    ReasonableFl a → ReasonableFl b → ReasonableJInt n → ReasonableFl x →
    make .f32 render a b n = .ok r → a.isfinite = true → b.isfinite = true →
    x.isfinite = true →
    ∀ i : I64, ReasonableJInt i → 1 ≤ i.val → i.val ≤ n.val →
      sameValue (promoted .f32 S)
        ((scalarRange .f32 S .mul left renderOut r x).bind
          (fun s => get (promoted .f32 S) s i))
        ((get .f32 r i).map (fun v => scalarValue .f32 S .mul left v x)) = true

theorem Mul32Reasonable_weaken : Mul32 → Mul32Reasonable := by
  intro h S left render renderOut a b n r x _ _ _ _ hm ha hb hx i _ hlo hhi
  apply h S left render renderOut a b n r x hm ha hb hx i hlo hhi

theorem Mul32Reasonable_refuted : ¬ Mul32Reasonable := by
  intro h
  have q := h .f32 false (fun _ => "") (fun _ => "")
    (rScalar .f32 4).start (rScalar .f32 4).stop (int 4) (rScalar .f32 4) (rationalInput .f32 1 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (int 2) (by decide +kernel) (by decide) (by decide)
  exact reasonable_mul32_failure q

def Add16Reasonable : Prop :=
  ∀ S left render renderOut a b n r x,
    ReasonableFl a → ReasonableFl b → ReasonableJInt n → ReasonableFl x →
    make .f16 render a b n = .ok r → a.isfinite = true → b.isfinite = true →
    x.isfinite = true →
    ∀ i : I64, ReasonableJInt i → 1 ≤ i.val → i.val ≤ n.val →
      sameValue (promoted .f16 S)
        ((scalarRange .f16 S .add left renderOut r x).bind
          (fun s => get (promoted .f16 S) s i))
        ((get .f16 r i).map (fun v => scalarValue .f16 S .add left v x)) = true

theorem Add16Reasonable_weaken : Add16 → Add16Reasonable := by
  intro h S left render renderOut a b n r x _ _ _ _ hm ha hb hx i _ hlo hhi
  apply h S left render renderOut a b n r x hm ha hb hx i hlo hhi

theorem Add16Reasonable_refuted : ¬ Add16Reasonable := by
  intro h
  have q := h .f16 false (fun _ => "") (fun _ => "")
    (rScalar .f16 4).start (rScalar .f16 4).stop (int 4) (rScalar .f16 4) (rationalInput .f16 3 10)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (int 2) (by decide +kernel) (by decide) (by decide)
  exact reasonable_add16_failure q

def Sub16Reasonable : Prop :=
  ∀ S left render renderOut a b n r x,
    ReasonableFl a → ReasonableFl b → ReasonableJInt n → ReasonableFl x →
    make .f16 render a b n = .ok r → a.isfinite = true → b.isfinite = true →
    x.isfinite = true →
    ∀ i : I64, ReasonableJInt i → 1 ≤ i.val → i.val ≤ n.val →
      sameValue (promoted .f16 S)
        ((scalarRange .f16 S .sub left renderOut r x).bind
          (fun s => get (promoted .f16 S) s i))
        ((get .f16 r i).map (fun v => scalarValue .f16 S .sub left v x)) = true

theorem Sub16Reasonable_weaken : Sub16 → Sub16Reasonable := by
  intro h S left render renderOut a b n r x _ _ _ _ hm ha hb hx i _ hlo hhi
  apply h S left render renderOut a b n r x hm ha hb hx i hlo hhi

theorem Sub16Reasonable_refuted : ¬ Sub16Reasonable := by
  intro h
  have q := h .f16 false (fun _ => "") (fun _ => "")
    (rScalar .f16 5).start (rScalar .f16 5).stop (int 5) (rScalar .f16 5) (rationalInput .f16 1 10)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (int 4) (by decide +kernel) (by decide) (by decide)
  exact reasonable_sub16_failure q

def Mul16Reasonable : Prop :=
  ∀ S left render renderOut a b n r x,
    ReasonableFl a → ReasonableFl b → ReasonableJInt n → ReasonableFl x →
    make .f16 render a b n = .ok r → a.isfinite = true → b.isfinite = true →
    x.isfinite = true →
    ∀ i : I64, ReasonableJInt i → 1 ≤ i.val → i.val ≤ n.val →
      sameValue (promoted .f16 S)
        ((scalarRange .f16 S .mul left renderOut r x).bind
          (fun s => get (promoted .f16 S) s i))
        ((get .f16 r i).map (fun v => scalarValue .f16 S .mul left v x)) = true

theorem Mul16Reasonable_weaken : Mul16 → Mul16Reasonable := by
  intro h S left render renderOut a b n r x _ _ _ _ hm ha hb hx i _ hlo hhi
  apply h S left render renderOut a b n r x hm ha hb hx i hlo hhi

theorem Mul16Reasonable_refuted : ¬ Mul16Reasonable := by
  intro h
  have q := h .f16 false (fun _ => "") (fun _ => "")
    (rScalar .f16 5).start (rScalar .f16 5).stop (int 5) (rScalar .f16 5) (rationalInput .f16 1 10)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (int 4) (by decide +kernel) (by decide) (by decide)
  exact reasonable_mul16_failure q



/-- Complete registry for this module; diagnostic rounding candidates are labeled as such. -/
def entries : List JuliaLean.Registry.Entry := [
  { id := "gaps-lin-constructor-metadata", juliaFile := "base/range.jl",
    juliaFns := ["LinRange", "first", "last", "length"],
    statement := "Every successful IEEE LinRange construction preserves the specified first endpoint, last endpoint and Int64 length.",
    source := "base/range.jl:555-558,597-609,808,870,879",
    status := .proven, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.ConstructorMetadata,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.constructor_metadata,
    notes := "All IEEE bit patterns, including nonfinite endpoints, and every Int64 length are quantified; successful construction is the precondition." },
  { id := "gaps-lin-reverse-metadata", juliaFile := "base/range.jl",
    juliaFns := ["reverse", "first", "last", "length"],
    statement := "Every successful LinRange reverse preserves length and swaps the endpoint accessors.",
    source := "base/range.jl:1453; container reversal invariant",
    status := .proven, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.ReverseMetadata,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.reverse_metadata },
  { id := "gaps-lin-reverse-involution", juliaFile := "base/range.jl",
    juliaFns := ["LinRange", "reverse"],
    statement := "Reversing an IEEE LinRange constructed successfully twice returns the entire original range representation.",
    source := "base/range.jl:597-609,1453; reverse involution invariant",
    status := .proven, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.ReverseInvolution,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.reverse_involution,
    notes := "Unlike value permutation, this holds exactly because constructors deterministically preserve or reconstruct the same stored fields." },
  { id := "gaps-lin-scalar-length", juliaFile := "base/broadcast.jl",
    juliaFns := ["broadcasted(+)", "broadcasted(-)", "broadcasted(*)", "length"],
    statement := "Successful scalar broadcasts +, -, and * preserve LinRange length for all nine IEEE element/scalar type pairs and either operand order.",
    source := "base/broadcast.jl:1196-1197,1210-1211,1218,1225",
    status := .proven, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.ScalarLength,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.scalar_length },
  { id := "gaps-lin-empty-collect", juliaFile := "base/range.jl",
    juliaFns := ["LinRange", "collect", "iterate"],
    statement := "The supplied iterator-value projection of a zero-length IEEE LinRange returns the empty list, for arbitrary endpoints.",
    source := "base/range.jl:555-558,928-933,1434-1443",
    status := .proven, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.EmptyCollection,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.empty_collection,
    notes := "Proves the collectIter value projection. Refinement to Julia's Array allocation and store loop is not proved." },
  { id := "gaps-lin-singleton-collect", juliaFile := "base/range.jl",
    juliaFns := ["LinRange", "collect", "getindex", "iterate"],
    statement := "The supplied iterator-value projection of a successfully constructed singleton IEEE LinRange returns precisely its sole indexed value.",
    source := "base/range.jl:555-558,928-933,1434-1443",
    status := .proven, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.SingletonCollection,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.singleton_collection,
    notes := "Proves the collectIter value projection. Refinement to Julia's Array allocation and store loop is not proved." },
  { id := "gaps-lin-indexed-endpoints", juliaFile := "base/range.jl",
    juliaFns := ["LinRange", "getindex"],
    statement := "For a nonempty successfully constructed LinRange with finite IEEE endpoints, indices 1 and length return numerically the supplied endpoints.",
    source := "base/range.jl:555-558,870,879,990-996; endpoint/index agreement invariant",
    status := .proven, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.IndexedEndpoints,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.indexed_endpoints,
    rprop := some ``IndexedEndpointsReasonable, rweaken := some ``IndexedEndpointsReasonable_weaken,
    rstatus := .proven, rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.indexed_endpoints_reasonable,
    notes := "Proved across all three IEEE formats (Float16/Float32/Float64) and all positive Int64 lengths. For n=1, make requires a == b and index 1 evaluates lerpi(0,1,a,b); for n>=2, r.lendiv = n-1 >= 1, Float64(r.lendiv) is positive and finite so 0/Float64(d) = +0.0 and Float64(d)/Float64(d) = 1.0, and widening/narrowing round-trips finite endpoints up to signed zero." },
  { id := "gaps-lin-collect-consistency", juliaFile := "base/range.jl",
    juliaFns := ["collect", "length", "getindex", "iterate"],
    statement := "The successful iterator-value projection of a valid IEEE LinRange has the requested length and agrees with scalar indexing at every list position.",
    source := "base/range.jl:555-558,928-933,1434-1443; collection invariant",
    status := .proven, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.CollectConsistent,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.collect_consistent,
    notes := "Covers the successful iterator-value projection. The Array allocation/store loop is separate." },
  { id := "gaps-lin-slice-length", juliaFile := "base/range.jl",
    juliaFns := ["getindex(LinRange,UnitRange)", "length"],
    statement := "A successful unit-index slice has cardinality max(0, hi-lo+1), including normalized empty UnitRange indices.",
    source := "base/range.jl:794-804,1110-1134; indexing cardinality invariant",
    status := .proven, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.SliceLength,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.slice_length,
    notes := "slice_shape extracts the successful bounds check and stored count. indexLength_cardinality proves the normalized wrapping count agrees with max(0,hi-lo+1); the slice bounds imply representability without an added hypothesis." },
  { id := "gaps-lin-reverse-f64", juliaFile := "base/range.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Reverse64Reasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Reverse64Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Reverse64Reasonable_refuted,
    juliaFns := ["reverse", "getindex"],
    statement := "Reverse preserves the indexed values in reverse order for every finite Float64 LinRange.",
    source := "base/range.jl:1453,990-996; reverse permutation invariant",
    status := .refuted, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Reverse64,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.reverse64_refuted, refutationEvidence := .runtime, issue := "not searched",
    notes := "reverse(LinRange(0.0,0.1,4))[2] = 0.06666666666666668 while r[3] = 0.06666666666666667. Julia 1.13.2: REPRODUCED. Julia 1.15.0-DEV.603: REPRODUCED for this exact witness. The proof targets f755f49; later nightly lerpi has changed." },
  { id := "gaps-lin-reverse-f32", juliaFile := "base/range.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Reverse32Reasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Reverse32Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Reverse32Reasonable_refuted,
    juliaFns := ["reverse", "getindex"],
    statement := "Reverse preserves the indexed values in reverse order for every finite Float32 LinRange.",
    source := "base/range.jl:1453,990-996; reverse permutation invariant",
    status := .refuted, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Reverse32,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.reverse32_refuted, refutationEvidence := .runtime, issue := "not searched",
    notes := "For r=LinRange{Float32}(0.1,-1,4), reverse(r)[3] is -0.26666668f0 while r[2] is -0.26666665f0. Julia 1.13.2: REPRODUCED. Julia 1.15.0-DEV.603: NOT_REPRODUCED for this exact witness. The proof targets f755f49; later nightly lerpi has changed." },
  { id := "gaps-lin-reverse-f16", juliaFile := "base/range.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Reverse16Reasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Reverse16Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Reverse16Reasonable_refuted,
    juliaFns := ["reverse", "getindex"],
    statement := "Reverse preserves the indexed values in reverse order for every finite Float16 LinRange.",
    source := "base/range.jl:1453,990-996; reverse permutation invariant",
    status := .refuted, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Reverse16,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.reverse16_refuted, refutationEvidence := .runtime, issue := "not searched",
    notes := "For r=LinRange{Float16}(0.3,-1,4), reverse(r)[2] is -0.56689453125 while r[3] is -0.56640625. Julia 1.13.2: REPRODUCED. Julia 1.15.0-DEV.603: NOT_REPRODUCED for this exact witness. The proof targets f755f49; later nightly lerpi has changed." },
  { id := "gaps-lin-slice-f64", juliaFile := "base/range.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Slice64Reasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Slice64Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Slice64Reasonable_refuted,
    juliaFns := ["getindex(LinRange,UnitRange)", "getindex"],
    statement := "Every valid nonempty unit-index slice preserves each selected value of every finite Float64 LinRange.",
    source := "base/range.jl:1110-1134,990-996; selected-index agreement invariant",
    status := .refuted, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Slice64,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.slice64_refuted, refutationEvidence := .runtime, issue := "not searched",
    notes := "For r=LinRange(0.0,0.1,5), r[2:5][3] is 0.075 while r[4] is 0.07500000000000001. Julia 1.13.2: REPRODUCED. Julia 1.15.0-DEV.603: NOT_REPRODUCED for this exact witness. The proof targets f755f49; later nightly lerpi has changed." },
  { id := "gaps-lin-slice-f32", juliaFile := "base/range.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Slice32Reasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Slice32Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Slice32Reasonable_refuted,
    juliaFns := ["getindex(LinRange,UnitRange)", "getindex"],
    statement := "Every valid nonempty unit-index slice preserves each selected value of every finite Float32 LinRange.",
    source := "base/range.jl:1110-1134,990-996; selected-index agreement invariant",
    status := .refuted, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Slice32,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.slice32_refuted, refutationEvidence := .runtime, issue := "not searched",
    notes := "For r=LinRange{Float32}(0,0.1,6), r[1:4][2] is 0.020000001f0 while r[2] is 0.02f0. Julia 1.13.2: REPRODUCED. Julia 1.15.0-DEV.603: REPRODUCED for this exact witness. The proof targets f755f49; later nightly lerpi has changed." },
  { id := "gaps-lin-slice-f16", juliaFile := "base/range.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Slice16Reasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Slice16Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Slice16Reasonable_refuted,
    juliaFns := ["getindex(LinRange,UnitRange)", "getindex"],
    statement := "Every valid nonempty unit-index slice preserves each selected value of every finite Float16 LinRange.",
    source := "base/range.jl:1110-1134,990-996; selected-index agreement invariant",
    status := .refuted, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Slice16,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.slice16_refuted, refutationEvidence := .runtime, issue := "not searched",
    notes := "For r=LinRange{Float16}(0,0.1,5), r[1:4][2] is 0.0249786376953125 while r[2] is 0.024993896484375. Julia 1.13.2: REPRODUCED. Julia 1.15.0-DEV.603: REPRODUCED for this exact witness. The proof targets f755f49; later nightly lerpi has changed." },
  { id := "gaps-lin-rounding-f64", juliaFile := "base/range.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Rounding64Reasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Rounding64Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Rounding64Reasonable_refuted,
    juliaFns := ["lerpi", "getindex"],
    statement := "Diagnostic stronger candidate: every indexed Float64 LinRange value is correctly rounded from exact interpolation of the stored binary endpoints.",
    source := "Diagnostic. base/range.jl:571-588 expressly disclaims floating-error correction; no quantitative tolerance is documented.",
    status := .refuted, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Rounding64,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.rounding64_refuted, refutationEvidence := .runtime, issue := "not searched",
    notes := "LinRange(0.0,0.1,6)[2] is 0.020000000000000004; the correctly rounded exact binary-endpoint affine value is 0.02. Julia 1.13.2: REPRODUCED. Julia 1.15.0-DEV.603: REPRODUCED for this exact witness. The proof targets f755f49; later nightly lerpi has changed. This refutes a stronger candidate, not an explicit LinRange rounding promise." },
  { id := "gaps-lin-rounding-f32", juliaFile := "base/range.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Rounding32Reasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Rounding32Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Rounding32Reasonable_refuted,
    juliaFns := ["lerpi", "getindex"],
    statement := "Diagnostic stronger candidate: every indexed Float32 LinRange value is correctly rounded from exact interpolation of the stored binary endpoints.",
    source := "Diagnostic. base/range.jl:571-588 expressly disclaims floating-error correction; no quantitative tolerance is documented.",
    status := .refuted, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Rounding32,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.rounding32_refuted, refutationEvidence := .runtime, issue := "not searched",
    notes := "LinRange{Float32}(1,-0.1,4)[3] rounds above the exact midpoint 17895697/67108864, whose nearest-even value is the lower Float32. Julia 1.13.2: REPRODUCED. Julia 1.15.0-DEV.603: NOT_REPRODUCED for this exact witness. The proof targets f755f49; later nightly lerpi has changed. This refutes a stronger candidate, not an explicit LinRange rounding promise." },
  { id := "gaps-lin-rounding-f16", juliaFile := "base/range.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Rounding16Reasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Rounding16Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Rounding16Reasonable_refuted,
    juliaFns := ["lerpi", "getindex"],
    statement := "Diagnostic stronger candidate: every indexed Float16 LinRange value is correctly rounded from exact interpolation of the stored binary endpoints.",
    source := "Diagnostic. base/range.jl:571-588 expressly disclaims floating-error correction; no quantitative tolerance is documented.",
    status := .refuted, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Rounding16,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.rounding16_refuted, refutationEvidence := .runtime, issue := "not searched",
    notes := "LinRange{Float16}(1,-0.3,4)[2] rounds above the exact midpoint 2321/4096, whose nearest-even value is the lower Float16. Julia 1.13.2: REPRODUCED. Julia 1.15.0-DEV.603: NOT_REPRODUCED for this exact witness. The proof targets f755f49; later nightly lerpi has changed. This refutes a stronger candidate, not an explicit LinRange rounding promise." },
  { id := "gaps-lin-membership-f64", juliaFile := "base/range.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Membership64Reasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Membership64Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Membership64Reasonable_refuted,
    juliaFns := ["in", "getindex"],
    statement := "Every indexed value of every finite Float64 LinRange is reported present by in.",
    source := "base/range.jl:1475-1484,990-996; membership/indexing agreement invariant",
    status := .refuted, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Membership64,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.membership64_refuted, refutationEvidence := .runtime, issue := "not searched",
    notes := "For r=LinRange(0.1,0.1,6), r[2] is 0.10000000000000002 and r[2] in r is false. Julia 1.13.2: REPRODUCED. Julia 1.15.0-DEV.603: NOT_REPRODUCED for this exact witness. The proof targets f755f49; later nightly lerpi has changed." },
  { id := "gaps-lin-membership-f32", juliaFile := "base/range.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Membership32Reasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Membership32Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Membership32Reasonable_refuted,
    juliaFns := ["in", "getindex"],
    statement := "Every indexed value of every finite Float32 LinRange is reported present by in.",
    source := "base/range.jl:1475-1484,990-996; membership/indexing agreement invariant",
    status := .refuted, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Membership32,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.membership32_refuted, refutationEvidence := .runtime, issue := "not searched",
    notes := "For r=LinRange{Float32}(0,0.1,1000000000), r[end] in r is false: membership reconstructs index 1000000001. Julia 1.13.2: REPRODUCED. Julia 1.15.0-DEV.603: REPRODUCED for this exact witness. The proof targets f755f49; later nightly lerpi has changed." },
  { id := "gaps-lin-membership-f16", juliaFile := "base/range.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Membership16Reasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Membership16Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Membership16Reasonable_refuted,
    juliaFns := ["in", "getindex"],
    statement := "Every indexed value of every finite Float16 LinRange is reported present by in.",
    source := "base/range.jl:1475-1484,990-996; membership/indexing agreement invariant",
    status := .refuted, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Membership16,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.membership16_refuted, refutationEvidence := .runtime, issue := "not searched",
    notes := "For r=LinRange{Float16}(0,1,1000), r[end] in r is false: membership reconstructs index 999. Julia 1.13.2: REPRODUCED. Julia 1.15.0-DEV.603: REPRODUCED for this exact witness. The proof targets f755f49; later nightly lerpi has changed." },
  { id := "gaps-lin-constant-f64", juliaFile := "base/range.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Constant64Reasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Constant64Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Constant64Reasonable_refuted,
    juliaFns := ["LinRange", "getindex"],
    statement := "A Float64 LinRange with equal finite endpoints has that same numerical value at every valid index.",
    source := "base/range.jl:555-558 (linearly spaced elements between start and stop),990-996",
    status := .refuted, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Constant64,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.constant64_refuted, refutationEvidence := .runtime, issue := "not searched",
    notes := "LinRange(0.1,0.1,6)[2] is 0.10000000000000002, differing from both equal endpoints. Julia 1.13.2: REPRODUCED. Julia 1.15.0-DEV.603: NOT_REPRODUCED for this exact witness. The proof targets f755f49; later nightly lerpi has changed." },
  { id := "gaps-lin-add-f64", juliaFile := "base/broadcast.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Add64Reasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Add64Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Add64Reasonable_refuted,
    juliaFns := ["broadcasted(+)", "getindex"],
    statement := "Scalar addition broadcasts on Float64 LinRange agree with per-element IEEE addition, for every IEEE scalar type and both operand orders.",
    source := "base/broadcast.jl:783-805 (elementwise semantics),1196-1197",
    status := .refuted, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Add64,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.add64_refuted, refutationEvidence := .runtime, issue := "not searched",
    notes := "For r=LinRange(0.0,0.1,4), (r .+ 0.1)[2] is 0.13333333333333336 while r[2]+0.1 is 0.13333333333333333. Julia 1.13.2: REPRODUCED. Julia 1.15.0-DEV.603: NOT_REPRODUCED for this exact witness. The proof targets f755f49; later nightly lerpi has changed." },
  { id := "gaps-lin-add-f32", juliaFile := "base/broadcast.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Add32Reasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Add32Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Add32Reasonable_refuted,
    juliaFns := ["broadcasted(+)", "getindex"],
    statement := "Scalar addition broadcasts on Float32 LinRange agree with per-element IEEE addition, for every IEEE scalar type and both operand orders.",
    source := "base/broadcast.jl:783-805 (elementwise semantics),1196-1197",
    status := .refuted, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Add32,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.add32_refuted, refutationEvidence := .runtime, issue := "not searched",
    notes := "For r=LinRange{Float32}(0,0.1,3) and c=Float32(1/3), (r .+ c)[2] is 0.38333333f0 while r[2]+c is 0.38333336f0. Julia 1.13.2: REPRODUCED. Julia 1.15.0-DEV.603: REPRODUCED for this exact witness. The proof targets f755f49; later nightly lerpi has changed." },
  { id := "gaps-lin-add-f16", juliaFile := "base/broadcast.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Add16Reasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Add16Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Add16Reasonable_refuted,
    juliaFns := ["broadcasted(+)", "getindex"],
    statement := "Scalar addition broadcasts on Float16 LinRange agree with per-element IEEE addition, for every IEEE scalar type and both operand orders.",
    source := "base/broadcast.jl:783-805 (elementwise semantics),1196-1197",
    status := .refuted, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Add16,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.add16_refuted, refutationEvidence := .runtime, issue := "not searched",
    notes := "For r=LinRange{Float16}(0,0.1,4) and c=Float16(0.3), (r .+ c)[2] has bits 0x3555 while r[2]+c has bits 0x3556. Julia 1.13.2: REPRODUCED. Julia 1.15.0-DEV.603: REPRODUCED for this exact witness. The proof targets f755f49; later nightly lerpi has changed." },
  { id := "gaps-lin-sub-f64", juliaFile := "base/broadcast.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Sub64Reasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Sub64Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Sub64Reasonable_refuted,
    juliaFns := ["broadcasted(-)", "getindex"],
    statement := "Scalar subtraction broadcasts on Float64 LinRange agree with per-element IEEE subtraction, for every IEEE scalar type and both operand orders.",
    source := "base/broadcast.jl:783-805 (elementwise semantics),1210-1211",
    status := .refuted, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Sub64,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.sub64_refuted, refutationEvidence := .runtime, issue := "not searched",
    notes := "For r=LinRange(0.0,0.1,4), (r .- 0.3)[3] is -0.2333333333333333 while r[3]-0.3 is -0.23333333333333334. Julia 1.13.2: REPRODUCED. Julia 1.15.0-DEV.603: NOT_REPRODUCED for this exact witness. The proof targets f755f49; later nightly lerpi has changed." },
  { id := "gaps-lin-sub-f32", juliaFile := "base/broadcast.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Sub32Reasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Sub32Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Sub32Reasonable_refuted,
    juliaFns := ["broadcasted(-)", "getindex"],
    statement := "Scalar subtraction broadcasts on Float32 LinRange agree with per-element IEEE subtraction, for every IEEE scalar type and both operand orders.",
    source := "base/broadcast.jl:783-805 (elementwise semantics),1210-1211",
    status := .refuted, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Sub32,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.sub32_refuted, refutationEvidence := .runtime, issue := "not searched",
    notes := "For r=LinRange{Float32}(0,0.1,3) and c=Float32(1/3), (r .- c)[2] is -0.28333336f0 while r[2]-c is -0.28333333f0. Julia 1.13.2: REPRODUCED. Julia 1.15.0-DEV.603: REPRODUCED for this exact witness. The proof targets f755f49; later nightly lerpi has changed." },
  { id := "gaps-lin-sub-f16", juliaFile := "base/broadcast.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Sub16Reasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Sub16Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Sub16Reasonable_refuted,
    juliaFns := ["broadcasted(-)", "getindex"],
    statement := "Scalar subtraction broadcasts on Float16 LinRange agree with per-element IEEE subtraction, for every IEEE scalar type and both operand orders.",
    source := "base/broadcast.jl:783-805 (elementwise semantics),1210-1211",
    status := .refuted, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Sub16,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.sub16_refuted, refutationEvidence := .runtime, issue := "not searched",
    notes := "For r=LinRange{Float16}(0,0.1,5) and c=Float16(0.1), (r .- c)[4] has bits 0xa666 while r[4]-c has bits 0xa668. Julia 1.13.2: REPRODUCED. Julia 1.15.0-DEV.603: REPRODUCED for this exact witness. The proof targets f755f49; later nightly lerpi has changed." },
  { id := "gaps-lin-mul-f64", juliaFile := "base/broadcast.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Mul64Reasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Mul64Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Mul64Reasonable_refuted,
    juliaFns := ["broadcasted(*)", "getindex"],
    statement := "Scalar multiplication broadcasts on Float64 LinRange agree with per-element IEEE multiplication, for every IEEE scalar type and both operand orders.",
    source := "base/broadcast.jl:783-805 (elementwise semantics),1218,1225",
    status := .refuted, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Mul64,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.mul64_refuted, refutationEvidence := .runtime, issue := "not searched",
    notes := "For r=LinRange(0.0,0.1,4), (r .* 0.1)[2] is 0.003333333333333334 while r[2]*0.1 is 0.0033333333333333335. Julia 1.13.2: REPRODUCED. Julia 1.15.0-DEV.603: REPRODUCED for this exact witness. The proof targets f755f49; later nightly lerpi has changed." },
  { id := "gaps-lin-mul-f32", juliaFile := "base/broadcast.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Mul32Reasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Mul32Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Mul32Reasonable_refuted,
    juliaFns := ["broadcasted(*)", "getindex"],
    statement := "Scalar multiplication broadcasts on Float32 LinRange agree with per-element IEEE multiplication, for every IEEE scalar type and both operand orders.",
    source := "base/broadcast.jl:783-805 (elementwise semantics),1218,1225",
    status := .refuted, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Mul32,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.mul32_refuted, refutationEvidence := .runtime, issue := "not searched",
    notes := "For r=LinRange{Float32}(0,0.1,4) and c=Float32(1/3), (r .* c)[2] is 0.011111111f0 while r[2]*c is 0.011111112f0. Julia 1.13.2: REPRODUCED. Julia 1.15.0-DEV.603: REPRODUCED for this exact witness. The proof targets f755f49; later nightly lerpi has changed." },
  { id := "gaps-lin-mul-f16", juliaFile := "base/broadcast.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Mul16Reasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Mul16Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Mul16Reasonable_refuted,
    juliaFns := ["broadcasted(*)", "getindex"],
    statement := "Scalar multiplication broadcasts on Float16 LinRange agree with per-element IEEE multiplication, for every IEEE scalar type and both operand orders.",
    source := "base/broadcast.jl:783-805 (elementwise semantics),1218,1225",
    status := .refuted, prop := ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.Mul16,
    thm := some ``JuliaLean.Proofs.base.twiceprecision.gaps.LinRange.mul16_refuted, refutationEvidence := .runtime, issue := "not searched",
    notes := "For r=LinRange{Float16}(0,0.1,5) and c=Float16(0.1), (r .* c)[4] has bits 0x1fad while r[4]*c has bits 0x1fac. Julia 1.13.2: REPRODUCED. Julia 1.15.0-DEV.603: REPRODUCED for this exact witness. The proof targets f755f49; later nightly lerpi has changed." }
]

end JuliaLean.Proofs.base.twiceprecision.gaps.LinRange
