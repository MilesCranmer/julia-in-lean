import JuliaLean.Proofs.base.twiceprecision.gaps.dispatch

/-!
# Corrected Float64 public constructor dispatch

Numerators retain their source integer width until the explicitly placed
conversions and widening. The corrected grid helper negates before conversion.
The rational endpoint helper also negates in the original Int64/Int128 type,
keeps the original type for its constant branch, and widens later products to
Int128 according to `W = widen(typeof(len))`.

The supplied short-length and floating-fallback algorithms are reused with
concrete Float64 dispatch. Diagnostic formatting retains the supplied model's
explicit abstraction: exception kinds and successful values are modeled,
not the printed interpolation of floating values into error messages.
For the Int64 length specialization, `len + 0` is the identity.
No universal equivalence to the supplied constructors is asserted.
-/

namespace JuliaLean.Proofs.base.twiceprecision.gaps.Dispatch.Public

open JuliaLean JuliaLean.base.range JuliaLean.base.twiceprecision
open JuliaLean.base.float
open JuliaLean.Promotion (Fl)

set_option exponentiation.threshold 2048

abbrev I64 := JInt .i64
abbrev I128 := JInt .i128

/-- Public Float64/Int64 binding with the corrected rational-grid callee.
Julia source: base/twiceprecision.jl:450-466
@ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function range_start_step_length(a::T, st::T, len::Integer) where T<:IEEEFloat
    len = len + 0 # promote with Int
    start_n, start_d = rat(a)
    step_n, step_d = rat(st)
    if start_d != 0 && step_d != 0 &&
            T(start_n/start_d) == a && T(step_n/step_d) == st
        den = lcm_unchecked(start_d, step_d)
        m = maxintfloat(T, Int)
        if abs(den*a) <= m && abs(den*st) <= m &&
                rem(den, start_d) == 0 && rem(den, step_d) == 0
            start_n *= div(den, start_d)
            step_n *= div(den, step_d)
            return floatrange(T, start_n, step_n, len, den)
        end
    end
    steprangelen_hp(T, a, st, 0, len, 1)
end
```
-/
def rangeStartStepLengthF64 (a st : F64) (len : I64) : JlX SRLF64 := do
  let (startN, startD) ← ratF64 a
  let (stepN, stepD) ← ratF64 st
  if !JuliaLean.base.int.eqSame startD (Spec.i64 0) &&
      !JuliaLean.base.int.eqSame stepD (Spec.i64 0) &&
      eq_IEEEFloat (div_IEEEFloat (floatOfInt .f64 startN) (floatOfInt .f64 startD)) a &&
      eq_IEEEFloat (div_IEEEFloat (floatOfInt .f64 stepN) (floatOfInt .f64 stepD)) st then
    let den ← lcmUncheckedI64 startD stepD
    let m := floatOfInt .f64 (Spec.i64 9007199254740992)
    let eligible ←
      if le_IEEEFloat (abs_IEEEFloat (mul_IEEEFloat (floatOfInt .f64 den) a)) m &&
          le_IEEEFloat (abs_IEEEFloat (mul_IEEEFloat (floatOfInt .f64 den) st)) m then do
        let remStart ← JuliaLean.base.twiceprecision.liftJl
          (JuliaLean.base.int.remSame den startD)
        if !JuliaLean.base.int.eqSame remStart (Spec.i64 0) then pure false
        else do
          let remStep ← JuliaLean.base.twiceprecision.liftJl
            (JuliaLean.base.int.remSame den stepD)
          pure (JuliaLean.base.int.eqSame remStep (Spec.i64 0))
      else pure false
    if eligible then
      let startScale ← JuliaLean.base.twiceprecision.liftJl
        (JuliaLean.base.int.divSame den startD)
      let startN := JuliaLean.base.int.mulSame startN startScale
      let stepScale ← JuliaLean.base.twiceprecision.liftJl
        (JuliaLean.base.int.divSame den stepD)
      let stepN := JuliaLean.base.int.mulSame stepN stepScale
      return ← Dispatch.gridF64 startN stepN len den
  hpFloat64 (.inl a) (.inl st) (Spec.i64 0) len (Spec.i64 1)

/-- Public stop/step/length construction uses the corrected starting-endpoint method.
Julia source: base/twiceprecision.jl:474-477
@ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function range_step_stop_length(step::IEEEFloat, stop::IEEEFloat, len::Integer)
    r = range_start_step_length(stop, negate(step), len)
    reverse(r)
end
```
-/
def rangeStepStopLengthF64 (step stop : F64) (len : I64) : JlX SRLF64 := do
  let r ← rangeStartStepLengthF64 stop (neg_IEEEFloat step) len
  srlReverseF64 r

/-- Float64 dispatch of the supplied short-length algorithm.
Julia source: base/twiceprecision.jl:737-750
@ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function _linspace1(::Type{T}, start, stop, len::Integer) where T<:IEEEFloat
    len >= 0 || throw(ArgumentError("range($start, stop=$stop, length=$len): negative length"))
    if len <= 1
        len == 1 && (start == stop || throw(ArgumentError("range($start, stop=$stop, length=$len): endpoints differ")))
        # Ensure that first(r)==start and last(r)==stop even for len==0
        # The output type must be consistent with steprangelen_hp
        if T<:Union{Float32,Float16}
            return StepRangeLen{T}(Float64(start), Float64(start) - Float64(stop), len, 1)
        else # T == Float64
            return StepRangeLen(TwicePrecision(start, zero(T)), TwicePrecision(start, -stop), len, 1)
        end
    end
    throw(ArgumentError("should only be called for len < 2, got $len"))
end
```
-/
def linspace1F64 (start stop : F64) (len : I64) : JlX SRLF64 :=
  JuliaLean.base.twiceprecision.linspace1F64 start stop len

/-- Width choices for the two concrete rational endpoint APIs. -/
private inductive NumeratorWidth where
  | int64 | int128

private def NumeratorWidth.ty : NumeratorWidth → IntTy
  | .int64 => .i64
  | .int128 => .i128

/-- Typed rational endpoint construction: negation and the constant branch retain the original numerator width; the later reference products and denominator use Int128.
Julia source: base/twiceprecision.jl:718-734
@ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function _linspace(::Type{T}, start_n::Integer, stop_n::Integer, len::Integer, den::Integer) where T<:IEEEFloat
    len = len + 0 # promote with Int
    len < 2 && return _linspace1(T, start_n/den, stop_n/den, len)
    L = typeof(len)
    start_n == stop_n && return steprangelen_hp(T, (start_n, den), (zero(start_n), den), 0, len, oneunit(L))
    tmin = -start_n/(Float64(stop_n) - Float64(start_n))
    imin = round(typeof(len), tmin*(len-1)+1)
    imin = clamp(imin, oneunit(L), len)
    W = widen(L)
    start_n = W(start_n)
    stop_n = W(stop_n)
    ref_num = W(len-imin) * start_n + W(imin-1) * stop_n
    ref_denom = W(len-1) * den
    ref = (ref_num, ref_denom)
    step_full = (stop_n - start_n, ref_denom)
    steprangelen_hp(T, ref, step_full, nbitslen(T, len, imin), len, imin)
end
```
-/
private def rational (width : NumeratorWidth)
    (startN stopN den : JInt width.ty) (len : I64) : JlX SRLF64 := do
  if JuliaLean.base.int.ltSame len (Spec.i64 2) then
    return ← linspace1F64
      (div_IEEEFloat (floatOfInt .f64 startN) (floatOfInt .f64 den))
      (div_IEEEFloat (floatOfInt .f64 stopN) (floatOfInt .f64 den)) len
  if JuliaLean.base.int.eqSame startN stopN then
    return ← hpRatioF64 (startN, den) (JuliaLean.base.int.lit width.ty 0, den)
      (Spec.i64 0) len (Spec.i64 1)
  let tmin := div_IEEEFloat (floatOfInt .f64 (JuliaLean.base.int.neg startN))
    (sub_IEEEFloat (floatOfInt .f64 stopN) (floatOfInt .f64 startN))
  let imin0 ← roundIntF64 (add_IEEEFloat
    (mul_IEEEFloat tmin (floatOfInt .f64 (JuliaLean.base.int.sub len (Spec.i64 1))))
    (one_float .f64))
  let imin := clampI64 imin0 (Spec.i64 1) len
  let wideStart := JuliaLean.base.int.widenTo .i128 startN
  let wideStop := JuliaLean.base.int.widenTo .i128 stopN
  let refNum := JuliaLean.base.int.add
    (JuliaLean.base.int.mulSame
      (JuliaLean.base.int.widenTo .i128 (JuliaLean.base.int.sub len imin)) wideStart)
    (JuliaLean.base.int.mulSame
      (JuliaLean.base.int.widenTo .i128 (JuliaLean.base.int.sub imin (Spec.i64 1))) wideStop)
  let refDen := JuliaLean.base.int.mulSame
    (JuliaLean.base.int.widenTo .i128 (JuliaLean.base.int.sub len (Spec.i64 1)))
    (JuliaLean.base.int.widenTo .i128 den)
  hpRatioF64 (refNum, refDen) (JuliaLean.base.int.sub wideStop wideStart, refDen)
    (nbitslenF64 len imin) len imin

/-- Int64 binding of the quoted source, base/twiceprecision.jl:718-734. -/
def linspaceRationalF64 (startN stopN den : I64) (len : I64) : JlX SRLF64 :=
  rational .int64 startN stopN den len

/-- Int128 binding of the quoted source, base/twiceprecision.jl:718-734.
Length remains Int64, so `widen(typeof(len))` is Int128. -/
def linspaceRational128F64 (startN stopN den : I128) (len : I64) : JlX SRLF64 :=
  rational .int128 startN stopN den len

/-- Denominator-one dispatch.
Julia source: base/twiceprecision.jl:717
@ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
_linspace(::Type{T}, start::Integer, stop::Integer, len::Integer) where {T<:IEEEFloat} = _linspace(T, start, stop, len, one(start))
```
-/
def linspaceIntegerTypeF64 (start stop len : I64) : JlX SRLF64 :=
  linspaceRationalF64 start stop (Spec.i64 1) len

/-- Float64 binding of the supplied fallback algorithm. The integer quotient produces Float64. Min/max use the supplied source intrinsic models.
Julia source: base/twiceprecision.jl:670-713
@ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function _linspace(start::T, stop::T, len::Integer) where {T<:IEEEFloat}
    len = len + 0 # promote with Int
    (isfinite(start) && isfinite(stop)) || throw(ArgumentError("start and stop must be finite, got $start and $stop"))
    # Find the index that returns the smallest-magnitude element
    Δ, Δfac = stop-start, 1
    if !isfinite(Δ)   # handle overflow for large endpoints
        Δ, Δfac = stop/len - start/len, len
    end
    tmin = -(start/Δ)/Δfac            # t such that (1-t)*start + t*stop == 0
    L = typeof(len)
    lenn1 = len - oneunit(L)
    imin = round(L, tmin*lenn1 + 1) # index approximately corresponding to t
    if 1 < imin < len
        # The smallest-magnitude element is in the interior
        t = (imin - 1)/lenn1
        ref = T((1-t)*start + t*stop)
        step = imin-1 < len-imin ? (ref-start)/(imin-1) : (stop-ref)/(len-imin)
    elseif imin <= 1
        imin = oneunit(L)
        ref = start
        step = (Δ/(lenn1))*Δfac
    else
        imin = len
        ref = stop
        step = (Δ/(lenn1))*Δfac
    end
    if len == 2 && !isfinite(step)
        # For very large endpoints where step overflows, exploit the
        # split-representation to handle the overflow
        return steprangelen_hp(T, start, (-start, stop), 0, len, oneunit(L))
    end
    # 2x calculations to get high precision endpoint matching while also
    # preventing overflow in ref_hi+(i-offset)*step_hi
    m, k = prevfloat(floatmax(T)), max(imin-1, len-imin)
    step_hi_pre = clamp(step, max(-(m+ref)/k, (-m+ref)/k), min((m-ref)/k, (m+ref)/k))
    nb = nbitslen(T, len, imin)
    step_hi = truncbits(step_hi_pre, nb)
    x1_hi, x1_lo = add12((1-imin)*step_hi, ref)
    x2_hi, x2_lo = add12((len-imin)*step_hi, ref)
    a, b = (start - x1_hi) - x1_lo, (stop - x2_hi) - x2_lo
    step_lo = (b - a)/(len - 1)
    ref_lo = a - (1 - imin)*step_lo
    steprangelen_hp(T, (ref, ref_lo), (step_hi, step_lo), 0, len, imin)
end
```
-/
def linspaceFloatF64 (start stop : F64) (len : I64) : JlX SRLF64 :=
  linspaceFloat f64RangeOps id roundIntF64 (floatOfInt .f64)
    (Spec.i64 1) isfinite_IEEEFloat prevfloat (floatmax_float .f64)
    (JuliaLean.MathCov.Bits.maxFloat (T := .f64))
    (JuliaLean.MathCov.Bits.minFloat (T := .f64))
    fclampF64 truncbitsF64 (add12Same f64Arithmetic JuliaLean.base.int.ifelse)
    (fun ref step nb n off => hpFloat64 (.inr ref) (.inr step) nb n off)
    (fun _ _ => "start and stop must be finite") start stop len

/-- Public Float64 endpoint/length construction reuses the supplied public control flow with corrected typed callees.
Julia source: base/twiceprecision.jl:647-668
@ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function range_start_stop_length(start::T, stop::T, len::Integer) where {T<:IEEEFloat}
    len = len + 0 # promote with Int
    len < 2 && return _linspace1(T, start, stop, len)
    if start == stop
        return steprangelen_hp(T, start, zero(T), 0, len, 1)
    end
    # Attempt to find exact rational approximations
    _, start_d = rat(start)
    _, stop_d = rat(stop)
    if start_d != 0 && stop_d != 0
        den = lcm_unchecked(start_d, stop_d)
        m = maxintfloat(T, Int)
        if den != 0 && abs(den*start) <= m && abs(den*stop) <= m
            start_n = round(Int, den*start)
            stop_n = round(Int, den*stop)
            if T(start_n/den) == start && T(stop_n/den) == stop
                return _linspace(T, start_n, stop_n, len, den)
            end
        end
    end
    _linspace(start, stop, len)
end
```
-/
def rangeStartStopLengthF64 (start stop : F64) (len : I64) : JlX SRLF64 :=
  rangeStartStopLength f64RangeOps id linspace1F64 linspaceFloatF64
    (fun a b n d => linspaceRationalF64 a b d n) roundIntF64
    start stop len (Spec.i64 1)

/-- Concrete representation used by the existing ordinary decimal witnesses. -/
def decimalRange3 : SRLF64 :=
  ⟨⟨Fl.ofBits 0x3fb999999999999a, Fl.ofBits 0xbc5999999999999a⟩,
    ⟨Fl.ofBits 0x3fb9999999999998, Fl.ofBits 0x3c7999999999999a⟩,
    Spec.i64 3, Spec.i64 1⟩

/-- Concrete representation used by the billion-length indexing/slice witnesses. -/
def billionRange : SRLF64 :=
  ⟨⟨Fl.ofBits 0x3fb999999999999a, Fl.ofBits 0xbc5999999999999a⟩,
    ⟨Fl.ofBits 0x3fb9999998000000, Fl.ofBits 0x3df999999999999a⟩,
    Spec.i64 1000000000, Spec.i64 1⟩

/-- Concrete representation used by the subnormal endpoint witness. -/
def subnormalRange : SRLF64 :=
  ⟨⟨Fl.zero false, Fl.zero false⟩, ⟨Fl.zero false, Fl.zero false⟩,
    Spec.i64 3, Spec.i64 1⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem decimalStartStep_fixture :
    rangeStartStepLengthF64 (Fl.ofBits 0x3fb999999999999a)
      (Fl.ofBits 0x3fb999999999999a) (Spec.i64 3) = .ok decimalRange3 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem decimalStepStop_fixture :
    rangeStepStopLengthF64 (Fl.ofBits 0x3fb999999999999a)
      (Fl.ofBits 0x3fd3333333333333) (Spec.i64 3) = .ok decimalRange3 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem decimalEndpoints_fixture :
    rangeStartStopLengthF64 (Fl.ofBits 0x3fb999999999999a)
      (Fl.ofBits 0x3fd3333333333333) (Spec.i64 3) = .ok decimalRange3 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem billion_fixture :
    rangeStartStepLengthF64 (Fl.ofBits 0x3fb999999999999a)
      (Fl.ofBits 0x3fb999999999999a) (Spec.i64 1000000000) = .ok billionRange := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem subnormal_fixture :
    rangeStartStopLengthF64 (Fl.zero false) (Fl.ofBits 1) (Spec.i64 3) =
      .ok subnormalRange := by decide

/-- Existing finite two-element membership witness, using the fallback path. -/
def narrowRange : SRLF64 :=
  ⟨⟨Fl.ofBits 0x3ff0000000000000, Fl.zero false⟩,
    ⟨Fl.ofBits 0x3ca14b37f4b51f71, Fl.zero false⟩, Spec.i64 2, Spec.i64 1⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem narrow_fixture :
    rangeStartStepLengthF64 (Fl.ofBits 0x3ff0000000000000)
      (Fl.ofBits 0x3ca14b37f4b51f71) (Spec.i64 2) = .ok narrowRange := by decide

/-- A typed boundary fixture: Int64 negation wraps first, then the later
numerator difference is taken after widening to Int128. -/
def minimum64Range : SRLF64 :=
  ⟨⟨Fl.ofBits 0xc3e0000000000000, Fl.zero false⟩,
    ⟨Fl.ofBits 0x43e0000000000000, Fl.zero false⟩, Spec.i64 2, Spec.i64 1⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem minimum64_fixture :
    linspaceRationalF64 (Spec.i64 (-9223372036854775808)) (Spec.i64 0)
      (Spec.i64 1) (Spec.i64 2) = .ok minimum64Range := by decide

/-- At Int128 width both the initial negation and the later difference wrap.
This fixture records the source representation, without an endpoint claim. -/
def minimum128Range : SRLF64 :=
  ⟨⟨Fl.ofBits 0xc7e0000000000000, Fl.zero false⟩,
    ⟨Fl.ofBits 0xc7e0000000000000, Fl.zero false⟩, Spec.i64 2, Spec.i64 1⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem minimum128_fixture :
    linspaceRational128F64
      (JuliaLean.base.int.lit .i128 (-170141183460469231731687303715884105728))
      (JuliaLean.base.int.lit .i128 0) (JuliaLean.base.int.lit .i128 1)
      (Spec.i64 2) = .ok minimum128Range := by decide

end JuliaLean.Proofs.base.twiceprecision.gaps.Dispatch.Public
