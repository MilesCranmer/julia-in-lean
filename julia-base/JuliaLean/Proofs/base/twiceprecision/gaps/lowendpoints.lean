import JuliaLean.Proofs.base.twiceprecision.gaps.smallcases
import JuliaLean.Reasonable

/-!
# Float16/Float32 endpoint-and-length construction

These concrete dispatches cover the public endpoint-and-length method for the
two small IEEE element types, on the target's Int64 platform. Julia stores the
reference and step in Float64. Its fallback calculation otherwise uses the
element type, except for the interior integer quotient and interpolation,
which use Float64 before the explicit conversion to the element type.

The source's rational reconstruction likewise divides integers in Float64
before converting back. Instantiating every floating operation of the supplied
generic model with the element type would miss both mixed-precision paths.
The short-length implementation is imported from SmallCases. Diagnostic float
rendering remains the same explicit boundary as in that supplied dispatch;
the claims concern successful values and exception classes, not message text.
-/

namespace JuliaLean.Proofs.base.twiceprecision.gaps.LowEndpoints

open JuliaLean JuliaLean.base.float JuliaLean.base.range JuliaLean.base.twiceprecision
open JuliaLean.Promotion (Fl)
open JuliaLean.Reasonable

set_option exponentiation.threshold 2048

abbrev I64 := JInt .i64

/-- Concrete round-to-Int64 dispatch used at base/twiceprecision.jl:660-661,681.
It is the same supplied machine operation used by `roundIntF64`, with the
input element type retained.
```julia
            start_n = round(Int, den*start)
            stop_n = round(Int, den*stop)
    imin = round(L, tmin*lenn1 + 1) # index approximately corresponding to t
```
-/
def roundI64 {T : FTy} (x : FV T) : JlX I64 :=
  JuliaLean.base.twiceprecision.liftJl (intOfFloat .i64 (round_Nearest_llvm x))

/-- Dispatch across the two IEEE type enumerations, using the
supplied intrinsic model, base/math.jl:839.
```julia
max(x::T, y::T) where {T<:IEEEFloat} = max_float(x, y)
```
-/
def maxFloat : (T : FTy) → FV T → FV T → FV T
  | .f16, x, y => JuliaLean.MathCov.Bits.maxFloat (T := .f16) x y
  | .f32, x, y => JuliaLean.MathCov.Bits.maxFloat (T := .f32) x y
  | .f64, x, y => JuliaLean.MathCov.Bits.maxFloat (T := .f64) x y

/-- Dispatch across the two IEEE type enumerations, using the
supplied intrinsic model, base/math.jl:838.
```julia
min(x::T, y::T) where {T<:IEEEFloat} = min_float(x, y)
```
-/
def minFloat : (T : FTy) → FV T → FV T → FV T
  | .f16, x, y => JuliaLean.MathCov.Bits.minFloat (T := .f16) x y
  | .f32, x, y => JuliaLean.MathCov.Bits.minFloat (T := .f32) x y
  | .f64, x, y => JuliaLean.MathCov.Bits.minFloat (T := .f64) x y

/-- Same-type floating dispatch of the supplied `clamp` model.
Julia source: base/intfuncs.jl:1461-1464 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function clamp(x::X, lo::L, hi::H) where {X,L,H}
    T = promote_type(X, L, H)
    return (x > hi) ? convert(T, hi) : (x < lo) ? convert(T, lo) : convert(T, x)
end
```
-/
def clampFloat {T : FTy} (x lo hi : FV T) : JlX (FV T) :=
  JuliaLean.base.twiceprecision.liftJl (JuliaLean.base.intfuncs.clamp
    (fun a b => lt_IEEEFloat b a) lt_IEEEFloat
    (fun a => .ok a) (fun a => .ok a) (fun a => .ok a) x lo hi)

/-- The rational helper's short branch receives Float64 arguments because
its inputs are integer quotients; conversion to the output element type is
deferred to indexing. This instantiates the supplied source model.
Julia source: base/twiceprecision.jl:737-750 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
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
def shortWide (T : FTy) (start stop : F64) (len : I64) : JlX (IEEE.SmallRange T) :=
  linspace1 (jintOps .i64) f64Arithmetic (fun _ => "") (fun _ => "")
    (fun _ => true) id (IEEE.make T)
    (fun _ _ _ _ => .error (.jl (.argumentError "inactive dispatch")))
    (fun msg _ _ _ => msg) start stop len

/-- Concrete small-output dispatch of the rational construction. The unary
negation of `start_n` occurs in Int64 before conversion to Float64, preserving
the source's behavior at the minimum Int64 value. This ordering is absent
from the supplied uniform floating-operation wrapper. The constant branch
retains Int64 ratios; only the subsequent numerator products have Int128
width. Division in both cases is supplied by `IEEE.hpRatio`.
Julia source: base/twiceprecision.jl:718-734 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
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
def rational (T : FTy) (startN stopN den len : I64) : JlX (IEEE.SmallRange T) := do
  if JuliaLean.base.int.ltSame len (Spec.i64 2) then
    return ← shortWide T
      (div_IEEEFloat (floatOfInt .f64 startN) (floatOfInt .f64 den))
      (div_IEEEFloat (floatOfInt .f64 stopN) (floatOfInt .f64 den)) len
  if JuliaLean.base.int.eqSame startN stopN then
    return ← IEEE.hpRatio T (startN, den) (Spec.i64 0, den)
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
  IEEE.hpRatio T (refNum, refDen) (JuliaLean.base.int.sub wideStop wideStart, refDen)
    (IEEE.nbits T len imin) len imin

/-- Source-faithful small-element fallback. In the interior branch `t` and
the computation preceding `T(...)` are Float64. All other arithmetic on
endpoint values retains the small element type, including endpoint error
corrections. `MathCov.Bits.minFloat/maxFloat` are the supplied intrinsic models.
Julia source: base/twiceprecision.jl:670-713 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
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
def fallback (T : FTy) (start stop : FV T) (len : I64) : JlX (IEEE.SmallRange T) := do
  if !(isfinite_IEEEFloat start && isfinite_IEEEFloat stop) then
    throw (.jl (.argumentError "start and stop must be finite"))
  let fi := floatOfInt T
  let (delta, deltaFac) := if isfinite_IEEEFloat (sub_IEEEFloat stop start) then
      (sub_IEEEFloat stop start, Spec.i64 1)
    else (sub_IEEEFloat (div_IEEEFloat stop (fi len))
      (div_IEEEFloat start (fi len)), len)
  let tmin := div_IEEEFloat (neg_IEEEFloat (div_IEEEFloat start delta)) (fi deltaFac)
  let lenn1 := JuliaLean.base.int.sub len (Spec.i64 1)
  let imin0 ← roundI64 (add_IEEEFloat (mul_IEEEFloat tmin (fi lenn1)) (one_float T))
  let (imin, ref, step) :=
    if JuliaLean.base.int.ltSame (Spec.i64 1) imin0 &&
        JuliaLean.base.int.ltSame imin0 len then
      let t := div_IEEEFloat (floatOfInt .f64 (JuliaLean.base.int.sub imin0 (Spec.i64 1)))
        (floatOfInt .f64 lenn1)
      let ref : FV T := Fl.convert (add_IEEEFloat
        (mul_IEEEFloat (sub_IEEEFloat (one_float .f64) t) (Fl.convert start))
        (mul_IEEEFloat t (Fl.convert stop)))
      let step := if JuliaLean.base.int.ltSame (JuliaLean.base.int.sub imin0 (Spec.i64 1))
          (JuliaLean.base.int.sub len imin0) then
        div_IEEEFloat (sub_IEEEFloat ref start) (fi (JuliaLean.base.int.sub imin0 (Spec.i64 1)))
      else div_IEEEFloat (sub_IEEEFloat stop ref) (fi (JuliaLean.base.int.sub len imin0))
      (imin0, ref, step)
    else if JuliaLean.base.int.leSame imin0 (Spec.i64 1) then
      (Spec.i64 1, start, mul_IEEEFloat (div_IEEEFloat delta (fi lenn1)) (fi deltaFac))
    else (len, stop, mul_IEEEFloat (div_IEEEFloat delta (fi lenn1)) (fi deltaFac))
  if JuliaLean.base.int.eqSame len (Spec.i64 2) && !isfinite_IEEEFloat step then
    return ← IEEE.hpFloat T (.inl start) (.inr (neg_IEEEFloat start, stop))
      (Spec.i64 0) len (Spec.i64 1)
  let m := prevfloat (floatmax_float T)
  let k := fi (JuliaLean.base.int.jmax (JuliaLean.base.int.sub imin (Spec.i64 1))
    (JuliaLean.base.int.sub len imin))
  let lo := maxFloat T
    (div_IEEEFloat (neg_IEEEFloat (add_IEEEFloat m ref)) k)
    (div_IEEEFloat (add_IEEEFloat (neg_IEEEFloat m) ref) k)
  let hi := minFloat T
    (div_IEEEFloat (sub_IEEEFloat m ref) k) (div_IEEEFloat (add_IEEEFloat m ref) k)
  let stepHiPre ← clampFloat step lo hi
  let nb := IEEE.nbits T len imin
  let stepHi := truncbitsIEEE (bitOpsIEEE T) stepHiPre nb
  let (x1Hi, x1Lo) := add12Same (fvArithmetic T) JuliaLean.base.int.ifelse
    (mul_IEEEFloat (fi (JuliaLean.base.int.sub (Spec.i64 1) imin)) stepHi) ref
  let (x2Hi, x2Lo) := add12Same (fvArithmetic T) JuliaLean.base.int.ifelse
    (mul_IEEEFloat (fi (JuliaLean.base.int.sub len imin)) stepHi) ref
  let a := sub_IEEEFloat (sub_IEEEFloat start x1Hi) x1Lo
  let b := sub_IEEEFloat (sub_IEEEFloat stop x2Hi) x2Lo
  let stepLo := div_IEEEFloat (sub_IEEEFloat b a) (fi (JuliaLean.base.int.sub len (Spec.i64 1)))
  let refLo := sub_IEEEFloat a (mul_IEEEFloat (fi (JuliaLean.base.int.sub (Spec.i64 1) imin)) stepLo)
  IEEE.hpFloat T (.inr (ref, refLo)) (.inr (stepHi, stepLo)) (Spec.i64 0) len imin

/-- Concrete endpoint-and-length dispatch for Float16/Float32. Unlike the
uniform-F supplied wrapper, the verification `T(start_n/den)` is evaluated
by Float64 integer division followed by conversion to the element type.
Julia source: base/twiceprecision.jl:647-668 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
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
def startStop (T : FTy) (start stop : FV T) (len : I64) : JlX (IEEE.SmallRange T) := do
  if JuliaLean.base.int.ltSame len (Spec.i64 2) then
    return ← SmallCases.shortRange T start stop len
  if eq_IEEEFloat start stop then
    return ← IEEE.hpFloat T (.inl start) (.inl (zero_float T))
      (Spec.i64 0) len (Spec.i64 1)
  let (_, startD) ← IEEE.ratSmall T start
  let (_, stopD) ← IEEE.ratSmall T stop
  if !JuliaLean.base.int.eqSame startD (Spec.i64 0) &&
      !JuliaLean.base.int.eqSame stopD (Spec.i64 0) then
    let den ← lcmUncheckedI64 startD stopD
    let m := floatOfInt T (Spec.i64 (if T = .f16 then 2048 else 16777216))
    if !JuliaLean.base.int.eqSame den (Spec.i64 0) &&
        le_IEEEFloat (abs_IEEEFloat (mul_IEEEFloat (floatOfInt T den) start)) m &&
        le_IEEEFloat (abs_IEEEFloat (mul_IEEEFloat (floatOfInt T den) stop)) m then
      let startN ← roundI64 (mul_IEEEFloat (floatOfInt T den) start)
      let stopN ← roundI64 (mul_IEEEFloat (floatOfInt T den) stop)
      let convertedRatio := fun (n d : I64) =>
        (Fl.convert (div_IEEEFloat (floatOfInt .f64 n) (floatOfInt .f64 d)) : FV T)
      if eq_IEEEFloat (convertedRatio startN den) start &&
          eq_IEEEFloat (convertedRatio stopN den) stop then
        return ← rational T startN stopN den len
  fallback T start stop len

/-- The source promises high precision endpoint matching in the fallback
and constructs from the supplied endpoints in the rational branch. Numerical
equality identifies the signs of zero. No magnitude restriction is added.
-/
def EndpointsExact (T : FTy) : Prop :=
  ∀ (a b : FV T) (n : I64) (r : IEEE.SmallRange T),
    Spec.finite a → Spec.finite b → 2 ≤ n.val →
    startStop T a b n = .ok r →
    Spec.sameResult (IEEE.first T r) a ∧ Spec.sameResult (IEEE.last T r) b

def EndpointsExactF16 : Prop := EndpointsExact .f16

def EndpointsExactF32 : Prop := EndpointsExact .f32

/-- Reasonable-input tier of `EndpointsExact`: finite reasonable endpoints and reasonable length. -/
def EndpointsExactReasonable (T : FTy) : Prop :=
  ∀ (a b : FV T) (n : I64) (r : IEEE.SmallRange T),
    ReasonableFl a → ReasonableFl b → ReasonableJInt n →
    Spec.finite a → Spec.finite b → 2 ≤ n.val →
    startStop T a b n = .ok r →
    Spec.sameResult (IEEE.first T r) a ∧ Spec.sameResult (IEEE.last T r) b

def EndpointsExactF16Reasonable : Prop := EndpointsExactReasonable .f16

def EndpointsExactF32Reasonable : Prop := EndpointsExactReasonable .f32

theorem endpointsExactF16Reasonable_weaken :
    EndpointsExactF16 → EndpointsExactF16Reasonable := by
  intro h a b n r _ _ _ ha hb hn hr
  exact h a b n r ha hb hn hr

theorem endpointsExactF32Reasonable_weaken :
    EndpointsExactF32 → EndpointsExactF32Reasonable := by
  intro h a b n r _ _ _ ha hb hn hr
  exact h a b n r ha hb hn hr

/-- The requested length is retained by every successful public construction,
including its short, constant, rational and floating fallback branches.
-/
def PublicLength : Prop :=
  ∀ T (a b : FV T) n (r : IEEE.SmallRange T), Spec.small T →
    startStop T a b n = .ok r → r.len = n

/-- All finite endpoint inputs in the constructor's documented shape domain
should construct: length is a nonnegative Int64, and singleton endpoints
must agree. No restriction is imposed on endpoint magnitude or separation.
-/
def FiniteConstructionTotal (T : FTy) : Prop :=
  ∀ (a b : FV T) (n : I64),
    Spec.finite a → Spec.finite b → 0 ≤ n.val →
    (n.val = 1 → Spec.numEq a b) →
    ∃ r : IEEE.SmallRange T, startStop T a b n = .ok r

def FiniteConstructionTotalF16 : Prop := FiniteConstructionTotal .f16

/-- Reasonable-input tier of `FiniteConstructionTotal`. -/
def FiniteConstructionTotalReasonable (T : FTy) : Prop :=
  ∀ (a b : FV T) (n : I64),
    ReasonableFl a → ReasonableFl b → ReasonableJInt n →
    Spec.finite a → Spec.finite b → 0 ≤ n.val →
    (n.val = 1 → Spec.numEq a b) →
    ∃ r : IEEE.SmallRange T, startStop T a b n = .ok r

def FiniteConstructionTotalF16Reasonable : Prop := FiniteConstructionTotalReasonable .f16

theorem finiteConstructionTotalF16Reasonable_weaken :
    FiniteConstructionTotalF16 → FiniteConstructionTotalF16Reasonable := by
  intro h a b n _ _ _ ha hb hn hs
  exact h a b n ha hb hn hs

private theorem bindOk {A B : Type} (x : JlX A) (f : A → JlX B) (b : B)
    (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem hpFloat_length (T : FTy) (ref step : FV T ⊕ (FV T × FV T))
    (nb n offset : I64) (r : IEEE.SmallRange T)
    (h : IEEE.hpFloat T ref step nb n offset = .ok r) : r.len = n := by
  exact IEEE.constructorLength T _ _ n offset r h

theorem hpRatio_length (T : FTy) {t : IntTy} (ref step : JInt t × JInt t)
    (nb n offset : I64) (r : IEEE.SmallRange T)
    (h : IEEE.hpRatio T ref step nb n offset = .ok r) : r.len = n := by
  exact IEEE.constructorLength T _ _ n offset r h

theorem shortWide_length (T : FTy) (a b : F64) (n : I64) (r : IEEE.SmallRange T)
    (h : shortWide T a b n = .ok r) : r.len = n := by
  unfold shortWide linspace1 at h
  dsimp only [pure, bind, MonadExceptOf.throw, Except.pure, Except.bind] at h
  repeat' first
    | exact IEEE.constructorLength T _ _ n _ r h
    | split at h
    | cases h

theorem short_length (T : FTy) (a b : FV T) (n : I64) (r : IEEE.SmallRange T)
    (h : SmallCases.shortRange T a b n = .ok r) : r.len = n := by
  unfold SmallCases.shortRange linspace1 at h
  dsimp only [pure, bind, MonadExceptOf.throw, Except.pure, Except.bind] at h
  repeat' first
    | exact IEEE.constructorLength T _ _ n _ r h
    | split at h
    | cases h

theorem rational_length (T : FTy) (a b d n : I64) (r : IEEE.SmallRange T)
    (h : rational T a b d n = .ok r) : r.len = n := by
  unfold rational at h
  try dsimp only at h
  split at h
  · exact shortWide_length T _ _ n r h
  · split at h
    · exact hpRatio_length T _ _ _ n _ r h
    · rcases bindOk _ _ _ h with ⟨off, _, h⟩
      exact hpRatio_length T _ _ _ n _ r h

theorem fallback_length (T : FTy) (a b : FV T) (n : I64) (r : IEEE.SmallRange T)
    (h : fallback T a b n = .ok r) : r.len = n := by
  unfold fallback at h
  dsimp only [pure, bind, MonadExceptOf.throw, Except.pure, Except.bind] at h
  repeat' first
    | exact hpFloat_length T _ _ _ n _ r h
    | split at h
    | cases h

theorem publicLength : PublicLength := by
  intro T a b n r hsmall h
  cases T <;> simp only [Spec.small] at hsmall
  all_goals
    unfold startStop at h
    simp only [reduceCtorEq, ↓reduceIte] at h
    try dsimp only at h
    split at h
    · exact short_length _ a b n r h
    · split at h
      · exact hpFloat_length _ _ _ _ n _ r h
      · rcases bindOk _ _ _ h with ⟨⟨_, ad⟩, _, h⟩
        rcases bindOk _ _ _ h with ⟨⟨_, bd⟩, _, h⟩
        try dsimp only at h
        split at h
        · rcases bindOk _ _ _ h with ⟨den, _, h⟩
          try dsimp only at h
          split at h
          · rcases bindOk _ _ _ h with ⟨an, _, h⟩
            rcases bindOk _ _ _ h with ⟨bn, _, h⟩
            try dsimp only at h
            split at h
            · exact rational_length _ an bn den n r h
            · exact fallback_length _ a b n r h
          · exact fallback_length _ a b n r h
        · exact fallback_length _ a b n r h

def decimalStopF16 : FV .f16 := Spec.literal .f16 1 10000

def decimalStopF32 : FV .f32 := Spec.literal .f32 1 100000000000000000000000000000000000000

def decimalRangeF16 : IEEE.SmallRange .f16 :=
  ⟨Fl.ofBits 0, Fl.ofBits 0x3f01780000000000, Spec.i64 4, Spec.i64 1⟩

def decimalRangeF32 : IEEE.SmallRange .f32 :=
  ⟨Fl.ofBits 0, Fl.ofBits 0x37eb38fc00000000, Spec.i64 5, Spec.i64 1⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem decimalRangeF16_constructed :
    startStop .f16 (Fl.zero false) decimalStopF16 (Spec.i64 4) =
      .ok decimalRangeF16 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem decimalRangeF32_constructed :
    startStop .f32 (Fl.zero false) decimalStopF32 (Spec.i64 5) =
      .ok decimalRangeF32 := by decide

set_option maxRecDepth 20000 in
theorem decimalRangeF16_last :
    IEEE.last .f16 decimalRangeF16 = .ok (Fl.ofBits 0x068d) := by decide

set_option maxRecDepth 20000 in
theorem decimalRangeF32_last :
    IEEE.last .f32 decimalRangeF32 = .ok (Fl.ofBits 0x006ce3f0) := by decide

set_option maxRecDepth 20000 in
theorem endpointsExactF16_refuted : ¬ EndpointsExactF16 := by
  intro h
  have claimed := h (Fl.zero false) decimalStopF16 (Spec.i64 4) decimalRangeF16
    (by decide) (by decide) (by decide) decimalRangeF16_constructed
  have bad := claimed.2
  rw [decimalRangeF16_last, Spec.sameResult_ok] at bad
  have mismatch : ¬ Spec.numEq (Fl.ofBits 0x068d : FV .f16) decimalStopF16 := by decide
  exact mismatch bad

set_option maxRecDepth 20000 in
theorem endpointsExactF32_refuted : ¬ EndpointsExactF32 := by
  intro h
  have claimed := h (Fl.zero false) decimalStopF32 (Spec.i64 5) decimalRangeF32
    (by decide) (by decide) (by decide) decimalRangeF32_constructed
  have bad := claimed.2
  rw [decimalRangeF32_last, Spec.sameResult_ok] at bad
  have mismatch : ¬ Spec.numEq (Fl.ofBits 0x006ce3f0 : FV .f32) decimalStopF32 := by decide
  exact mismatch bad

/-- Concrete two-point rational reconstruction, common to both small types. -/
def twoPointTenths (T : FTy) : IEEE.SmallRange T :=
  ⟨Fl.ofBits 0x3fb999999999999a, Fl.ofBits 0x3fc999999999999a, Spec.i64 2, Spec.i64 1⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem twoPointTenthsF16_constructed :
    startStop .f16 (Spec.literal .f16 1 10) (Spec.literal .f16 3 10) (Spec.i64 2) =
      .ok (twoPointTenths .f16) := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem twoPointTenthsF32_constructed :
    startStop .f32 (Spec.literal .f32 1 10) (Spec.literal .f32 3 10) (Spec.i64 2) =
      .ok (twoPointTenths .f32) := by decide

set_option maxRecDepth 20000 in
theorem twoPointTenthsF16_endpoints :
    Spec.sameResult (IEEE.get .f16 (twoPointTenths .f16) (Spec.i64 1)) (Spec.literal .f16 1 10) ∧
    Spec.sameResult (IEEE.get .f16 (twoPointTenths .f16) (Spec.i64 2)) (Spec.literal .f16 3 10) := by
  constructor
  · exact ⟨Spec.literal .f16 1 10, by decide, by decide⟩
  · exact ⟨Spec.literal .f16 3 10, by decide, by decide⟩

set_option maxRecDepth 20000 in
theorem twoPointTenthsF32_endpoints :
    Spec.sameResult (IEEE.get .f32 (twoPointTenths .f32) (Spec.i64 1)) (Spec.literal .f32 1 10) ∧
    Spec.sameResult (IEEE.get .f32 (twoPointTenths .f32) (Spec.i64 2)) (Spec.literal .f32 3 10) := by
  constructor
  · exact ⟨Spec.literal .f32 1 10, by decide, by decide⟩
  · exact ⟨Spec.literal .f32 3 10, by decide, by decide⟩

/-- A reachable interior fallback verifies the Float64 interpolation before
the explicit Float16 conversion; computing its quotient in Float16 changes
the reference. Input: range(Float16(-1e-4),stop=Float16(3e-4),length=4).
-/
def interiorF16 : IEEE.SmallRange .f16 :=
  ⟨Fl.ofBits 0x3f01780000000000, Fl.ofBits 0x3f217a0000000000, Spec.i64 4, Spec.i64 2⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem interiorF16_constructed :
    startStop .f16 (Spec.literal .f16 (-1) 10000) (Spec.literal .f16 3 10000)
      (Spec.i64 4) = .ok interiorF16 := by decide

/-- The corresponding Float32 interior fallback also requires a Float64
quotient and interpolation before narrowing the reference.
-/
def interiorF32 : IEEE.SmallRange .f32 :=
  ⟨Fl.ofBits 0x3f0179ecd5555500, Fl.ofBits 0x3f2179eca5555540, Spec.i64 4, Spec.i64 2⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem interiorF32_constructed :
    startStop .f32 (Spec.literal .f32 (-1) 10000) (Spec.literal .f32 3 10000)
      (Spec.i64 4) = .ok interiorF32 := by decide

/-- Boundary dispatch fixture: integer negation wraps before division in
Base._linspace(Float32,typemin(Int),-1,2,1). The source chooses offset one;
negating after conversion to Float64 would incorrectly choose offset two.
-/
def rationalMinF32 : IEEE.SmallRange .f32 :=
  ⟨Fl.ofBits 0xc3e0000000000000, Fl.ofBits 0x43e0000000000000, Spec.i64 2, Spec.i64 1⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem rationalMinF32_constructed :
    rational .f32 (Spec.i64 (-9223372036854775808)) (Spec.i64 (-1))
      (Spec.i64 1) (Spec.i64 2) = .ok rationalMinF32 := by decide

def narrowStart : FV .f16 := Spec.literal .f16 1 10

def narrowStop : FV .f16 := Spec.literal .f16 1001 10000

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem narrowRange_error :
    startStop .f16 narrowStart narrowStop (Spec.i64 1000) =
      .error (.jl (.inexactError "Int64")) := by decide

set_option maxRecDepth 20000 in
theorem finiteConstructionTotalF16_refuted : ¬ FiniteConstructionTotalF16 := by
  intro h
  have singleton : (Spec.i64 1000).val = 1 → Spec.numEq narrowStart narrowStop := by
    intro hn
    change (1000 : Int) = 1 at hn
    omega
  obtain ⟨r, hr⟩ := h narrowStart narrowStop (Spec.i64 1000)
    (by decide) (by decide) (by decide) singleton
  rw [narrowRange_error] at hr
  cases hr

def reasonableRangeF16 : IEEE.SmallRange .f16 :=
  ⟨Fl.ofBits 0x3ff0080000000000, Fl.ofBits 0xc029632000000000, Spec.i64 11, Spec.i64 11⟩

def reasonableRangeF32 : IEEE.SmallRange .f32 :=
  ⟨Fl.ofBits 0xbd40000000000000, Fl.ofBits 0xbfaf58d124924a00, Spec.i64 50, Spec.i64 50⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem reasonableRangeF16_constructed :
    startStop .f16 (Fl.ofBits 0x57ff) (Fl.ofBits 0x3c01) (Spec.i64 11) =
      .ok reasonableRangeF16 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem reasonableRangeF32_constructed :
    startStop .f32 (Fl.ofBits 0x40400001) (Fl.zero false) (Spec.i64 50) =
      .ok reasonableRangeF32 := by decide

set_option maxRecDepth 20000 in
theorem reasonableRangeF16_last :
    IEEE.last .f16 reasonableRangeF16 = .ok (Fl.ofBits 0x3c02) := by decide

set_option maxRecDepth 20000 in
theorem reasonableRangeF32_last :
    IEEE.last .f32 reasonableRangeF32 = .ok (Fl.ofBits 0xaa000000) := by decide

set_option maxRecDepth 20000 in
theorem endpointsExactF16Reasonable_refuted : ¬ EndpointsExactF16Reasonable := by
  intro h
  have claimed := h (Fl.ofBits 0x57ff) (Fl.ofBits 0x3c01) (Spec.i64 11) reasonableRangeF16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    reasonableRangeF16_constructed
  have bad := claimed.2
  rw [reasonableRangeF16_last, Spec.sameResult_ok] at bad
  have mismatch : ¬ Spec.numEq (Fl.ofBits 0x3c02 : FV .f16) (Fl.ofBits 0x3c01 : FV .f16) := by
    decide
  exact mismatch bad

set_option maxRecDepth 20000 in
theorem endpointsExactF32Reasonable_refuted : ¬ EndpointsExactF32Reasonable := by
  intro h
  have claimed := h (Fl.ofBits 0x40400001) (Fl.zero false) (Spec.i64 50) reasonableRangeF32
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    reasonableRangeF32_constructed
  have bad := claimed.2
  rw [reasonableRangeF32_last, Spec.sameResult_ok] at bad
  have mismatch : ¬ Spec.numEq (Fl.ofBits 0xaa000000 : FV .f32) (Fl.zero false : FV .f32) := by
    decide
  exact mismatch bad

set_option maxRecDepth 20000 in
theorem finiteConstructionTotalF16Reasonable_refuted : ¬ FiniteConstructionTotalF16Reasonable := by
  intro h
  have singleton : (Spec.i64 1000).val = 1 → Spec.numEq narrowStart narrowStop := by
    intro hn
    change (1000 : Int) = 1 at hn
    omega
  obtain ⟨r, hr⟩ := h narrowStart narrowStop (Spec.i64 1000)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) singleton
  rw [narrowRange_error] at hr
  cases hr

def entries : List JuliaLean.Registry.Entry := [
  { id := "gaps-low-public-length", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["range_start_stop_length(::Float16,::Float16,::Int64)",
      "range_start_stop_length(::Float32,::Float32,::Int64)"],
    statement := "Every successful small-IEEE endpoint/length constructor preserves the requested Int64 length.",
    source := "base/twiceprecision.jl:647-750; range length contract", status := .proven,
    prop := ``PublicLength, thm := some ``publicLength,
    notes := "All short, constant, rational and fallback branches are covered by the metadata proof." },
  { id := "gaps-low-endpoints-f16", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["range_start_stop_length(::Float16,::Float16,::Int64)", "_linspace"],
    statement := "Successful finite Float16 endpoint/length ranges of length at least two preserve both endpoints.",
    source := "base/twiceprecision.jl:701-712; high precision endpoint matching invariant", status := .refuted,
    refutationEvidence := .runtime, prop := ``EndpointsExactF16,
    thm := some ``endpointsExactF16_refuted,
    rprop := some ``EndpointsExactF16Reasonable,
    rweaken := some ``endpointsExactF16Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``endpointsExactF16Reasonable_refuted,
    notes := "range(Float16(0),stop=Float16(1e-4),length=4) has last bits 0x068d, while the supplied stop has bits 0x068e. Public-constructor reachability and the observed last value are kernel-checked." },
  { id := "gaps-low-endpoints-f32", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["range_start_stop_length(::Float32,::Float32,::Int64)", "_linspace"],
    statement := "Successful finite Float32 endpoint/length ranges of length at least two preserve both endpoints.",
    source := "base/twiceprecision.jl:701-712; high precision endpoint matching invariant", status := .refuted,
    refutationEvidence := .runtime, prop := ``EndpointsExactF32,
    thm := some ``endpointsExactF32_refuted,
    rprop := some ``EndpointsExactF32Reasonable,
    rweaken := some ``endpointsExactF32Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``endpointsExactF32Reasonable_refuted,
    notes := "range(0f0,stop=1f-38,length=5) has last bits 0x006ce3f0, while the supplied stop has bits 0x006ce3ee. Public-constructor reachability and the observed last value are kernel-checked." },
  { id := "gaps-low-construction-total-f16", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["range_start_stop_length(::Float16,::Float16,::Int64)", "_linspace"],
    statement := "Finite Float16 endpoints and a nonnegative Int64 length construct a range, with equal endpoints required when length is one.",
    source := "base/twiceprecision.jl:647-750; constructor valid-input contract; base/range.jl:79-85", status := .refuted,
    refutationEvidence := .runtime, prop := ``FiniteConstructionTotalF16,
    thm := some ``finiteConstructionTotalF16_refuted,
    rprop := some ``FiniteConstructionTotalF16Reasonable,
    rweaken := some ``finiteConstructionTotalF16Reasonable_weaken,
    rstatus := .refuted,
    rthm := some ``finiteConstructionTotalF16Reasonable_refuted,
    notes := "range(Float16(0.1),stop=Float16(0.1001),length=1000) throws InexactError converting -Inf16 to Int64. The floating fallback rounds its unbounded tmin-derived index at twiceprecision.jl:681 before choosing an endpoint reference." }
]

end JuliaLean.Proofs.base.twiceprecision.gaps.LowEndpoints



