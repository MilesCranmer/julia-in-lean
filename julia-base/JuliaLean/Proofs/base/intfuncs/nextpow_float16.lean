import JuliaLean.Bindings.base.math
import JuliaLean.base.special.pow
import JuliaLean.Registry.Types
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.intfuncs.nextpow_float16

open JuliaLean JuliaLean.base.float

/--
Julia source: base/float.jl:456-456 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
round(::Type{Integer},  x::IEEEFloat, r::RoundingMode) = round(Int, x, r)
```
Julia source: base/float.jl:460-460 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
round(x::IEEEFloat, ::RoundingMode{:Up})      = ceil_llvm(x)
```
Julia source: base/rounding.jl:487-491 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
 ceil(::Type{T}, x) where T = round(T, x, RoundUp)
round(::Type{T}, x) where T = round(T, x, RoundNearest)

round(::Type{T}, x, r::RoundingMode) where T = _round_convert(T, round(x, r), x, r)
_round_convert(::Type{T}, x_integer, x, r) where T = convert(T, x_integer)
```
-/
def ceilLogFloat16 (a x : FV .f16) : Jl Int := do
  let logarithm ← JuliaLean.Bindings.base.math.logBaseFloat16 a x
  let exponent ← intOfFloat .i64 (ceil_llvm logarithm)
  return exponent.val

/--
Julia source: base/intfuncs.jl:649-669 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function nextpow(a::Real, x::Real)
    x <= 0 && throw(DomainError(x, "`x` must be positive."))
    # Special case fast path for x::Integer, a == 2.
    # This is a very common case. Constant prop will make sure that a call site
    # specified as `nextpow(2, x)` will get this special case inlined.
    a == 2 && isa(x, Integer) && return _nextpow2(x)
    a <= 1 && throw(DomainError(a, "`a` must be greater than 1."))
    x <= 1 && return one(a)
    n = ceil(Integer,log(a, x))
    # round-off error of log can go either direction, so need some checks
    p = a^(n-1)
    hastypemax(typeof(p)) && x > typemax(p) &&
        throw(DomainError(x,"argument is beyond the range of type of the base"))
    p >= x && return p
    wp = a^n
    wp > p || throw(OverflowError("result is beyond the range of type of the base"))
    wp >= x && return wp
    wwp = a^(n+1)
    wwp > wp || throw(OverflowError("result is beyond the range of type of the base"))
    return wwp
end
```
Julia source: base/special/pow.jl:109-114 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
@inline function pow_body(x::Union{Float16, Float32}, n::Int32)
    n == -2 && return (i=inv(x); i*i)
    n == 3 && return x*x*x #keep compatibility with literal_pow
    n < 0 && return oftype(x, Base.power_by_squaring(inv(widen(x)), -n))
    return oftype(x, Base.power_by_squaring(widen(x), n))
end
```
-/
def nextpowFloat16 (a x : FV .f16) : Jl (FV .f16) :=
  JuliaLean.base.intfuncs.nextpow
    (fun x => le_IEEEFloat x (zero_float .f16))
    (fun a => eq_IEEEFloat a (JuliaLean.Promotion.Fl.ofInt 2)) false
    (fun _ => .error (.methodError "_nextpow2"))
    (fun a => le_IEEEFloat a (one_float .f16))
    (fun x => le_IEEEFloat x (one_float .f16))
    (fun _ => one_float .f16) ceilLogFloat16
    (fun a n => pure (JuliaLean.MathCov.Special.powFI (T := .f16) a n))
    (fun _ => true)
    (fun x _ => lt_IEEEFloat typemax_Float16 x)
    (fun p x => le_IEEEFloat x p)
    (fun p q => lt_IEEEFloat q p) a x

/--
Julia source: base/intfuncs.jl:629-630 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
The smallest `a^n` not less than `x`, where `n` is a non-negative integer. `a` must be
greater than 1, and `x` must be greater than 0.
```
-/
def NextpowFloat16LowerBound : Prop :=
  ∀ (a x r : FV .f16),
    a.isfinite = true → lt_IEEEFloat (one_float .f16) a = true →
    x.isfinite = true → lt_IEEEFloat (zero_float .f16) x = true →
    nextpowFloat16 a x = .ok r → le_IEEEFloat x r = true

theorem nextpowFloat16LowerBound_refuted : ¬ NextpowFloat16LowerBound := by
  intro h
  let a : FV .f16 := JuliaLean.Promotion.Fl.ofBits 0x3c01
  let x : FV .f16 := JuliaLean.Promotion.Fl.ofBits 0x6400
  let r : FV .f16 := JuliaLean.Promotion.Fl.ofBits 0x63ff
  have hcall : nextpowFloat16 a x = .ok r := by decide +kernel
  have hbound := h a x r (by decide) (by decide) (by decide) (by decide) hcall
  exact (by decide : ¬ le_IEEEFloat x r = true) hbound

open JuliaLean JuliaLean.base.float JuliaLean.Reasonable

def NextpowFloat16LowerBoundReasonable : Prop :=
  ∀ (a x r : FV .f16),
    ReasonableFl a → ReasonableFl x →
    a.isfinite = true → lt_IEEEFloat (one_float .f16) a = true →
    x.isfinite = true → lt_IEEEFloat (zero_float .f16) x = true →
    nextpowFloat16 a x = .ok r → le_IEEEFloat x r = true

theorem NextpowFloat16LowerBoundReasonable_weaken :
    NextpowFloat16LowerBound → NextpowFloat16LowerBoundReasonable := by
  intro h a x r ha hx haf hag hxf hxg hcall
  apply h a x r haf hag hxf hxg hcall

theorem NextpowFloat16LowerBoundReasonable_refuted : ¬ NextpowFloat16LowerBoundReasonable := by
  intro h
  let a : FV .f16 := JuliaLean.Promotion.Fl.ofBits 0x3c03
  let x : FV .f16 := JuliaLean.Promotion.Fl.ofBits 0x52dd
  let r : FV .f16 := JuliaLean.Promotion.Fl.ofBits 0x52dc
  have hcall : nextpowFloat16 a x = .ok r := by decide +kernel
  have hbound := h a x r (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hcall
  exact (by decide : ¬ le_IEEEFloat x r = true) hbound

def entries : List JuliaLean.Registry.Entry := [
  { id := "intfuncs-nextpow-float16-near-one", juliaFile := "base/intfuncs.jl",
    juliaFns := ["nextpow(::Float16, ::Float16)"],
    statement := "For every finite Float16 base greater than one and positive finite Float16 input, every successful nextpow result is at least the input.",
    source := "base/intfuncs.jl:629-630,649-669; base/math.jl:259,1306-1312; base/special/pow.jl:80-89,109-114",
    status := .refuted, prop := ``NextpowFloat16LowerBound,
    thm := some ``nextpowFloat16LowerBound_refuted,
    rprop := some ``NextpowFloat16LowerBoundReasonable,
    rweaken := some ``NextpowFloat16LowerBoundReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``NextpowFloat16LowerBoundReasonable_refuted,
    issue := "No matching duplicate found in focused nextpow/Float16 and exact-value searches; related JuliaLang/julia#45067. No novelty claim.",
    notes := "nextpow(nextfloat(Float16(1)), Float16(1024)) returns 1023.5: the Float16 logarithm gives seed 7100 and all three trial powers are below 1024." }
]

end JuliaLean.Proofs.base.intfuncs.nextpow_float16
