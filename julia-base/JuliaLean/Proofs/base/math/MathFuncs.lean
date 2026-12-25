import JuliaLean.Core
import JuliaLean.Registry.Types
import JuliaLean.Proofs.base.math.Basic
import JuliaLean.Proofs.base.special.MathFuncsProps
import JuliaLean.Proofs.base.special.trig.MathFuncsProps
import JuliaLean.Proofs.base.math.Universal
import JuliaLean.Proofs.base.intfuncs.PrevPow
import JuliaLean.Proofs.base.math.FloatBits
import JuliaLean.Proofs.base.math.Eval
import JuliaLean.Proofs.base.special.exp.IntExp2
import JuliaLean.Proofs.base.special.trig.MathFuncs
import JuliaLean.Reasonable

/-!
`base/math.jl` and the pure-Julia Float64 functions of `base/special/` (master
`bbfa0ce4150`): `hypot`, `ldexp`/`frexp`/`exponent`/`significand`, `min`/`max`/`minmax`,
`clamp`, `copysign`/`flipsign`, `evalpoly`, `deg2rad`/`rad2deg`, `fourthroot`, `cbrt`,
`log`/`log2`/`log10`/`log1p`, `exp`/`exp2`/`exp10`/`expm1`, `^`, `sinpi`/`cospi`/`tanpi`/
`sincospi`, `rem2pi`/`mod2pi`, `rem_pio2_kernel`, and `prevpow` for a Float32 base.
Each model is differential-tested bit for bit against Julia by `MathFuncs/Check*.lean`
and `repro/mathfuncs-differential-*.jl`.
-/

namespace JuliaLean.MathFuncs

open JuliaLean.Registry

open JuliaLean.Float JuliaLean.Reasonable in
def remPio2KernelSignReasonable : Prop :=
  ∀ x : F64, ReasonableF64 x → F64.isfinite x = true →
    (F64.lt F64.zero x = true → 0 < (remPio2Kernel x).1) ∧
    (F64.le x F64.zero = true → (remPio2Kernel x).1 < 0)

theorem remPio2KernelSignReasonable_weaken :
    remPio2KernelSign → remPio2KernelSignReasonable :=
  fun h x _ => h x

open JuliaLean.Float in
theorem remPio2KernelSignReasonable_refuted : ¬ remPio2KernelSignReasonable := by
  intro h
  let x := F64.ofBits 0xc202a05f20000000
  have bad := (h x (by decide +kernel) (by decide +kernel)).2 (by decide +kernel)
  exact absurd bad (by decide +kernel)

open JuliaLean.Float JuliaLean.Reasonable in
def powNegZeroOddSignReasonable : Prop :=
  ∀ n : Int, ReasonableInt n → n % 2 = 1 → n.natAbs < 2^53 →
    ∃ r, powFF (F64.neg F64.zero) (F64.ofInt n) = .ok r ∧ F64.signbit r = true

theorem powNegZeroOddSignReasonable_weaken (h : powNegZeroOddSign) :
    powNegZeroOddSignReasonable := fun n _ => h n

open JuliaLean.Float in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 4096 in
theorem powNegZeroOddSignReasonable_refuted : ¬ powNegZeroOddSignReasonable := by
  intro h
  obtain ⟨r, hr, hs⟩ := h 24577 (by decide) (by decide) (by decide)
  have hv : powFF (F64.neg F64.zero) (F64.ofInt 24577) = .ok F64.zero := by decide
  rw [hv] at hr
  cases hr
  exact absurd hs (by decide)

open JuliaLean.Reasonable in
def rem2piFloat32RangeReasonable : Prop :=
  ∀ x : F32, ReasonableFl (JuliaLean.Promotion.Fl.ofBits x.toNat :
      JuliaLean.Promotion.Fl JuliaLean.Promotion.single) → F32.isfinite x = true →
    0 ≤ (F32.toRat (mod2pi32 x)).1 ∧
      (F32.toRat (mod2pi32 x)).1 * 10^17 < 628318530717958648 * ((F32.toRat (mod2pi32 x)).2 : Int)

theorem rem2piFloat32RangeReasonable_weaken (h : rem2piFloat32Range) :
    rem2piFloat32RangeReasonable := fun x _ => h x

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
set_option exponentiation.threshold 4096 in
theorem rem2piFloat32RangeReasonable_refuted : ¬ rem2piFloat32RangeReasonable := by
  intro h
  have bad := h (BitVec.ofNat 32 0xb2800000) (by decide) (by decide)
  exact absurd bad.2 (by decide)

/-- Registry entries of this area. -/
def entries : List Entry := [
  { id := "mathfuncs-pow-negzero-odd", juliaFile := "base/special/pow.jl",
    juliaFns := ["^(::Float64, ::Float64)"],
    statement := "(-0.0)^Float64(n) is -0.0 or -Inf for every odd integer n with |n| < 2^53.",
    source := "IEEE 754-2019 9.2.1 pow; agreement with ^(::Float64, ::Integer), base/special/pow.jl:7-31,58-75", status := .refuted,
    prop := ``powNegZeroOddSign, thm := some ``powNegZeroOddSign_refuted,
    rprop := some ``powNegZeroOddSignReasonable, rweaken := some ``powNegZeroOddSignReasonable_weaken,
    rstatus := .refuted, rthm := some ``powNegZeroOddSignReasonable_refuted,
    issue := "none found (queries: negative zero power odd, pow -0.0 odd, signed zero pow, pow_body zero, pow negative zero, power negative zero sign)",
    notes := "(-0.0)^24577.0 === 0.0 and (-0.0)^-24577.0 === Inf, but (-0.0)^24577 === -0.0: line 22 ignores odd exponents outside the power-by-squaring range." },
  { id := "mathfuncs-exp2-int128-wrap", juliaFile := "base/special/exp.jl",
    juliaFns := ["exp2(::Int128)"],
    statement := "exp2(x) == 0.0 for every Int128 x < -1074.",
    source := "base/special/exp.jl:354 (exp2 docstring: 2^x)", status := .proven,
    prop := ``exp2Int128Underflow, thm := some ``exp2Int128Underflow_proven,
    issue := "none found (queries: exp2 Int128, exp2 integer overflow, exp2)",
    notes := "The earlier implementation returned 1.6e-322 for exp2(-(Int128(2)^64) - 1069); master now checks underflow before reducing to UInt." },
  { id := "mathfuncs-exp2-bitinteger-underflow", juliaFile := "base/special/exp.jl",
    juliaFns := ["exp2(::Base.BitInteger)"],
    statement := "exp2(x) == 0.0 for every fixed-width integer x < -1074.",
    source := "exp2 docstring; base/special/exp.jl:391-405", status := .proven,
    prop := ``exp2BitIntegerUnderflow, thm := some ``exp2BitIntegerUnderflow_proven },
  { id := "mathfuncs-exp2-bitinteger-exact", juliaFile := "base/special/exp.jl",
    juliaFns := ["exp2(::Base.BitInteger)"],
    statement := "exp2(x) is the exact binary64 power of two for every fixed-width integer exponent, with overflow to infinity and underflow to zero.",
    source := "exp2 docstring; base/special/exp.jl:391-405", status := .proven,
    prop := ``exp2BitIntegerExact, thm := some ``exp2BitIntegerExact_proven },
  { id := "mathfuncs-rem2pi-float32-range", juliaFile := "base/special/rem2pi.jl",
    juliaFns := ["mod2pi(::Float32)", "rem2pi(::Float32, RoundDown)"],
    statement := "mod2pi(x) lies in [0, 2pi) for every finite Float32 x.",
    source := "base/math.jl:1223 (mod2pi docstring)", status := .refuted,
    prop := ``rem2piFloat32Range, thm := some ``rem2piFloat32Range_refuted,
    rprop := some ``rem2piFloat32RangeReasonable, rweaken := some ``rem2piFloat32RangeReasonable_weaken,
    rstatus := .refuted, rthm := some ``rem2piFloat32RangeReasonable_refuted,
    issue := "none found (queries: mod2pi Float32, rem2pi Float32, mod2pi range, rem2pi range, mod2pi returns 2pi, mod2pi, rem2pi)",
    notes := "mod2pi(-nextfloat(0f0)) == 6.2831855f0 > 2pi: Float32(rem2pi(Float64(x))) rounds to Float32(2pi). Documentation-level (P3)." },
  { id := "mathfuncs-rempio2-kernel-sign", juliaFile := "base/special/rem_pio2.jl",
    juliaFns := ["Base.Math.rem_pio2_kernel(::Float64)"],
    statement := "rem_pio2_kernel(x) returns k > 0 for x > 0 and k < 0 for x <= 0, for every finite Float64.",
    source := "base/special/rem_pio2.jl:218 (rem_pio2_kernel docstring)", status := .refuted,
    prop := ``remPio2KernelSign, thm := some ``remPio2KernelSign_refuted,
    rprop := some ``remPio2KernelSignReasonable, rweaken := some ``remPio2KernelSignReasonable_weaken,
    rstatus := .refuted, rthm := some ``remPio2KernelSignReasonable_refuted,
    issue := "none found (queries: rem_pio2_kernel, paynehanek quadrant, rem2pi, Payne-Hanek); related #63574",
    notes := "rem_pio2_kernel(-3.0e300) returns k = 0; the Payne-Hanek branch returns the quadrant mod 4 only." },
  { id := "mathfuncs-copysign-float", juliaFile := "base/floatfuncs.jl",
    juliaFns := ["copysign(::Float64, ::Float64)"],
    statement := "copysign(x, y) has the sign bit of y and the magnitude bits of x, for every Float64 pair.",
    source := "base/number.jl:260 (copysign docstring)", status := .proven,
    prop := ``copysignFloatSpec, thm := some ``copysignFloatSpec_proven },
  { id := "mathfuncs-flipsign-float", juliaFile := "base/floatfuncs.jl",
    juliaFns := ["flipsign(::Float64, ::Float64)"],
    statement := "flipsign(x, y) keeps the magnitude of x and flips its sign bit iff y has its sign bit set.",
    source := "base/number.jl:244 (flipsign docstring)", status := .proven,
    prop := ``flipsignFloatSpec, thm := some ``flipsignFloatSpec_proven },
  { id := "mathfuncs-exp-zero", juliaFile := "base/special/exp.jl",
    juliaFns := ["exp(::Float64)", "exp2(::Float64)", "exp10(::Float64)", "expm1(::Float64)"],
    statement := "exp, exp2, exp10 of ±0.0 are 1.0 and expm1(±0.0) === ±0.0.",
    source := "base/special/exp.jl:337,495 (exp/expm1 docstrings), IEEE 754", status := .proven,
    prop := ``expZero, thm := some ``expZero_proven },
  { id := "mathfuncs-log-one", juliaFile := "base/special/log.jl",
    juliaFns := ["log(::Float64)", "log2(::Float64)", "log10(::Float64)", "log1p(::Float64)"],
    statement := "log, log2, log10 of 1.0 are +0.0 and log1p(±0.0) === ±0.0.",
    source := "base/math.jl:538,616 (docstring examples), IEEE 754", status := .proven,
    prop := ``logOne, thm := some ``logOne_proven },
  { id := "mathfuncs-log-zero", juliaFile := "base/special/log.jl",
    juliaFns := ["log(::Float64)", "log2(::Float64)", "log10(::Float64)", "log1p(::Float64)"],
    statement := "log, log2, log10 of ±0.0 are -Inf and log1p(-1.0) == -Inf.",
    source := "IEEE 754-2019 9.2.1 log", status := .proven,
    prop := ``logZero, thm := some ``logZero_proven },
  { id := "mathfuncs-log-domain", juliaFile := "base/special/log.jl",
    juliaFns := ["log(::Float64)", "log2(::Float64)", "log10(::Float64)"],
    statement := "log, log2, log10 throw DomainError for every negative Float64, -Inf included.",
    source := "base/math.jl:511,550,583 (docstrings)", status := .proven,
    prop := ``logNegDomain, thm := some ``logNegDomain_proven },
  { id := "mathfuncs-log1p-domain", juliaFile := "base/special/log.jl",
    juliaFns := ["log1p(::Float64)"],
    statement := "log1p throws DomainError for every Float64 below -1.",
    source := "base/math.jl:608-609 (log1p docstring)", status := .proven,
    prop := ``log1pDomain, thm := some ``log1pDomain_proven },
  { id := "mathfuncs-log2-pow2", juliaFile := "base/special/log.jl",
    juliaFns := ["log2(::Float64)"],
    statement := "log2(2^k) === Float64(k) for every binary64 power of two, -1074 <= k <= 1023.",
    source := "base/math.jl:570 (log2 docstring example, generalised)", status := .proven,
    prop := ``log2Pow2Exact, thm := some ``log2Pow2Exact_proven },
  { id := "mathfuncs-exp2-integer", juliaFile := "base/special/exp.jl",
    juliaFns := ["exp2(::Float64)"],
    statement := "exp2(Float64(k)) === 2^k for every integer -1074 <= k <= 1023.",
    source := "base/special/exp.jl:360 (exp2 docstring example, generalised)", status := .proven,
    prop := ``exp2IntegerExact, thm := some ``exp2IntegerExact_proven },
  { id := "mathfuncs-exp10-log10-integer", juliaFile := "base/special/exp.jl",
    juliaFns := ["exp10(::Float64)", "log10(::Float64)"],
    statement := "exp10(k) === 10.0^k and log10(10.0^k) === k for 0 <= k <= 22.",
    source := "base/special/exp.jl:381, base/math.jl:589 (docstring examples, generalised)", status := .proven,
    prop := ``exp10Log10Exact, thm := some ``exp10Log10Exact_proven },
  { id := "mathfuncs-pow-zero-exponent", juliaFile := "base/special/pow.jl",
    juliaFns := ["^(::Float64, ::Float64)", "^(::Float64, ::Integer)"],
    statement := "x^0.0, x^-0.0 and x^0 are 1.0 for every Float64 x, NaN included.",
    source := "IEEE 754-2019 pow(x, ±0) = 1; base/special/pow.jl:17,60", status := .proven,
    prop := ``powZeroExponent, thm := some ``powZeroExponent_proven },
  { id := "mathfuncs-pow-one-base", juliaFile := "base/special/pow.jl",
    juliaFns := ["^(::Float64, ::Float64)"],
    statement := "1.0^y == 1.0 for every Float64 y, NaN and infinities included.",
    source := "IEEE 754-2019 pow(+1, y) = 1; base/special/pow.jl:9", status := .proven,
    prop := ``powOneBase, thm := some ``powOneBase_proven },
  { id := "mathfuncs-pow-zero-neg-one", juliaFile := "base/special/pow.jl",
    juliaFns := ["^(::Float64, ::Float64)", "^(::Float64, ::Integer)"],
    statement := "(±0.0)^-1.0 and (±0.0)^-1 are ±Inf.",
    source := "IEEE 754-2019 pow(±0, y) for odd negative integer y", status := .proven,
    prop := ``powZeroNegOne, thm := some ``powZeroNegOne_proven },
  { id := "mathfuncs-pow-one-exponent", juliaFile := "base/special/pow.jl",
    juliaFns := ["^(::Float64, ::Float64)", "^(::Float64, ::Integer)"],
    statement := "x^1.0 === x and x^1 === x for every non-NaN Float64 x.",
    source := "invariant (IEEE 754 pow(x, 1) = x)", status := .proven,
    prop := ``powOneExponent, thm := some ``powOneExponent_proven },
  { id := "mathfuncs-sincospi-consistent", juliaFile := "base/special/trig.jl",
    juliaFns := ["sincospi(::Float64)", "sinpi(::Float64)", "cospi(::Float64)"],
    statement := "sincospi(x) === (sinpi(x), cospi(x)) for every non-infinite Float64 x.",
    source := "base/special/trig.jl:995 (sincospi docstring)", status := .proven,
    prop := ``sincospiConsistent, thm := some ``sincospiConsistent_proven },
  { id := "mathfuncs-cospi-even", juliaFile := "base/special/trig.jl",
    juliaFns := ["cospi(::Float64)"],
    statement := "cospi(-x) === cospi(x) for every Float64 x.",
    source := "invariant (cos is even)", status := .proven,
    prop := ``cospiEven, thm := some ``cospiEven_proven },
  { id := "mathfuncs-sinpi-odd", juliaFile := "base/special/trig.jl",
    juliaFns := ["sinpi(::Float64)"],
    statement := "sinpi(-x) === -sinpi(x) for every non-NaN Float64 x.",
    source := "invariant (sin is odd)", status := .proven,
    prop := ``sinpiOdd, thm := some ``sinpiOdd_proven },
  { id := "mathfuncs-pitrig-special", juliaFile := "base/special/trig.jl",
    juliaFns := ["sinpi(::Float64)", "cospi(::Float64)", "tanpi(::Float64)", "sincospi(::Float64)"],
    statement := "sinpi, cospi, tanpi, sincospi throw DomainError for ±Inf and return NaN for NaN.",
    source := "base/special/trig.jl:930,964,998,1037 (docstrings)", status := .proven,
    prop := ``piTrigSpecial, thm := some ``piTrigSpecial_proven },
  { id := "mathfuncs-pitrig-large", juliaFile := "base/special/trig.jl",
    juliaFns := ["sinpi(::Float64)", "cospi(::Float64)", "tanpi(::Float64)"],
    statement := "For finite |x| >= 2^53, sinpi(x) and tanpi(x) are copysign(0.0, x) and cospi(x) == 1.0.",
    source := "invariant (such x are even integers); base/special/trig.jl:941,975,1054", status := .proven,
    prop := ``piTrigLarge, thm := some ``piTrigLarge_proven },
  { id := "mathfuncs-rem2pi-small-exact", juliaFile := "base/special/rem2pi.jl",
    juliaFns := ["rem2pi(::Float64, ::RoundingMode)", "mod2pi(::Float64)"],
    statement := "rem2pi(x, r) === x when the rounded quotient is zero: |x| < pi (Nearest), 0 <= x < 2pi (Down), -2pi < x <= 0 (Up), |x| <= 2pi (ToZero).",
    source := "base/math.jl:1193-1195 (rem2pi docstring)", status := .proven,
    prop := ``rem2piSmallExact, thm := some ``rem2piSmallExact_proven },
  { id := "mathfuncs-rem2pi-nonfinite", juliaFile := "base/special/rem2pi.jl",
    juliaFns := ["rem2pi(::Float64, ::RoundingMode)"],
    statement := "rem2pi of NaN or ±Inf is NaN in each of the four rounding modes.",
    source := "IEEE 754 remainder; base/special/rem2pi.jl:15-16,41-42,69-70,101-102", status := .proven,
    prop := ``rem2piNonfinite, thm := some ``rem2piNonfinite_proven },
  { id := "mathfuncs-cbrt-special", juliaFile := "base/special/cbrt.jl",
    juliaFns := ["cbrt(::Float64)"],
    statement := "cbrt(±0.0) === ±0.0, cbrt(±Inf) === ±Inf, cbrt(NaN) is NaN.",
    source := "IEEE 754-2019 rootn(x, 3); base/special/cbrt.jl:144-150", status := .proven,
    prop := ``cbrtSpecial, thm := some ``cbrtSpecial_proven },
  { id := "mathfuncs-cbrt-exact-cubes", juliaFile := "base/special/cbrt.jl",
    juliaFns := ["cbrt(::Float64)"],
    statement := "cbrt(±k^3) === ±k for every integer 1 <= k <= 1024.",
    source := "invariant (cube root of an exactly representable cube is exact; cbrt.jl:135 error < 0.667 ulp)", status := .proven,
    prop := ``cbrtExactCubes, thm := some ``cbrtExactCubes_proven }
]

end JuliaLean.MathFuncs
