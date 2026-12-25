import JuliaLean.Proofs.base.rational.RationalRangesAndRounding
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.rational.Models1Group20

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Reasonable

/-!
Independent complex rational integer-power contract. Exact Gaussian integer
powers below use repeated multiplication in unbounded mathematics solely as
a specification, independently of the source's exponentiation-by-squaring
control flow, native checked arithmetic, and machine exponent negation.
Every native exponent and normalized real/imaginary input component remains
in the domain. No success, nonzero, finite-value, or safe-intermediate
assumption is a precondition of the public property.
-/

/-- Mathematical Gaussian integer power, specified by ordinary repeated
multiplication; this is not an executable Julia arithmetic model. -/
def complexPowerGaussian (a b : Int) : Nat → Int × Int
  | 0 => (1, 0)
  | k + 1 =>
      let p := complexPowerGaussian a b k
      (p.1 * a - p.2 * b, p.1 * b + p.2 * a)

/-- A normalized finite fraction fits the component type after exact gcd
reduction. This is only a conclusion-side success criterion and never
restricts the quantified native input domain. -/
def ComplexPowerFractionFits (t : IntTy) (n d : Int) : Prop :=
  let g : Int := Int.ofNat (Nat.gcd n.natAbs d.natAbs)
  0 < d ∧ g ≠ 0 ∧ RoundedFits t (n.tdiv g) ∧ RoundedFits t (d.tdiv g)

/-- Exact finite complex value, with positive result denominators preventing
vacuous cross-product comparisons with rational infinity. -/
def ComplexPowerFiniteValue {t : IntTy}
    (out : JuliaLean.base.complex.Complex (Rat t)) (nr ni d : Int) : Prop :=
  Normalized out.re ∧ Normalized out.im ∧
    0 < out.re.den.val ∧ 0 < out.im.den.val ∧
    out.re.num.val * d = nr * out.re.den.val ∧
    out.im.num.val * d = ni * out.im.den.val

/-- Canonical complex zero, an independent value invariant. -/
def ComplexPowerZero {t : IntTy}
    (out : JuliaLean.base.complex.Complex (Rat t)) : Prop :=
  out.re.num.val = 0 ∧ out.re.den.val = 1 ∧
  out.im.num.val = 0 ∧ out.im.den.val = 1

/-- Canonical complex multiplicative identity. -/
def ComplexPowerOne {t : IntTy}
    (out : JuliaLean.base.complex.Complex (Rat t)) : Prop :=
  out.re.num.val = 1 ∧ out.re.den.val = 1 ∧
  out.im.num.val = 0 ∧ out.im.den.val = 1

/-- Error classes of checked rational arithmetic and integer power. Invalid
rational intermediates may raise ArgumentError or DivideError; native
checked operations raise OverflowError, and the integer-power implementation
has a DomainError branch. Message text is not assumed by the contract. -/
def ComplexPowerAllowedError (e : JlError) : Prop :=
  e = .divideError ∨
  (∃ message, e = .overflowError message) ∨
  (∃ message, e = .argumentError message) ∨
  (∃ message, e = .domainError message)

/-- Finite numerical correctness includes all failures, and demands a
successful exact value whenever both normalized mathematical components are
representable. Intermediate source values need not fit: the mathematical
contract remains able to expose their avoidable overflow. -/
def ComplexPowerFiniteOutcome {t : IntTy}
    (run : Jl (JuliaLean.base.complex.Complex (Rat t))) (nr ni d : Int) : Prop :=
  (∀ out, run = .ok out → ComplexPowerFiniteValue out nr ni d) ∧
  ((ComplexPowerFractionFits t nr d ∧ ComplexPowerFractionFits t ni d) →
    ∃ out, run = .ok out ∧ ComplexPowerFiniteValue out nr ni d)

/-- The documented mathematical integer-power promise, over the full
concrete native component/exponent family. Finite exact values are specified
through Gaussian powers and gcd-reduced representability. Negative powers
of complex zero report DivideError. For nonfinite inputs, a negative power
returns canonical zero, exponent zero returns one, exponent one preserves
the input, and other successful powers remain nonfinite. Every returned
component is normalized, and every error is explicitly classified.

This statement is intentionally unproved and falsifiable: the source eagerly
squares even for exponent zero/one, can overflow in a representable-result
calculation, and wraps negation of the minimum native exponent. None of those
cases is discarded with a success or safe-range assumption. -/
def PowerNativeComplexIntegerCorrect : Prop :=
  ∀ (t s : IntTy) (z : JuliaLean.base.complex.Complex (Rat t)) (n : JInt s),
    Normalized z.re → Normalized z.im →
    let run := powerNativeComplexInteger z n
    (∀ out, run = .ok out → Normalized out.re ∧ Normalized out.im) ∧
    (∀ e, run = .error e → ComplexPowerAllowedError e) ∧
    (if 0 < z.re.den.val ∧ 0 < z.im.den.val then
      let a := z.re.num.val * z.im.den.val
      let b := z.im.num.val * z.re.den.val
      let d := z.re.den.val * z.im.den.val
      let norm := a * a + b * b
      if n.val < 0 ∧ norm = 0 then run = .error .divideError
      else if n.val < 0 then
        let p := complexPowerGaussian a (-b) n.val.natAbs
        let scale := d ^ n.val.natAbs
        ComplexPowerFiniteOutcome run (scale * p.1) (scale * p.2)
          (norm ^ n.val.natAbs)
      else
        let p := complexPowerGaussian a b n.val.natAbs
        ComplexPowerFiniteOutcome run p.1 p.2 (d ^ n.val.natAbs)
    else if n.val < 0 then
      ∃ out, run = .ok out ∧ ComplexPowerZero out
    else if n.val = 0 then
      ∃ out, run = .ok out ∧ ComplexPowerOne out
    else if n.val = 1 then run = .ok z
    else
      ∀ out, run = .ok out → out.re.den.val = 0 ∨ out.im.den.val = 0)

def PowerNativeComplexIntegerCorrectReasonable : Prop :=
  ∀ (t s : IntTy) (z : JuliaLean.base.complex.Complex (Rat t)) (n : JInt s),
    ReasonableJInt z.re.num → ReasonableJInt z.re.den →
    ReasonableJInt z.im.num → ReasonableJInt z.im.den →
    ReasonableJInt n →
    Normalized z.re → Normalized z.im →
    let run := powerNativeComplexInteger z n
    (∀ out, run = .ok out → Normalized out.re ∧ Normalized out.im) ∧
    (∀ e, run = .error e → ComplexPowerAllowedError e) ∧
    (if 0 < z.re.den.val ∧ 0 < z.im.den.val then
      let a := z.re.num.val * z.im.den.val
      let b := z.im.num.val * z.re.den.val
      let d := z.re.den.val * z.im.den.val
      let norm := a * a + b * b
      if n.val < 0 ∧ norm = 0 then run = .error .divideError
      else if n.val < 0 then
        let p := complexPowerGaussian a (-b) n.val.natAbs
        let scale := d ^ n.val.natAbs
        ComplexPowerFiniteOutcome run (scale * p.1) (scale * p.2)
          (norm ^ n.val.natAbs)
      else
        let p := complexPowerGaussian a b n.val.natAbs
        ComplexPowerFiniteOutcome run p.1 p.2 (d ^ n.val.natAbs)
    else if n.val < 0 then
      ∃ out, run = .ok out ∧ ComplexPowerZero out
    else if n.val = 0 then
      ∃ out, run = .ok out ∧ ComplexPowerOne out
    else if n.val = 1 then run = .ok z
    else
      ∀ out, run = .ok out → out.re.den.val = 0 ∨ out.im.den.val = 0)

theorem PowerNativeComplexIntegerCorrectReasonable_weaken :
    PowerNativeComplexIntegerCorrect → PowerNativeComplexIntegerCorrectReasonable :=
  fun h t s z n _ _ _ _ _ hre him => h t s z n hre him

end JuliaLean.Proofs.base.rational.Models1Group20

namespace JuliaLean.Derived.Topic10.Group2

open JuliaLean JuliaLean.base.rational
open JuliaLean.Proofs.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.Models1Group20

def g20PowerTwelve : JuliaLean.base.complex.Complex (Rat .i8) :=
  ⟨⟨JInt.lit .i8 12, JInt.lit .i8 1⟩,
   ⟨JInt.lit .i8 0, JInt.lit .i8 1⟩⟩

set_option maxRecDepth 4096 in
theorem g20PowerTwelveZeroRun :
    powerNativeComplexInteger g20PowerTwelve (JInt.lit .i8 0) =
      .error (.overflowError "12 * 12 overflowed for type Int8") := by
  decide

set_option maxRecDepth 4096 in
theorem Models1G20PowerNativeComplexInteger_refuted :
    ¬ JuliaLean.Proofs.base.rational.Models1Group20.PowerNativeComplexIntegerCorrect := by
  intro h
  have hx := h .i8 .i8 g20PowerTwelve (JInt.lit .i8 0)
    (by unfold Normalized g20PowerTwelve; decide)
    (by unfold Normalized g20PowerTwelve; decide)
  have hout : ComplexPowerFiniteOutcome
      (powerNativeComplexInteger g20PowerTwelve (JInt.lit .i8 0)) 1 0 1 := hx.2.2
  have hfit : ComplexPowerFractionFits .i8 1 1 ∧ ComplexPowerFractionFits .i8 0 1 := by
    unfold ComplexPowerFractionFits RoundedFits
    decide
  obtain ⟨out, hrun, _⟩ := hout.2 hfit
  rw [g20PowerTwelveZeroRun] at hrun
  cases hrun

set_option maxRecDepth 4096 in
theorem Models1G20PowerNativeComplexIntegerReasonable_refuted :
    ¬ JuliaLean.Proofs.base.rational.Models1Group20.PowerNativeComplexIntegerCorrectReasonable := by
  intro h
  have hx := h .i8 .i8 g20PowerTwelve (JInt.lit .i8 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Normalized g20PowerTwelve; decide)
    (by unfold Normalized g20PowerTwelve; decide)
  have hout : ComplexPowerFiniteOutcome
      (powerNativeComplexInteger g20PowerTwelve (JInt.lit .i8 0)) 1 0 1 := hx.2.2
  have hfit : ComplexPowerFractionFits .i8 1 1 ∧ ComplexPowerFractionFits .i8 0 1 := by
    unfold ComplexPowerFractionFits RoundedFits
    decide
  obtain ⟨out, hrun, _⟩ := hout.2 hfit
  rw [g20PowerTwelveZeroRun] at hrun
  cases hrun


end JuliaLean.Derived.Topic10.Group2

namespace JuliaLean.Proofs.base.rational.Models1Group20

open JuliaLean.Registry
open JuliaLean JuliaLean.base.rational JuliaLean.base.rational.Models1Group20

/-- Registry entry for the source-637 closure. -/
def complexPowerEntries : List JuliaLean.Registry.Entry := [
  { id := "intarith-complex-rational-zero-power-overflow", juliaFile := "base/rational.jl",
    juliaFns := ["^(z::Complex{<:Rational}, n::Integer)"],
    statement := "For every complex value with normalized native rational components and every native signed or unsigned exponent, successful finite powers are the exact Gaussian rational powers, representable mathematical results succeed, negative powers of zero report DivideError, nonfinite negative powers return zero, exponent zero returns one, exponent one preserves its input, and every error is an explicit rational arithmetic or power-domain error class.",
    source := "base/rational.jl:637-639; base/complex.jl:283-295,358; base/intfuncs.jl:399-443; doc/src/manual/mathematical-operations.md:10-23; doc/src/manual/complex-and-rational-numbers.md:180-247",
    issue := "Counterexample confirmed on release and pinned master; duplicate search and runtime evidence: bugs/intarith-complex-rational-zero-power-overflow.yaml.", status := .refuted,
    prop := ``JuliaLean.Proofs.base.rational.Models1Group20.PowerNativeComplexIntegerCorrect,
    thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20PowerNativeComplexInteger_refuted,
    rprop := some ``JuliaLean.Proofs.base.rational.Models1Group20.PowerNativeComplexIntegerCorrectReasonable,
    rweaken := some ``JuliaLean.Proofs.base.rational.Models1Group20.PowerNativeComplexIntegerCorrectReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20PowerNativeComplexIntegerReasonable_refuted,
    notes := "Counterexample confirmed on Julia 1.13.2 and pinned master. See bugs/intarith-complex-rational-zero-power-overflow.yaml." }
]

end JuliaLean.Proofs.base.rational.Models1Group20


namespace JuliaLean.Proofs.base.rational.Models1Group20

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20

/-- Mathematical native range; used only in specifications. -/
abbrev GcdxFits (t : IntTy) (n : Int) : Prop := t.min ≤ n ∧ n ≤ t.max

def GcdxArgument {A : Type} (run : Jl A) : Prop :=
  ∃ message, run = .error (.argumentError message)

def GcdxInexact {A : Type} (run : Jl A) : Prop :=
  ∃ message, run = .error (.inexactError message)

def GcdxOverflow {A : Type} (run : Jl A) : Prop :=
  ∃ message, run = .error (.overflowError message)

def GcdxDomain {A : Type} (run : Jl A) : Prop :=
  ∃ message, run = .error (.domainError message)

/-- The mixed signed/unsigned magnitude conversion fails exactly at the signed
minimum when the result has unsigned signedness at the same width. Negating
that minimum still leaves a negative signed integer, which cannot be converted
to the unsigned promotion type. Wider result types avoid this boundary.
This condition is expressed using type bounds and original mathematical values;
it does not invoke the mixed-promotion or gcd models.
Source: base/intfuncs.jl:146-150,155-160,276-285. -/
abbrev GcdxMixedMagnitudeInexact (t s : IntTy) (a b : Int) : Prop :=
  t.signed ≠ s.signed ∧ (t.promote s).signed = false ∧
    ((t.signed = true ∧ a = (t.promote s).toSigned.min) ∨
     (s.signed = true ∧ b = (t.promote s).toSigned.min))

/-- The finite integer gcdx coefficients satisfy Bezout modulo their native
width for the actual wrapped local-idiv inputs. This remains meaningful for
signed component arithmetic whose unchecked idiv products have overflowed.
The rational gcd numerator/denominator are specified independently elsewhere;
no unsupported Bezout identity for the unwrapped original rationals is assumed.
Documentation: base/intfuncs.jl:194-234; source: base/rational.jl:670-671. -/
def GcdxWrappedBezout (r : IntTy) (a b x y : Int) : Prop :=
  let g : Int := Int.ofNat (Nat.gcd x.natAbs y.natAbs)
  (a * x + b * y - g) % (2 : Int) ^ r.bits = 0

/-- Complete native rational gcdx outcome, including all source-ordered error
classes. Mixed finite/infinite inputs fail first. The mixed magnitude boundary
can reject the numerator gcd before any denominator work; an unrepresentable
numerator gcd or denominator lcm raises OverflowError. Zero and infinity use
the direct coefficient branch. In the finite branch the two exact scaled
integer arguments are reduced modulo their actual local-idiv result widths;
integer gcdx can then fail with InexactError during mixed promotion or with
DomainError when its own nonnegative gcd cannot fit. Every remaining case must
return a normalized rational gcd and computed modular Bezout coefficients.

The whole normalized domain is covered: none of the error or success conditions
is a premise on a public property. This specification uses only mathematical
gcd/lcm, integer bounds, integer quotients and modular arithmetic.
Sources: base/rational.jl:650-655,662-674;
base/intfuncs.jl:54-66,136-160,194-260,276-285. -/
def NativeRationalGcdxOutcome {t s : IntTy} (x : Rat t) (y : Rat s)
    (run : Jl (NativeRationalGcdxResult t s)) : Prop :=
  let p := t.promote s
  let gn : Int := Int.ofNat (Nat.gcd x.num.val.natAbs y.num.val.natAbs)
  let ld : Int := Int.ofNat (Nat.lcm x.den.val.natAbs y.den.val.natAbs)
  if (x.den.val = 0 ∧ y.den.val ≠ 0) ∨ (x.den.val ≠ 0 ∧ y.den.val = 0) then
    GcdxArgument run
  else if GcdxMixedMagnitudeInexact t s x.num.val y.num.val then
    GcdxInexact run
  else if ¬ GcdxFits p gn then
    GcdxOverflow run
  else if ¬ GcdxFits p ld then
    GcdxOverflow run
  else if gn = 0 then
    ∃ (c : Rat p) (a b : JInt p),
      run = .ok (c, .direct a b) ∧ Normalized c ∧
      c.num.val = 0 ∧ c.den.val = 1 ∧ a.val = 0 ∧ b.val = 0
  else if ld = 0 then
    ∃ (c : Rat p) (a b : JInt p),
      run = .ok (c, .direct a b) ∧ Normalized c ∧
      c.num.val = 1 ∧ c.den.val = 0 ∧ a.val = 1 ∧ b.val = 1
  else
    let tx := gcdxIdivResultTy t p
    let ty := gcdxIdivResultTy s p
    let r := gcdxComputedCoefficientTy t s
    let ix := x.num.val.tdiv gn * ld.tdiv x.den.val
    let iy := y.num.val.tdiv gn * ld.tdiv y.den.val
    let wx := wrapInt tx ix
    let wy := wrapInt ty iy
    let integerGcd : Int := Int.ofNat (Nat.gcd wx.natAbs wy.natAbs)
    if GcdxMixedMagnitudeInexact tx ty wx wy then
      GcdxInexact run
    else if ¬ GcdxFits r integerGcd then
      GcdxDomain run
    else
      ∃ (c : Rat p) (a b : JInt r),
        run = .ok (c, .computed a b) ∧ Normalized c ∧
        c.num.val = gn ∧ c.den.val = ld ∧
        GcdxWrappedBezout r a.val b.val wx wy

/-- Every ordered pair of native integer component types, every finite or
infinite normalized rational pair, and every source error branch. Computed
coefficients retain their actual type even when it differs from the rational
gcd component. No successful-run or representability premise is imposed.
Sources: base/rational.jl:662-674; base/intfuncs.jl:194-234. -/
def NativeRationalGcdxCorrect : Prop :=
  ∀ (t s : IntTy) (x : Rat t) (y : Rat s),
    Normalized x → Normalized y →
      NativeRationalGcdxOutcome x y (gcdxRationalNative x y)

/-- Complete independent local-idiv outcome on normalized native rationals.
The numerator division fails before the denominator division when its divisor
is zero or its two signed operands form typemin / -1. Otherwise a zero original
rational denominator fails the second division. All other cases succeed with
the product of the mathematical truncating quotients, wrapped once to the
actual product type. Wrapping earlier mixed signedness quotients gives the
same residue because both quotient types and the product have the maximum
input width. Source: base/rational.jl:670; base/int.jl:275-276,353-358,1092-1100. -/
def NativeGcdxIdivOutcome {t p : IntTy} (x : Rat t) (c : Rat p)
    (run : Jl (JInt (gcdxIdivResultTy t p))) : Prop :=
  let numeratorType := JuliaLean.base.div.divMixedResultTy t p
  let firstFailure := c.num.val = 0 ∨
    (t.signed = true ∧ p.signed = true ∧
      x.num.val = numeratorType.min ∧ c.num.val = -1)
  if firstFailure then
    run = .error .divideError
  else if x.den.val = 0 then
    run = .error .divideError
  else
    ∃ out, run = .ok out ∧ out.val =
      wrapInt (gcdxIdivResultTy t p)
        (x.num.val.tdiv c.num.val * c.den.val.tdiv x.den.val)

/-- The standalone source670 binding covers all native type pairs, finite and
infinite normalized inputs, zero numerator divisors, signed division overflow
and unchecked multiplication overflow without narrowing its input domain.
Source: base/rational.jl:662-674, local idiv at 670. -/
def NativeGcdxIdivCorrect : Prop :=
  ∀ (t p : IntTy) (x : Rat t) (c : Rat p),
    Normalized x → Normalized c → NativeGcdxIdivOutcome x c (gcdxIdivNative x c)

end JuliaLean.Proofs.base.rational.Models1Group20

namespace JuliaLean.Proofs.base.rational

end JuliaLean.Proofs.base.rational

namespace JuliaLean.Derived.Topic10.Group2
open JuliaLean JuliaLean.base.promotion JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.Models1Group20


def g20IntegerPromotion : Option IntTy → Option IntTy → PrimitiveType
  | none, none => .bool
  | none, some s => .int s
  | some t, none => .int t
  | some t, some s => .int (t.promote s)

section G20PromotionTables
attribute [local simp]
  JuliaLean.base.promotion.primitivePromoteType
  JuliaLean.base.promotion.promoteType
  JuliaLean.base.promotion.promoteTypeDispatch_unfold
  JuliaLean.base.promotion.promoteRuleDispatch
  JuliaLean.base.promotion.promoteResultDispatch
  JuliaLean.base.promotion.primitivePromoteRule
  JuliaLean.base.promotion.primitiveTypeOfPType
  JuliaLean.base.promotion.primitivePType
  JuliaLean.base.promotion.primitiveBoolRuleWitness
  JuliaLean.base.promotion.primitiveIntName
  JuliaLean.base.promotion.primitiveFloatName
  JuliaLean.base.int.promote_rule
  JuliaLean.base.int.promote_rule_Int16
  JuliaLean.base.int.promote_rule_Int32
  JuliaLean.base.int.promote_rule_Int64
  JuliaLean.base.int.promote_rule_Int128
  JuliaLean.base.int.promote_rule_UInt16
  JuliaLean.base.int.promote_rule_UInt32
  JuliaLean.base.int.promote_rule_UInt64
  JuliaLean.base.int.promote_rule_UInt128
  JuliaLean.base.int.promote_rule_UInt8_Int8
  JuliaLean.base.int.promote_rule_UInt16_Int16
  JuliaLean.base.int.promote_rule_UInt32_Int32
  JuliaLean.base.int.promote_rule_UInt64_Int64
  JuliaLean.base.int.promote_rule_UInt128_Int128
  JuliaLean.base.float.promote_rule_float_int
  JuliaLean.base.float.promote_rule_float
  JuliaLean.base.float.promote_rule_float_Bool
  JuliaLean.base.float.promote_rule_Float64_UInt128
  JuliaLean.base.float.promote_rule_Float64_Int128
  JuliaLean.base.float.promote_rule_Float32_UInt128
  JuliaLean.base.float.promote_rule_Float32_Int128
  JuliaLean.base.float.promote_rule_Float16_UInt128
  JuliaLean.base.float.promote_rule_Float16_Int128
  JuliaLean.base.float.promote_rule_Float32_Float16
  JuliaLean.base.float.promote_rule_Float64_Float16
  JuliaLean.base.float.promote_rule_Float64_Float32
  JuliaLean.base.promotion.pEqual
  JuliaLean.base.promotion.pIsType
  JuliaLean.base.promotion.pListEqual
  JuliaLean.base.promotion.pOptionEqual
  JuliaLean.base.promotion.promoteTypePair
  JuliaLean.base.promotion.promoteTypeSame
  JuliaLean.base.promotion.promoteTypeBottomBottom
  JuliaLean.base.promotion.promoteTypeRightBottom
  JuliaLean.base.promotion.promoteTypeLeftBottom
  JuliaLean.base.promotion.promoteRuleDefault
  JuliaLean.base.promotion.promoteResultDefault
  JuliaLean.base.promotion.promoteResultNoRules
  JuliaLean.base.promotion.promoteRuleBottomBoth
  JuliaLean.base.promotion.promoteRuleBottomThenType
  JuliaLean.base.promotion.promoteRuleTypeThenBottom
  JuliaLean.base.float.promote_rule_float_BitSigned64
  JuliaLean.base.float.promote_rule_float_BitUnsigned64
  JuliaLean.base.promotion.pPromotionNumber
  JuliaLean.base.promotion.pPromotionReal
  JuliaLean.base.promotion.pPromotionInteger
  JuliaLean.base.promotion.pPromotionSigned
  JuliaLean.base.promotion.pPromotionUnsigned
  JuliaLean.base.promotion.pPromotionAbstractFloat
  IntTy.bits IntTy.signed

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem g20IntegerPromotion_table (t s : Option IntTy) :
    primitivePromoteType (primitiveIntegerType t) (primitiveIntegerType s) =
      some (primitivePType (g20IntegerPromotion t s)) := by
  cases t with
  | none =>
      cases s with
      | none => simp [primitiveIntegerType, g20IntegerPromotion]
      | some s => cases s <;> simp [primitiveIntegerType, g20IntegerPromotion]
  | some t =>
      cases s with
      | none => cases t <;> simp [primitiveIntegerType, g20IntegerPromotion]
      | some s =>
          cases t <;> cases s <;>
            simp [primitiveIntegerType, g20IntegerPromotion, IntTy.promote]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem g20FloatPromotion_table (t : Option IntTy) (f : JuliaLean.base.float.FTy) :
    primitivePromoteType (primitiveIntegerType t) (primitivePType (.float f)) =
      some (primitivePType (.float f)) := by
  cases t with
  | none => cases f <;> simp [primitiveIntegerType]
  | some t => cases t <;> cases f <;> simp [primitiveIntegerType]

end G20PromotionTables

theorem g20IntegerPromotion_component (t s : Option IntTy) :
    IntegerPromotionComponent t s (primitivePType (g20IntegerPromotion t s)) := by
  cases t with
  | none => cases s <;> rfl
  | some t =>
      cases s with
      | none => rfl
      | some s =>
          refine ⟨t.promote s, rfl, ?_, ?_⟩
          · cases t <;> cases s <;> decide
          · cases t <;> cases s <;> decide


theorem Models1G20RationalIntegerPromotion_proven : JuliaLean.Proofs.base.rational.Models1Group20.RationalIntegerPromotion := by
  intro t s
  refine ⟨primitivePType (g20IntegerPromotion t s), ?_, g20IntegerPromotion_component t s⟩
  change (primitivePromoteType (primitiveIntegerType t) (primitiveIntegerType s)).map
    rationalType = some (rationalType (primitivePType (g20IntegerPromotion t s)))
  rw [g20IntegerPromotion_table]
  rfl


theorem Models1G20RationalRationalPromotion_proven : JuliaLean.Proofs.base.rational.Models1Group20.RationalRationalPromotion := by
  exact Models1G20RationalIntegerPromotion_proven


theorem Models1G20RationalFloatPromotion_proven : JuliaLean.Proofs.base.rational.Models1Group20.RationalFloatPromotion := by
  intro t f
  exact g20FloatPromotion_table t f


theorem Models1G20RationalTypeWidening_proven : JuliaLean.Proofs.base.rational.Models1Group20.RationalWidening := by
  intro t
  cases t with
  | none => rfl
  | some s =>
      cases s with
      | i8 =>
          refine ⟨.i16, rfl, rfl, rfl, ?_⟩
          intro n hlo hhi
          change -128 ≤ n at hlo
          change n ≤ 127 at hhi
          change -32768 ≤ n ∧ n ≤ 32767
          omega
      | i16 =>
          refine ⟨.i32, rfl, rfl, rfl, ?_⟩
          intro n hlo hhi
          change -32768 ≤ n at hlo
          change n ≤ 32767 at hhi
          change -2147483648 ≤ n ∧ n ≤ 2147483647
          omega
      | i32 =>
          refine ⟨.i64, rfl, rfl, rfl, ?_⟩
          intro n hlo hhi
          change -2147483648 ≤ n at hlo
          change n ≤ 2147483647 at hhi
          change -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807
          omega
      | i64 =>
          refine ⟨.i128, rfl, rfl, rfl, ?_⟩
          intro n hlo hhi
          change -9223372036854775808 ≤ n at hlo
          change n ≤ 9223372036854775807 at hhi
          change -170141183460469231731687303715884105728 ≤ n ∧
            n ≤ 170141183460469231731687303715884105727
          omega
      | i128 => rfl
      | u8 =>
          refine ⟨.u16, rfl, rfl, rfl, ?_⟩
          intro n hlo hhi
          change 0 ≤ n at hlo
          change n ≤ 255 at hhi
          change 0 ≤ n ∧ n ≤ 65535
          omega
      | u16 =>
          refine ⟨.u32, rfl, rfl, rfl, ?_⟩
          intro n hlo hhi
          change 0 ≤ n at hlo
          change n ≤ 65535 at hhi
          change 0 ≤ n ∧ n ≤ 4294967295
          omega
      | u32 =>
          refine ⟨.u64, rfl, rfl, rfl, ?_⟩
          intro n hlo hhi
          change 0 ≤ n at hlo
          change n ≤ 4294967295 at hhi
          change 0 ≤ n ∧ n ≤ 18446744073709551615
          omega
      | u64 =>
          refine ⟨.u128, rfl, rfl, rfl, ?_⟩
          intro n hlo hhi
          change 0 ≤ n at hlo
          change n ≤ 18446744073709551615 at hhi
          change 0 ≤ n ∧ n ≤ 340282366920938463463374607431768211455
          omega
      | u128 => rfl


end JuliaLean.Derived.Topic10.Group2

namespace JuliaLean.Derived.Topic10.Group2
open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational
open JuliaLean.Proofs.base.rational.DivGcdCtorLemmas
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.int

theorem Models1G20DivgcdNative_proven : JuliaLean.Proofs.base.rational.Models1Group20.DivgcdNativeCorrect := by
  intro t s x y
  have h := dgBits_spec x y
  rw [g20DivgcdMixed_eq_dgBits]
  dsimp only
  split
  · exact h.1 (by assumption)
  · obtain ⟨a, b, hab, _, _, _, _, hcop, ha, hb, _⟩ := h.2 (by assumption)
    exact ⟨a, b, hab, ha, hb, hcop⟩


end JuliaLean.Derived.Topic10.Group2

namespace JuliaLean.Derived.Topic10.Group2

open JuliaLean JuliaLean.base.rational
open JuliaLean.Proofs.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.Models1Group20

theorem g20RationalizeOneNative {t : IntTy} (x : JInt t) :
    oneNativeInteger x = .ok (JInt.lit t 1) := by
  cases t <;> rfl

theorem g20RationalizeLitOne (t : IntTy) : (JInt.lit t 1).val = 1 := by
  cases t <;> rfl

theorem Models1G20RationalizeIntegerKeywords_proven :
    JuliaLean.Proofs.base.rational.Models1Group20.IntegerRationalizeKeywords := by
  intro t K x kwargs
  refine ⟨⟨x, JInt.lit t 1⟩, ?_, ?_, g20RationalizeLitOne t, rfl⟩
  · unfold rationalizeIntegerKeywords rationalizeIntegerGeneric
    dsimp only
    rw [g20RationalizeOneNative]
    rfl
  · change 0 ≤ (JInt.lit t 1).val ∧
      Nat.gcd x.val.natAbs (JInt.lit t 1).val.natAbs = 1
    rw [g20RationalizeLitOne]
    exact ⟨by decide, Nat.gcd_one_right _⟩

theorem Models1G20RationalizeBoolKeywords_proven :
    JuliaLean.Proofs.base.rational.Models1Group20.BooleanRationalizeKeywords := by
  intro K x kwargs
  refine ⟨⟨x, true⟩, ?_, rfl, rfl⟩
  rfl

theorem g20BwandTrue (a b : Bool) : bwand a b = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

theorem Models1G20NativeComplexRationalEquality_proven :
    JuliaLean.Proofs.base.rational.Models1Group20.NativeComplexRationalEquality := by
  intro t s z x hx
  change bwand (z.im.val == 0)
      (eqRatIntSource (fun d => JuliaLean.base.int.eq d (JInt.lit .i64 1))
        JuliaLean.base.int.eq x z.re) = true ↔
      z.im.val = 0 ∧ x.den.val ≠ 0 ∧ z.re.val * x.den.val = x.num.val
  rw [Layer5.native_integer_equality_aux s t x z.re hx, g20BwandTrue]
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨hi, hd, hn⟩
    exact ⟨hi, by omega, hn.symm⟩
  · rintro ⟨hi, hd, hn⟩
    have hnonneg := hx.1
    exact ⟨hi, by omega, hn.symm⟩

theorem Models1G20RationalNativeComplexEquality_proven :
    JuliaLean.Proofs.base.rational.Models1Group20.RationalNativeComplexEquality := by
  intro t s x z hx
  exact Models1G20NativeComplexRationalEquality_proven t s z x hx

theorem g20IntegerRationalizeNegative {t s : IntTy} {K : Type}
    (x : JInt s) (kwargs : K) (hu : t.signed = false) (hx : x.val < 0) :
    rationalizeIntegerForComplex t x kwargs =
      .error (.overflowError "cannot negate unsigned number") := by
  unfold rationalizeIntegerForComplex rationalizeIntegerTypedSource
  dsimp only
  simp only [JuliaLean.Proofs.base.int.lt_eq]
  have hz : (JInt.lit .i64 0).val = 0 := rfl
  simp only [jintOps, hu, Bool.not_false, hz, decide_eq_true hx,
    Bool.true_and, ite_true]
  rfl

theorem g20IntegerRationalizeImage {t s : IntTy} {K : Type}
    (x : JInt s) (kwargs : K) (hsafe : t.signed = true ∨ 0 ≤ x.val) :
    ∃ q : Rat t, rationalizeIntegerForComplex t x kwargs = .ok q ∧
      IntegerRationalizeImage t x.val q := by
  have hall := Layer5.native_integer_rationalize_aux t s x
  change
    (t.signed = false → x.val < 0 →
      Layer5.IsOverflow (rationalizeIntegerForComplex t x kwargs)) ∧
    (t.signed = true → x.val < t.min →
      ∃ q, rationalizeIntegerForComplex t x kwargs = .ok q ∧
        Normalized q ∧ q.num.val = -1 ∧ q.den.val = 0) ∧
    (t.max < x.val →
      ∃ q, rationalizeIntegerForComplex t x kwargs = .ok q ∧
        Normalized q ∧ q.num.val = 1 ∧ q.den.val = 0) ∧
    ((t.min ≤ x.val ∧ x.val ≤ t.max) →
      ∃ q, rationalizeIntegerForComplex t x kwargs = .ok q ∧
        Normalized q ∧ q.num.val = x.val ∧ q.den.val = 1) at hall
  have hbounds : t.min ≤ t.max :=
    Int.le_trans (CoreLemmas.min_le_zero t) (CoreLemmas.zero_le_max t)
  by_cases hlo : x.val < t.min
  · have hsign : t.signed = true := by
      rcases hsafe with hsign | hnonneg
      · exact hsign
      · have hmin := CoreLemmas.min_le_zero t
        omega
    obtain ⟨q, hq, hn, hv, hd⟩ := hall.2.1 hsign hlo
    refine ⟨q, hq, hn, ?_, ?_, ?_⟩
    · intro hfit
      omega
    · intro _
      exact ⟨hd, by omega⟩
    · intro hhi
      omega
  · by_cases hhi : t.max < x.val
    · obtain ⟨q, hq, hn, hv, hd⟩ := hall.2.2.1 hhi
      refine ⟨q, hq, hn, ?_, ?_, ?_⟩
      · intro hfit
        omega
      · intro hlo'
        omega
      · intro _
        exact ⟨hd, by omega⟩
    · have hfit : t.min ≤ x.val ∧ x.val ≤ t.max := by omega
      obtain ⟨q, hq, hn, hv, hd⟩ := hall.2.2.2 hfit
      refine ⟨q, hq, hn, ?_, ?_, ?_⟩
      · intro _
        exact ⟨hd, hv⟩
      · intro hlo'
        omega
      · intro hhi'
        omega

theorem g20ComplexRationalizePair {t s : IntTy} {K : Type}
    (z : JuliaLean.base.complex.Complex (JInt s)) (kwargs : K)
    (a b : Rat t)
    (ha : rationalizeIntegerForComplex t z.re kwargs = .ok a)
    (hb : rationalizeIntegerForComplex t z.im kwargs = .ok b) :
    rationalizeComplexIntegersTyped t z kwargs = .ok ⟨a, b⟩ := by
  unfold rationalizeComplexIntegersTyped rationalizeComplexTypedSource
  simp only [ha, hb, Bind.bind, Except.bind, Pure.pure, Except.pure]
  rfl

theorem Models1G20RationalizeComplexNativeTyped_proven :
    JuliaLean.Proofs.base.rational.Models1Group20.ComplexIntegerRationalizeTyped := by
  intro t s K z kwargs
  by_cases hbad : t.signed = false ∧ (z.re.val < 0 ∨ z.im.val < 0)
  · rw [ite_eq_left hbad]
    rcases hbad with ⟨hu, hre | him⟩
    · have herr := g20IntegerRationalizeNegative z.re kwargs hu hre
      unfold rationalizeComplexIntegersTyped rationalizeComplexTypedSource
      simp only [herr, Bind.bind, Except.bind]
    · by_cases hre : z.re.val < 0
      · have herr := g20IntegerRationalizeNegative z.re kwargs hu hre
        unfold rationalizeComplexIntegersTyped rationalizeComplexTypedSource
        simp only [herr, Bind.bind, Except.bind]
      · obtain ⟨a, ha, _⟩ := g20IntegerRationalizeImage (t := t) z.re kwargs
          (Or.inr (by omega))
        have herr := g20IntegerRationalizeNegative z.im kwargs hu him
        unfold rationalizeComplexIntegersTyped rationalizeComplexTypedSource
        simp only [ha, herr, Bind.bind, Except.bind]
  · rw [ite_eq_right hbad]
    have hre : t.signed = true ∨ 0 ≤ z.re.val := by
      cases hs : t.signed
      · right
        by_cases h : z.re.val < 0
        · exact False.elim (hbad ⟨hs, Or.inl h⟩)
        · omega
      · exact Or.inl rfl
    have him : t.signed = true ∨ 0 ≤ z.im.val := by
      cases hs : t.signed
      · right
        by_cases h : z.im.val < 0
        · exact False.elim (hbad ⟨hs, Or.inr h⟩)
        · omega
      · exact Or.inl rfl
    obtain ⟨a, ha, hia⟩ := g20IntegerRationalizeImage z.re kwargs hre
    obtain ⟨b, hb, hib⟩ := g20IntegerRationalizeImage z.im kwargs him
    exact ⟨⟨a, b⟩, g20ComplexRationalizePair z kwargs a b ha hb, hia, hib⟩

theorem Models1G20RationalizeComplexNativeDefault_proven :
    JuliaLean.Proofs.base.rational.Models1Group20.ComplexIntegerRationalizeDefault := by
  intro s K z kwargs
  have h := Models1G20RationalizeComplexNativeTyped_proven .i64 s z kwargs
  have hfalse : ¬ (IntTy.i64.signed = false ∧ (z.re.val < 0 ∨ z.im.val < 0)) := by
    intro hc
    cases hc.1
  rw [ite_eq_right hfalse] at h
  exact h


end JuliaLean.Derived.Topic10.Group2

namespace JuliaLean.Derived.Topic10.Group2

set_option maxRecDepth 4096

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.Models1Group20

theorem Models1G20NativeIntegerDenominator_proven : JuliaLean.Proofs.base.rational.Models1Group20.NativeIntegerDenominatorOne := by
  intro t x
  cases t <;> exact ⟨_, rfl, rfl, by change (0 : Int) < 1; decide⟩

theorem Models1G20BoolDenominator_proven : JuliaLean.Proofs.base.rational.Models1Group20.BooleanDenominatorOne := by
  intro x
  rfl

theorem Models1G20NativeComplexIntegerDenominator_proven : JuliaLean.Proofs.base.rational.Models1Group20.NativeComplexIntegerDenominatorOne := by
  intro t x
  cases t <;> exact ⟨_, rfl, rfl, rfl⟩

theorem Models1G20RationalizeBottomMethoderror_proven : JuliaLean.Proofs.base.rational.Models1Group20.RationalizeBottomMethodError := by
  intro Args Kw Result args kwargs
  rfl

theorem Models1G20RationalBoolUnaryMinus_proven : JuliaLean.Proofs.base.rational.Models1Group20.UnaryMinusBoolRationalComponents := by
  intro x
  refine ⟨⟨JuliaLean.base.bool.negBool x.num, JuliaLean.base.int.ofBool .i64 x.den⟩,
    rfl, ?_, ?_⟩
  · change (JuliaLean.base.int.neg (JuliaLean.base.int.ofBool .i64 x.num)).val = _
    rw [JuliaLean.Proofs.base.int.neg_ofBool_val .i64 rfl]
    cases x.num <;> rfl
  · cases x.den <;> rfl

theorem Models1G20RationalBoolWrappingMinus_proven : JuliaLean.Proofs.base.rational.Models1Group20.WrappingMinusBoolRationalComponents := by
  exact Models1G20RationalBoolUnaryMinus_proven

theorem Models1G20RationalBoolTimesBool_proven : JuliaLean.Proofs.base.rational.Models1Group20.BoolBoolRationalMultiplication := by
  intro b x
  cases b
  · constructor
    · refine ⟨⟨false, true⟩, rfl, ?_⟩
      constructor
      · intro h; cases h
      · intro _; exact ⟨rfl, rfl⟩
    · refine ⟨⟨false, true⟩, rfl, ?_⟩
      constructor
      · intro h; cases h
      · intro _; exact ⟨rfl, rfl⟩
  · constructor
    · exact ⟨x, rfl, by intro _; rfl, by intro h; cases h⟩
    · exact ⟨x, rfl, by intro _; rfl, by intro h; cases h⟩


end JuliaLean.Derived.Topic10.Group2

namespace JuliaLean.Derived.Topic10.Group2

open JuliaLean JuliaLean.base.rational
open JuliaLean.Proofs.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.Models1Group20

def g20BoolNativeZero (t : IntTy) : Rat t := ⟨JInt.lit t 0, JInt.lit t 1⟩

theorem g20BoolNativeZeroValue (t : IntTy) :
    Normalized (g20BoolNativeZero t) ∧
      (g20BoolNativeZero t).num.val = 0 ∧ (g20BoolNativeZero t).den.val = 1 := by
  unfold Normalized g20BoolNativeZero
  cases t <;> decide

theorem g20BoolNativeZeroCall {t : IntTy} (x : Rat t) :
    middleZeroNativeRational x = .ok (g20BoolNativeZero t) := by
  cases t <;> rfl

theorem g20BoolNativeZeroNegate (t : IntTy) :
    (if h : t.signed = true then negBitSignedSource h
      else negUnsignedSource (jintOps t).zero
        (fun a b => !(JuliaLean.base.int.eq a b))) (g20BoolNativeZero t) =
      .ok (g20BoolNativeZero t) := by
  cases t <;> rfl

theorem g20BoolNativeIfelseSelf {A : Type} (b : Bool) (x : A) :
    JuliaLean.base.int.ifelse b x x = x := by
  cases b <;> rfl

theorem g20BoolNativeCopysignZero {t : IntTy} (x : Rat t) :
    middleCopysignNativeRational (g20BoolNativeZero t) x = .ok (g20BoolNativeZero t) := by
  have hp : unaryPlusRatSource JuliaLean.base.operators.unaryPlusNumber
      (g20BoolNativeZero t) = g20BoolNativeZero t := rfl
  unfold middleCopysignNativeRational JuliaLean.base.number.copysign
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    g20BoolNativeZeroNegate, hp, g20BoolNativeIfelseSelf]

theorem g20BoolNativeMultiply {t : IntTy} (b : Bool) (x : Rat t) :
    boolTimesNativeRational b x =
      .ok (JuliaLean.base.int.ifelse b x (g20BoolNativeZero t)) := by
  unfold boolTimesNativeRational boolMulRatSource
  simp only [g20BoolNativeZeroCall, g20BoolNativeCopysignZero,
    Bind.bind, Except.bind, Pure.pure, Except.pure, JuliaLean.base.number.convertSame]

theorem g20BoolNativeOutcome {t : IntTy} (b : Bool) (x : Rat t) :
    MiddleNativeBoolScaleOutcome b x (boolTimesNativeRational b x) := by
  cases b
  · refine ⟨g20BoolNativeZero t, g20BoolNativeMultiply false x, ?_, ?_⟩
    · intro hf
      cases hf
    · intro _
      exact g20BoolNativeZeroValue t
  · refine ⟨x, g20BoolNativeMultiply true x, ?_, ?_⟩
    · intro _
      rfl
    · intro hf
      cases hf

theorem Models1G20RationalBoolTimesNative_proven :
    JuliaLean.Proofs.base.rational.Models1Group20.BoolNativeRationalMultiplication := by
  intro t b x
  exact ⟨g20BoolNativeOutcome b x, g20BoolNativeOutcome b x⟩


end JuliaLean.Derived.Topic10.Group2
