import JuliaLean.Proofs.base.rational.IntegerPower

namespace JuliaLean.Proofs.base.rational.Models1Group20

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20

/-- The documented quotient pair after cancellation by the positive gcd.
Both zero arguments raise DivideError. No success or fit premise is imposed.
Julia documentation: base/rational.jl:52-62. -/
def DivgcdNativeCorrect : Prop :=
  ∀ (t s : IntTy) (x : JInt t) (y : JInt s),
    let g : Int := Nat.gcd x.val.natAbs y.val.natAbs
    if g = 0 then divgcdMixed x y = .error .divideError
    else ∃ a b, divgcdMixed x y = .ok (a, b) ∧
      a.val * g = x.val ∧ b.val * g = y.val ∧
      Nat.gcd a.val.natAbs b.val.natAbs = 1

/-- Mathematical representability in a component type; this helper is used
only by specifications and does not implement machine arithmetic. -/
def Fits (t : IntTy) (n : Int) : Prop := t.min ≤ n ∧ n ≤ t.max

/-- An exact finite rational result is normalized and has the expected value.
The expected numerator/denominator are unreduced mathematical coordinates. -/
def RepresentsFinite {t : IntTy} (q : Rat t) (n d : Int) : Prop :=
  Normalized q ∧ 0 < q.den.val ∧ q.num.val * d = n * q.den.val

/-- These are machine-range obligations of the documented checked complex
operation, not an execution of its implementation. The final value below is
specified separately by the ordinary complex quotient identity. -/
def ComplexQuotientFits (p : IntTy) (a b c d : Int) : Prop :=
  let g : Int := Nat.gcd c.natAbs d.natAbs
  let cr := c.tdiv g
  let dr := d.tdiv g
  Fits p (c * cr) ∧ Fits p (d * dr) ∧ Fits p (c * cr + d * dr) ∧
  Fits p (a * cr) ∧ Fits p (b * dr) ∧ Fits p (a * cr + b * dr) ∧
  Fits p (b * cr) ∧ Fits p (a * dr) ∧ Fits p (-(a * dr)) ∧
  Fits p (b * cr - a * dr)

/-- Exact complex division for every native type pair, including promotion
failures, zero divisors and checked overflow. Source: base/rational.jl:64-91,
144-152; doc/src/manual/complex-and-rational-numbers.md:184-245.
No case is excluded by a successful-call or range precondition. -/
def ComplexIntegerDivisionCorrect : Prop :=
  ∀ (t s : IntTy) (x : JuliaLean.base.complex.Complex (JInt t))
    (y : JuliaLean.base.complex.Complex (JInt s)),
    let p := ((t.promote t).promote s).promote s
    let converted := Fits p x.re.val ∧ Fits p x.im.val ∧
      Fits p y.re.val ∧ Fits p y.im.val
    let zeroDivisor := y.re.val = 0 ∧ y.im.val = 0
    let safe := ComplexQuotientFits p x.re.val x.im.val y.re.val y.im.val
    let run := complexIntegerQuotient x y
    (¬converted → ∃ msg, run = .error (.inexactError msg)) ∧
    (converted → zeroDivisor → run = .error .divideError) ∧
    (converted → ¬zeroDivisor → safe →
      ∃ q, run = .ok q ∧
        RepresentsFinite q.re (x.re.val * y.re.val + x.im.val * y.im.val)
          (y.re.val ^ 2 + y.im.val ^ 2) ∧
        RepresentsFinite q.im (x.im.val * y.re.val - x.re.val * y.im.val)
          (y.re.val ^ 2 + y.im.val ^ 2)) ∧
    (converted → ¬zeroDivisor → ¬safe → ∃ msg, run = .error (.overflowError msg))

/-- Integer divided by a native complex value has the ordinary complex
quotient, with all failures included. Source: base/rational.jl:64-91,141-143.
This expected value does not call either complex division model. -/
def IntegerComplexDivisionCorrect : Prop :=
  ∀ (t s : IntTy) (x : JInt t) (y : JuliaLean.base.complex.Complex (JInt s)),
    let p := ((t.promote t).promote s).promote s
    let converted := Fits p x.val ∧ Fits p y.re.val ∧ Fits p y.im.val
    let zeroDivisor := y.re.val = 0 ∧ y.im.val = 0
    let safe := ComplexQuotientFits p x.val 0 y.re.val y.im.val
    let run := integerComplexQuotient x y
    (¬converted → ∃ msg, run = .error (.inexactError msg)) ∧
    (converted → zeroDivisor → run = .error .divideError) ∧
    (converted → ¬zeroDivisor → safe →
      ∃ q, run = .ok q ∧
        RepresentsFinite q.re (x.val * y.re.val) (y.re.val ^ 2 + y.im.val ^ 2) ∧
        RepresentsFinite q.im (-(x.val * y.im.val)) (y.re.val ^ 2 + y.im.val ^ 2)) ∧
    (converted → ¬zeroDivisor → ¬safe → ∃ msg, run = .error (.overflowError msg))

end JuliaLean.Proofs.base.rational.Models1Group20


namespace JuliaLean.Proofs.base.rational.Models1Group20

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20

/-- A mathematical fraction represented by a normalized native rational.
Finite values use the ordinary cross-product identity and a positive denominator.
Infinite values have zero denominator and numerator equal to the sign of the
nonzero original numerator. Zero over zero has no representation here.
Documentation: doc/src/manual/complex-and-rational-numbers.md:184-210,283-305;
base/rational.jl:64-91. This definition invokes no construction model. -/
def ComplexScalarFractionValue {p : IntTy} (q : Rat p) (n d : Int) : Prop :=
  (n ≠ 0 ∨ d ≠ 0) ∧ Normalized q ∧
    (d ≠ 0 → 0 < q.den.val ∧ q.num.val * d = n * q.den.val) ∧
    (d = 0 → q.den.val = 0 ∧ q.num.val = (if n < 0 then -1 else 1))

/-- Whether the exact normalized fraction has any representation in the result
component type. This independent mathematical existence condition includes the
positive-denominator convention; it detects both denominator and numerator
overflow during normalization without running gcd or the constructor. -/
def ComplexScalarFractionRepresentable (p : IntTy) (n d : Int) : Prop :=
  ∃ q : Rat p, ComplexScalarFractionValue q n d

/-- Both input integers must survive the source's promotion before reduction.
This requirement concerns the original input values, not just their ratio.
Source: base/rational.jl:49,91,116; base/promotion.jl:397-401. -/
def ComplexScalarInputsFit (p : IntTy) (n d : Int) : Prop :=
  p.min ≤ n ∧ n ≤ p.max ∧ p.min ≤ d ∧ d ≤ p.max

/-- The complete mathematical success condition for either component quotient. -/
def ComplexScalarComponentReady (p : IntTy) (n d : Int) : Prop :=
  ComplexScalarInputsFit p n d ∧ ComplexScalarFractionRepresentable p n d

/-- Ordered error classes for one component: failed input conversion first,
then invalid zero/zero, then failure to represent the normalized exact ratio.
The final condition is an independent representability assertion and does not
call the model. Source: base/rational.jl:20-47,49,91,116. Message rendering is
not strengthened beyond the existing shared error representation. -/
def ComplexScalarComponentErrors {A : Type} (p : IntTy) (n d : Int)
    (run : Jl A) : Prop :=
  (¬ ComplexScalarInputsFit p n d →
    ∃ message, run = .error (.inexactError message)) ∧
  (ComplexScalarInputsFit p n d →
    (n = 0 → d = 0 → ∃ message, run = .error (.argumentError message)) ∧
    ((n ≠ 0 ∨ d ≠ 0) → ¬ ComplexScalarFractionRepresentable p n d →
      ∃ message, run = .error (.overflowError message)))

/-- Exact division of every native complex-integer value by every native
integer scalar. Real-component failures precede all imaginary-component work.
When the real component is representable, imaginary failures propagate; when
both are representable the result has both exact normalized values, including
signed rational infinities. There is no successful-run, normalization or range
precondition on the inputs.
Sources: base/rational.jl:20-49,64-91,116;
doc/src/manual/complex-and-rational-numbers.md:184-210,283-305. -/
def ComplexIntegerScalarDivisionCorrect : Prop :=
  ∀ (t s : IntTy) (x : JuliaLean.base.complex.Complex (JInt t)) (y : JInt s),
    let p := t.promote s
    let run := complexIntegerScalarQuotient x y
    ComplexScalarComponentErrors p x.re.val y.val run ∧
    (ComplexScalarComponentReady p x.re.val y.val →
      ComplexScalarComponentErrors p x.im.val y.val run) ∧
    (ComplexScalarComponentReady p x.re.val y.val →
      ComplexScalarComponentReady p x.im.val y.val →
      ∃ q, run = .ok q ∧
        ComplexScalarFractionValue q.re x.re.val y.val ∧
        ComplexScalarFractionValue q.im x.im.val y.val)

end JuliaLean.Proofs.base.rational.Models1Group20


namespace JuliaLean.Proofs.base.rational.Models1Group20

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20

/- Source120 is an internal helper and receives no invented public contract.
The following statements concern public source137. Every arithmetic expression
below uses unbounded mathematics solely to describe values and machine-range
obligations; none implements a callee or assumes a successful model execution. -/

/-- Mathematical representability in a native component type. -/
def ComplexRationalFits (t : IntTy) (z : Int) : Prop := t.min ≤ z ∧ z ≤ t.max

/-- Canonical mathematical coordinates when the denominator is nonnegative.
Zero/zero remains zero/zero; the stage criterion below excludes each source
division by zero independently. This is specification arithmetic only. -/
def ComplexRationalReduced (n d : Int) : Int × Int :=
  let g : Int := Int.ofNat (Nat.gcd n.natAbs d.natAbs)
  (n.tdiv g, d.tdiv g)

/-- The mathematical squared magnitude, expressed using ordinary fraction
cross products. Any infinite component has positive infinite magnitude. -/
def ComplexRationalMagnitude (c d : Int × Int) : Int × Int :=
  if c.2 = 0 ∨ d.2 = 0 then (1, 0)
  else ComplexRationalReduced
    (c.1 ^ 2 * d.2 ^ 2 + d.1 ^ 2 * c.2 ^ 2) (c.2 ^ 2 * d.2 ^ 2)

/-- The independent range obligations of the checked squared-magnitude
calculation on normalized input components. The direct infinity-plus-infinity
case does not require the denominator-gcd arithmetic. Source:
base/complex.jl:282; base/rational.jl:415-422,482-486. -/
def ComplexRationalMagnitudeFits (s : IntTy) (c d : Int × Int) : Prop :=
  let cn := c.1 ^ 2
  let cd := c.2 ^ 2
  let dn := d.1 ^ 2
  let dd := d.2 ^ 2
  let g : Int := Int.ofNat (Nat.gcd cd.natAbs dd.natAbs)
  let a := cn * dd.tdiv g
  let b := dn * cd.tdiv g
  ComplexRationalFits s cn ∧ ComplexRationalFits s cd ∧
    ComplexRationalFits s dn ∧ ComplexRationalFits s dd ∧
    ((c.2 = 0 ∧ d.2 = 0) ∨
      (g ≠ 0 ∧ ComplexRationalFits s a ∧ ComplexRationalFits s b ∧
        ComplexRationalFits s (a + b) ∧ ComplexRationalFits s (cd * dd.tdiv g)))

/-- Original operands must be representable before the two nonzero
cross-cancellation gcds and checked products. This includes zero/infinity
indeterminacy as a failure condition. Source: base/rational.jl:482-486. -/
def ComplexRationalProductFits (p : IntTy) (a b : Int × Int) : Prop :=
  let g : Int := Int.ofNat (Nat.gcd a.1.natAbs b.2.natAbs)
  let h : Int := Int.ofNat (Nat.gcd a.2.natAbs b.1.natAbs)
  ComplexRationalFits p a.1 ∧ ComplexRationalFits p b.2 ∧ g ≠ 0 ∧
    ComplexRationalFits p a.2 ∧ ComplexRationalFits p b.1 ∧ h ≠ 0 ∧
    ComplexRationalFits p (a.1.tdiv g * b.1.tdiv h) ∧
    ComplexRationalFits p (a.2.tdiv h * b.2.tdiv g)

/-- Range and nonzero-gcd conditions for exact division by a nonnegative
normalized magnitude. Its nonnegative numerator and denominator make the
checked-denominator sign-normalization branch inactive. Source:
base/rational.jl:106-114. -/
def ComplexRationalMagnitudeDivisionFits (p : IntTy) (a b : Int × Int) : Prop :=
  let g : Int := Int.ofNat (Nat.gcd a.1.natAbs b.1.natAbs)
  let h : Int := Int.ofNat (Nat.gcd a.2.natAbs b.2.natAbs)
  0 ≤ b.1 ∧ 0 ≤ b.2 ∧
    ComplexRationalFits p a.1 ∧ ComplexRationalFits p b.1 ∧ g ≠ 0 ∧
    ComplexRationalFits p a.2 ∧ ComplexRationalFits p b.2 ∧ h ≠ 0 ∧
    ComplexRationalFits p (a.1.tdiv g * b.2.tdiv h) ∧
    ComplexRationalFits p (a.2.tdiv h * b.1.tdiv g)

/-- All checked stages of source137, described independently as mathematical
range and definedness obligations. These are conclusion-side conditions, never
input hypotheses. Mathematical multiplication and squared magnitude supply
the intermediate exact values; no model result appears in this definition. -/
def ComplexRationalDivisionStagesFit {t s : IntTy} (x : Rat t)
    (y : JuliaLean.base.complex.Complex (Rat s)) : Prop :=
  let a := (x.num.val, x.den.val)
  let c := (y.re.num.val, y.re.den.val)
  let d := (y.im.num.val, y.im.den.val)
  let infinite := c.2 = 0 ∨ d.2 = 0
  let cr := if infinite then (0, 1) else c
  let ci := if infinite then (0, 1) else (-d.1, d.2)
  let mag := ComplexRationalMagnitude c d
  let pr := ComplexRationalReduced (a.1 * cr.1) (a.2 * cr.2)
  let pi := ComplexRationalReduced (a.1 * ci.1) (a.2 * ci.2)
  let p := t.promote s
  let r := p.promote s
  (infinite ∨ ComplexRationalFits s (-d.1)) ∧
    ComplexRationalMagnitudeFits s c d ∧
    ComplexRationalProductFits p a cr ∧ ComplexRationalProductFits p a ci ∧
    ComplexRationalMagnitudeDivisionFits r pr mag ∧
    ComplexRationalMagnitudeDivisionFits r pi mag

/-- The ordinary complex quotient identity, using original unbounded fraction
coordinates. Division of a finite real rational by an infinite complex value
is zero in both components. Otherwise the finite complex divisor is nonzero,
and the two components have the exact algebraic ratios, permitting signed
infinite results for an infinite real numerator. Source: base/rational.jl:64-91,
137-140; doc/src/manual/complex-and-rational-numbers.md:184-305. -/
def ComplexRationalQuotientValue {t s r : IntTy} (x : Rat t)
    (y : JuliaLean.base.complex.Complex (Rat s))
    (q : JuliaLean.base.complex.Complex (Rat r)) : Prop :=
  Normalized q.re ∧ Normalized q.im ∧
    if y.re.den.val = 0 ∨ y.im.den.val = 0 then
      x.den.val ≠ 0 ∧ q.re.num.val = 0 ∧ q.re.den.val = 1 ∧
        q.im.num.val = 0 ∧ q.im.den.val = 1
    else
      let magnitude := y.re.num.val ^ 2 * y.im.den.val ^ 2 +
        y.im.num.val ^ 2 * y.re.den.val ^ 2
      magnitude ≠ 0 ∧
        ComplexScalarFractionValue q.re
          (x.num.val * y.re.num.val * y.re.den.val * y.im.den.val ^ 2)
          (x.den.val * magnitude) ∧
        ComplexScalarFractionValue q.im
          (-(x.num.val * y.im.num.val * y.re.den.val ^ 2 * y.im.den.val))
          (x.den.val * magnitude)

/-- All permitted exception classes on normalized native rational inputs. -/
def ComplexRationalDivisionError {A : Type} (run : Jl A) : Prop :=
  run = .error .divideError ∨
    (∃ message, run = .error (.inexactError message)) ∨
    (∃ message, run = .error (.overflowError message))

/-- Full normalized native input-domain contract for public source137.
Every checked-stage-safe input must succeed with the independent exact complex
value. Every failure of a stage condition must return an actual arithmetic
exception. Every successful result satisfies the value contract. Conjugation
and magnitude overflow are additionally required to occur before any later
mixed-type promotion errors. Inputs are never restricted to successful or
representable intermediate calculations.

The contract deliberately permits overflow despite a representable final
quotient: Int8 1//(12+0im) checks 12*12 before division. This is preserved
intermediate behavior, not a claimed Julia bug.
Sources: base/rational.jl:106-140,402-422,482-486; base/complex.jl:280-282,345. -/
def RationalComplexDivisionCorrect : Prop :=
  ∀ (t s : IntTy) (x : Rat t) (y : JuliaLean.base.complex.Complex (Rat s)),
    Normalized x → Normalized y.re → Normalized y.im →
      let run := rationalComplexQuotient x y
      let fits := ComplexRationalDivisionStagesFit x y
      (fits → ∃ q, run = .ok q ∧ ComplexRationalQuotientValue x y q) ∧
      (¬ fits → ComplexRationalDivisionError run) ∧
      (∀ q, run = .ok q → ComplexRationalQuotientValue x y q) ∧
      (((y.re.den.val ≠ 0 ∧ y.im.den.val ≠ 0 ∧
          ¬ ComplexRationalFits s (-y.im.num.val)) ∨
        ¬ ComplexRationalMagnitudeFits s
          (y.re.num.val, y.re.den.val) (y.im.num.val, y.im.den.val)) →
        ∃ message, run = .error (.overflowError message))

end JuliaLean.Proofs.base.rational.Models1Group20





namespace JuliaLean.Proofs.base.rational.Models1Group20

open JuliaLean JuliaLean.base.promotion
open JuliaLean.base.rational.Models1Group20

/-- Independent result-type specification for native integer promotion.
The manual says larger widths win and unsigned wins equal-width ties
(`doc/src/manual/conversion-and-promotion.md:238-242`). The Bool cases preserve
its built-in neutral promotion rule. No promotion model is called by this specification. -/
def IntegerPromotionComponent (t s : Option IntTy) (component : PType) : Prop :=
  match t, s with
  | none, none => component = primitivePType .bool
  | none, some s => component = primitivePType (.int s)
  | some t, none => component = primitivePType (.int t)
  | some t, some s => ∃ r : IntTy,
      component = primitivePType (.int r) ∧
      r.bits = max t.bits s.bits ∧
      (r.signed = true ↔
        (t.signed = true ∧ s.signed = true) ∨
        (t.signed = true ∧ s.bits < t.bits) ∨
        (s.signed = true ∧ t.bits < s.bits))

/-- Every built-in Bool/native-integer pair terminates with a Base.Rational type
whose component obeys the independently stated width and signedness rules.
No successful-run premise is imposed. Julia source: base/rational.jl:230.
Documentation: doc/src/manual/conversion-and-promotion.md:238-242,338-355. -/
def RationalIntegerPromotion : Prop :=
  ∀ (t s : Option IntTy), ∃ component : PType,
    promoteRuleRationalInteger t s =
      some (.data ⟨"Base", "Rational"⟩ "Rational" [component] (some pPromotionReal)) ∧
    IntegerPromotionComponent t s component

/-- Both rational component domains range over Bool and all ten machine integer types.
The required result is a Rational type with the manual's width/signedness component.
Julia source: base/rational.jl:231.
Documentation: doc/src/manual/conversion-and-promotion.md:238-242,338-355. -/
def RationalRationalPromotion : Prop :=
  ∀ (t s : Option IntTy), ∃ component : PType,
    promoteRuleRationalRational t s =
      some (.data ⟨"Base", "Rational"⟩ "Rational" [component] (some pPromotionReal)) ∧
    IntegerPromotionComponent t s component

/-- Every IEEE floating target wins native rational/float promotion, including
128-bit integer rational components and Bool. The result must be the concrete
IEEE type, not Rational or an abstract supertype. Julia source: base/rational.jl:232;
base/float.jl:247-264. Documentation: doc/src/manual/conversion-and-promotion.md:351-355. -/
def RationalFloatPromotion : Prop :=
  ∀ (t : Option IntTy) (f : JuliaLean.base.float.FTy),
    promoteRuleRationalFloat t f = some (primitivePType (.float f))

/-- Native rational widening doubles component width below 128 bits, preserves
signedness and all original component values, and reaches BigInt at either 128-bit
boundary. The complete Bool branch throws MethodError, as its component has no
widen method. Julia source: base/rational.jl:234; base/int.jl:911-918;
base/gmp.jl:298-299; base/operators.jl:976.
Documentation: base/operators.jl:955-964. This is a type/representation contract;
it makes no unsupported claim about rational addition avoiding all overflow. -/
def RationalWidening : Prop :=
  ∀ (t : Option IntTy),
    match t with
    | none => widenRational t = .error (.methodError "widen")
    | some s =>
        if s.bits < 128 then
          ∃ w : IntTy,
            widenRational t = .ok
              (.data ⟨"Base", "Rational"⟩ "Rational"
                [primitivePType (.int w)] (some pPromotionReal)) ∧
            w.bits = 2 * s.bits ∧ w.signed = s.signed ∧
            (∀ n : Int, s.min ≤ n → n ≤ s.max → w.min ≤ n ∧ n ≤ w.max)
        else
          widenRational t = .ok
            (.data ⟨"Base", "Rational"⟩ "Rational"
              [.data ⟨"Base.GMP", "BigInt"⟩ "BigInt" [] (some pPromotionSigned)]
              (some pPromotionReal))

end JuliaLean.Proofs.base.rational.Models1Group20


namespace JuliaLean.Proofs.base.rational.Models1Group20

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20

/-- Value-oriented specification for the existing typed Integer rationalization
callee at base/rational.jl:335-342. Finite representable inputs are exact; inputs
below or above the finite target range land at the corresponding canonical infinity.
The specification neither invokes the constructor nor assumes any callee law. -/
def IntegerRationalizeImage (t : IntTy) (n : Int) (q : Rat t) : Prop :=
  Normalized q ∧
  (t.min ≤ n ∧ n ≤ t.max → q.den.val = 1 ∧ q.num.val = n) ∧
  (n < t.min → q.den.val = 0 ∧ q.num.val < 0) ∧
  (t.max < n → q.den.val = 0 ∧ 0 < q.num.val)

/-- Complete native-component contract for source322, with no input-range or
successful-run premise. Unsigned targets reject a negative component with
OverflowError. Otherwise each output component has the independently specified
extended integer image, even when an input component does not fit the target.
Julia source: base/rational.jl:322,335-342; documentation: base/rational.jl:239-255. -/
def ComplexIntegerRationalizeTyped : Prop :=
  ∀ (t s : IntTy) {K : Type}
      (z : JuliaLean.base.complex.Complex (JInt s)) (kwargs : K),
    if t.signed = false ∧ (z.re.val < 0 ∨ z.im.val < 0) then
      rationalizeComplexIntegersTyped t z kwargs =
        .error (.overflowError "cannot negate unsigned number")
    else
      ∃ q : JuliaLean.base.complex.Complex (Rat t),
        rationalizeComplexIntegersTyped t z kwargs = .ok q ∧
        IntegerRationalizeImage t z.re.val q.re ∧
        IntegerRationalizeImage t z.im.val q.im

/-- The default complex overload uses Int64 for both output components on the
bundled 64-bit platform, covers every native input width, and ignores the keyword
payload exactly as the selected integer callees do. Oversized integer components
are included, rather than excluded by a fitting-input premise.
Julia source: base/rational.jl:323,335-342; documentation: base/rational.jl:239-255. -/
def ComplexIntegerRationalizeDefault : Prop :=
  ∀ (s : IntTy) {K : Type}
      (z : JuliaLean.base.complex.Complex (JInt s)) (kwargs : K),
    ∃ q : JuliaLean.base.complex.Complex (Rat .i64),
      rationalizeComplexIntegersDefault z kwargs = .ok q ∧
      IntegerRationalizeImage .i64 z.re.val q.re ∧
      IntegerRationalizeImage .i64 z.im.val q.im

/-- All machine integers retain their original width and signedness and embed
exactly as canonical finite rationals, for every keyword payload including
irrelevant or negative tolerance values. Julia source: base/rational.jl:334,50.
Documentation: base/rational.jl:239-255;
doc/src/manual/complex-and-rational-numbers.md:182-220. -/
def IntegerRationalizeKeywords : Prop :=
  ∀ (t : IntTy) {K : Type} (x : JInt t) (kwargs : K),
    ∃ q : Rat t,
      rationalizeIntegerKeywords x kwargs = .ok q ∧
      Normalized q ∧ q.den.val = 1 ∧ q.num.val = x.val

/-- Both Boolean integers embed exactly with a true denominator and preserve the
Boolean component type, independently of every ignored keyword payload.
Julia source: base/rational.jl:334,50; base/number.jl:405-406; base/bool.jl:170. -/
def BooleanRationalizeKeywords : Prop :=
  ∀ {K : Type} (x : Bool) (kwargs : K), ∃ q : Rational Bool,
    rationalizeBooleanKeywords x kwargs = .ok q ∧ q.den = true ∧
    (if q.num then (1 : Int) else 0) = (if x then (1 : Int) else 0)

end JuliaLean.Proofs.base.rational.Models1Group20


namespace JuliaLean.Proofs.base.rational.Models1Group20

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20

/-- Every native integer has a finite positive denominator with numerical value
one, in the same native type. All values, including typemin and typemax, are in
the domain. Documentation: base/rational.jl:369-383, especially its denominator(4)
example; doc/src/manual/complex-and-rational-numbers.md:206-226. -/
def NativeIntegerDenominatorOne : Prop :=
  ∀ (t : IntTy) (x : JInt t), ∃ d,
    denominatorNativeInteger x = .ok d ∧ d.val = 1 ∧ 0 < d.val

/-- Bool's denominator succeeds and retains the Boolean multiplicative identity.
Source: base/rational.jl:383; base/number.jl:405-406; base/bool.jl:170. -/
def BooleanDenominatorOne : Prop :=
  ∀ x : Bool, denominatorBoolean x = .ok true

/-- A complex value with native integer fields has denominator 1+0im in the
same component type. No input range or successful-call premise is used.
Source: base/rational.jl:383; base/number.jl:405-406; base/complex.jl:42.
This states the multiplicative identity's independent numerical components,
not an equality to the implementation of one or its constructor. -/
def NativeComplexIntegerDenominatorOne : Prop :=
  ∀ (t : IntTy) (x : JuliaLean.base.complex.Complex (JInt t)), ∃ d,
    denominatorNativeComplexInteger x = .ok d ∧
      d.re.val = 1 ∧ d.im.val = 0

end JuliaLean.Proofs.base.rational.Models1Group20


namespace JuliaLean.Proofs.base.rational.Models1Group20

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20

/-- A bottom target never selects a numerical rationalization implementation.
Every argument and keyword tuple produces MethodError naming rationalize.
Source: base/rational.jl:343. This tests the actual error class, without a
supplied exception operation or a successful-run premise. -/
def RationalizeBottomMethodError : Prop :=
  ∀ {Args Kw Result : Type} (args : Args) (kwargs : Kw),
    match rationalizeBottom (Result := Result) args kwargs with
    | .error (.methodError fn) => fn = "rationalize"
    | _ => False

/-- Unary plus preserves each rational component's numerical value and promotes
Bool components to Int64. Both canonical rationals and values made by
unsafe_rational are included. Source: base/rational.jl:399; base/bool.jl:140;
doc/src/manual/complex-and-rational-numbers.md:210-252. -/
def UnaryPlusBoolRationalComponents : Prop :=
  ∀ (x : Rational Bool), ∃ y,
    unaryPlusBoolRational x = .ok y ∧
    y.num.val = (if x.num then (1 : Int) else 0) ∧
    y.den.val = (if x.den then (1 : Int) else 0)

theorem UnaryPlusBoolRationalComponents_proven : UnaryPlusBoolRationalComponents := by
  intro ⟨num, den⟩
  cases num <;> cases den <;> exact ⟨_, rfl, rfl, rfl⟩

/-- Generic negation reverses the numerator's mathematical value and preserves
the denominator, including Boolean rational infinity and unsafe zero/zero.
The output component type is Int64. Source: base/rational.jl:400;
base/bool.jl:142; doc/src/manual/complex-and-rational-numbers.md:210-252. -/
def UnaryMinusBoolRationalComponents : Prop :=
  ∀ (x : Rational Bool), ∃ y,
    unaryMinusBoolRational x = .ok y ∧
    y.num.val = -(if x.num then (1 : Int) else 0) ∧
    y.den.val = (if x.den then (1 : Int) else 0)

/-- Wrapping negation agrees with exact negation for the complete Bool domain,
whose negated numerator is always representable in the actual Int64 result.
Source: base/rational.jl:413; base/bool.jl:143. -/
def WrappingMinusBoolRationalComponents : Prop :=
  ∀ (x : Rational Bool), ∃ y,
    wrappingMinusBoolRational x = .ok y ∧
    y.num.val = -(if x.num then (1 : Int) else 0) ∧
    y.den.val = (if x.den then (1 : Int) else 0)

/-- Independent strong-zero/multiplicative-identity postcondition. It includes
non-normalized raw values because the public method inspects only sign and type
while constructing its zero. In particular, infinity times false is finite zero. -/
def MiddleNativeBoolScaleOutcome {t : IntTy} (b : Bool) (x : Rat t)
    (run : Jl (Rat t)) : Prop :=
  ∃ y, run = .ok y ∧
    (b = true → y = x) ∧
    (b = false → Normalized y ∧ y.num.val = 0 ∧ y.den.val = 1)

/-- Bool multiplication has the strong-zero and identity laws in both argument
orders, for every value of every native component type. No representability or
successful-run hypotheses are imposed. Source: base/rational.jl:495-500;
doc/src/manual/complex-and-rational-numbers.md:210-252,283-299. -/
def BoolNativeRationalMultiplication : Prop :=
  ∀ (t : IntTy) (b : Bool) (x : Rat t),
    MiddleNativeBoolScaleOutcome b x (boolTimesNativeRational b x) ∧
    MiddleNativeBoolScaleOutcome b x (nativeRationalTimesBool x b)

/-- The Bool-component version additionally promises that the annotated return
conversion succeeds and retains Rational Bool, including an infinite input. -/
def MiddleBoolRationalScaleOutcome (b : Bool) (x : Rational Bool)
    (run : Jl (Rational Bool)) : Prop :=
  ∃ y, run = .ok y ∧
    (b = true → y = x) ∧
    (b = false → y.num = false ∧ y.den = true)

/-- Every Bool-component rational satisfies strong-zero multiplication in both
argument orders. The domain includes all four raw numerator/denominator pairs,
so error/default-return bugs in the temporary Int64-to-Bool conversion can be
found. Source: base/rational.jl:495-500; base/bool.jl:140-143,170;
base/number.jl:271,363; base/rational.jl:190-195. -/
def BoolBoolRationalMultiplication : Prop :=
  ∀ (b : Bool) (x : Rational Bool),
    MiddleBoolRationalScaleOutcome b x (boolTimesBoolRational b x) ∧
    MiddleBoolRationalScaleOutcome b x (boolRationalTimesBool x b)

end JuliaLean.Proofs.base.rational.Models1Group20


namespace JuliaLean.Proofs.base.rational.Models1Group20

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20

/-- Mathematical machine-range predicate used only by specifications. -/
def RemainderFits (t : IntTy) (n : Int) : Prop := t.min ≤ n ∧ n ≤ t.max

/-- Only exception class is promised; text payload is not part of the public contract. -/
def RemainderInexact {α : Type} (run : Jl α) : Prop :=
  ∃ message, run = .error (.inexactError message)

def RemainderOverflow {α : Type} (run : Jl α) : Prop :=
  ∃ message, run = .error (.overflowError message)

def RemainderArgument {α : Type} (run : Jl α) : Prop :=
  ∃ message, run = .error (.argumentError message)

/-- Mathematical scaled remainder: exact truncation and floor are mathematical
integer operations in this specification, not machine operations in a model. -/
def RemainderMathematical (floorMode : Bool) (dividend divisor : Int) : Int :=
  if floorMode then dividend - divisor * dividend.fdiv divisor
  else dividend - divisor * dividend.tdiv divisor

/-- Independent total outcome for a normalized rational dividend and a native
integer divisor. Conversion and checked-product overflow are obligations of
the public checked arithmetic. Once these succeed, zero product means a zero
divisor (or rational infinity) and must raise DivideError; every other case
must return the exact remainder, retain the original denominator and remain
normalized. There is no successful-run or range precondition.

The output type pOut is supplied by the model's typed result, not assumed to be
the type of the checked product. The expected value does not invoke any model.
Source: base/rational.jl:460-466; base/int.jl:292-299; base/div.jl:80-96. -/
def RationalIntegerRemainderOutcome {t s pOut : IntTy}
    (floorMode : Bool) (x : Rat t) (y : JInt s) (run : Jl (Rat pOut)) : Prop :=
  let p := t.promote s
  let d := x.den.val
  let n := x.num.val
  let k := y.val
  let converted := RemainderFits p d ∧ RemainderFits p k
  let productFits := RemainderFits p (d * k)
  (¬converted → RemainderInexact run) ∧
  (converted → ¬productFits → RemainderOverflow run) ∧
  (converted → productFits →
    (d * k = 0 → run = .error .divideError) ∧
    (d * k ≠ 0 → ∃ q, run = .ok q ∧ Normalized q ∧
      q.den.val = d ∧ q.num.val = RemainderMathematical floorMode n (d * k)))

/-- Every native Rational/Integer rem call is accounted for, including negative
numerators against unsigned divisors, zero integer divisors, infinite rationals,
failed checked promotion and product overflow. The only premise is the genuine
normalized-rational representation invariant. Source: base/rational.jl:460-466;
base/int.jl:278-279; base/div.jl:80-96. -/
def RationalRemIntegerNativeCorrect : Prop :=
  ∀ (t s : IntTy) (x : Rat t) (y : JInt s), Normalized x →
    RationalIntegerRemainderOutcome false x y (rationalRemIntegerNative x y)

/-- The corresponding complete native mod contract uses floor rather than
truncation. It also detects spurious conversion of a negative numerator into
an unsigned intermediate. Source: base/rational.jl:460-466;
base/int.jl:292-299,335-351. -/
def RationalModIntegerNativeCorrect : Prop :=
  ∀ (t s : IntTy) (x : Rat t) (y : JInt s), Normalized x →
    RationalIntegerRemainderOutcome true x y (rationalModIntegerNative x y)

/-- Complete normalized-domain outcome for Integer/Rational remainder.
The expected exact ratio is derived from the original rational divisor.
Every finite nonzero divisor requires successful normalization once the checked
product fits. A zero rational divisor raises DivideError. An infinite rational
reaches the Rational(0,0) rejection after its nonzero numerator divides zero;
it therefore raises ArgumentError, rather than returning an invented value.
Earlier checked conversion/overflow errors retain their source priority.
Source: base/rational.jl:474-480,30-46; base/int.jl:278-279,342-351. -/
def IntegerRationalRemainderOutcome {t s pOut : IntTy}
    (floorMode : Bool) (y : JInt s) (x : Rat t) (run : Jl (Rat pOut)) : Prop :=
  let p := t.promote s
  let d := x.den.val
  let n := x.num.val
  let k := y.val
  let converted := RemainderFits p d ∧ RemainderFits p k
  let productFits := RemainderFits p (d * k)
  (¬converted → RemainderInexact run) ∧
  (converted → ¬productFits → RemainderOverflow run) ∧
  (converted → productFits →
    (n = 0 → run = .error .divideError) ∧
    (n ≠ 0 → d = 0 → RemainderArgument run) ∧
    (n ≠ 0 → 0 < d → ∃ q, run = .ok q ∧ Normalized q ∧ 0 < q.den.val ∧
      q.num.val * d = RemainderMathematical floorMode (d * k) n * q.den.val))

/-- Integer/Rational rem preserves the exact truncating remainder ratio across
all native signedness and width pairs, normalizes its output, and has the full
exception classification above. Source: base/rational.jl:474-480. -/
def IntegerRemRationalNativeCorrect : Prop :=
  ∀ (t s : IntTy) (y : JInt s) (x : Rat t), Normalized x →
    IntegerRationalRemainderOutcome false y x (integerRemRationalNative y x)

/-- Integer/Rational mod preserves the exact floor remainder ratio, including
negative rational divisors of unsigned integers. Source: base/rational.jl:474-480. -/
def IntegerModRationalNativeCorrect : Prop :=
  ∀ (t s : IntTy) (y : JInt s) (x : Rat t), Normalized x →
    IntegerRationalRemainderOutcome true y x (integerModRationalNative y x)

end JuliaLean.Proofs.base.rational.Models1Group20


namespace JuliaLean.Proofs.base.rational.Models1Group20

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20

/-- All native integer-component complex numbers and normalized native
rationals compare by mathematical value: the imaginary component vanishes,
the rational is finite, and its cross product equals the real component.
No machine arithmetic is used in the expected mathematical equality.
Sources: base/rational.jl:583 and
doc/src/manual/complex-and-rational-numbers.md:177-248. -/
def NativeComplexRationalEquality : Prop :=
  ∀ (t s : IntTy) (z : JuliaLean.base.complex.Complex (JInt t)) (x : Rat s),
    Normalized x →
      (eqNativeComplexRational z x = true ↔
        z.im.val = 0 ∧ x.den.val ≠ 0 ∧
          z.re.val * x.den.val = x.num.val)

/-- The reverse equality overload has the same independent mathematical
complex/rational value condition for every represented native width and
signedness, including finite and infinite rational values.
Sources: base/rational.jl:584 and
doc/src/manual/complex-and-rational-numbers.md:177-248. -/
def RationalNativeComplexEquality : Prop :=
  ∀ (t s : IntTy) (x : Rat s) (z : JuliaLean.base.complex.Complex (JInt t)),
    Normalized x →
      (eqRationalNativeComplex x z = true ↔
        z.im.val = 0 ∧ x.den.val ≠ 0 ∧
          z.re.val * x.den.val = x.num.val)

end JuliaLean.Proofs.base.rational.Models1Group20
