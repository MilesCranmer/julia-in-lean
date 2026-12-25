import JuliaLean.Proofs.base.rational.ConstructorEffects

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError liftJulia)

/-- Mathematical admissibility of the original values for the source's
promotion, before any fraction reduction. This invokes no model.
Source: base/rational.jl:49,91,116;
doc/src/manual/conversion-and-promotion.md:203-240. -/
def ComplexRealInputFits (target : IntTy) (num den : Int) : Prop :=
  target.min ≤ num ∧ num ≤ target.max ∧
  target.min ≤ den ∧ den ≤ target.max

/-- A native component can be returned exactly when promotion represents
its original values and its unique canonical fraction is representable.
The reused predicate is purely mathematical; applying it to a hypothetical
successful value does not execute a constructor or assume its correctness.
Source: base/rational.jl:30-49,91,116;
doc/src/manual/complex-and-rational-numbers.md:184-210,283-305. -/
def ComplexRealComponentReady (target : IntTy) (num den : Int) : Prop :=
  ComplexRealInputFits target num den ∧
  ∃ value : Rat target,
    NativeRationalCanonicalOutcome target num den (.ok value)

/-- Independent error classification for one native component. Original
promotion failure is InexactError, an admitted zero pair is ArgumentError,
and a nonzero admitted pair whose canonical fraction is unrepresentable
is OverflowError. The cases use mathematics and type bounds only.
Source: base/rational.jl:20-49,91,116. -/
def ComplexRealComponentFailure (target : IntTy) (num den : Int)
    (error : ArrayError) : Prop :=
  (¬ ComplexRealInputFits target num den ∧
    ∃ message : String, error = .julia (.inexactError message)) ∨
  (ComplexRealInputFits target num den ∧ num = 0 ∧ den = 0 ∧
    ∃ message : String, error = .julia (.argumentError message)) ∨
  (ComplexRealInputFits target num den ∧ (num ≠ 0 ∨ den ≠ 0) ∧
    (¬ ∃ value : Rat target,
      NativeRationalCanonicalOutcome target num den (.ok value)) ∧
    ∃ message : String, error = .julia (.overflowError message))

/-- Ghost observations of the method's own selected calls. The internals
of selected methods are neither observed nor constrained.
Source: base/rational.jl:116. -/
inductive ComplexRealEvent where
  | division | construction
  deriving DecidableEq, BEq

/-- Hide the ghost trace from the arbitrary stateful selected methods.
Every observed outcome preserves its result, exception and actual world;
the trace counts completed or throwing selected calls exactly once.
Source: base/rational.jl:116. -/
def observeComplexRealCalls {World T Y Q R : Type}
    (ops : ComplexRealOps (EStateM ArrayError World) T Y Q R) :
    ComplexRealOps (EStateM ArrayError (World × List ComplexRealEvent))
      T Y Q R where
  divide value scalar := fun (world, calls) =>
    match ops.divide value scalar world with
    | .ok result after => .ok result (after, calls ++ [.division])
    | .error error after => .error error (after, calls ++ [.division])
  complex re im := fun (world, calls) =>
    match ops.complex re im world with
    | .ok result after => .ok result (after, calls ++ [.construction])
    | .error error after => .error error (after, calls ++ [.construction])

/-- Independent private-count and partial-order invariant: a division is
first, no more than two divisions and one construction occur, and every
construction has exactly two prior divisions. This does not enumerate a
full trace or replay the method as an expected result.
Source: base/rational.jl:116. -/
def ComplexRealTraceInvariant (calls : List ComplexRealEvent) : Prop :=
  calls.head? = some .division ∧
  1 ≤ calls.count .division ∧ calls.count .division ≤ 2 ∧
  calls.count .construction ≤ 1 ∧
  ∀ (before after : List ComplexRealEvent),
    calls = before ++ (.construction :: after) → before.count .division = 2

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError liftJulia)
open JuliaLean.base.abstractarray.Models1Group1 (TypeAssertion)

/-- Concrete native-Rational bindings for the generic inverse-pair body.
The currently installed rational infinity test, Bool bitwise-or, complex
zero, conjugation and squared magnitude are used directly. In particular,
zero performs actual typed Complex/Rational field conversion, conjugation
uses conj_ComplexM with native rational negation, and abs2 uses
abs2_ComplexM with native rational multiplication/addition. No whole inverse
body or missing concrete operation is supplied as a callback.
Source: base/rational.jl:120-128; base/number.jl:363;
base/complex.jl:42,280,282; base/bool.jl:15. -/
def nativeRationalComplexInverseOps (t : IntTy) :
    ComplexInverseOps (Except ArrayError) (Rat t) Bool Empty
      (JuliaLean.base.complex.Complex (Rat t))
      (JuliaLean.base.complex.Complex (Rat t)) (Rat t) where
  isinf value := pure (JuliaLean.base.rational.Models1Group20.nativeRationalIsInfinite value)
  bitOr a b := pure (.accepted (JuliaLean.base.bool.orBool a b))
  zero value := liftJulia (JuliaLean.base.rational.Models1Group20.nativeComplexRationalZero value)
  conjOriginal value := liftJulia
    (JuliaLean.base.rational.Models1Group20.nativeComplexRationalConjugate value)
  conjZero value := liftJulia
    (JuliaLean.base.rational.Models1Group20.nativeComplexRationalConjugate value)
  abs2 value := liftJulia (JuliaLean.base.rational.Models1Group20.nativeComplexRationalAbs2 value)

/-- Ghost events for selected calls made by the inverse helper itself.
Source: base/rational.jl:120-128. -/
inductive ComplexInverseEvent where
  | predicate | bitOr | zero | conjOriginal | conjZero | magnitude
  deriving DecidableEq, BEq

/-- Private observations retain call counts, actual result provenance,
the actual magnitude argument, and selected failure/world provenance.
Selected implementations receive only World and cannot alter these fields.
Source: base/rational.jl:120-128. -/
structure ComplexInverseObservation (World T N D : Type) where
  world : World
  calls : List ComplexInverseEvent
  numerator : Option N
  denominator : Option D
  magnitudeArgument : Option (JuliaLean.base.complex.Complex T)
  failure : Option (ArrayError × World)

/-- Observe a selected call once, retaining its exact outcome and world.
The remember function updates only specification observations in callers
below; it does not implement any Julia operation or constrain a callee.
Source: base/rational.jl:120-128. -/
def recordComplexInverseCall {World T N D A : Type}
    (event : ComplexInverseEvent) (action : EStateM ArrayError World A)
    (remember : A → ComplexInverseObservation World T N D →
      ComplexInverseObservation World T N D) :
    EStateM ArrayError (ComplexInverseObservation World T N D) A :=
  fun observed =>
    match action observed.world with
    | .ok result after =>
        .ok result (remember result
          { observed with world := after, calls := observed.calls ++ [event] })
    | .error error after =>
        .error error { observed with world := after, calls := observed.calls ++ [event], failure := some (error, after) }

/-- Instrument selected calls without changing their values, errors,
state or dispatch. The magnitude argument is recorded even when magnitude
throws, and numerator/denominator results are recorded without replay.
Source: base/rational.jl:120-128. -/
def observeComplexInverseCalls {World T P NotBool Z N D : Type}
    (ops : ComplexInverseOps (EStateM ArrayError World) T P NotBool Z N D) :
    ComplexInverseOps
      (EStateM ArrayError (ComplexInverseObservation World T N D))
      T P NotBool Z N D where
  isinf value := recordComplexInverseCall .predicate (ops.isinf value)
    (fun _ observed => observed)
  bitOr a b := recordComplexInverseCall .bitOr (ops.bitOr a b)
    (fun _ observed => observed)
  zero value := recordComplexInverseCall .zero (ops.zero value)
    (fun _ observed => observed)
  conjOriginal value := recordComplexInverseCall .conjOriginal (ops.conjOriginal value)
    (fun result observed => { observed with numerator := some result })
  conjZero value := recordComplexInverseCall .conjZero (ops.conjZero value)
    (fun result observed => { observed with numerator := some result })
  abs2 value := fun observed =>
    recordComplexInverseCall .magnitude (ops.abs2 value)
      (fun result state => { state with denominator := some result })
      { observed with magnitudeArgument := some value }

/-- Independent count and partial-order restrictions: both predicates
precede |; the zero and original-conjugation branches exclude each other;
zero-conjugation follows zero; and magnitude follows exactly one chosen
conjugation. No expected complete execution trace is enumerated.
Source: base/rational.jl:120-128. -/
def ComplexInverseTraceInvariant (calls : List ComplexInverseEvent) : Prop :=
  calls.head? = some .predicate ∧
  calls.count .predicate ≤ 2 ∧ calls.count .bitOr ≤ 1 ∧
  calls.count .zero ≤ 1 ∧ calls.count .magnitude ≤ 1 ∧
  calls.count .conjOriginal + calls.count .conjZero ≤ 1 ∧
  (.conjOriginal ∈ calls → .zero ∉ calls ∧ .conjZero ∉ calls) ∧
  (∀ before after,
    calls = before ++ (.bitOr :: after) → before.count .predicate = 2) ∧
  (∀ before after,
    calls = before ++ (.zero :: after) → before.count .bitOr = 1) ∧
  (∀ before after,
    calls = before ++ (.conjOriginal :: after) → before.count .bitOr = 1) ∧
  (∀ before after,
    calls = before ++ (.conjZero :: after) → before.count .zero = 1) ∧
  (∀ before after,
    calls = before ++ (.magnitude :: after) →
      before.count .conjOriginal + before.count .conjZero = 1)

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError liftJulia)

/-- Independent mathematical representation of an integer complex inverse
pair. The numerator has coprime component magnitudes and conjugate signs;
multiplication by the original complex value gives the positive real
denominator with zero imaginary part. These equations characterize the
primitive inverse pair without computing the source's gcd quotients or
checked products as expected outputs. Candidate values themselves are
JInt t, so their constructibility includes every native range restriction.
This is an internal representation invariant, not a new public API promise.
Source: base/rational.jl:118-135;
doc/src/manual/complex-and-rational-numbers.md:20-42,88-115. -/
def IntegerComplexInverseRepresentation {t : IntTy}
    (input numerator : JuliaLean.base.complex.Complex (JInt t))
    (denominator : JInt t) : Prop :=
  0 < denominator.val ∧
  Nat.gcd numerator.re.val.natAbs numerator.im.val.natAbs = 1 ∧
  Int.sign numerator.re.val = Int.sign input.re.val ∧
  Int.sign numerator.im.val = -(Int.sign input.im.val) ∧
  input.re.val * numerator.re.val - input.im.val * numerator.im.val =
    denominator.val ∧
  input.re.val * numerator.im.val + input.im.val * numerator.re.val = 0

/-- Existence of a constructible primitive inverse pair is purely
mathematical. It includes numerator as well as denominator bounds, so
unsigned imaginary negation is not silently accepted. No model or
selected callback occurs in this predicate.
Source: base/rational.jl:129-135. -/
def IntegerComplexInverseRepresentable {t : IntTy}
    (input : JuliaLean.base.complex.Complex (JInt t)) : Prop :=
  ∃ numerator : JuliaLean.base.complex.Complex (JInt t),
    ∃ denominator : JInt t,
      IntegerComplexInverseRepresentation input numerator denominator

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError)

/-- Ghost events for the source's selected calls. Call internals are not
observed or constrained. Source: base/rational.jl:129-135. -/
inductive IntegerComplexInverseEvent where
  | reduction | realProduct | imaginaryProduct | addition | negation | construction
  deriving DecidableEq, BEq

/-- Private observations of the returned numerator and denominator,
selected-call failure/world provenance, and call counts/order. Selected
implementations receive only the original World.
Source: base/rational.jl:129-135. -/
structure IntegerComplexInverseObservation (World N S : Type) where
  world : World
  calls : List IntegerComplexInverseEvent
  numerator : Option N
  denominator : Option S
  failure : Option (ArrayError × World)

/-- Record one selected outcome, preserving its result and actual world.
The local remember functions below record results without rerunning calls
or supplying mathematical laws. Source: base/rational.jl:129-135. -/
def recordIntegerComplexInverseCall {World N S A : Type}
    (event : IntegerComplexInverseEvent) (action : EStateM ArrayError World A)
    (remember : A → IntegerComplexInverseObservation World N S →
      IntegerComplexInverseObservation World N S) :
    EStateM ArrayError (IntegerComplexInverseObservation World N S) A :=
  fun observed =>
    match action observed.world with
    | .ok result after =>
        .ok result (remember result
          { observed with world := after, calls := observed.calls ++ [event] })
    | .error error after =>
        .error error { observed with world := after, calls := observed.calls ++ [event], failure := some (error, after) }

/-- An independent partial-order prerequisite, expressed on each prefix
containing a later call. It does not enumerate an expected full trace.
Source: base/rational.jl:129-135. -/
def IntegerComplexInverseCallPrecedes (calls : List IntegerComplexInverseEvent)
    (earlier later : IntegerComplexInverseEvent) : Prop :=
  ∀ (before after : List IntegerComplexInverseEvent),
    calls = before ++ (later :: after) → before.count earlier = 1

/-- Every stage occurs at most once. Both checked products precede their
sum; the sum precedes checked negation; construction requires negation.
These restrictions are independent counts and partial order, without
numeric assumptions or an expected complete execution trace.
Source: base/rational.jl:129-135. -/
def IntegerComplexInverseTraceInvariant
    (calls : List IntegerComplexInverseEvent) : Prop :=
  calls.head? = some .reduction ∧
  (∀ event : IntegerComplexInverseEvent, calls.count event ≤ 1) ∧
  IntegerComplexInverseCallPrecedes calls .reduction .realProduct ∧
  IntegerComplexInverseCallPrecedes calls .realProduct .imaginaryProduct ∧
  IntegerComplexInverseCallPrecedes calls .imaginaryProduct .addition ∧
  IntegerComplexInverseCallPrecedes calls .addition .negation ∧
  IntegerComplexInverseCallPrecedes calls .negation .construction

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

/-- Specification-only call categories for Number/Complex division.
Source: base/rational.jl:137-140. -/
inductive NumberComplexCall where
  | inverse | multiply | divide
  deriving DecidableEq, BEq

/-- Private observations of actual calls, arguments and results. Selected
implementations receive only World, so cannot fabricate these observations.
All recorded values retain their original carriers and reference identity.
Source: base/rational.jl:137-140. -/
structure NumberComplexObservation
    (Error World X T N D Product R : Type) where
  world : World
  calls : List NumberComplexCall
  inverseArgument : Option (JuliaLean.base.complex.Complex T)
  inverseResult : Option (JuliaLean.base.complex.Complex N × D)
  multiplyArguments : Option (X × JuliaLean.base.complex.Complex N)
  multiplyResult : Option Product
  divideArguments : Option (Product × D)
  returned : Option (R × World)
  failure : Option (Error × World × NumberComplexCall)

/-- Record a selected call without changing its argument, return value,
exception or world. The update function records a successful result only.
It is specification instrumentation, not a Julia-operation implementation.
Source: base/rational.jl:137-140. -/
def recordNumberComplexCall
    {Error World X T N D Product R A : Type}
    (call : NumberComplexCall) (action : EStateM Error World A)
    (remember : A → NumberComplexObservation Error World X T N D Product R →
      NumberComplexObservation Error World X T N D Product R) :
    EStateM Error (NumberComplexObservation Error World X T N D Product R) A :=
  fun observed =>
    match action observed.world with
    | .ok result after =>
        .ok result (remember result
          { observed with world := after, calls := observed.calls ++ [call] })
    | .error error after =>
        .error error { observed with world := after, calls := observed.calls ++ [call], failure := some (error, after, call) }

/-- Independent bounds and partial ordering: one inverse call; at most
one multiplication and final division; neither later operation precedes
its required earlier operation. These conditions do not replay the model
or specify any selected operation's mathematical result.
Source: base/rational.jl:137-140. -/
def NumberComplexCallInvariant (calls : List NumberComplexCall) : Prop :=
  calls.count .inverse = 1 ∧ calls.count .multiply ≤ 1 ∧
  calls.count .divide ≤ 1 ∧
  (∀ before after,
    calls = before ++ (.multiply :: after) → before.count .inverse = 1) ∧
  (∀ before after,
    calls = before ++ (.divide :: after) → before.count .multiply = 1)

/-- Argument provenance independently checks that the original inputs and
the observed intermediate values reach their proper consumers. The exact
denominator comes from the same observed inverse pair as the numerator;
the final numerator is the observed multiplication result. This includes
type-changing results and reference-valued carriers without a purity law.
Source: base/rational.jl:137-140. -/
def NumberComplexArgumentInvariant
    {Error World X T N D Product R : Type}
    (x : X) (y : JuliaLean.base.complex.Complex T)
    (observed : NumberComplexObservation Error World X T N D Product R) : Prop :=
  observed.inverseArgument = some y ∧
  (match observed.multiplyArguments with
  | none => True
  | some (seenX, seenN) =>
      seenX = x ∧ ∃ seenD, observed.inverseResult = some (seenN, seenD)) ∧
  (match observed.divideArguments with
  | none => True
  | some (seenP, seenD) =>
      observed.multiplyResult = some seenP ∧
      ∃ seenN, observed.inverseResult = some (seenN, seenD))

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

/-- Specification-only call categories for Integer/Complex forwarding.
Source: base/rational.jl:141-143. -/
inductive IntegerComplexCall where
  | construct | divide
  deriving DecidableEq, BEq

/-- Private observations retain the actual constructor input/result,
division arguments, final result, exception and worlds. Arbitrary selected
implementations receive only World and cannot modify these observations.
Source: base/rational.jl:141-143. -/
structure IntegerComplexObservation (Error World I T C R : Type) where
  world : World
  calls : List IntegerComplexCall
  constructorArgument : Option I
  constructed : Option (JuliaLean.base.complex.Complex C)
  divideArguments : Option
    (JuliaLean.base.complex.Complex C × JuliaLean.base.complex.Complex T)
  returned : Option (R × World)
  failure : Option (Error × World × IntegerComplexCall)

/-- Record a selected call's actual outcome and post-call world, without
changing the result or exposing the ghost observations to that call.
Source: base/rational.jl:141-143. -/
def recordIntegerComplexCall {Error World I T C R A : Type}
    (call : IntegerComplexCall) (action : EStateM Error World A)
    (remember : A → IntegerComplexObservation Error World I T C R →
      IntegerComplexObservation Error World I T C R) :
    EStateM Error (IntegerComplexObservation Error World I T C R) A :=
  fun observed =>
    match action observed.world with
    | .ok result after =>
        .ok result (remember result
          { observed with world := after, calls := observed.calls ++ [call] })
    | .error error after =>
        .error error { observed with world := after, calls := observed.calls ++ [call], failure := some (error, after, call) }

/-- Independent call bounds and argument provenance: construction occurs
once on original x, division at most once after construction, and division
receives the observed constructed value and original y. This admits all
type-changing Complex component results and mutable reference carriers
within the documented complex-valued constructor protocol.
Source: base/rational.jl:141-143. -/
def IntegerComplexForwardingInvariant {Error World I T C R : Type}
    (x : I) (y : JuliaLean.base.complex.Complex T)
    (observed : IntegerComplexObservation Error World I T C R) : Prop :=
  observed.calls.count .construct = 1 ∧ observed.calls.count .divide ≤ 1 ∧
  (∀ before after,
    observed.calls = before ++ (.divide :: after) → before.count .construct = 1) ∧
  observed.constructorArgument = some x ∧
  (match observed.divideArguments with
  | none => True
  | some (seenValue, seenDivisor) =>
      observed.constructed = some seenValue ∧ seenDivisor = y)

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError liftJulia)

/-- Exact common type selected by the installed four-native-integer
promotion. This type-level adapter retains the actual left-associated
four-value promotion index without replacing it by a numerical fit test.
Source: base/rational.jl:144-152; base/promotion.jl:411-415,435-441. -/
def ComplexIntegerPromotionTarget (t s : IntTy) : IntTy :=
  ((t.promote t).promote s).promote s

/-- Concrete same-native-type scalar exact division used after the
integer-complex numerator is constructed. Rational(num,den) selects the
same-component outer constructor, whose typed callee is the installed
rationalSameBitsSource. The source116 complex/scalar body and source91
integer exact-division body are both executed. The final lowercase complex
constructor uses installed same-type promotion on the Rational results.
Source: base/rational.jl:48,91,116; base/complex.jl:17,170. -/
def nativeSameComplexScalarOps (t : IntTy) :
    ComplexRealOps (Except ArrayError) (JInt t) (JInt t) (Rat t)
      (JuliaLean.base.complex.Complex (Rat t)) :=
  let sameOps : RationalSameOps (Except ArrayError) (JInt t) (Rat t) := {
    constructTyped := fun num den => liftJulia (rationalSameBitsSource num den) }
  let integerOps : ExactIntegerOps (Except ArrayError) (JInt t) (JInt t)
      (Rat t) := {
    rational := rationalSameInteger sameOps }
  { divide := exactDivideIntegers integerOps
    complex := fun re im => liftJulia
      (JuliaLean.base.complex.complex_Real_Real
        (fun a b => pure (JuliaLean.base.intfuncs.promoteSamePair a b)) re im) }

/-- Original component representability in the actual four-value
promotion target. All arithmetic in this predicate is mathematical and
no model or selected computation is executed.
Source: base/rational.jl:145; doc/src/manual/conversion-and-promotion.md:203-240. -/
def ComplexIntegerInputsFit {t s : IntTy} (target : IntTy)
    (x : JuliaLean.base.complex.Complex (JInt t))
    (y : JuliaLean.base.complex.Complex (JInt s)) : Prop :=
  ComplexRealInputFits target x.re.val x.im.val ∧
  ComplexRealInputFits target y.re.val y.im.val

/-- Independent exact quotient relation: both returned Rational
components are finite and normalized, and multiplying the quotient by
the original divisor gives the original dividend. The two displayed
integer equations merely clear the positive component denominators.
They do not compute the source's reduction, checked products, or sums.
Source: base/rational.jl:144-152;
doc/src/manual/complex-and-rational-numbers.md:20-42,184-210. -/
def ComplexIntegerQuotientRelation {t s resultType : IntTy}
    (x : JuliaLean.base.complex.Complex (JInt t))
    (y : JuliaLean.base.complex.Complex (JInt s))
    (result : JuliaLean.base.complex.Complex (Rat resultType)) : Prop :=
  0 < result.re.den.val ∧ 0 < result.im.den.val ∧
  Normalized result.re ∧ Normalized result.im ∧
  y.re.val * result.re.num.val * result.im.den.val -
      y.im.val * result.im.num.val * result.re.den.val =
    x.re.val * result.re.den.val * result.im.den.val ∧
  y.im.val * result.re.num.val * result.im.den.val +
      y.re.val * result.im.num.val * result.re.den.val =
    x.im.val * result.re.den.val * result.im.den.val

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational.Models2Group10

/-- Private labels for selected calls in complex-integer division.
Source: base/rational.jl:144-152. -/
inductive ComplexIntegerEvent where
  | promotion | reduction | realProduct | imaginaryProduct | addition
  | negation | imaginaryAddition | construction | division
  deriving DecidableEq, BEq

/-- Private result and argument provenance, inaccessible to callees.
The first plain sum is the denominator and the second the real numerator.
Source: base/rational.jl:144-152. -/
structure ComplexIntegerObservation (Error World S SI C R : Type) where
  world : World
  calls : List ComplexIntegerEvent
  denominator : Option S
  realNumerator : Option S
  imaginaryNumerator : Option SI
  constructorArguments : Option (S × SI)
  constructed : Option C
  divisionArguments : Option (C × S)
  result : Option R
  resultWorld : Option World
  failure : Option (Error × World × Nat)

/-- Observe actual outcomes without constraining selected implementations.
The first failure is immutable and records its call index, so later
calls after a caught error cannot overwrite the failure observation.
Source: base/rational.jl:144-152. -/
def recordComplexIntegerCall {Error World S SI C R A : Type}
    (event : ComplexIntegerEvent) (action : EStateM Error World A)
    (remember : A → ComplexIntegerObservation Error World S SI C R →
      ComplexIntegerObservation Error World S SI C R) :
    EStateM Error (ComplexIntegerObservation Error World S SI C R) A :=
  fun observed =>
    match action observed.world with
    | .ok value after => .ok value
        (remember value { observed with world := after, calls := observed.calls ++ [event] })
    | .error error after => .error error
        { observed with world := after, calls := observed.calls ++ [event], failure := match observed.failure with
            | none => some (error, after, observed.calls.length + 1)
            | some first => some first }

/-- Independent counts and stage dependencies: reduction precedes products,
each sum follows its product pair, norm precedes numerator work, and
negation/construction/division follow their prerequisites. This supplies
no expected full trace or arithmetic laws. Source: base/rational.jl:144-152. -/
def ComplexIntegerTraceInvariant (calls : List ComplexIntegerEvent) : Prop :=
  calls.head? = some .promotion ∧ calls.count .promotion = 1 ∧
  calls.count .reduction ≤ 1 ∧
  calls.count .realProduct ≤ 3 ∧ calls.count .imaginaryProduct ≤ 3 ∧
  calls.count .addition ≤ 2 ∧ calls.count .negation ≤ 1 ∧
  calls.count .imaginaryAddition ≤ 1 ∧ calls.count .construction ≤ 1 ∧
  calls.count .division ≤ 1 ∧
  (∀ before after, calls = before ++ (.reduction :: after) →
    before.count .promotion = 1) ∧
  (∀ before after, calls = before ++ (.realProduct :: after) →
    before.count .reduction = 1 ∧
    before.count .addition = before.count .realProduct ∧
    before.count .realProduct = before.count .imaginaryProduct) ∧
  (∀ before after, calls = before ++ (.imaginaryProduct :: after) →
    before.count .reduction = 1 ∧
    before.count .realProduct = before.count .imaginaryProduct + 1) ∧
  (∀ before after, calls = before ++ (.addition :: after) →
    before.count .realProduct = before.count .addition + 1 ∧
    before.count .imaginaryProduct = before.count .addition + 1) ∧
  (∀ before after, calls = before ++ (.negation :: after) →
    before.count .realProduct = 3 ∧ before.count .imaginaryProduct = 3 ∧
    before.count .addition = 2) ∧
  (∀ before after, calls = before ++ (.imaginaryAddition :: after) →
    before.count .negation = 1) ∧
  (∀ before after, calls = before ++ (.construction :: after) →
    before.count .addition = 2 ∧ before.count .imaginaryAddition = 1) ∧
  (∀ before after, calls = before ++ (.division :: after) →
    before.count .construction = 1)

end JuliaLean.Proofs.base.rational.Models2Group10
