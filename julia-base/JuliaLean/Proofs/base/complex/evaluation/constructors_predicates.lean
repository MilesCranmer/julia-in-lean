import JuliaLean.Proofs.base.complex.ieee.specifications

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.Float JuliaLean.Promotion
open JuliaLean.base.complex JuliaLean.base.complex.Models2Group9

/-!
Independent observations of the early generic methods.  The observer runs each
arbitrary dispatch callee once, records its actual arguments, result and state
transition, and then lets the method continue.  The propositions recognize
allowed finite call traces and test their returned observations.  They do not
assume a scalar correctness law or execute an expected copy of the method.
The trace is specification data, not a represented Julia array.
-/

abbrev EarlyState (E S A : Type) := ExceptT (Error E) (StateM S) A
abbrev EarlyTrace (E S Event A : Type) := EarlyState E (S × List Event) A

structure EarlyCall (E S Input Output : Type) where
  input : Input
  outcome : Except (Error E) Output
  before : S
  after : S

/-- Observe a selected call without changing its state/error semantics. -/
def earlyObserve {E S Input Output Event : Type}
    (input : Input) (embed : EarlyCall E S Input Output → Event)
    (action : EarlyState E S Output) : EarlyTrace E S Event Output :=
  fun state =>
    let (outcome, after) := action.run state.1
    let call : EarlyCall E S Input Output :=
      { input := input, outcome := outcome, before := state.1, after := after }
    (outcome, (after, state.2 ++ [embed call]))

def earlyRun {E S A : Type} (action : EarlyState E S A) (state : S) :
    Except (Error E) A × S := action.run state

/-- A forwarding wrapper makes precisely one call with the original argument,
and returns its actual outcome and post-call state unchanged. -/
def EarlyOneCallSpec {E S Input Output : Type} (input : Input) (initial : S)
    (observed : Except (Error E) Output × (S × List (EarlyCall E S Input Output))) : Prop :=
  match observed.2.2 with
  | [call] => call.input = input ∧ call.before = initial ∧
      observed.1 = call.outcome ∧ observed.2.1 = call.after
  | _ => False

/-- A two-call dataflow invariant.  The second argument is computed from the
actual recorded first result.  Error traces end at the throwing call; normal
traces satisfy a separate observation relation on the returned value. -/
def EarlyTwoCallsSpec {E S I J A B C : Type} (firstInput : I)
    (secondInput : A → J) (returned : A → B → C → Prop) (initial : S)
    (observed : Except (Error E) C ×
      (S × List (Sum (EarlyCall E S I A) (EarlyCall E S J B)))) : Prop :=
  match observed.2.2 with
  | [.inl first] =>
      first.input = firstInput ∧ first.before = initial ∧
      observed.2.1 = first.after ∧
      match first.outcome with
      | .error error => observed.1 = .error error
      | .ok _ => False
  | [.inl first, .inr second] =>
      first.input = firstInput ∧ first.before = initial ∧
      second.before = first.after ∧ observed.2.1 = second.after ∧
      match first.outcome with
      | .error _ => False
      | .ok a => second.input = secondInput a ∧
          match second.outcome, observed.1 with
          | .error expected, .error actual => actual = expected
          | .ok b, .ok c => returned a b c
          | _, _ => False
  | _ => False

/-- Constructor evaluation preserves zero-before-construction, the original
real input, and the actual zero result, including arbitrary state and errors.
Documentation/invariant: base/complex.jl:18; manual/constructors.md. -/
def ConstructorRealEffects : Prop :=
  ∀ (E S A Zero Result : Type)
    (ops : RealConstructorOps (EarlyState E S) A Zero Result) (x : A) (s : S),
    let traced : RealConstructorOps
        (EarlyTrace E S (Sum (EarlyCall E S A Zero)
          (EarlyCall E S (A × Zero) Result))) A Zero Result :=
      { zero := fun a => earlyObserve a Sum.inl (ops.zero a)
        construct := fun a z => earlyObserve (a, z) Sum.inr (ops.construct a z) }
    EarlyTwoCallsSpec x (fun zero => (x, zero)) (fun _ output actual => actual = output) s
      (earlyRun (complexReal traced x) (s, []))

/-- Typed real construction forwards the real input and a native Int zero,
with exactly one selected constructor call and no extra conversion or effects.
Documentation/invariant: base/complex.jl:42. -/
def ConstructorTypedRealEffects : Prop :=
  ∀ (E S A Result : Type)
    (ops : TypedRealConstructorOps (EarlyState E S) A Result) (x : A) (s : S),
    let traced : TypedRealConstructorOps
        (EarlyTrace E S (EarlyCall E S (A × JInt .i64) Result)) A Result :=
      { construct := fun a zero => earlyObserve (a, zero) id (ops.construct a zero) }
    let observed := earlyRun (complexTypedReal traced x) (s, [])
    EarlyOneCallSpec (x, JInt.lit .i64 0) s observed ∧
      (∀ call ∈ observed.2.2, call.input.2.val = 0)

/-- Typed complex construction passes each stored coordinate in its original
position and preserves the selected constructor's complete outcome.
Documentation/invariant: base/complex.jl:43; complex-number field documentation. -/
def ConstructorTypedComplexEffects : Prop :=
  ∀ (E S A Result : Type)
    (ops : TypedComplexConstructorOps (EarlyState E S) A Result)
    (z : Complex A) (s : S),
    let traced : TypedComplexConstructorOps
        (EarlyTrace E S (EarlyCall E S (A × A) Result)) A Result :=
      { construct := fun a b => earlyObserve (a, b) id (ops.construct a b) }
    EarlyOneCallSpec (z.re, z.im) s (earlyRun (complexTypedComplex traced z) (s, []))

abbrev EarlyRealConversionEvent (E S A T NotBool NotT : Type) :=
  Sum (EarlyCall E S (Sum A (Complex A)) (Checked Bool NotBool))
    (EarlyCall E S A (Checked T NotT))

/-- Expected first argument to the selected isreal branch.  The inherited
method uses the imaginary field; a more-specific selection receives z. -/
def earlyRealCheckInput {m : Type → Type} {A R : Type}
    (dispatch : IsRealDispatch m A R) (z : Complex A) : Sum A (Complex A) :=
  match dispatch with
  | .inherited _ => .inl z.im
  | .selectedCustom _ => .inr z

/-- Record the actual selected predicate and constructor, without assuming
that either returns a value of the expected runtime type. -/
def earlyTraceRealConversion {E S A T NotBool NotT : Type}
    (ops : RealConversionOps (EarlyState E S) A T NotBool NotT) :
    RealConversionOps (EarlyTrace E S (EarlyRealConversionEvent E S A T NotBool NotT))
      A T NotBool NotT where
  isreal := match ops.isreal with
    | .inherited iszero => .inherited (fun a =>
        earlyObserve (.inl a : Sum A (Complex A)) Sum.inl (iszero a))
    | .selectedCustom call => .selectedCustom (fun z =>
        earlyObserve (.inr z : Sum A (Complex A)) Sum.inl (call z))
  construct := fun a => earlyObserve a Sum.inr (ops.construct a)
  typeName := ops.typeName

/-- Outcome of the explicit result type assertion, independently inspecting
the returned runtime partition and its error class. -/
def EarlyCheckedResult {E T Other : Type} (context : String)
    (returned : Except (Error E) (Checked T Other)) (actual : Except (Error E) T) : Prop :=
  match returned with
  | .error error => actual = .error error
  | .ok (.accepted value) => actual = .ok value
  | .ok (.rejected _) => actual = .error (.typeError context)

def EarlyRealConversionSpec {E S A T NotBool NotT : Type}
    (firstInput : Sum A (Complex A)) (realInput : A) (typeName : String) (initial : S)
    (observed : Except (Error E) T ×
      (S × List (EarlyRealConversionEvent E S A T NotBool NotT))) : Prop :=
  match observed.2.2 with
  | [.inl first] =>
      first.input = firstInput ∧ first.before = initial ∧ observed.2.1 = first.after ∧
      match first.outcome with
      | .error error => observed.1 = .error error
      | .ok (.rejected _) => observed.1 = .error (.typeError "if")
      | .ok (.accepted false) => observed.1 = .error (.jl (.inexactError typeName))
      | .ok (.accepted true) => False
  | [.inl first, .inr second] =>
      first.input = firstInput ∧ first.before = initial ∧
      first.outcome = .ok (.accepted true) ∧
      second.input = realInput ∧ second.before = first.after ∧
      observed.2.1 = second.after ∧
      EarlyCheckedResult "T(real(z))::T" second.outcome observed.1
  | _ => False

/-- Conversion only reaches the real constructor after an accepted true
condition.  False yields InexactError; malformed conditions and wrong-type
constructor returns yield TypeError at their respective source checks.
Documentation/invariant: base/complex.jl:44-45,126-149. -/
def ComplexRealConversionEffects : Prop :=
  ∀ (E S A T NotBool NotT : Type)
    (ops : RealConversionOps (EarlyState E S) A T NotBool NotT)
    (z : Complex A) (s : S),
    EarlyRealConversionSpec (earlyRealCheckInput ops.isreal z) z.re ops.typeName s
      (earlyRun (realFromComplex (E := E) (earlyTraceRealConversion ops) z) (s, []))

/-- A type transform calls its scalar operation once, then either constructs
the Complex type from the returned admissible parameter or rejects the actual
inadmissible result.  A dispatch error is preserved unchanged. -/
def EarlyTypeTransformSpec {E S Input Parameter Rejected : Type}
    (input : Input) (initial : S)
    (observed : Except (Error E) (ComplexTy Parameter) ×
      (S × List (EarlyCall E S Input (TypeParameter Parameter Rejected)))) : Prop :=
  match observed.2.2 with
  | [call] => call.input = input ∧ call.before = initial ∧ observed.2.1 = call.after ∧
      match call.outcome with
      | .error error => observed.1 = .error error
      | .ok (.admissible parameter) =>
          ∃ result, observed.1 = .ok result ∧
            (match result with | .complex stored => stored = parameter | _ => False)
      | .ok (.rejected _) => observed.1 = .error (.typeError "Complex type parameter")
  | _ => False

/-- A Real imaginary-part query calls zero exactly once with the original
value and preserves its type-changing return, error and state.
Documentation/invariant: base/complex.jl:89. -/
def ImaginaryRealEffects : Prop :=
  ∀ (E S A Result : Type)
    (ops : ImaginaryRealOps (EarlyState E S) A Result) (x : A) (s : S),
    let traced : ImaginaryRealOps (EarlyTrace E S (EarlyCall E S A Result)) A Result :=
      { zero := fun a => earlyObserve a id (ops.zero a) }
    EarlyOneCallSpec x s (earlyRun (imaginaryReal traced x) (s, []))

/-- Real and imaginary queries each receive the original unrestricted input,
in that order.  Successful tuple coordinates retain their respective actual
results; a failing first query suppresses the second.
Documentation/invariant: base/complex.jl:91-102. -/
def RealImaginaryEffects : Prop :=
  ∀ (E S A R I : Type) (ops : ReimOps (EarlyState E S) A R I) (x : A) (s : S),
    let traced : ReimOps
        (EarlyTrace E S (Sum (EarlyCall E S A R) (EarlyCall E S A I))) A R I :=
      { real := fun a => earlyObserve a Sum.inl (ops.real a)
        imag := fun a => earlyObserve a Sum.inr (ops.imag a) }
    EarlyTwoCallsSpec x (fun _ => x) (fun r i pair => pair.1 = r ∧ pair.2 = i) s
      (earlyRun (realImaginary traced x) (s, []))

/-- Type reflection applies real to the actual zero result, then returns the
runtime type tag of the actual real result.  Errors/state survive both calls.
Documentation/invariant: base/complex.jl:104-120. -/
def RealTypeQueryEffects : Prop :=
  ∀ (E S Tag : Type) (Value : Tag → Type)
    (ops : RealTypeQueryOps (EarlyState E S) Tag Value) (t : Tag) (s : S),
    let traced : RealTypeQueryOps
        (EarlyTrace E S (Sum (EarlyCall E S Tag (Sigma Value))
          (EarlyCall E S (Sigma Value) (Sigma Value)))) Tag Value :=
      { zero := fun a => earlyObserve a Sum.inl (ops.zero a)
        real := fun a => earlyObserve a Sum.inr (ops.real a) }
    EarlyTwoCallsSpec t id (fun _ returned actual => actual = returned.1) s
      (earlyRun (realTypeQuery traced t) (s, []))

inductive EarlyPredicateKind where
  | isrealCustom | isinteger | isfinite | isnan | isinf | iszero | isone
  | andOther | orOther

inductive EarlyPredicateArgument (A Other : Type) where
  | scalar (value : A)
  | complex (value : Complex A)
  | predicate (value : PredicateValue Other)

structure EarlyPredicateInput (A Other : Type) where
  kind : EarlyPredicateKind
  arguments : List (EarlyPredicateArgument A Other)

abbrev EarlyPredicateCall (E S A Other : Type) :=
  EarlyCall E S (EarlyPredicateInput A Other) (PredicateValue Other)

def earlyPredicateScalarInput {A Other : Type} (kind : EarlyPredicateKind) (a : A) :
    EarlyPredicateInput A Other := ⟨kind, [.scalar a]⟩

def earlyPredicateCombinationInput {A Other : Type} (disjunction : Bool)
    (a b : PredicateValue Other) : EarlyPredicateInput A Other :=
  ⟨if disjunction then .orOther else .andOther, [.predicate a, .predicate b]⟩

/-- Record every scalar and nonnative Boolean-combination call. -/
def earlyTracePredicates {E S A Other : Type}
    (ops : PredicateOps (EarlyState E S) A Other) :
    PredicateOps (EarlyTrace E S (EarlyPredicateCall E S A Other)) A Other where
  isreal := match ops.isreal with
    | .inherited iszero => .inherited (fun a =>
        earlyObserve (earlyPredicateScalarInput .iszero a) id (iszero a))
    | .selectedCustom call => .selectedCustom (fun z =>
        earlyObserve (⟨.isrealCustom, [.complex z]⟩ : EarlyPredicateInput A Other) id (call z))
  isinteger := fun a => earlyObserve (earlyPredicateScalarInput .isinteger a) id (ops.isinteger a)
  isfinite := fun a => earlyObserve (earlyPredicateScalarInput .isfinite a) id (ops.isfinite a)
  isnan := fun a => earlyObserve (earlyPredicateScalarInput .isnan a) id (ops.isnan a)
  isinf := fun a => earlyObserve (earlyPredicateScalarInput .isinf a) id (ops.isinf a)
  iszero := fun a => earlyObserve (earlyPredicateScalarInput .iszero a) id (ops.iszero a)
  isone := fun a => earlyObserve (earlyPredicateScalarInput .isone a) id (ops.isone a)
  andOther := fun a b => earlyObserve (earlyPredicateCombinationInput false a b) id (ops.andOther a b)
  orOther := fun a b => earlyObserve (earlyPredicateCombinationInput true a b) id (ops.orOther a b)

/-- Independent Boolean truth relation, rather than the implementation's
Bool.and/Bool.or expression. -/
def EarlyBooleanResult (disjunction a b actual : Bool) : Prop :=
  if disjunction then (actual = true ↔ a = true ∨ b = true)
  else (actual = true ↔ a = true ∧ b = true)

/-- Both predicates are evaluated eagerly before combination, unless an
exception interrupts evaluation.  Bool/Bool uses the logical truth relation
and no selected combination call.  Other results reach exactly one selected
combination with both actual predicate results, preserving its effects. -/
def EarlyPredicateSpec {E S A Other : Type} (disjunction : Bool)
    (firstInput secondInput : EarlyPredicateInput A Other) (initial : S)
    (observed : Except (Error E) (PredicateValue Other) ×
      (S × List (EarlyPredicateCall E S A Other))) : Prop :=
  match observed.2.2 with
  | [first] =>
      first.input = firstInput ∧ first.before = initial ∧ observed.2.1 = first.after ∧
      match first.outcome with
      | .error error => observed.1 = .error error
      | .ok _ => False
  | [first, second] =>
      first.input = firstInput ∧ first.before = initial ∧
      second.input = secondInput ∧ second.before = first.after ∧
      observed.2.1 = second.after ∧
      match first.outcome, second.outcome with
      | .ok _, .error error => observed.1 = .error error
      | .ok (.boolean a), .ok (.boolean b) =>
          ∃ actual, observed.1 = .ok (.boolean actual) ∧
            EarlyBooleanResult disjunction a b actual
      | _, _ => False
  | [first, second, combine] =>
      first.input = firstInput ∧ first.before = initial ∧
      second.input = secondInput ∧ second.before = first.after ∧
      combine.before = second.after ∧ observed.2.1 = combine.after ∧
      match first.outcome, second.outcome with
      | .ok a, .ok b =>
          (¬ ∃ x y : Bool, a = .boolean x ∧ b = .boolean y) ∧
          combine.input = earlyPredicateCombinationInput disjunction a b ∧
          observed.1 = combine.outcome
      | _, _ => False
  | _ => False

def earlyIntegerFirstInput {E S A Other : Type}
    (ops : PredicateOps (EarlyState E S) A Other) (z : Complex A) :
    EarlyPredicateInput A Other :=
  match ops.isreal with
  | .inherited _ => earlyPredicateScalarInput .iszero z.im
  | .selectedCustom _ => ⟨.isrealCustom, [.complex z]⟩

/-- Integer classification tests realness first and the real component's
integrality second, including a false first result and a later exception.
Documentation/invariant: base/complex.jl:150. -/
def IntegerComplexEffects : Prop :=
  ∀ (E S A Other : Type) (ops : PredicateOps (EarlyState E S) A Other)
    (z : Complex A) (s : S),
    EarlyPredicateSpec false (earlyIntegerFirstInput ops z)
      (earlyPredicateScalarInput .isinteger z.re) s
      (earlyRun (integerComplex (earlyTracePredicates ops) z) (s, []))

/-- Finiteness observes both stored components in order before eager &.
Documentation/invariant: base/complex.jl:151. -/
def FiniteComplexEffects : Prop :=
  ∀ (E S A Other : Type) (ops : PredicateOps (EarlyState E S) A Other)
    (z : Complex A) (s : S),
    EarlyPredicateSpec false (earlyPredicateScalarInput .isfinite z.re)
      (earlyPredicateScalarInput .isfinite z.im) s
      (earlyRun (finiteComplex (earlyTracePredicates ops) z) (s, []))

/-- NaN classification cannot suppress the imaginary call after a true real
predicate; eager | uses native Boolean logic or the selected other dispatch.
Documentation/invariant: base/complex.jl:152. -/
def NaNComplexEffects : Prop :=
  ∀ (E S A Other : Type) (ops : PredicateOps (EarlyState E S) A Other)
    (z : Complex A) (s : S),
    EarlyPredicateSpec true (earlyPredicateScalarInput .isnan z.re)
      (earlyPredicateScalarInput .isnan z.im) s
      (earlyRun (nanComplex (earlyTracePredicates ops) z) (s, []))

/-- Infinity classification retains both scalar calls, their order, and all
exceptions, including an exception following a true first result.
Documentation/invariant: base/complex.jl:153. -/
def InfiniteComplexEffects : Prop :=
  ∀ (E S A Other : Type) (ops : PredicateOps (EarlyState E S) A Other)
    (z : Complex A) (s : S),
    EarlyPredicateSpec true (earlyPredicateScalarInput .isinf z.re)
      (earlyPredicateScalarInput .isinf z.im) s
      (earlyRun (infiniteComplex (earlyTracePredicates ops) z) (s, []))

/-- Complex zero classification tests real then imaginary even when the real
coordinate's result is false, before native or custom & dispatch.
Documentation/invariant: base/complex.jl:154. -/
def ZeroComplexEffects : Prop :=
  ∀ (E S A Other : Type) (ops : PredicateOps (EarlyState E S) A Other)
    (z : Complex A) (s : S),
    EarlyPredicateSpec false (earlyPredicateScalarInput .iszero z.re)
      (earlyPredicateScalarInput .iszero z.im) s
      (earlyRun (zeroComplex (earlyTracePredicates ops) z) (s, []))

/-- Complex one classification uses isone on real and iszero on imaginary,
without short-circuiting either selected computation.
Documentation/invariant: base/complex.jl:155. -/
def OneComplexEffects : Prop :=
  ∀ (E S A Other : Type) (ops : PredicateOps (EarlyState E S) A Other)
    (z : Complex A) (s : S),
    EarlyPredicateSpec false (earlyPredicateScalarInput .isone z.re)
      (earlyPredicateScalarInput .iszero z.im) s
      (earlyRun (oneComplex (earlyTracePredicates ops) z) (s, []))


/-- The installed native converters, with their exception classes retained. -/
def earlyLiftJl {A : Type} (value : Jl A) : Except (Error Unit) A :=
  match value with
  | .ok x => .ok x
  | .error e => .error (.jl e)

/-- A known machine-integer two-field constructor uses installed conversions;
there are no user-supplied semantic laws in this concrete instance. -/
def earlyTypedIntegerOps (t s : IntTy) :
    TypedComplexConstructorOps Jl (JInt s) (Complex (JInt t)) where
  construct := constructTypedComplex
    (fun a => JInt.convert t.name t a.val)
    (fun b => JInt.convert t.name t b.val)

/-- Native integer constructor observations cover every width and value,
including all failed checked conversions.  The expected coordinates and
representability conditions are mathematical, not a copy of promotion code.
Documentation: base/complex.jl:3-18,42-45;
manual/conversion-and-promotion.md:201-243. -/
def NativeIntegerConstructorFields : Prop :=
  (∀ (t : IntTy) (x : JInt t),
    let ops : RealConstructorOps Jl (JInt t) (JInt t)
        (Complex (JInt (IntTy.promote t t))) :=
      { zero := fun a => .ok (zero_JInt a)
        construct := JuliaLean.base.complex.Models1Group19.complexIntPair }
    EarlyIntegerPairObservation (IntTy.promote t t) x.val 0 (complexReal ops x)) ∧
  (∀ (t s : IntTy) (x : JInt s),
    let ops : TypedRealConstructorOps Jl (JInt s) (Complex (JInt t)) :=
      { construct := constructTypedComplex
          (fun a => JInt.convert t.name t a.val)
          (fun b => JInt.convert t.name t b.val) }
    EarlyIntegerPairObservation t x.val 0 (complexTypedReal ops x)) ∧
  (∀ (t s : IntTy) (z : Complex (JInt s)),
    EarlyIntegerPairObservation t z.re.val z.im.val
      (complexTypedComplex (earlyTypedIntegerOps t s) z)) ∧
  (∀ (t s : IntTy) (z : Complex (JInt s)),
    let ops : RealConversionOps (Except (Error Unit)) (JInt s) (JInt t) Unit Unit :=
      { isreal := .inherited (fun a => .ok (.accepted (iszero_JInt a)))
        construct := fun a => (earlyLiftJl (JInt.convert t.name t a.val)).map Checked.accepted
        typeName := t.name }
    match realFromComplex (E := Unit) ops z with
    | .ok value => z.im.val = 0 ∧ value.val = z.re.val
    | .error (.jl (.inexactError _)) =>
        ¬ (z.im.val = 0 ∧ EarlyIntegerFits t z.re.val)
    | .error _ => False)

/-- Concrete scalar zero and part operations used by the public methods. -/
def earlyIntegerPredicateOps (t : IntTy) :
    PredicateOps (Except (Error Unit)) (JInt t) Unit where
  isreal := .inherited (fun a => .ok (.boolean (iszero_JInt a)))
  isinteger := fun a => .ok (.boolean (isinteger_JInt a))
  isfinite := fun a => .ok (.boolean (isfinite_JInt a))
  isnan := fun a => .ok (.boolean (isnan_JInt a))
  isinf := fun a => .ok (.boolean (isinf_JInt a))
  iszero := fun a => .ok (.boolean (iszero_JInt a))
  isone := fun a => .ok (.boolean (isone_JInt a))
  andOther := fun _ _ => .error (.user ())
  orOther := fun _ _ => .error (.user ())

/-- Gaussian integer classification on every machine-integer width/value.
The unreachable nonnative-combination branches above throw, so success also
checks that fixed Bool/Bool combination never calls those branches.
Documentation/invariant: base/complex.jl:126-155. -/
def NativeIntegerClassification : Prop :=
  ∀ (t : IntTy) (z : Complex (JInt t)),
    let ops := earlyIntegerPredicateOps t
    (∃ b : Bool, integerComplex ops z = .ok (.boolean b) ∧
      (b = true ↔ z.im.val = 0)) ∧
    finiteComplex ops z = .ok (.boolean true) ∧
    nanComplex ops z = .ok (.boolean false) ∧
    infiniteComplex ops z = .ok (.boolean false) ∧
    (∃ b : Bool, zeroComplex ops z = .ok (.boolean b) ∧
      (b = true ↔ z.re.val = 0 ∧ z.im.val = 0)) ∧
    (∃ b : Bool, oneComplex ops z = .ok (.boolean b) ∧
      (b = true ↔ z.re.val = 1 ∧ z.im.val = 0))

/-- Native real values have zero imaginary coordinate.  Real/imaginary
queries retain the exact real value, including every Float64 signed-zero and
NaN bit pattern, and the Float64 imaginary zero is positive.
Documentation: base/complex.jl:59-102; manual/complex-and-rational-numbers.md. -/
def NativeRealParts : Prop :=
  (∀ (t : IntTy) (x : JInt t),
    let zeroOps : ImaginaryRealOps Jl (JInt t) (JInt t) :=
      { zero := fun a => .ok (zero_JInt a) }
    let partsOps : ReimOps Jl (JInt t) (JInt t) (JInt t) :=
      { real := fun a => .ok (real_Real a)
        imag := fun a => .ok (imag_Real zero_JInt a) }
    (match imaginaryReal zeroOps x with
     | .ok value => value.val = 0
     | .error _ => False) ∧
    (match realImaginary partsOps x with
     | .ok pair => pair.1 = x ∧ pair.2.val = 0
     | .error _ => False)) ∧
  (∀ x : F64,
    let zeroOps : ImaginaryRealOps Jl F64 F64 :=
      { zero := fun a => .ok (zero_F64 a) }
    let partsOps : ReimOps Jl F64 F64 F64 :=
      { real := fun a => .ok (real_Real a)
        imag := fun a => .ok (imag_Real zero_F64 a) }
    imaginaryReal zeroOps x = .ok (F64.zero false) ∧
    (match realImaginary partsOps x with
     | .ok pair => pair.1 = x ∧ F64.toBits pair.2 = 0
     | .error _ => False))

end JuliaLean.Proofs.base.complex.Models2Group9
