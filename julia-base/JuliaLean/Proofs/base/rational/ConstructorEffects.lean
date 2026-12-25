import JuliaLean.Proofs.base.rational.PowerPromotionAndRationalization




namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError liftJulia)
open JuliaLean.base.abstractarray.Models1Group1 (TypeAssertion)

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError liftJulia)
open JuliaLean.base.abstractarray.Models1Group1 (TypeAssertion)

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError liftJulia)
open JuliaLean.base.abstractarray.Models1Group1 (TypeAssertion)

/-- An exception from the initial sign observation is the exact final
exception and world for arbitrary inputs, states and selected callees.
The antecedent observes a call outcome and imposes no correctness law.
Source: base/rational.jl:20-26. -/
def CheckedDenSignbitFailure : Prop :=
  ∀ (World T Neg NotBool R : Type)
    (ops : CheckedDenOps (EStateM ArrayError World) T Neg NotBool R)
    (num den : T) (initial after : World) (error : ArrayError),
    ops.signbit den initial = .error error after →
    checkedDenTyped ops num den initial = .error error after

/-- A non-Boolean sign result raises TypeError at the condition, retaining
its returned world without negation or selected-constructor effects.
Source: base/rational.jl:21. -/
def CheckedDenSignbitTypeError : Prop :=
  ∀ (World T Neg NotBool R : Type)
    (ops : CheckedDenOps (EStateM ArrayError World) T Neg NotBool R)
    (num den : T) (initial after : World) (invalid : NotBool),
    ops.signbit den initial = .ok (.rejected invalid) after →
    checkedDenTyped ops num den initial = .error (.showError .typeError) after

/-- Denominator negation has first refusal: its failure cannot be replaced
by numerator negation or construction, including their world effects.
No correctness, purity or numerical negation law is assumed.
Source: base/rational.jl:21-23. -/
def CheckedDenDenominatorFailure : Prop :=
  ∀ (World T Neg NotBool R : Type)
    (ops : CheckedDenOps (EStateM ArrayError World) T Neg NotBool R)
    (num den : T) (initial afterSign afterNegation : World)
    (error : ArrayError),
    ops.signbit den initial = .ok (.accepted true) afterSign →
    ops.checkedNeg den afterSign = .error error afterNegation →
    checkedDenTyped ops num den initial = .error error afterNegation

/-- After successful denominator negation, numerator failure retains its
exact error and world; no selected constructor has yet been invoked.
Source: base/rational.jl:21-25. -/
def CheckedDenNumeratorFailure : Prop :=
  ∀ (World T Neg NotBool R : Type)
    (ops : CheckedDenOps (EStateM ArrayError World) T Neg NotBool R)
    (num den : T) (negativeDen : Neg)
    (initial afterSign afterDen afterNum : World) (error : ArrayError),
    ops.signbit den initial = .ok (.accepted true) afterSign →
    ops.checkedNeg den afterSign = .ok negativeDen afterDen →
    ops.checkedNeg num afterDen = .error error afterNum →
    checkedDenTyped ops num den initial = .error error afterNum

/-- A selected constructor failure on original components is retained
exactly, even when that constructor is a custom method with arbitrary
state effects and an unrestricted result carrier.
Source: base/rational.jl:21,25. -/
def CheckedDenOriginalConstructorFailure : Prop :=
  ∀ (World T Neg NotBool R : Type)
    (ops : CheckedDenOps (EStateM ArrayError World) T Neg NotBool R)
    (num den : T) (initial afterSign afterConstruct : World)
    (error : ArrayError),
    ops.signbit den initial = .ok (.accepted false) afterSign →
    ops.unsafeOriginal num den afterSign = .error error afterConstruct →
    checkedDenTyped ops num den initial = .error error afterConstruct

/-- A selected constructor failure on negated components retains the
exception and world after both negations; no constructor law is assumed.
Source: base/rational.jl:21-25. -/
def CheckedDenNegatedConstructorFailure : Prop :=
  ∀ (World T Neg NotBool R : Type)
    (ops : CheckedDenOps (EStateM ArrayError World) T Neg NotBool R)
    (num den : T) (negativeNum negativeDen : Neg)
    (initial afterSign afterDen afterNum afterConstruct : World)
    (error : ArrayError),
    ops.signbit den initial = .ok (.accepted true) afterSign →
    ops.checkedNeg den afterSign = .ok negativeDen afterDen →
    ops.checkedNeg num afterDen = .ok negativeNum afterNum →
    ops.unsafeNegated negativeNum negativeDen afterNum =
      .error error afterConstruct →
    checkedDenTyped ops num den initial = .error error afterConstruct

/-- Ghost observations of calls made by this method. Selected constructor
internals are not observed or constrained. Source: base/rational.jl:20-26. -/
inductive CheckedDenEvent where
  | signbit | negation | originalConstructor | negatedConstructor
  deriving DecidableEq, BEq

/-- Instrument arbitrary stateful selected calls without exposing the
trace to their implementations. Actual results and worlds, including
worlds at exceptions, are retained. This is specification instrumentation,
not a runtime operation or a numerical implementation.
Source: base/rational.jl:20-26. -/
def observeCheckedDenCalls {World T Neg NotBool R : Type}
    (ops : CheckedDenOps (EStateM ArrayError World) T Neg NotBool R) :
    CheckedDenOps (EStateM ArrayError (World × List CheckedDenEvent))
      T Neg NotBool R where
  signbit value := fun (world, calls) =>
    match ops.signbit value world with
    | .ok result after => .ok result (after, calls ++ [.signbit])
    | .error error after => .error error (after, calls ++ [.signbit])
  checkedNeg value := fun (world, calls) =>
    match ops.checkedNeg value world with
    | .ok result after => .ok result (after, calls ++ [.negation])
    | .error error after => .error error (after, calls ++ [.negation])
  unsafeOriginal num den := fun (world, calls) =>
    match ops.unsafeOriginal num den world with
    | .ok result after => .ok result (after, calls ++ [.originalConstructor])
    | .error error after => .error error (after, calls ++ [.originalConstructor])
  unsafeNegated num den := fun (world, calls) =>
    match ops.unsafeNegated num den world with
    | .ok result after => .ok result (after, calls ++ [.negatedConstructor])
    | .error error after => .error error (after, calls ++ [.negatedConstructor])

/-- Independent call-count and partial-order restrictions: signbit is
first and unique, at most two negations and one constructor occur, original
construction excludes the negated branch, and negated construction has
exactly two prior negations. No full trace is enumerated or recomputed.
Source: base/rational.jl:20-26. -/
def CheckedDenTraceInvariant (calls : List CheckedDenEvent) : Prop :=
  calls.head? = some .signbit ∧
  calls.count .signbit = 1 ∧
  calls.count .negation ≤ 2 ∧
  calls.count .originalConstructor + calls.count .negatedConstructor ≤ 1 ∧
  (.originalConstructor ∈ calls →
    .negation ∉ calls ∧ .negatedConstructor ∉ calls) ∧
  ∀ (before after : List CheckedDenEvent),
    calls = before ++ (.negatedConstructor :: after) →
      before.count .negation = 2

/-- Every selected-callee run obeys the independent call bounds and partial
order. Successful runs make exactly one constructor call. This covers
arbitrary result types, worlds, failures and type-changing negations without
replaying dispatch or assuming numerical behavior.
Source: base/rational.jl:20-26. -/
def CheckedDenNoPrematureStorage : Prop :=
  ∀ (World T Neg NotBool R : Type)
    (ops : CheckedDenOps (EStateM ArrayError World) T Neg NotBool R)
    (num den : T) (initial : World),
    match checkedDenTyped (observeCheckedDenCalls ops) num den (initial, []) with
    | .ok _ (_, calls) =>
        CheckedDenTraceInvariant calls ∧
        calls.count .originalConstructor + calls.count .negatedConstructor = 1
    | .error _ (_, calls) => CheckedDenTraceInvariant calls

/-- Ghost count, outcome and final-world observations for the selected
typed overload of the source27 wrapper. The selected implementation receives
only its original world and cannot inspect or modify these observations.
Its result may have any type R. Source: base/rational.jl:27. -/
def observeCheckedDenSameCall {World T R : Type}
    (ops : CheckedDenSameOps (EStateM ArrayError World) T R) :
    CheckedDenSameOps
      (EStateM ArrayError
        (World × Nat × Option (Except ArrayError R) × Option World)) T R where
  checkedTyped num den := fun (world, calls, _, _) =>
    match ops.checkedTyped num den world with
    | .ok result after =>
        .ok result (after, calls + 1, some (.ok result), some after)
    | .error error after =>
        .error error (after, calls + 1, some (.error error), some after)

/-- The same-type wrapper invokes its selected typed overload once, and
its outcome and final world are precisely the recorded selected-call
outcome and world. This is a call-count/provenance invariant over all
implementations, not a numerical callee law or a replay of the callback.
Source: base/rational.jl:27. -/
def CheckedDenSameDispatchEffects : Prop :=
  ∀ (World T R : Type)
    (ops : CheckedDenSameOps (EStateM ArrayError World) T R)
    (num den : T) (initial : World),
    match checkedDenSame (observeCheckedDenSameCall ops)
        num den (initial, 0, none, none) with
    | .ok result (finalWorld, calls, outcome, observedWorld) =>
        calls = 1 ∧ outcome = some (.ok result) ∧ observedWorld = some finalWorld
    | .error error (finalWorld, calls, outcome, observedWorld) =>
        calls = 1 ∧ outcome = some (.error error) ∧ observedWorld = some finalWorld

/-- Typed checked_den preserves condition checking, selected errors and
worlds, denominator-negation priority, and delayed construction. Its
same-type wrapper separately preserves arbitrary typed-overload dispatch.
No selected-callee correctness law is assumed in either statement.
Source: base/rational.jl:20-27. -/
def CheckedDenEffects : Prop :=
  CheckedDenSignbitFailure ∧ CheckedDenSignbitTypeError ∧
  CheckedDenDenominatorFailure ∧ CheckedDenNumeratorFailure ∧
  CheckedDenOriginalConstructorFailure ∧ CheckedDenNegatedConstructorFailure ∧
  CheckedDenNoPrematureStorage ∧ CheckedDenSameDispatchEffects

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError liftJulia)
open JuliaLean.base.abstractarray.Models1Group1 (TypeAssertion)

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError liftJulia)
open JuliaLean.base.abstractarray.Models1Group1 (TypeAssertion)

/-- Independent mathematical outcome for native same-component Rational
construction. The zero pair is invalid. Otherwise the positive mathematical
gcd determines the unique reduced pair with nonnegative denominator and the
original quotient sign, including signed infinities. Success stores this
pair exactly when both normalized components fit the target; all remaining
cases are OverflowError. There is no success, nonzero, normalization or
representability precondition. Int and Nat here specify mathematics only.
Source: base/rational.jl:30-48;
doc/src/manual/complex-and-rational-numbers.md:184-210,283-305. -/
def NativeRationalCanonicalOutcome (target : IntTy) (num den : Int)
    (run : Except ArrayError (Rat target)) : Prop :=
  if num = 0 ∧ den = 0 then
    ∃ message : String, run = .error (.julia (.argumentError message))
  else
    let divisor : Int := Nat.gcd num.natAbs den.natAbs
    let reducedNum := num / divisor
    let reducedDen := den / divisor
    let canonicalNum := if den < 0 then -reducedNum else reducedNum
    let canonicalDen := if den < 0 then -reducedDen else reducedDen
    let fits : Prop :=
      (target.min ≤ canonicalNum ∧ canonicalNum ≤ target.max) ∧
      (target.min ≤ canonicalDen ∧ canonicalDen ≤ target.max)
    match run with
    | .ok result =>
        fits ∧ result.num.val = canonicalNum ∧ result.den.val = canonicalDen
    | .error error =>
        ¬ fits ∧ ∃ message : String, error = .julia (.overflowError message)

/-- All native same-type outer-constructor inputs obey the independent
canonical-fraction outcome. The selected Rational{T} callee is the actual
installed rationalSameBitsSource, including its real gcd, conversions,
ordered sign checks and error branches. No callee law is supplied.
Source: base/rational.jl:48; doc/src/manual/complex-and-rational-numbers.md:184-210,283-305. -/
def RationalSameNative : Prop :=
  ∀ (target : IntTy) (num den : JInt target),
    let ops : RationalSameOps (Except ArrayError) (JInt target) (Rat target) := {
      constructTyped := fun n d => liftJulia (rationalSameBitsSource n d) }
    NativeRationalCanonicalOutcome target num.val den.val
      (rationalSameInteger ops num den)

/-- Private mathematical call-count observation, used only in properties.
The dispatch-selected computation receives the original world without the
counters. Its actual resulting world and exception are retained. A first
call increments only the first counter; a second call only the second.
No behavior or correctness law is imposed on the observed computation.
Source: base/rational.jl:48-50. -/
def observeRationalCall {World Result : Type} (first : Bool)
    (action : EStateM ArrayError World Result) :
    EStateM ArrayError (World × Nat × Nat) Result :=
  fun (world, firstCalls, secondCalls) =>
    let firstAfter := if first then firstCalls + 1 else firstCalls
    let secondAfter := if first then secondCalls else secondCalls + 1
    match action world with
    | .ok result after => .ok result (after, firstAfter, secondAfter)
    | .error error after => .error error (after, firstAfter, secondAfter)

/-- An error from the selected typed constructor is retained together with
the world at its throw, for arbitrary component/result types and stateful
dispatch. The premise is an actual observed outcome, not a correctness law.
Source: base/rational.jl:48. -/
def RationalSameFailure : Prop :=
  ∀ (World T R : Type)
    (ops : RationalSameOps (EStateM ArrayError World) T R)
    (num den : T) (initial after : World) (error : ArrayError),
    ops.constructTyped num den initial = .error error after →
    rationalSameInteger ops num den initial = .error error after

/-- The selected typed constructor is called exactly once on every
success or failure. This includes arbitrary dispatch implementations, input
values and mutable worlds, with no callee laws. Source: base/rational.jl:48. -/
def RationalSameSingleCall : Prop :=
  ∀ (World T R : Type)
    (ops : RationalSameOps (EStateM ArrayError World) T R)
    (num den : T) (initial : World),
    let observed : RationalSameOps
        (EStateM ArrayError (World × Nat × Nat)) T R := {
      constructTyped := fun n d => observeRationalCall true (ops.constructTyped n d) }
    match rationalSameInteger observed num den (initial, 0, 0) with
    | .ok _ (_, firstCalls, secondCalls) => firstCalls = 1 ∧ secondCalls = 0
    | .error _ (_, firstCalls, secondCalls) => firstCalls = 1 ∧ secondCalls = 0

/-- Selected-constructor failure/world preservation and single-call
invariants, without callee correctness assumptions. Source: base/rational.jl:48. -/
def RationalSameEffects : Prop := RationalSameFailure ∧ RationalSameSingleCall

/-- A failure of one is retained with its exact resulting world before
unsafe-constructor dispatch. The result carrier of one can differ from the
input type, and the eventual return type is unrestricted; no callee law is
assumed. Source: base/rational.jl:50. -/
def RationalIntegerFirstFailure : Prop :=
  ∀ (World A B R : Type)
    (ops : RationalFromIntegerOps (EStateM ArrayError World) A B R)
    (num : A) (initial after : World) (error : ArrayError),
    ops.one num initial = .error error after →
    rationalFromInteger ops num initial = .error error after

/-- The original integer's one method is called once and selected unsafe
construction at most once, with both called once on success. All stateful
dispatch implementations and type-changing results are included, with no
correctness laws. Source: base/rational.jl:50. -/
def RationalIntegerSingleCalls : Prop :=
  ∀ (World A B R : Type)
    (ops : RationalFromIntegerOps (EStateM ArrayError World) A B R)
    (num : A) (initial : World),
    let observed : RationalFromIntegerOps
        (EStateM ArrayError (World × Nat × Nat)) A B R := {
      one := fun n => observeRationalCall true (ops.one n)
      constructUnsafe := fun n d => observeRationalCall false (ops.constructUnsafe n d) }
    match rationalFromInteger observed num (initial, 0, 0) with
    | .ok _ (_, oneCalls, constructorCalls) => oneCalls = 1 ∧ constructorCalls = 1
    | .error _ (_, oneCalls, constructorCalls) => oneCalls = 1 ∧ constructorCalls ≤ 1

/-- One failure/world preservation and single-call invariants for arbitrary
Integer dispatch, including type-changing one methods.
Source: base/rational.jl:50. -/
def RationalIntegerEffects : Prop :=
  RationalIntegerFirstFailure ∧ RationalIntegerSingleCalls

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError liftJulia)
open JuliaLean.base.abstractarray.Models1Group1 (TypeAssertion)

/-- Native runtime membership for the tuple-conversion boundary. Every
BitInteger is a concrete final Julia type, so membership uses equality of
the actual and requested type indices, not numeric representability.
The dependent cast changes only Lean's representation of an equal type;
it performs no Julia conversion. Rejected payloads retain their actual
native type and value. This is a concrete specification adapter, not a
replacement for any arithmetic or conversion primitive.
Source: base/essentials.jl:661-664; base/rational.jl:59. -/
def nativeDivgcdMembership (target actual : IntTy) (value : JInt actual) :
    TypeAssertion (JInt target) (Sigma JInt) :=
  if h : actual = target then .accepted (h ▸ value)
  else .rejected ⟨actual, value⟩

/-- Concrete Base instantiation of the full divgcd interface. Unsigned
magnitudes, heterogeneous gcd, quotient result types and exact conversions
are the installed native models. Quotients retain their actual division
result type until the tuple-return conversion; already matching elements
therefore bypass conversion exactly as the Base tuple method requires.
The unselected custom branch is bound to the actual Base tuple algorithm,
so this adapter contains no default result or unavailable-operation stub.
Source: base/rational.jl:59-62; base/essentials.jl:652-667. -/
def nativeDivgcdOps (tx ty : IntTy) :
    DivgcdOps (Except ArrayError)
      (JInt tx) (JInt ty)
      (JInt tx.toUnsigned) (JInt ty.toUnsigned)
      (JInt (tx.toUnsigned.promote ty.toUnsigned))
      (Sigma JInt) (Sigma JInt) Empty :=
  let elements : TupleElementOps (Except ArrayError)
      (JInt tx) (JInt ty) (Sigma JInt) (Sigma JInt) := {
    convertX := fun raw => do
      pure (.accepted (← liftJulia (JuliaLean.base.int.convert tx raw.2)))
    convertY := fun raw => do
      pure (.accepted (← liftJulia (JuliaLean.base.int.convert ty raw.2))) }
  let returns : TupleReturnOps (Except ArrayError)
      (JInt tx) (JInt ty) (Sigma JInt) (Sigma JInt) Empty := {
    elements := elements
    selected := fun _ _ => .base
    custom := fun qx qy => do
      pure (.accepted (← convertReturnTupleBase elements qx qy)) }
  { uabsX := fun value => pure (JuliaLean.base.float.uabs value)
    uabsY := fun value => pure (JuliaLean.base.float.uabs value)
    gcd := fun ux uy => liftJulia (JuliaLean.base.intfuncs.gcdMixedBits ux uy)
    divX := fun value g => do
      let quotient ← liftJulia
        (JuliaLean.base.div.divBitIntegerMixedMode value g .ToZero)
      pure (nativeDivgcdMembership tx
        (JuliaLean.base.div.divMixedResultTy tx
          (tx.toUnsigned.promote ty.toUnsigned)) quotient)
    divY := fun value g => do
      let quotient ← liftJulia
        (JuliaLean.base.div.divBitIntegerMixedMode value g .ToZero)
      pure (nativeDivgcdMembership ty
        (JuliaLean.base.div.divMixedResultTy ty
          (tx.toUnsigned.promote ty.toUnsigned)) quotient)
    returnOps := returns }

/-- Over every ordered native type pair and all native values, divgcd
returns components of the original respective types whose magnitudes are
coprime, whose signs match the original components, and whose cross-product
ratio is unchanged. Neither magnitude grows. These independent conditions
specify the reduced pair without recomputing either input's gcd quotient.
The sole failing input is the zero pair, with DivideError; there is no
nonzero, fit, normalized-value or successful-run premise. Signed minimums,
unsigned maximums, mixed widths, and either single zero are included.

The native adapter calls the full generic model and its actual tuple
return-conversion helper with installed numerical callees. Mathematical
Int/Nat operations below belong only to the specification.
Documentation: base/rational.jl:53-62;
doc/src/manual/mathematical-operations.md:624. -/
def DivgcdNativeReduction : Prop :=
  ∀ (tx ty : IntTy) (x : JInt tx) (y : JInt ty),
    match divgcd (nativeDivgcdOps tx ty) x y with
    | .ok result =>
        (x.val ≠ 0 ∨ y.val ≠ 0) ∧
        Nat.gcd result.1.val.natAbs result.2.val.natAbs = 1 ∧
        Int.sign result.1.val = Int.sign x.val ∧
        Int.sign result.2.val = Int.sign y.val ∧
        result.1.val * y.val = x.val * result.2.val ∧
        result.1.val.natAbs ≤ x.val.natAbs ∧
        result.2.val.natAbs ≤ y.val.natAbs
    | .error error =>
        x.val = 0 ∧ y.val = 0 ∧ error = .julia .divideError

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError)
open JuliaLean.base.abstractarray.Models1Group1 (TypeAssertion)

/-- The first magnitude call has first refusal: an exception from uabs(x)
is the final exception with exactly its final world. No later magnitude,
gcd, division or conversion effect can replace it. This quantifies all
selected implementations without a correctness or purity law.
Source: base/rational.jl:59-62. -/
def DivgcdFirstMagnitudeFailure : Prop :=
  ∀ (World X Y UX UY G OtherX OtherY OtherTuple : Type)
    (ops : DivgcdOps (EStateM ArrayError World)
      X Y UX UY G OtherX OtherY OtherTuple)
    (x : X) (y : Y) (initial after : World) (error : ArrayError),
    ops.uabsX x initial = .error error after →
    divgcd ops x y initial = .error error after

/-- Second-division failure wins over all return-conversion and
return-type errors, even when the first quotient has the wrong target
type. The premises observe actual selected-call outcomes; they impose no
numerical law or globally correct-callee assumption.
Source: base/rational.jl:59-62; base/essentials.jl:652-667. -/
def DivgcdSecondDivisionFailure : Prop :=
  ∀ (World X Y UX UY G OtherX OtherY OtherTuple : Type)
    (ops : DivgcdOps (EStateM ArrayError World)
      X Y UX UY G OtherX OtherY OtherTuple)
    (x : X) (y : Y) (ux : UX) (uy : UY) (g : G)
    (qx : TypeAssertion X OtherX)
    (initial afterX afterY afterG afterDivX afterDivY : World)
    (error : ArrayError),
    ops.uabsX x initial = .ok ux afterX →
    ops.uabsY y afterX = .ok uy afterY →
    ops.gcd ux uy afterY = .ok g afterG →
    ops.divX x g afterG = .ok qx afterDivX →
    ops.divY y g afterDivX = .error error afterDivY →
    divgcd ops x y initial = .error error afterDivY

/-- In the known Base tuple conversion, an invalid value returned by the
first element conversion must not hide a later conversion exception. The
second conversion's exact exception and world win. Original X/Y witnesses
express the inhabited target-tuple invariant of this internal helper.
No conversion law, successful-return premise or first-result validity is
assumed. Source: base/essentials.jl:659-667; base/rational.jl:59. -/
def TupleReturnLaterConversionFailure : Prop :=
  ∀ (World X Y OtherX OtherY : Type)
    (_originalX : X) (_originalY : Y)
    (ops : TupleElementOps (EStateM ArrayError World) X Y OtherX OtherY)
    (rawX invalidX : OtherX) (rawY : OtherY)
    (initial afterX afterY : World) (error : ArrayError),
    ops.convertX rawX initial = .ok (.rejected invalidX) afterX →
    ops.convertY rawY afterX = .error error afterY →
    convertReturnTupleBase ops (.rejected rawX) (.rejected rawY) initial =
      .error error afterY

/-- If the first converted value still has the wrong type and the second
conversion succeeds, the final TypeError retains the second conversion's
world. Thus a malformed earlier result cannot erase later conversion
effects. The second result may itself have either target membership tag.
Source: base/essentials.jl:659-667; base/rational.jl:59. -/
def TupleReturnDelayedTypeError : Prop :=
  ∀ (World X Y OtherX OtherY : Type)
    (_originalX : X) (_originalY : Y)
    (ops : TupleElementOps (EStateM ArrayError World) X Y OtherX OtherY)
    (rawX invalidX : OtherX) (rawY : OtherY)
    (convertedY : TypeAssertion Y OtherY)
    (initial afterX afterY : World),
    ops.convertX rawX initial = .ok (.rejected invalidX) afterX →
    ops.convertY rawY afterX = .ok convertedY afterY →
    convertReturnTupleBase ops (.rejected rawX) (.rejected rawY) initial =
      .error (.showError .typeError) afterY

/-- Every selected custom tuple conversion is checked against the actual
annotated return type, with its returned world retained on TypeError.
The original quotient tags are unrestricted, including the both-accepted
case: a Base identity shortcut cannot suppress selected custom dispatch.
Source: base/rational.jl:59; base/essentials.jl:652-667;
doc/src/manual/conversion-and-promotion.md:101-109. -/
def TupleReturnCustomTypeError : Prop :=
  ∀ (World X Y OtherX OtherY OtherTuple : Type)
    (_originalX : X) (_originalY : Y)
    (ops : TupleReturnOps (EStateM ArrayError World)
      X Y OtherX OtherY OtherTuple)
    (qx : TypeAssertion X OtherX) (qy : TypeAssertion Y OtherY)
    (invalid : OtherTuple) (initial after : World),
    ops.selected qx qy = .custom →
    ops.custom qx qy initial = .ok (.rejected invalid) after →
    convertReturnTuple ops qx qy initial =
      .error (.showError .typeError) after

/-- Observed calls in divgcd's own body and known tuple-return helper.
Selected callee internals remain opaque. Source: base/rational.jl:59-62;
base/essentials.jl:652-667. -/
inductive DivgcdEvent where
  | uabsX | uabsY | gcd | divX | divY | convertX | convertY | customConversion
  deriving DecidableEq, BEq

/-- Record one selected call while leaving its world separate from the
ghost trace. Its result, exception and final world are retained unchanged.
This is specification instrumentation, not an arithmetic or conversion
implementation. Source: base/rational.jl:59-62. -/
def recordDivgcdCall {World A : Type} (event : DivgcdEvent)
    (action : EStateM ArrayError World A) :
    EStateM ArrayError (World × List DivgcdEvent) A :=
  fun (world, calls) =>
    match action world with
    | .ok result after => .ok result (after, calls ++ [event])
    | .error error after => .error error (after, calls ++ [event])

/-- Instrument every open call without exposing or replaying the trace to
any selected implementation. The selection metadata remains unchanged;
known tuple traversal and final assertions stay in the actual model.
Source: base/rational.jl:59-62; base/essentials.jl:652-667. -/
def observeDivgcdCalls
    {World X Y UX UY G OtherX OtherY OtherTuple : Type}
    (ops : DivgcdOps (EStateM ArrayError World)
      X Y UX UY G OtherX OtherY OtherTuple) :
    DivgcdOps (EStateM ArrayError (World × List DivgcdEvent))
      X Y UX UY G OtherX OtherY OtherTuple where
  uabsX x := recordDivgcdCall .uabsX (ops.uabsX x)
  uabsY y := recordDivgcdCall .uabsY (ops.uabsY y)
  gcd ux uy := recordDivgcdCall .gcd (ops.gcd ux uy)
  divX x g := recordDivgcdCall .divX (ops.divX x g)
  divY y g := recordDivgcdCall .divY (ops.divY y g)
  returnOps := {
    elements := {
      convertX := fun raw =>
        recordDivgcdCall .convertX (ops.returnOps.elements.convertX raw)
      convertY := fun raw =>
        recordDivgcdCall .convertY (ops.returnOps.elements.convertY raw) }
    selected := ops.returnOps.selected
    custom := fun qx qy =>
      recordDivgcdCall .customConversion (ops.returnOps.custom qx qy) }

/-- A partial-order constraint: every occurrence of a later call has
exactly one earlier prerequisite in its prefix. This does not enumerate
or replay a complete execution trace.
Source: base/rational.jl:59-62; base/essentials.jl:659-667. -/
def DivgcdCallPrecedes (calls : List DivgcdEvent)
    (earlier later : DivgcdEvent) : Prop :=
  ∀ (before after : List DivgcdEvent),
    calls = before ++ (later :: after) → before.count earlier = 1

/-- Independent call-count and partial-order bounds. Each own-body call
occurs at most once. Magnitudes precede gcd and divisions, and no return
conversion occurs before the second division. Base element conversion
keeps left-to-right order when both are needed; selected custom conversion
excludes Base element conversions entirely. No full trace or conversion
result is supplied as an expected execution.
Source: base/rational.jl:59-62; base/essentials.jl:652-667. -/
def DivgcdTraceInvariant (calls : List DivgcdEvent) : Prop :=
  calls.head? = some .uabsX ∧
  (∀ event : DivgcdEvent, calls.count event ≤ 1) ∧
  DivgcdCallPrecedes calls .uabsX .uabsY ∧
  DivgcdCallPrecedes calls .uabsY .gcd ∧
  DivgcdCallPrecedes calls .gcd .divX ∧
  DivgcdCallPrecedes calls .divX .divY ∧
  DivgcdCallPrecedes calls .divY .convertX ∧
  DivgcdCallPrecedes calls .divY .convertY ∧
  DivgcdCallPrecedes calls .divY .customConversion ∧
  (∀ (before after : List DivgcdEvent),
    calls = before ++ (.convertX :: after) → .convertY ∉ before) ∧
  (.customConversion ∈ calls → .convertX ∉ calls ∧ .convertY ∉ calls)

/-- All inputs, intermediate carriers, worlds and selected implementations
obey these partial-order and call-count restrictions. A successful result
requires both magnitude calls, gcd and both divisions to have occurred.
Failure runs obey the same ordering bounds without a success precondition.
No purity, arithmetic or conversion correctness law is assumed.
Source: base/rational.jl:59-62; base/essentials.jl:652-667. -/
def DivgcdNoPrematureReturnConversion : Prop :=
  ∀ (World X Y UX UY G OtherX OtherY OtherTuple : Type)
    (ops : DivgcdOps (EStateM ArrayError World)
      X Y UX UY G OtherX OtherY OtherTuple)
    (x : X) (y : Y) (initial : World),
    match divgcd (observeDivgcdCalls ops) x y (initial, []) with
    | .ok _ (_, calls) =>
        DivgcdTraceInvariant calls ∧
        calls.count .uabsX = 1 ∧ calls.count .uabsY = 1 ∧
        calls.count .gcd = 1 ∧ calls.count .divX = 1 ∧ calls.count .divY = 1
    | .error _ (_, calls) => DivgcdTraceInvariant calls

/-- Full selected-callee effects and exception priorities for divgcd,
including the concrete tuple-conversion helper on which it depends.
These independent invariants include malformed custom conversion results
and arbitrary state effects, without any callee-correctness premises.
Source: base/rational.jl:59-62; base/essentials.jl:652-667;
base/ntuple.jl:65-73. -/
def DivgcdEffects : Prop :=
  DivgcdFirstMagnitudeFailure ∧ DivgcdSecondDivisionFailure ∧
  TupleReturnLaterConversionFailure ∧ TupleReturnDelayedTypeError ∧
  TupleReturnCustomTypeError ∧ DivgcdNoPrematureReturnConversion

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError liftJulia)

/-- Any exception from selected Rational construction remains the exact
division error together with the world at its throw. This quantifies all
represented Integer/result types, inputs, mutable worlds and constructor
implementations, without a numerical or purity law. The premise is an
observed call outcome, not a correctness assumption.
Source: base/rational.jl:91. -/
def ExactIntegersFailure : Prop :=
  ∀ (World A B R : Type)
    (ops : ExactIntegerOps (EStateM ArrayError World) A B R)
    (num : A) (den : B) (initial after : World) (error : ArrayError),
    ops.rational num den initial = .error error after →
    exactDivideIntegers ops num den initial = .error error after

/-- Integer exact division performs exactly one selected Rational
constructor call, on both success and failure. Mathematical counters are
private specification observations; the arbitrary constructor implementation
receives only the original world and cannot alter them. No callee law is
assumed and no model execution is replayed as an expected output.
Source: base/rational.jl:91. -/
def ExactIntegersSingleCall : Prop :=
  ∀ (World A B R : Type)
    (ops : ExactIntegerOps (EStateM ArrayError World) A B R)
    (num : A) (den : B) (initial : World),
    let observed : ExactIntegerOps
        (EStateM ArrayError (World × Nat × Nat)) A B R := {
      rational := fun n d => observeRationalCall true (ops.rational n d) }
    match exactDivideIntegers observed num den (initial, 0, 0) with
    | .ok _ (_, constructorCalls, otherCalls) => constructorCalls = 1 ∧ otherCalls = 0
    | .error _ (_, constructorCalls, otherCalls) => constructorCalls = 1 ∧ otherCalls = 0

/-- Arbitrary selected constructor failure/world preservation and exact
single-call invariants. The separate native property supplies the numerical
division contract. Source: base/rational.jl:91. -/
def ExactIntegersEffects : Prop := ExactIntegersFailure ∧ ExactIntegersSingleCall

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError liftJulia)
open JuliaLean.base.abstractarray.Models1Group1 (TypeAssertion)

/-- Actual native iszero dispatch, including the installed Number fallback,
native zero and native equality. The accepted tag records that these
concrete Base calls return Bool. Source: base/number.jl:44;
base/rational.jl:97,110. -/
def nativeExactIszero {t : IntTy} (value : JInt t) :
    Except ArrayError (TypeAssertion Bool Empty) := do
  let result ← liftJulia (JuliaLean.base.number.iszero
    (fun x => pure (JuliaLean.base.int.zero x))
    (fun x y => pure (JuliaLean.base.int.eq x y)) value)
  pure (.accepted result)

/-- Independent canonical fraction outcome for exact rational division.
The coordinates are mathematical products of the original components;
they are not the source's cross-cancelled intermediate products. A zero
coordinate pair is indeterminate and gives DivideError. Otherwise the
unique reduced pair has nonnegative denominator, with infinity retaining
the numerator sign. Both the reduced coordinates before sign normalization
and the final canonical coordinates must fit: a positive product can
overflow before a later sign change would make it representable. Success
stores the canonical pair exactly when both range conditions hold; other
nonzero-pair outcomes are OverflowError. The Sigma result exposes, rather
than assumes, its actual component type. Int and Nat specify mathematics.
Source: base/rational.jl:93-114;
doc/src/manual/complex-and-rational-numbers.md:184-210,283-305. -/
def NativeExactRationalCanonicalOutcome (target : IntTy) (num den : Int)
    (run : Except ArrayError (Sigma Rat)) : Prop :=
  if num = 0 ∧ den = 0 then
    run = .error (.julia .divideError)
  else
    let divisor : Int := Nat.gcd num.natAbs den.natAbs
    let reducedNum := num / divisor
    let reducedDen := den / divisor
    let canonicalNum := if den < 0 then -reducedNum else reducedNum
    let canonicalDen := if den < 0 then -reducedDen else reducedDen
    let productsFit : Prop :=
      (target.min ≤ reducedNum ∧ reducedNum ≤ target.max) ∧
      (target.min ≤ reducedDen ∧ reducedDen ≤ target.max)
    let canonicalFits : Prop :=
      (target.min ≤ canonicalNum ∧ canonicalNum ≤ target.max) ∧
      (target.min ≤ canonicalDen ∧ canonicalDen ≤ target.max)
    match run with
    | .ok result =>
        result.1 = target ∧ productsFit ∧ canonicalFits ∧
        result.2.num.val = canonicalNum ∧ result.2.den.val = canonicalDen
    | .error error =>
        ¬ (productsFit ∧ canonicalFits) ∧
        ∃ message : String, error = .julia (.overflowError message)

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError)
open JuliaLean.base.abstractarray.Models1Group1 (TypeAssertion)

/-- Specification-only categories of selected dispatch calls in exact
rational division. These observations are not Julia runtime values.
Source: base/rational.jl:93-114. -/
inductive ExactCallKind where
  | promotion | reduction | zeroTest | signTest | negation | product | finish
  deriving DecidableEq

/-- A private call observation records whether dispatch threw, a returned
Boolean when applicable, and whether product/final dispatch used a negated
numerator carrier. No numerical behavior is assumed.
Source: base/rational.jl:93-114. -/
structure ExactCallEvent where
  kind : ExactCallKind
  failed : Bool
  boolean : Option Bool
  negated : Bool

/-- The specification records actual callback outcomes and worlds. The
selected implementations receive only World, so they cannot modify these
observations. The list is mathematical ghost data, not a Julia array.
Source: base/rational.jl:93-114. -/
structure ExactCallLog (World R : Type) where
  events : List ExactCallEvent := []
  lastError : Option ArrayError := none
  lastWorld : Option World := none
  lastResult : Option R := none

/-- Observe one actual selected call without changing its world, result
or error. Boolean observations and final-result provenance are extracted
from that call's returned value, not from an assumed correctness law.
Source: base/rational.jl:93-114. -/
def observeExactCall {World R Value : Type}
    (kind : ExactCallKind) (negated : Bool)
    (boolean : Value → Option Bool) (returned : Value → Option R)
    (action : EStateM ArrayError World Value) :
    EStateM ArrayError (World × ExactCallLog World R) Value :=
  fun (world, log) =>
    match action world with
    | .ok value after =>
        .ok value (after, {
          events := log.events ++ [{ kind := kind, failed := false, boolean := boolean value, negated := negated }]
          lastError := none
          lastWorld := some after
          lastResult := returned value })
    | .error error after =>
        .error error (after, {
          events := log.events ++ [{ kind := kind, failed := true, boolean := none, negated := negated }]
          lastError := some error
          lastWorld := some after
          lastResult := none })

/-- Observe a non-predicate intermediate call; its numeric result is
unrestricted and is not interpreted by the specification.
Source: base/rational.jl:93-114. -/
def observeExactPlain {World R Value : Type}
    (kind : ExactCallKind) (negated : Bool)
    (action : EStateM ArrayError World Value) :
    EStateM ArrayError (World × ExactCallLog World R) Value :=
  observeExactCall kind negated (fun _ => none) (fun _ => none) action

/-- A returned non-Bool value is observed as none and remains subject to
the method's real runtime assertion. No Bool-returning callee law is assumed.
Source: base/rational.jl:97,110. -/
def observeExactPredicate {World R Other : Type} (kind : ExactCallKind)
    (action : EStateM ArrayError World (TypeAssertion Bool Other)) :
    EStateM ArrayError (World × ExactCallLog World R) (TypeAssertion Bool Other) :=
  observeExactCall kind false
    (fun value => match value with | .accepted b => some b | .rejected _ => none)
    (fun _ => none) action

/-- The final selected checked_den result is recorded without interpreting
or constraining its type or value. Source: base/rational.jl:100,104,113. -/
def observeExactFinish {World R : Type} (negated : Bool)
    (action : EStateM ArrayError World R) :
    EStateM ArrayError (World × ExactCallLog World R) R :=
  observeExactCall .finish negated (fun _ => none) some action

/-- A mathematical call count in the private observation list.
Source: base/rational.jl:93-114. -/
def exactCallCount (kind : ExactCallKind) (events : List ExactCallEvent) : Nat :=
  (events.filter (fun event => decide (event.kind = kind))).length

/-- Whether selected signbit returned true in the observed prefix.
Source: base/rational.jl:97,110. -/
def exactSignWasTrue (events : List ExactCallEvent) : Bool :=
  events.any (fun event => decide
    (event.kind = .signTest ∧ event.boolean = some true))

/-- Products may start only once the Boolean guard is resolved and any
required numerator negation has returned successfully. This is a safety
invariant over observed outcomes, not an expected execution of the method.
Source: base/rational.jl:97-100,110-113. -/
def ExactGuardCompleted (events : List ExactCallEvent) : Prop :=
  (∃ event ∈ events, event.kind = .zeroTest ∧ event.boolean = some false) ∨
  (∃ event ∈ events, event.kind = .signTest ∧ event.boolean = some false) ∨
  ((∃ event ∈ events, event.kind = .signTest ∧ event.boolean = some true) ∧
   (∃ event ∈ events, event.kind = .negation ∧ event.failed = false))

/-- Independent partial-order and bounded-call invariants. Reduction
requires its promotion; no product precedes the required reductions or sign
adjustment; signbit is skipped when the zero test is false; negation requires
a true sign test. Callback errors and non-Bool predicates end dispatch.
Products finish before final construction, whose selected branch agrees with
the observed guard. This constrains observations without replaying a complete
expected trace or assuming any numerical law.
Source: base/rational.jl:93-114. -/
def ExactCallsOrdered (pairs products : Nat) (guarded : Bool)
    (events : List ExactCallEvent) : Prop :=
  1 ≤ exactCallCount .promotion events ∧
  exactCallCount .promotion events ≤ pairs ∧
  exactCallCount .reduction events ≤ pairs ∧
  exactCallCount .zeroTest events ≤ 1 ∧
  exactCallCount .signTest events ≤ 1 ∧
  exactCallCount .negation events ≤ 1 ∧
  exactCallCount .product events ≤ products ∧
  exactCallCount .finish events ≤ 1 ∧
  (guarded = false → exactCallCount .zeroTest events = 0 ∧
    exactCallCount .signTest events = 0 ∧ exactCallCount .negation events = 0) ∧
  ∀ (before after : List ExactCallEvent) (event : ExactCallEvent),
    events = before ++ (event :: after) →
    (event.failed = true → after = []) ∧
    ((event.kind = .zeroTest ∨ event.kind = .signTest) →
      event.boolean = none → after = []) ∧
    (match event.kind with
    | .promotion =>
        exactCallCount .promotion before = exactCallCount .reduction before ∧
        exactCallCount .product before = 0
    | .reduction =>
        exactCallCount .promotion before = exactCallCount .reduction before + 1 ∧
        exactCallCount .product before = 0
    | .zeroTest =>
        exactCallCount .reduction before = pairs ∧
        exactCallCount .product before = 0
    | .signTest =>
        (∃ zero ∈ before, zero.kind = .zeroTest ∧ zero.boolean = some true) ∧
        exactCallCount .product before = 0
    | .negation =>
        exactSignWasTrue before = true ∧ exactCallCount .product before = 0
    | .product =>
        exactCallCount .reduction before = pairs ∧
        (guarded = true → ExactGuardCompleted before) ∧
        exactCallCount .finish before = 0 ∧
        (if guarded = true ∧ products = 2 ∧ exactCallCount .product before = 0
          then event.negated = exactSignWasTrue before
          else event.negated = false)
    | .finish =>
        exactCallCount .product before = products ∧
        event.negated = (if guarded then exactSignWasTrue before else false))

/-- A successful division has completed every mandatory cancellation and
product and exactly one final constructor dispatch. Conditional sign and
negation calls remain governed by the observed predicates above.
Source: base/rational.jl:93-114. -/
def ExactCallsCompleted (pairs products : Nat) (guarded : Bool)
    (events : List ExactCallEvent) : Prop :=
  exactCallCount .promotion events = pairs ∧
  exactCallCount .reduction events = pairs ∧
  exactCallCount .product events = products ∧
  exactCallCount .finish events = 1 ∧
  exactCallCount .zeroTest events = (if guarded then 1 else 0)

/-- An error is the unchanged last selected-call error, or the actual
TypeError caused by the last predicate's successful non-Bool result.
No invented error or default value is admitted. Source: base/rational.jl:93-114. -/
def ExactErrorOrigin {World R : Type} (error : ArrayError)
    (log : ExactCallLog World R) : Prop :=
  (∃ reported : ArrayError, log.lastError = some reported ∧ error = reported) ∨
  (∃ (before : List ExactCallEvent) (last : ExactCallEvent),
    log.events = before ++ [last] ∧
    (last.kind = .zeroTest ∨ last.kind = .signTest) ∧
    last.failed = false ∧ last.boolean = none ∧
    error = .showError .typeError)

end JuliaLean.Proofs.base.rational.Models2Group10
