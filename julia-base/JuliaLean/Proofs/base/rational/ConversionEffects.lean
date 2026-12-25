import JuliaLean.Proofs.base.rational.ArrayAndIoEffects

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError liftJulia)

/-- Private labels shared by typed-constructor properties.
Source: base/rational.jl:190-195. -/
inductive TypedConstructorEvent where
  | conversion | one | storage
  deriving DecidableEq, BEq

/-- Actual selected final result and immutable first error/world/index.
Callees cannot access this record. Source: base/rational.jl:190-195. -/
structure TypedConstructorObservation (Error World R : Type) where
  world : World
  calls : List TypedConstructorEvent
  returned : Option (R × World)
  failure : Option (Error × World × Nat)

/-- Observe outcomes without replaying source arithmetic or imposing laws.
Source: base/rational.jl:190-195. -/
def recordTypedConstructorCall {Error World R A : Type}
    (event : TypedConstructorEvent) (action : EStateM Error World A)
    (remember : A → TypedConstructorObservation Error World R →
      TypedConstructorObservation Error World R) :
    EStateM Error (TypedConstructorObservation Error World R) A :=
  fun observed => match action observed.world with
    | .ok value after => .ok value (remember value
        { observed with world := after, calls := observed.calls ++ [event] })
    | .error error after => .error error
        { observed with world := after, calls := observed.calls ++ [event], failure := match observed.failure with
            | none => some (error, after, observed.calls.length + 1)
            | some first => some first }

/-- Instrument explicit conversions and final selected construction.
Source: base/rational.jl:190-192. -/
def observeRationalConvertOps {Error World Target Source Converted R : Type}
    (ops : RationalConvertOps (EStateM Error World) Target Source Converted R) :
    RationalConvertOps
      (EStateM Error (TypedConstructorObservation Error World R))
      Target Source Converted R where
  convert target value := recordTypedConstructorCall .conversion
    (ops.convert target value) (fun _ observed => observed)
  store target numerator denominator := recordTypedConstructorCall .storage
    (ops.store target numerator denominator)
    (fun result observed => { observed with returned := some (result, observed.world) })

/-- Numerator conversion has first refusal on the original target/value,
retaining its exact error and world. Source: base/rational.jl:190-192. -/
def RationalConversionFirstFailure : Prop :=
  ∀ (Error World Target Source Converted R : Type)
    (ops : RationalConvertOps (EStateM Error World) Target Source Converted R)
    (target : Target) (x : Rational Source) (initial after : World) (error : Error),
    ops.convert target x.num initial = .error error after →
    convertRationalValue ops target x initial = .error error after

/-- Two bounded conversions precede storage; no one operation occurs.
This independent count/dependency invariant assumes no callee law.
Source: base/rational.jl:190-192. -/
def RationalConversionTrace (calls : List TypedConstructorEvent) : Prop :=
  calls.head? = some .conversion ∧ calls.count .conversion ≤ 2 ∧
  calls.count .one = 0 ∧ calls.count .storage ≤ 1 ∧
  ∀ before after, calls = before ++ (.storage :: after) →
    before.count .conversion = 2

/-- The final selected stored result/world or first actual exception/world
is preserved, with its index equal to the final call count. Success needs
two conversions and one storage. No expected execution is supplied.
Source: base/rational.jl:190-192. -/
def RationalConversionProvenance : Prop :=
  ∀ (Error World Target Source Converted R : Type)
    (ops : RationalConvertOps (EStateM Error World) Target Source Converted R)
    (target : Target) (x : Rational Source) (initial : World),
    let observation : TypedConstructorObservation Error World R := {
      world := initial, calls := [], returned := none, failure := none }
    match convertRationalValue (observeRationalConvertOps ops) target x observation with
    | .ok result observed =>
        RationalConversionTrace observed.calls ∧
        observed.calls.count .conversion = 2 ∧ observed.calls.count .storage = 1 ∧
        observed.returned = some (result, observed.world) ∧ observed.failure = none
    | .error error observed =>
        RationalConversionTrace observed.calls ∧ observed.returned = none ∧
        ∃ stopIndex, observed.failure = some (error, observed.world, stopIndex) ∧
          observed.calls.length = stopIndex

/-- Generic constructor effects without conversion laws.
Source: base/rational.jl:190-192. -/
def RationalConversionEffects : Prop :=
  RationalConversionFirstFailure ∧ RationalConversionProvenance

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError liftJulia)

/-- Observe each actual constructor/one/storage call, retaining private
selected-result and immutable first-error provenance without callee laws.
Source: base/rational.jl:193-195. -/
def observeTypedIntegerRationalOps {Error World Target Input Num One Den R : Type}
    (ops : TypedRationalIntegerOps (EStateM Error World)
      Target Input Num One Den R) :
    TypedRationalIntegerOps
      (EStateM Error (TypedConstructorObservation Error World R))
      Target Input Num One Den R where
  constructInput target value := recordTypedConstructorCall .conversion
    (ops.constructInput target value) (fun _ observed => observed)
  one value := recordTypedConstructorCall .one (ops.one value)
    (fun _ observed => observed)
  constructOne target value := recordTypedConstructorCall .conversion
    (ops.constructOne target value) (fun _ observed => observed)
  store target numerator denominator := recordTypedConstructorCall .storage
    (ops.store target numerator denominator)
    (fun result observed => { observed with returned := some (result, observed.world) })

/-- T(x) failure wins before one(x), its conversion or storage, retaining
exact error and world. Source: base/rational.jl:193-195. -/
def TypedIntegerRationalFirstFailure : Prop :=
  ∀ (Error World Target Input Num One Den R : Type)
    (ops : TypedRationalIntegerOps (EStateM Error World)
      Target Input Num One Den R)
    (target : Target) (x : Input) (initial after : World) (error : Error),
    ops.constructInput target x initial = .error error after →
    rationalFromIntegerAs ops target x initial = .error error after

/-- Independent call bounds: one occurs between the two conversions, and
storage follows all three successful prerequisites. Source: base/rational.jl:193-195. -/
def TypedIntegerRationalTrace (calls : List TypedConstructorEvent) : Prop :=
  calls.head? = some .conversion ∧ calls.count .conversion ≤ 2 ∧
  calls.count .one ≤ 1 ∧ calls.count .storage ≤ 1 ∧
  (∀ before after, calls = before ++ (.one :: after) →
    before.count .conversion = 1) ∧
  (∀ before after, calls = before ++ (.conversion :: after) →
    before.count .conversion = 1 → before.count .one = 1) ∧
  (∀ before after, calls = before ++ (.storage :: after) →
    before.count .conversion = 2 ∧ before.count .one = 1)

/-- All arbitrary selected implementations retain exact final result/world
or immutable first exception/world, stopping at its recorded call index.
Success completes both conversions, one and storage exactly once as
applicable. No correct-callee law or expected full execution is supplied.
Source: base/rational.jl:193-195. -/
def TypedIntegerRationalProvenance : Prop :=
  ∀ (Error World Target Input Num One Den R : Type)
    (ops : TypedRationalIntegerOps (EStateM Error World)
      Target Input Num One Den R)
    (target : Target) (x : Input) (initial : World),
    let observation : TypedConstructorObservation Error World R := {
      world := initial, calls := [], returned := none, failure := none }
    match rationalFromIntegerAs (observeTypedIntegerRationalOps ops)
        target x observation with
    | .ok result observed =>
        TypedIntegerRationalTrace observed.calls ∧
        observed.calls.count .conversion = 2 ∧ observed.calls.count .one = 1 ∧
        observed.calls.count .storage = 1 ∧
        observed.returned = some (result, observed.world) ∧ observed.failure = none
    | .error error observed =>
        TypedIntegerRationalTrace observed.calls ∧ observed.returned = none ∧
        ∃ stopIndex, observed.failure = some (error, observed.world, stopIndex) ∧
          observed.calls.length = stopIndex

/-- Full generic typed-Integer constructor effects and provenance.
Source: base/rational.jl:193-195. -/
def TypedIntegerRationalEffects : Prop :=
  TypedIntegerRationalFirstFailure ∧ TypedIntegerRationalProvenance

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError)
open JuliaLean.base.abstractarray.Models1Group1 (TypeAssertion)

/-- Actual native Rational/Integer equality, including its eager denominator
and numerator comparisons with the installed heterogeneous integer equality.
Both literal operands retain Julia's Int64 type. There is no supplied
numeric correctness law. Source: base/rational.jl:199-200,514. -/
def nativeRationalBoolOps (t : IntTy) :
    RationalBoolOps (Except ArrayError) (JInt t) Empty where
  equal x literal := pure (.accepted
    (eqRatIntSource
      (fun den => JuliaLean.base.int.eq den (JInt.lit .i64 1))
      JuliaLean.base.int.eq x literal))

/-- Complete native Bool-conversion outcome on every raw Rational value.
Unsafe/non-normalized fields, infinities and 0/0 are included: the source
requires the stored denominator to equal one, so an unreduced 0/2 or 2/2
does not pass either integer equality. All other values raise exactly the
known Bool InexactError. No normalization or successful-run premise is used.
Source: base/rational.jl:199-200,514. -/
def RationalBoolNative : Prop :=
  ∀ (t : IntTy) (x : Rat t),
    let run := boolFromRational (nativeRationalBoolOps t) x
    (run = .ok false ↔ x.den.val = 1 ∧ x.num.val = 0) ∧
    (run = .ok true ↔ x.den.val = 1 ∧ x.num.val = 1) ∧
    (run = .error (.julia (.inexactError "Bool")) ↔
      x.den.val ≠ 1 ∨ (x.num.val ≠ 0 ∧ x.num.val ≠ 1))

/-- The first selected equality has first refusal, including its exact
exception and final world. No later equality or error construction occurs.
Source: base/rational.jl:199-200. -/
def RationalBoolFirstFailure : Prop :=
  ∀ (World T NotBool : Type)
    (ops : RationalBoolOps (EStateM ArrayError World) T NotBool)
    (x : Rational T) (initial after : World) (error : ArrayError),
    ops.equal x (JInt.lit .i64 0) initial = .error error after →
    boolFromRational ops x initial = .error error after

/-- A true zero comparison returns false immediately, even when another
equality call would mutate or throw. The only hypothesis is an observed
selected-call outcome, with no law about what equality should mean.
Source: base/rational.jl:199-200. -/
def RationalBoolZeroShortCircuit : Prop :=
  ∀ (World T NotBool : Type)
    (ops : RationalBoolOps (EStateM ArrayError World) T NotBool)
    (x : Rational T) (initial after : World),
    ops.equal x (JInt.lit .i64 0) initial = .ok (.accepted true) after →
    boolFromRational ops x initial = .ok false after

/-- A malformed first predicate is rejected before any later equality.
The predicate's completed state effects survive the source TypeError.
Source: base/rational.jl:199-200. -/
def RationalBoolFirstTypeError : Prop :=
  ∀ (World T NotBool : Type)
    (ops : RationalBoolOps (EStateM ArrayError World) T NotBool)
    (x : Rational T) (initial after : World) (bad : NotBool),
    ops.equal x (JInt.lit .i64 0) initial = .ok (.rejected bad) after →
    boolFromRational ops x initial = .error (.showError .typeError) after

/-- Private actual arguments, predicate results, exception and world.
Selected implementations receive only the underlying World, so they cannot
fabricate or alter the observations. Source: base/rational.jl:199-200. -/
structure RationalBoolObservation (World T NotBool : Type) where
  world : World
  arguments : List (Rational T × JInt .i64)
  answers : List (TypeAssertion Bool NotBool)
  lastWorld : Option World
  failure : Option (ArrayError × World)

/-- Record each actual selected equality once, without replaying it or
assuming anything about its arithmetic, purity or success.
Source: base/rational.jl:199-200. -/
def observeRationalBoolCalls {World T NotBool : Type}
    (ops : RationalBoolOps (EStateM ArrayError World) T NotBool) :
    RationalBoolOps
      (EStateM ArrayError (RationalBoolObservation World T NotBool)) T NotBool where
  equal x literal := fun observed =>
    let entered := { observed with
      arguments := observed.arguments ++ [(x, literal)] }
    match ops.equal x literal observed.world with
    | .ok result after =>
        .ok result { entered with world := after, answers := observed.answers ++ [result], lastWorld := some after }
    | .error error after =>
        .error error { entered with world := after, lastWorld := some after, failure := some (error, after) }

/-- Independent count, original-argument and dependency invariants.
There are one or two comparisons; every comparison retains the original
Rational handle. A later comparison is with Int64 one and can occur only
after the first comparison actually returned false. No expected full trace
or numerical equality law is supplied. Source: base/rational.jl:199-200. -/
def RationalBoolObservationInvariant {World T NotBool : Type}
    (observed : RationalBoolObservation World T NotBool) (x : Rational T) : Prop :=
  0 < observed.arguments.length ∧ observed.arguments.length ≤ 2 ∧
  observed.arguments.head? = some (x, JInt.lit .i64 0) ∧
  observed.lastWorld = some observed.world ∧
  ∀ before argument after,
    observed.arguments = before ++ (argument :: after) →
      argument.1 = x ∧
      (before.length = 1 → argument.2 = JInt.lit .i64 1 ∧
        observed.answers.head? = some (.accepted false))

/-- Full arbitrary-dispatch outcome provenance. Successful results have an
actual accepting comparison; selected errors retain their exact world.
The only locally raised errors are a malformed condition's TypeError or
the known InexactError after two false answers. Counts and argument
identities are private observations, not an oracle for the method body.
Source: base/rational.jl:199-200; base/boot.jl:539-543. -/
def RationalBoolProvenance : Prop :=
  ∀ (World T NotBool : Type)
    (ops : RationalBoolOps (EStateM ArrayError World) T NotBool)
    (x : Rational T) (initial : World),
    let observation : RationalBoolObservation World T NotBool := {
      world := initial, arguments := [], answers := [], lastWorld := none, failure := none }
    match boolFromRational (observeRationalBoolCalls ops) x observation with
    | .ok result observed =>
        RationalBoolObservationInvariant observed x ∧ observed.failure = none ∧
        (if result then
          observed.arguments.length = 2 ∧
            observed.answers[1]? = some (.accepted true)
        else
          observed.arguments.length = 1 ∧
            observed.answers.head? = some (.accepted true))
    | .error error observed =>
        RationalBoolObservationInvariant observed x ∧
        (match observed.failure with
        | some (recorded, after) => error = recorded ∧ observed.world = after
        | none =>
            (error = .showError .typeError ∧
              ∃ bad : NotBool, (.rejected bad) ∈ observed.answers) ∨
            (error = .julia (.inexactError "Bool") ∧
              observed.answers.length = 2 ∧
              ∀ answer ∈ observed.answers, answer = .accepted false))

/-- Registered complete-domain independent error, short-circuit,
argument/count and outcome/world invariants. No selected equality law is
assumed. Source: base/rational.jl:199-200. -/
def RationalBoolEffects : Prop :=
  RationalBoolFirstFailure ∧ RationalBoolZeroShortCircuit ∧
  RationalBoolFirstTypeError ∧ RationalBoolProvenance

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError liftJulia)
open JuliaLean.base.abstractarray.Models1Group1 (TypeAssertion)

/-- Actual native integrality and conversion bindings. Unit denotes the
fixed target t. IntTy.name is that primitive DataType's immutable name
metadata, so the concrete nameof field projection returns it directly.
The actual native conversion still executes before its result is tagged.
Source: base/rational.jl:201-202,396; base/runtime_internals.jl:487;
base/int.jl:83-159. -/
def nativeIntegerFromRationalOps (t s : IntTy) :
    IntegerFromRationalOps (Except ArrayError) Unit (JInt s) (JInt t) Empty Empty where
  isInteger x := pure (.accepted (isIntegerRatSource
    (fun den => JuliaLean.base.int.eq den (JInt.lit .i64 1)) x))
  convert _ value := do
    let result ← liftJulia (JuliaLean.base.int.convert t value)
    pure (.accepted result)
  nameof _ := pure t.name

/-- Complete raw-domain native conversion classification. Success requires
the stored denominator to be one and the original numerator to fit the
target, then preserves that numerator exactly. Every other case raises
InexactError; a nonunit denominator uses the target's actual name, while
range failures retain the underlying native conversion's name. Unsafe
unreduced values, signed denominators, infinities and 0/0 are not excluded.
Source: base/rational.jl:201-202,396; base/int.jl:83-159. -/
def IntegerFromRationalNative : Prop :=
  ∀ (t s : IntTy) (x : Rat s),
    let ready : Prop := x.den.val = 1 ∧ t.min ≤ x.num.val ∧ x.num.val ≤ t.max
    let run := integerFromRational (nativeIntegerFromRationalOps t s) () x
    (match run with
    | .ok result => ready ∧ result.val = x.num.val
    | .error error => ¬ ready ∧
        ∃ name : String, error = .julia (.inexactError name) ∧
          (x.den.val ≠ 1 → name = t.name)) ∧
    (ready → ∃ result, run = .ok result)

/-- A selected integrality failure retains its exact exception and world,
before target conversion or target-name lookup.
Source: base/rational.jl:201-202. -/
def IntegerFromRationalFirstFailure : Prop :=
  ∀ (World Target S T NotBool NotT : Type)
    (ops : IntegerFromRationalOps (EStateM ArrayError World)
      Target S T NotBool NotT)
    (target : Target) (x : Rational S) (initial after : World) (error : ArrayError),
    ops.isInteger x initial = .error error after →
    integerFromRational ops target x initial = .error error after

/-- A non-Bool integrality result is rejected before either branch, keeping
the selected predicate's completed state effects.
Source: base/rational.jl:201-202. -/
def IntegerFromRationalConditionTypeError : Prop :=
  ∀ (World Target S T NotBool NotT : Type)
    (ops : IntegerFromRationalOps (EStateM ArrayError World)
      Target S T NotBool NotT)
    (target : Target) (x : Rational S) (initial after : World) (bad : NotBool),
    ops.isInteger x initial = .ok (.rejected bad) after →
    integerFromRational ops target x initial = .error (.showError .typeError) after

/-- The explicit ::T assertion rejects a wrong-target conversion result
after the conversion's effects, without obtaining the target name or
replacing the TypeError with InexactError.
Source: base/rational.jl:201-202. -/
def IntegerFromRationalResultTypeError : Prop :=
  ∀ (World Target S T NotBool NotT : Type)
    (ops : IntegerFromRationalOps (EStateM ArrayError World)
      Target S T NotBool NotT)
    (target : Target) (x : Rational S)
    (initial afterPredicate afterConversion : World) (bad : NotT),
    ops.isInteger x initial = .ok (.accepted true) afterPredicate →
    ops.convert target x.num afterPredicate = .ok (.rejected bad) afterConversion →
    integerFromRational ops target x initial =
      .error (.showError .typeError) afterConversion

/-- Private selected-call labels; these do not occur in the runtime model.
Source: base/rational.jl:201-202. -/
inductive IntegerFromRationalEvent where
  | predicate | conversion | name
  deriving DecidableEq, BEq

/-- Private argument, outcome and first-error observations. The underlying
selected implementations cannot access this bookkeeping.
Source: base/rational.jl:201-202. -/
structure IntegerFromRationalObservation (World Target S T NotBool NotT : Type) where
  world : World
  calls : List IntegerFromRationalEvent
  predicateArgument : Option (Rational S)
  predicateResult : Option (TypeAssertion Bool NotBool)
  conversionArguments : Option (Target × S)
  conversionResult : Option (TypeAssertion T NotT)
  nameArgument : Option Target
  nameResult : Option String
  lastWorld : Option World
  failure : Option (ArrayError × World × Nat)

/-- Observe one selected call without repeating it or imposing a result
law. The recorded first-error index permits an independent no-later-calls
invariant even when the selected world itself is unchanged.
Source: base/rational.jl:201-202. -/
def recordIntegerFromRationalCall {World Target S T NotBool NotT A : Type}
    (event : IntegerFromRationalEvent) (action : EStateM ArrayError World A)
    (remember : A → IntegerFromRationalObservation World Target S T NotBool NotT →
      IntegerFromRationalObservation World Target S T NotBool NotT) :
    EStateM ArrayError (IntegerFromRationalObservation World Target S T NotBool NotT) A :=
  fun observed =>
    match action observed.world with
    | .ok result after =>
        .ok result (remember result { observed with world := after, calls := observed.calls ++ [event], lastWorld := some after })
    | .error error after =>
        .error error { observed with world := after, calls := observed.calls ++ [event], lastWorld := some after, failure := match observed.failure with
            | none => some (error, after, observed.calls.length + 1)
            | some first => some first }

/-- Record original descriptors/values at each actual call and actual
predicate, conversion and name results on return. No expected trace or
arithmetic execution is supplied. Source: base/rational.jl:201-202. -/
def observeIntegerFromRationalCalls {World Target S T NotBool NotT : Type}
    (ops : IntegerFromRationalOps (EStateM ArrayError World)
      Target S T NotBool NotT) :
    IntegerFromRationalOps
      (EStateM ArrayError
        (IntegerFromRationalObservation World Target S T NotBool NotT))
      Target S T NotBool NotT where
  isInteger x := fun observed =>
    recordIntegerFromRationalCall .predicate (ops.isInteger x)
      (fun result after => { after with predicateResult := some result })
      { observed with predicateArgument := some x }
  convert target value := fun observed =>
    recordIntegerFromRationalCall .conversion (ops.convert target value)
      (fun result after => { after with conversionResult := some result })
      { observed with conversionArguments := some (target, value) }
  nameof target := fun observed =>
    recordIntegerFromRationalCall .name (ops.nameof target)
      (fun result after => { after with nameResult := some result })
      { observed with nameArgument := some target }

/-- Independent bounded counts, branch exclusion, dependency and argument
identity. Conversion and name lookup are mutually exclusive and require
the appropriate actual Boolean predicate result. Both use the original
target, while conversion receives the original numerator. The final world
is the last selected call's world. Source: base/rational.jl:201-202. -/
def IntegerFromRationalObservationInvariant {World Target S T NotBool NotT : Type}
    (observed : IntegerFromRationalObservation World Target S T NotBool NotT)
    (target : Target) (x : Rational S) : Prop :=
  observed.calls.head? = some .predicate ∧ observed.calls.count .predicate = 1 ∧
  observed.calls.count .conversion + observed.calls.count .name ≤ 1 ∧
  observed.predicateArgument = some x ∧ observed.lastWorld = some observed.world ∧
  (observed.calls.count .conversion = 1 →
    observed.predicateResult = some (.accepted true) ∧
    observed.conversionArguments = some (target, x.num)) ∧
  (observed.calls.count .name = 1 →
    observed.predicateResult = some (.accepted false) ∧
    observed.nameArgument = some target) ∧
  ∀ before event after,
    observed.calls = before ++ (event :: after) →
    event ≠ .predicate → before.count .predicate = 1

/-- Full represented-domain result, local-error and selected-error
provenance, with no numerical or purity laws for the callbacks. Success is
the actual accepted converted value. Selected exceptions preserve their
world and stop at their recorded call index; the only local failures are
an observed malformed condition/result or the InexactError named by the
actual branch-local nameof result. No non-symbol name assertion is added.
Source: base/rational.jl:201-202; base/boot.jl:539-543. -/
def IntegerFromRationalProvenance : Prop :=
  ∀ (World Target S T NotBool NotT : Type)
    (ops : IntegerFromRationalOps (EStateM ArrayError World)
      Target S T NotBool NotT)
    (target : Target) (x : Rational S) (initial : World),
    let observation : IntegerFromRationalObservation World Target S T NotBool NotT := {
      world := initial, calls := [], predicateArgument := none, predicateResult := none, conversionArguments := none, conversionResult := none, nameArgument := none, nameResult := none, lastWorld := none, failure := none }
    match integerFromRational (observeIntegerFromRationalCalls ops)
        target x observation with
    | .ok result observed =>
        IntegerFromRationalObservationInvariant observed target x ∧
        observed.calls.count .conversion = 1 ∧ observed.calls.count .name = 0 ∧
        observed.conversionResult = some (.accepted result) ∧ observed.failure = none
    | .error error observed =>
        IntegerFromRationalObservationInvariant observed target x ∧
        (match observed.failure with
        | some (recorded, after, index) =>
            error = recorded ∧ observed.world = after ∧ observed.calls.length = index
        | none =>
            (error = .showError .typeError ∧
              ((∃ bad : NotBool, observed.predicateResult = some (.rejected bad)) ∨
               (∃ bad : NotT, observed.conversionResult = some (.rejected bad)))) ∨
            (observed.calls.count .name = 1 ∧
              ∃ name : String, observed.nameResult = some name ∧
                error = .julia (.inexactError name)))

/-- Registered independent predicate/result type checks and arbitrary
selected-dispatch provenance over the documented Symbol name protocol.
Source: base/rational.jl:201-202. -/
def IntegerFromRationalEffects : Prop :=
  IntegerFromRationalFirstFailure ∧ IntegerFromRationalConditionTypeError ∧
  IntegerFromRationalResultTypeError ∧ IntegerFromRationalProvenance

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError)
open JuliaLean.base.abstractarray.Models1Group1 (TypeAssertion)

/-- Private observations of actual selected conversions and division.
The first-failure index counts entered calls, including a failing call.
Only the original mutable world is visible to selected implementations.
Source: base/rational.jl:204. -/
structure RationalAbstractFloatObservation (World T Converted AF NotFloat : Type) where
  world : World
  floatCalls : Nat
  divisionCalls : Nat
  floatArguments : List T
  convertedValues : List Converted
  divisionArguments : Option (Converted × Converted)
  floatsAtDivision : Option Nat
  divisionResult : Option (TypeAssertion AF NotFloat)
  divisionWorld : Option World
  firstFailure : Option (ArrayError × World × Nat)

/-- Observe selected calls once, retaining their actual raw values and
worlds. The final type assertion remains in the source model and is not
performed by this observer. Source: base/rational.jl:204. -/
def observeRationalAbstractFloatCalls {World T Converted AF NotFloat : Type}
    (ops : RationalAbstractFloatOps (EStateM ArrayError World)
      T Converted AF NotFloat) :
    RationalAbstractFloatOps
      (EStateM ArrayError (RationalAbstractFloatObservation World T Converted AF NotFloat))
      T Converted AF NotFloat where
  floatValue value := fun observed =>
    let entered := { observed with floatCalls := observed.floatCalls + 1, floatArguments := observed.floatArguments ++ [value] }
    match ops.floatValue value observed.world with
    | .ok converted after => .ok converted
        { entered with world := after, convertedValues := observed.convertedValues ++ [converted] }
    | .error error after =>
        let first := match observed.firstFailure with
          | none => some (error, after, observed.floatCalls + observed.divisionCalls + 1)
          | some earlier => some earlier
        .error error { entered with world := after, firstFailure := first }
  divide numerator denominator := fun observed =>
    let entered := { observed with divisionCalls := observed.divisionCalls + 1, divisionArguments := some (numerator, denominator), floatsAtDivision := some observed.floatCalls }
    match ops.divide numerator denominator observed.world with
    | .ok result after => .ok result
        { entered with world := after, divisionResult := some result, divisionWorld := some after }
    | .error error after =>
        let first := match observed.firstFailure with
          | none => some (error, after, observed.floatCalls + observed.divisionCalls + 1)
          | some earlier => some earlier
        .error error { entered with world := after, firstFailure := first }

/-- Independent call limits, original-field ordering and intermediate
result provenance. Division is entered only after both conversions and
receives their actual values in numerator/denominator order. No floating
accuracy, purity, normalization or successful-conversion law is imposed.
Source: base/rational.jl:204. -/
def RationalAbstractFloatInvariant {World T Converted AF NotFloat : Type}
    (x : Rational T)
    (observed : RationalAbstractFloatObservation World T Converted AF NotFloat) : Prop :=
  1 ≤ observed.floatCalls ∧ observed.floatCalls ≤ 2 ∧ observed.divisionCalls ≤ 1 ∧
  observed.floatArguments.length = observed.floatCalls ∧
  (observed.floatArguments = [x.num] ∨ observed.floatArguments = [x.num, x.den]) ∧
  (observed.divisionCalls = 1 → observed.floatsAtDivision = some 2 ∧
    ∃ numerator denominator,
      observed.convertedValues = [numerator, denominator] ∧
      observed.divisionArguments = some (numerator, denominator))

/-- Numerator float conversion has first refusal, retaining any mutations
before its selected exception. Source: base/rational.jl:204. -/
def RationalAbstractFloatFirstFailure : Prop :=
  ∀ (World T Converted AF NotFloat : Type)
    (ops : RationalAbstractFloatOps (EStateM ArrayError World)
      T Converted AF NotFloat)
    (x : Rational T) (initial after : World) (error : ArrayError),
    ops.floatValue x.num initial = .error error after →
    abstractFloatRational ops x initial = .error error after

/-- Every raw Rational field pair, custom Integer/float/division dispatch,
return carrier and mutable world is included. Success requires both float
calls and one division and retains the accepted division value and world.
A failure is either the first actual selected error with its original
call index, or the final TypeError after division returned a non-float.
No later selected call, rollback, fabricated result, or earlier assertion
is compatible with these private observations. The statement does not
recompute the floating quotient or assume a callee correctness law.
Source: base/rational.jl:204;
doc/src/manual/complex-and-rational-numbers.md:246-280. -/
def RationalAbstractFloatProvenance : Prop :=
  ∀ (World T Converted AF NotFloat : Type)
    (ops : RationalAbstractFloatOps (EStateM ArrayError World)
      T Converted AF NotFloat)
    (x : Rational T) (initial : World),
    let observation : RationalAbstractFloatObservation World T Converted AF NotFloat := {
      world := initial, floatCalls := 0, divisionCalls := 0, floatArguments := [], convertedValues := [], divisionArguments := none, floatsAtDivision := none, divisionResult := none, divisionWorld := none, firstFailure := none }
    match abstractFloatRational (observeRationalAbstractFloatCalls ops) x observation with
    | .ok result observed =>
        RationalAbstractFloatInvariant x observed ∧
        observed.floatCalls = 2 ∧ observed.divisionCalls = 1 ∧
        observed.divisionResult = some (.accepted result) ∧
        observed.divisionWorld = some observed.world ∧ observed.firstFailure = none
    | .error error observed =>
        RationalAbstractFloatInvariant x observed ∧
        (match observed.firstFailure with
        | some (selectedError, after, index) =>
            error = selectedError ∧ observed.world = after ∧
              observed.floatCalls + observed.divisionCalls = index
        | none =>
            error = .showError .typeError ∧ observed.floatCalls = 2 ∧
              observed.divisionCalls = 1 ∧ observed.divisionWorld = some observed.world ∧
              ∃ wrong, observed.divisionResult = some (.rejected wrong))

/-- Registered complete-domain selected-error, argument/result/order and
final type-assertion invariants. Source: base/rational.jl:204. -/
def RationalAbstractFloatEffects : Prop :=
  RationalAbstractFloatFirstFailure ∧ RationalAbstractFloatProvenance

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError)
open JuliaLean.base.abstractarray.Models1Group1 (TypeAssertion)

/-- Private categories of selected calls. Source: base/rational.jl:205-208. -/
inductive RationalTypedFloatCall where
  | promotion | promotedConversion | division | targetConversion
  deriving DecidableEq, BEq

/-- Actual type descriptors, raw returned values, arguments, worlds and
first-failure location. Selected implementations see only World, not any
of these private observations. Source: base/rational.jl:205-208. -/
structure RationalTypedFloatObservation
    (World Target Source S Promoted Converted Quotient F NotF : Type) where
  world : World
  calls : List RationalTypedFloatCall
  promotionArguments : Option (Target × Source)
  promoted : Option Promoted
  conversionArguments : List (Promoted × S)
  convertedValues : List Converted
  divisionArguments : Option (Converted × Converted)
  quotient : Option Quotient
  targetArguments : Option (Target × Quotient)
  targetResult : Option (TypeAssertion F NotF)
  targetWorld : Option World
  firstFailure : Option (ArrayError × World × Nat)

/-- Observe one actual selected action without imposing a law on it or
replaying it. The first failure and its completed call index are immutable.
Source: base/rational.jl:205-208. -/
def recordRationalTypedFloatCall
    {World Target Source S Promoted Converted Quotient F NotF A : Type}
    (call : RationalTypedFloatCall) (action : EStateM ArrayError World A)
    (remember : A → RationalTypedFloatObservation
        World Target Source S Promoted Converted Quotient F NotF →
      RationalTypedFloatObservation World Target Source S Promoted Converted Quotient F NotF) :
    EStateM ArrayError
      (RationalTypedFloatObservation World Target Source S Promoted Converted Quotient F NotF) A :=
  fun observed =>
    match action observed.world with
    | .ok value after => .ok value
        (remember value { observed with world := after, calls := observed.calls ++ [call] })
    | .error error after =>
        let first := match observed.firstFailure with
          | none => some (error, after, observed.calls.length + 1)
          | some earlier => some earlier
        .error error { observed with world := after, calls := observed.calls ++ [call], firstFailure := first }

/-- Record actual arguments before each selected call and its raw result
after success. Promotion is not replayed or replaced by a precomputed type.
Source: base/rational.jl:205-208. -/
def observeRationalTypedFloatCalls
    {World Target Source S Promoted Converted Quotient F NotF : Type}
    (ops : RationalTypedFloatOps (EStateM ArrayError World)
      Target Source S Promoted Converted Quotient F NotF) :
    RationalTypedFloatOps
      (EStateM ArrayError
        (RationalTypedFloatObservation World Target Source S Promoted Converted Quotient F NotF))
      Target Source S Promoted Converted Quotient F NotF where
  promoteType target source := fun observed =>
    recordRationalTypedFloatCall .promotion (ops.promoteType target source)
      (fun value state => { state with promoted := some value })
      { observed with promotionArguments := some (target, source) }
  convertPromoted promoted value := fun observed =>
    recordRationalTypedFloatCall .promotedConversion (ops.convertPromoted promoted value)
      (fun result state => { state with convertedValues := state.convertedValues ++ [result] })
      { observed with conversionArguments := observed.conversionArguments ++ [(promoted, value)] }
  divide numerator denominator := fun observed =>
    recordRationalTypedFloatCall .division (ops.divide numerator denominator)
      (fun value state => { state with quotient := some value })
      { observed with divisionArguments := some (numerator, denominator) }
  convertTarget target quotient := fun observed =>
    recordRationalTypedFloatCall .targetConversion (ops.convertTarget target quotient)
      (fun value state => { state with targetResult := some value, targetWorld := some state.world })
      { observed with targetArguments := some (target, quotient) }

/-- Independent counts and stage dependencies, without a complete
expected trace. Both promoted conversions follow promotion and precede
division; the target conversion follows that division.
Source: base/rational.jl:205-208. -/
def RationalTypedFloatOrder (calls : List RationalTypedFloatCall) : Prop :=
  calls.head? = some .promotion ∧ calls.count .promotion = 1 ∧
  calls.count .promotedConversion ≤ 2 ∧ calls.count .division ≤ 1 ∧
  calls.count .targetConversion ≤ 1 ∧
  (∀ before after, calls = before ++ (.promotedConversion :: after) →
    before.count .promotion = 1 ∧ before.count .division = 0 ∧
      before.count .targetConversion = 0) ∧
  (∀ before after, calls = before ++ (.division :: after) →
    before.count .promotedConversion = 2) ∧
  (∀ before after, calls = before ++ (.targetConversion :: after) →
    before.count .division = 1)

/-- Original type descriptors and stored fields retain their identities.
Both conversions receive the actual single promotion result, division
receives the two actual conversion results, and the final conversion uses
the original target with the actual quotient. No type-preservation or
numerical law is imposed on intermediate custom results.
Source: base/rational.jl:205-208. -/
def RationalTypedFloatArguments
    {World Target Source S Promoted Converted Quotient F NotF : Type}
    (target : Target) (source : Source) (x : Rational S)
    (observed : RationalTypedFloatObservation
      World Target Source S Promoted Converted Quotient F NotF) : Prop :=
  observed.promotionArguments = some (target, source) ∧
  observed.conversionArguments.length = observed.calls.count .promotedConversion ∧
  (observed.conversionArguments = [] ∨
    ∃ promoted, observed.promoted = some promoted ∧
      (observed.conversionArguments = [(promoted, x.num)] ∨
       observed.conversionArguments = [(promoted, x.num), (promoted, x.den)])) ∧
  (match observed.divisionArguments with
  | none => True
  | some (numerator, denominator) => observed.convertedValues = [numerator, denominator]) ∧
  (match observed.targetArguments with
  | none => True
  | some (seenTarget, quotient) => seenTarget = target ∧ observed.quotient = some quotient)

/-- A complete successful branch must include both promoted conversions,
division and the final target conversion. Source: base/rational.jl:205-208. -/
def RationalTypedFloatCompleted (calls : List RationalTypedFloatCall) : Prop :=
  calls.count .promotedConversion = 2 ∧ calls.count .division = 1 ∧
  calls.count .targetConversion = 1

/-- Promotion has first refusal, including all effects before its
selected exception. Source: base/rational.jl:205-208. -/
def RationalTypedFloatPromotionFailure : Prop :=
  ∀ (World Target Source S Promoted Converted Quotient F NotF : Type)
    (ops : RationalTypedFloatOps (EStateM ArrayError World)
      Target Source S Promoted Converted Quotient F NotF)
    (target : Target) (source : Source) (x : Rational S)
    (initial after : World) (error : ArrayError),
    ops.promoteType target source initial = .error error after →
    typedFloatRational ops target source x initial = .error error after

/-- All valid target/source descriptors, raw Rational fields, custom
dispatch implementations, intermediate/result carriers and worlds are
covered. A success retains the actual accepted target-conversion result
and world. A failure is either the first selected exception at its exact
call-prefix index, or the final ::T TypeError after a wrong-type target
conversion result. No intermediate assertion, silent conversion, lost
mutation, extra call after failure or substituted target is permitted.
This does not execute a second expected conversion algorithm or assume a
numeric, promotion or conversion correctness law.
Source: base/rational.jl:205-208;
doc/src/manual/conversion-and-promotion.md:101-127,203-240. -/
def RationalTypedFloatProvenance : Prop :=
  ∀ (World Target Source S Promoted Converted Quotient F NotF : Type)
    (ops : RationalTypedFloatOps (EStateM ArrayError World)
      Target Source S Promoted Converted Quotient F NotF)
    (target : Target) (source : Source) (x : Rational S) (initial : World),
    let observation : RationalTypedFloatObservation
        World Target Source S Promoted Converted Quotient F NotF := {
      world := initial, calls := [], promotionArguments := none, promoted := none, conversionArguments := [], convertedValues := [], divisionArguments := none, quotient := none, targetArguments := none, targetResult := none, targetWorld := none, firstFailure := none }
    match typedFloatRational (observeRationalTypedFloatCalls ops)
        target source x observation with
    | .ok result observed =>
        RationalTypedFloatOrder observed.calls ∧
        RationalTypedFloatArguments target source x observed ∧
        RationalTypedFloatCompleted observed.calls ∧
        observed.targetResult = some (.accepted result) ∧
        observed.targetWorld = some observed.world ∧ observed.firstFailure = none
    | .error error observed =>
        RationalTypedFloatOrder observed.calls ∧
        RationalTypedFloatArguments target source x observed ∧
        (match observed.firstFailure with
        | some (selectedError, after, index) =>
            error = selectedError ∧ observed.world = after ∧ observed.calls.length = index
        | none =>
            error = .showError .typeError ∧ RationalTypedFloatCompleted observed.calls ∧
              observed.targetWorld = some observed.world ∧
              ∃ wrong, observed.targetResult = some (.rejected wrong))

/-- Registered complete-domain promotion, ordered conversion, final type
assertion and result/error/world provenance. Source: base/rational.jl:205-208. -/
def RationalTypedFloatEffects : Prop :=
  RationalTypedFloatPromotionFailure ∧ RationalTypedFloatProvenance

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

/-- The first selected big call has first refusal, preserving its actual
error and mutated world before any denominator conversion or construction.
Source: base/rational.jl:226. -/
def RationalBigFirstFailure : Prop :=
  ∀ (Error World T B R : Type)
    (ops : RationalBigOps (EStateM Error World) T B R)
    (q : Rational T) (initial after : World) (error : Error),
    ops.big q.num initial = .error error after →
    bigRational ops q initial = .error error after

/-- Private observations of actual arguments, returned handles, final
result, worlds and the first selected error's call index. The counters are
mathematical observations, not a replacement runtime array or GMP store.
Selected callees receive only World. Source: base/rational.jl:226. -/
structure RationalBigObservation (Error World T B R : Type) where
  world : World
  bigCalls : Nat
  storageCalls : Nat
  bigArguments : List T
  bigResults : List B
  storageArguments : Option (B × B)
  bigCountAtStorage : Option Nat
  storedResult : Option R
  lastWorld : Option World
  firstFailure : Option (Error × World × Nat)

/-- Observe each real selected call once; the source itself still decides
when calls occur. No conversion, allocation or arithmetic behavior is
reimplemented or constrained by this observer.
Source: base/rational.jl:226. -/
def observeRationalBigCalls {Error World T B R : Type}
    (ops : RationalBigOps (EStateM Error World) T B R) :
    RationalBigOps
      (EStateM Error (RationalBigObservation Error World T B R)) T B R where
  big value := fun observed =>
    let entered := { observed with bigCalls := observed.bigCalls + 1, bigArguments := observed.bigArguments ++ [value] }
    match ops.big value observed.world with
    | .ok result after =>
        .ok result { entered with world := after, bigResults := observed.bigResults ++ [result], lastWorld := some after }
    | .error error after =>
        .error error { entered with world := after, lastWorld := some after, firstFailure := match observed.firstFailure with
            | none => some (error, after, observed.bigCalls + observed.storageCalls + 1)
            | some first => some first }
  unsafeRational numerator denominator := fun observed =>
    let entered := { observed with storageCalls := observed.storageCalls + 1, storageArguments := some (numerator, denominator), bigCountAtStorage := some observed.bigCalls }
    match ops.unsafeRational numerator denominator observed.world with
    | .ok result after =>
        .ok result { entered with world := after, storedResult := some result, lastWorld := some after }
    | .error error after =>
        .error error { entered with world := after, lastWorld := some after, firstFailure := match observed.firstFailure with
            | none => some (error, after, observed.bigCalls + observed.storageCalls + 1)
            | some first => some first }

/-- Independent bounded-call and argument/result dependency invariants.
The original numerator is first; any second conversion gets the original
denominator, including an aliased handle. Construction is possible only
after two conversions and receives their exact actual results in order.
No complete expected execution trace or BigInt arithmetic law is supplied.
Source: base/rational.jl:226,361,384. -/
def RationalBigObservationInvariant {Error World T B R : Type}
    (observed : RationalBigObservation Error World T B R) (q : Rational T) : Prop :=
  1 ≤ observed.bigCalls ∧ observed.bigCalls ≤ 2 ∧ observed.storageCalls ≤ 1 ∧
  observed.bigArguments.length = observed.bigCalls ∧
  observed.bigArguments.head? = some q.num ∧
  (observed.bigCalls = 2 → observed.bigArguments[1]? = some q.den) ∧
  observed.lastWorld = some observed.world ∧
  (observed.storageCalls = 1 → observed.bigCountAtStorage = some 2 ∧
    ∃ numerator denominator,
      observed.bigResults[0]? = some numerator ∧
      observed.bigResults[1]? = some denominator ∧
      observed.storageArguments = some (numerator, denominator))

/-- Every selected implementation, component/result carrier, error and
world is quantified. Successful big conversion forwards the actual final
selected constructor result after two big calls; any failure is the first
actual selected error with its exact final world and call index. Thus no
unrecorded normalization, fabricated error/result, rollback or later
selected call is compatible with this property. Arbitrary allocations,
type changes and aliases are retained without assuming callee laws.
Source: base/rational.jl:226; base/gmp.jl:475-492. -/
def RationalBigProvenance : Prop :=
  ∀ (Error World T B R : Type)
    (ops : RationalBigOps (EStateM Error World) T B R)
    (q : Rational T) (initial : World),
    let observation : RationalBigObservation Error World T B R := {
      world := initial, bigCalls := 0, storageCalls := 0, bigArguments := [], bigResults := [], storageArguments := none, bigCountAtStorage := none, storedResult := none, lastWorld := none, firstFailure := none }
    match bigRational (observeRationalBigCalls ops) q observation with
    | .ok result observed =>
        RationalBigObservationInvariant observed q ∧
        observed.bigCalls = 2 ∧ observed.storageCalls = 1 ∧
        observed.storedResult = some result ∧ observed.firstFailure = none
    | .error error observed =>
        RationalBigObservationInvariant observed q ∧
        ∃ index, observed.firstFailure = some (error, observed.world, index) ∧
          observed.bigCalls + observed.storageCalls = index

/-- Registered full represented-domain selected-error and private
argument/result/order/world provenance invariants. No concrete GMP
implementation, numerical correctness law or successful-run premise is
asserted. Source: base/rational.jl:226. -/
def RationalBigEffects : Prop :=
  RationalBigFirstFailure ∧ RationalBigProvenance

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

/-- Private observations of target identity, the complete original Complex
value, selected outcome and final world. Runtime component handles stay
inside the actual installed Complex/Rational representations; selected
code receives only World. Source: base/rational.jl:228. -/
structure BigComplexRationalObservation (Error World T R : Type) where
  world : World
  calls : Nat
  target : Option BigComplexRationalTarget
  argument : Option (JuliaLean.base.complex.Complex (Rational T))
  outcome : Option (Except Error R)
  afterCall : Option World

/-- Observe the actual target-constructor call without evaluating any
replacement conversion, component big operation or expected execution.
Both successful and exceptional outcomes record the same original target
and value received by the selected constructor.
Source: base/rational.jl:228. -/
def observeBigComplexRationalCall {Error World T R : Type}
    (ops : BigComplexRationalOps (EStateM Error World) T R) :
    BigComplexRationalOps
      (EStateM Error (BigComplexRationalObservation Error World T R)) T R where
  construct target z := fun observed =>
    let entered := { observed with calls := observed.calls + 1, target := some target, argument := some z }
    match ops.construct target z observed.world with
    | .ok result after =>
        .ok result { entered with world := after, outcome := some (.ok result), afterCall := some after }
    | .error error after =>
        .error error { entered with world := after, outcome := some (.error error), afterCall := some after }

/-- Independent exactly-once, descriptor, input-identity and world
invariants. No arithmetic, target-conversion or allocation law is assumed.
Source: base/rational.jl:228. -/
def BigComplexRationalObservationInvariant {Error World T R : Type}
    (observed : BigComplexRationalObservation Error World T R)
    (z : JuliaLean.base.complex.Complex (Rational T)) : Prop :=
  observed.calls = 1 ∧ observed.target = some .complexRationalBigInt ∧
  observed.argument = some z ∧ observed.afterCall = some observed.world

/-- Full represented-domain forwarding invariant over every Integer
component, selected target-constructor implementation, result/error carrier
and mutable world. The wrapper calls the distinct selected constructor
exactly once with its fixed target and original complete input, then
preserves its actual outcome and final world. The property detects wrong
targets, changed input values/handles, repeated calls, fabricated outcomes and
rolled-back effects without assuming any GMP or conversion correctness.
Source: base/rational.jl:228; base/gmp.jl:475-492. -/
def BigComplexRationalEffects : Prop :=
  ∀ (Error World T R : Type)
    (ops : BigComplexRationalOps (EStateM Error World) T R)
    (z : JuliaLean.base.complex.Complex (Rational T)) (initial : World),
    let observation : BigComplexRationalObservation Error World T R := {
      world := initial, calls := 0, target := none, argument := none, outcome := none, afterCall := none }
    match bigComplexRational (observeBigComplexRationalCall ops) z observation with
    | .ok result observed =>
        BigComplexRationalObservationInvariant observed z ∧
        observed.outcome = some (.ok result)
    | .error error observed =>
        BigComplexRationalObservationInvariant observed z ∧
        observed.outcome = some (.error error)

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational.Models2Group10

/-- Private observations of the actual selected promotion. Only world is
visible to the selected implementation; its arbitrary mutation cannot alter
the count, descriptor arguments or recorded outcome.
Source: base/rational.jl:232. -/
structure RationalFloatPromotionObservation
    (Error World IntegerType FloatType R : Type) where
  world : World
  calls : Nat
  arguments : Option (IntegerType × FloatType)
  returned : Option (R × World)
  failure : Option (Error × World × Nat)

/-- Execute the actual selected leaf and observe its arguments and outcome,
including effects on failure. Counts include throwing attempts.
Source: base/rational.jl:232. -/
def observeRationalFloatPromotion {Error World IntegerType FloatType R : Type}
    (ops : RationalFloatPromotionOps (EStateM Error World) IntegerType FloatType R) :
    RationalFloatPromotionOps
      (EStateM Error
        (RationalFloatPromotionObservation Error World IntegerType FloatType R))
      IntegerType FloatType R where
  promoteType componentType floatType := fun observed =>
    let index := observed.calls + 1
    match ops.promoteType componentType floatType observed.world with
    | .ok result after =>
        .ok result { observed with world := after, calls := index, arguments := some (componentType, floatType), returned := some (result, after) }
    | .error error after =>
        .error error { observed with world := after, calls := index, arguments := some (componentType, floatType), failure := match observed.failure with
            | none => some (error, after, index)
            | some first => some first }

/-- For all represented Integer/AbstractFloat descriptors, selected promotion
implementations, unrestricted result carriers, mutable worlds and error
types, the rational/float rule invokes promotion exactly once on the original
component T followed by the original float S. Success preserves its actual
result and world; failure preserves its first exception, failure world and
call index. There is no retry, wrapper construction or return-type check.

This independent argument, count and outcome-provenance contract assumes no
purity, success or promotion correctness law and never replays the callback
as an expected whole execution. R may include non-type custom results.
Source: base/rational.jl:232. -/
def RationalFloatPromotionEffects : Prop :=
  ∀ (Error World IntegerType FloatType R : Type)
    (ops : RationalFloatPromotionOps (EStateM Error World) IntegerType FloatType R)
    (componentType : IntegerType) (floatType : FloatType) (initial : World),
    let observation :
        RationalFloatPromotionObservation Error World IntegerType FloatType R := {
      world := initial, calls := 0, arguments := none, returned := none, failure := none }
    match promoteRationalFloatType (observeRationalFloatPromotion ops)
        componentType floatType observation with
    | .ok result observed =>
        observed.calls = 1 ∧ observed.arguments = some (componentType, floatType) ∧
        observed.returned = some (result, observed.world) ∧ observed.failure = none
    | .error error observed =>
        observed.calls = 1 ∧ observed.arguments = some (componentType, floatType) ∧
        observed.failure = some (error, observed.world, 1) ∧ observed.returned = none

end JuliaLean.Proofs.base.rational.Models2Group10
