import JuliaLean.Proofs.base.rational.RationalizeEffects

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

/-- A numerator-sign failure prevents oftype and preserves its exact
exception and completed state effects. Source: base/rational.jl:387. -/
def RationalSignFirstFailure : Prop :=
  ∀ (Error World S Signed R : Type)
    (ops : RationalSignOps (EStateM Error World) S Signed R)
    (x : Rational S) (initial after : World) (error : Error),
    ops.sign x.num initial = .error error after →
    signRational ops x initial = .error error after

/-- Private observations of original numerator, actual sign result,
original Rational passed to oftype, returned value and first exception.
Selected callees see only World. Source: base/rational.jl:387. -/
structure RationalSignObservation (Error World S Signed R : Type) where
  world : World
  signCalls : Nat
  oftypeCalls : Nat
  signArgument : Option S
  signResult : Option Signed
  oftypeArguments : Option (Rational S × Signed)
  signsAtOftype : Option Nat
  returned : Option R
  lastWorld : Option World
  firstFailure : Option (Error × World × Nat)

/-- Observe actual calls without replacing sign arithmetic, oftype's
selected implementation or the known fallback's isa/convert behavior.
Source: base/rational.jl:387. -/
def observeRationalSignCalls {Error World S Signed R : Type}
    (ops : RationalSignOps (EStateM Error World) S Signed R) :
    RationalSignOps
      (EStateM Error (RationalSignObservation Error World S Signed R)) S Signed R where
  sign value := fun observed =>
    let entered := { observed with signCalls := observed.signCalls + 1, signArgument := some value }
    match ops.sign value observed.world with
    | .ok result after =>
        .ok result { entered with world := after, signResult := some result, lastWorld := some after }
    | .error error after =>
        .error error { entered with world := after, lastWorld := some after, firstFailure := match observed.firstFailure with
            | none => some (error, after, observed.signCalls + observed.oftypeCalls + 1)
            | some first => some first }
  oftype original signed := fun observed =>
    let entered := { observed with oftypeCalls := observed.oftypeCalls + 1, oftypeArguments := some (original, signed), signsAtOftype := some observed.signCalls }
    match ops.oftype original signed observed.world with
    | .ok result after =>
        .ok result { entered with world := after, returned := some result, lastWorld := some after }
    | .error error after =>
        .error error { entered with world := after, lastWorld := some after, firstFailure := match observed.firstFailure with
            | none => some (error, after, observed.signCalls + observed.oftypeCalls + 1)
            | some first => some first }

/-- Independent argument/count and data-dependency invariants. Exactly
one sign call receives the original numerator; any oftype call follows it
and receives its actual result plus the entire original Rational, including
raw denominator and any aliased handles. Source: base/rational.jl:387. -/
def RationalSignObservationInvariant {Error World S Signed R : Type}
    (observed : RationalSignObservation Error World S Signed R) (x : Rational S) : Prop :=
  observed.signCalls = 1 ∧ observed.oftypeCalls ≤ 1 ∧
  observed.signArgument = some x.num ∧ observed.lastWorld = some observed.world ∧
  (observed.oftypeCalls = 1 → observed.signsAtOftype = some 1 ∧
    ∃ signed, observed.signResult = some signed ∧
      observed.oftypeArguments = some (x, signed))

/-- Full represented-domain sign provenance, over all raw Rational fields,
selected implementations and error/result/world carriers. Success is the
actual selected oftype result. Every failure is the first selected error
with its exact world and call index, excluding later calls and fabricated
local failures. No arithmetic, sign, conversion or purity law is assumed.
Source: base/rational.jl:387; base/essentials.jl:718. -/
def RationalSignProvenance : Prop :=
  ∀ (Error World S Signed R : Type)
    (ops : RationalSignOps (EStateM Error World) S Signed R)
    (x : Rational S) (initial : World),
    let observation : RationalSignObservation Error World S Signed R := {
      world := initial, signCalls := 0, oftypeCalls := 0, signArgument := none, signResult := none, oftypeArguments := none, signsAtOftype := none, returned := none, lastWorld := none, firstFailure := none }
    match signRational (observeRationalSignCalls ops) x observation with
    | .ok result observed =>
        RationalSignObservationInvariant observed x ∧ observed.oftypeCalls = 1 ∧
        observed.returned = some result ∧ observed.firstFailure = none
    | .error error observed =>
        RationalSignObservationInvariant observed x ∧
        ∃ index, observed.firstFailure = some (error, observed.world, index) ∧
          observed.signCalls + observed.oftypeCalls = index

/-- Registered independent selected-error and original-input/result/
order/world invariants for sign. Source: base/rational.jl:387. -/
def RationalSignEffects : Prop :=
  RationalSignFirstFailure ∧ RationalSignProvenance

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

/-- Actual native signbit binding, with an independent mathematical sign
predicate over every native type and raw Rational field pair. Infinities,
negative or zero denominators and unsafe non-normalized pairs are included.
Source: base/rational.jl:388; base/int.jl:183-184. -/
def RationalSignbitNative : Prop :=
  ∀ (t : IntTy) (x : Rat t),
    let ops : RationalSignbitOps Id (JInt t) Bool := {
      signbit := JuliaLean.base.int.signbit }
    signbitRational ops x = decide (x.num.val < 0)

/-- Private selected-call argument/outcome/world observations.
The selected implementation receives only the original World and actual
numerator value/handle. Source: base/rational.jl:388. -/
structure RationalSignbitObservation (Error World S R : Type) where
  world : World
  calls : Nat
  argument : Option S
  outcome : Option (Except Error R)
  afterCall : Option World

/-- Record the actual selected signbit call without inspecting or coercing
its result. Source: base/rational.jl:388. -/
def observeRationalSignbitCall {Error World S R : Type}
    (ops : RationalSignbitOps (EStateM Error World) S R) :
    RationalSignbitOps
      (EStateM Error (RationalSignbitObservation Error World S R)) S R where
  signbit value := fun observed =>
    let entered := { observed with calls := observed.calls + 1, argument := some value }
    match ops.signbit value observed.world with
    | .ok result after =>
        .ok result { entered with world := after, outcome := some (.ok result), afterCall := some after }
    | .error error after =>
        .error error { entered with world := after, outcome := some (.error error), afterCall := some after }

/-- The selected result or exception and world are retained without a
Bool restriction, for every raw Rational and implementation. Private
observations enforce exactly one call on the original numerator, detecting
wrong fields, repeated calls, fabricated results and lost effects.
Source: base/rational.jl:388. -/
def RationalSignbitProvenance : Prop :=
  ∀ (Error World S R : Type)
    (ops : RationalSignbitOps (EStateM Error World) S R)
    (x : Rational S) (initial : World),
    let observation : RationalSignbitObservation Error World S R := {
      world := initial, calls := 0, argument := none, outcome := none, afterCall := none }
    match signbitRational (observeRationalSignbitCall ops) x observation with
    | .ok result observed =>
        observed.calls = 1 ∧ observed.argument = some x.num ∧
        observed.outcome = some (.ok result) ∧ observed.afterCall = some observed.world
    | .error error observed =>
        observed.calls = 1 ∧ observed.argument = some x.num ∧
        observed.outcome = some (.error error) ∧ observed.afterCall = some observed.world

/-- Changing only the stored denominator cannot affect signbit's value,
exception or final world from the same initial world. Raw zero/negative
denominators and different aliased handles are included. This two-input
independence statement assumes no signbit correctness or purity law.
Source: base/rational.jl:388. -/
def RationalSignbitDenominatorIndependence : Prop :=
  ∀ (Error World S R : Type)
    (ops : RationalSignbitOps (EStateM Error World) S R)
    (numerator firstDenominator secondDenominator : S) (initial : World),
    signbitRational ops (⟨numerator, firstDenominator⟩ : Rational S) initial =
      signbitRational ops (⟨numerator, secondDenominator⟩ : Rational S) initial

/-- Registered independent arbitrary-dispatch provenance and denominator
independence for the complete signbit body. Source: base/rational.jl:388. -/
def RationalSignbitEffects : Prop :=
  RationalSignbitProvenance ∧ RationalSignbitDenominatorIndependence

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

/-- A selected checked_abs exception has first refusal and retains its
actual final world, without entering unsafe construction.
Source: base/rational.jl:390. -/
def RationalAbsFirstFailure : Prop :=
  ∀ (Error World S Absolute R : Type)
    (ops : RationalAbsOps (EStateM Error World) S Absolute R)
    (x : Rational S) (initial after : World) (error : Error),
    ops.checkedAbs x.num initial = .error error after →
    absRational ops x initial = .error error after

/-- Private observations of actual numerator conversion and selected
unsafe construction. Result/value handles remain arbitrary runtime
carriers and the selected implementations access only World.
Source: base/rational.jl:390. -/
structure RationalAbsObservation (Error World S Absolute R : Type) where
  world : World
  absoluteCalls : Nat
  storageCalls : Nat
  absoluteArgument : Option S
  absoluteResult : Option Absolute
  storageArguments : Option (Absolute × S)
  absolutesAtStorage : Option Nat
  returned : Option R
  lastWorld : Option World
  firstFailure : Option (Error × World × Nat)

/-- Observe each actual selected call once without implementing checked
arithmetic, assuming type preservation or replacing unsafe construction.
The immutable first-failure index catches calls attempted after an error.
Source: base/rational.jl:390. -/
def observeRationalAbsCalls {Error World S Absolute R : Type}
    (ops : RationalAbsOps (EStateM Error World) S Absolute R) :
    RationalAbsOps
      (EStateM Error (RationalAbsObservation Error World S Absolute R)) S Absolute R where
  checkedAbs value := fun observed =>
    let entered := { observed with absoluteCalls := observed.absoluteCalls + 1, absoluteArgument := some value }
    match ops.checkedAbs value observed.world with
    | .ok result after =>
        .ok result { entered with world := after, absoluteResult := some result, lastWorld := some after }
    | .error error after =>
        .error error { entered with world := after, lastWorld := some after, firstFailure := match observed.firstFailure with
            | none => some (error, after, observed.absoluteCalls + observed.storageCalls + 1)
            | some first => some first }
  unsafeRational numerator denominator := fun observed =>
    let entered := { observed with storageCalls := observed.storageCalls + 1, storageArguments := some (numerator, denominator), absolutesAtStorage := some observed.absoluteCalls }
    match ops.unsafeRational numerator denominator observed.world with
    | .ok result after =>
        .ok result { entered with world := after, returned := some result, lastWorld := some after }
    | .error error after =>
        .error error { entered with world := after, lastWorld := some after, firstFailure := match observed.firstFailure with
            | none => some (error, after, observed.absoluteCalls + observed.storageCalls + 1)
            | some first => some first }

/-- Independent bounded-call, original-input and result dependencies.
Exactly one checked_abs gets the original numerator. Any construction
occurs afterward and gets that call's actual result plus the unchanged
original denominator, including negative/zero values or aliased handles.
The final world is the last selected call's world.
Source: base/rational.jl:390. -/
def RationalAbsObservationInvariant {Error World S Absolute R : Type}
    (observed : RationalAbsObservation Error World S Absolute R) (x : Rational S) : Prop :=
  observed.absoluteCalls = 1 ∧ observed.storageCalls ≤ 1 ∧
  observed.absoluteArgument = some x.num ∧ observed.lastWorld = some observed.world ∧
  (observed.storageCalls = 1 → observed.absolutesAtStorage = some 1 ∧
    ∃ numerator, observed.absoluteResult = some numerator ∧
      observed.storageArguments = some (numerator, x.den))

/-- Full represented-domain raw-Rational provenance over all selected
checked_abs/unsafe-constructor implementations and result/error/world
carriers. Success is the actual final selected result. Failure is the
first actual selected exception with exact world and stopping call index.
No normalization, numerator/denominator arithmetic, type-preservation or
purity law is assumed for the selected callees.
Source: base/rational.jl:390. -/
def RationalAbsProvenance : Prop :=
  ∀ (Error World S Absolute R : Type)
    (ops : RationalAbsOps (EStateM Error World) S Absolute R)
    (x : Rational S) (initial : World),
    let observation : RationalAbsObservation Error World S Absolute R := {
      world := initial, absoluteCalls := 0, storageCalls := 0, absoluteArgument := none, absoluteResult := none, storageArguments := none, absolutesAtStorage := none, returned := none, lastWorld := none, firstFailure := none }
    match absRational (observeRationalAbsCalls ops) x observation with
    | .ok result observed =>
        RationalAbsObservationInvariant observed x ∧ observed.storageCalls = 1 ∧
        observed.returned = some result ∧ observed.firstFailure = none
    | .error error observed =>
        RationalAbsObservationInvariant observed x ∧
        ∃ index, observed.firstFailure = some (error, observed.world, index) ∧
          observed.absoluteCalls + observed.storageCalls = index

/-- Registered independent selected-error, raw-denominator and actual
argument/result/order/world invariants. Source: base/rational.jl:390. -/
def RationalAbsEffects : Prop :=
  RationalAbsFirstFailure ∧ RationalAbsProvenance

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational.Models2Group10

/-- Private observations for the Signed minimum composition. Selected
callees can mutate only World; target descriptors, actual values, entry
counts and first-failure provenance are retained separately.
Source: base/rational.jl:392. -/
structure RationalSignedMinimumObservation
    (Error World Target One Neg Zero R : Type) where
  world : World
  calls : Nat
  oneCalls : Nat
  negateCalls : Nat
  zeroCalls : Nat
  constructorCalls : Nat
  oneTarget : Option Target
  oneReturned : Option One
  negateArgument : Option One
  oneCountAtNegation : Option Nat
  negateReturned : Option Neg
  zeroTarget : Option Target
  countsAtZero : Option (Nat × Nat)
  zeroReturned : Option Zero
  constructorArguments : Option (Target × Neg × Zero)
  countsAtConstruction : Option (Nat × Nat × Nat)
  returned : Option (R × World)
  firstFailure : Option (Error × World × Nat)

/-- Observe a selected operation once without knowing the extrema body.
The exception's first actual index/world remains immutable.
Source: base/rational.jl:392. -/
def observeRationalSignedMinimumStep
    {Error World Target One Neg Zero R A : Type}
    (action : EStateM Error World A)
    (record : A → RationalSignedMinimumObservation Error World Target One Neg Zero R →
      RationalSignedMinimumObservation Error World Target One Neg Zero R) :
    EStateM Error
      (RationalSignedMinimumObservation Error World Target One Neg Zero R) A :=
  fun observed =>
    let index := observed.calls + 1
    match action observed.world with
    | .ok value after =>
        .ok value (record value { observed with world := after, calls := index })
    | .error error after =>
        .error error { observed with world := after, calls := index, firstFailure := match observed.firstFailure with
            | none => some (error, after, index)
            | some first => some first }

/-- Instrument only the calls actually entered, retaining original type
descriptors and the values/results each selected implementation sees.
Source: base/rational.jl:392. -/
def observeRationalSignedMinimum
    {Error World Target One Neg Zero R : Type}
    (ops : RationalSignedMinimumOps (EStateM Error World) Target One Neg Zero R) :
    RationalSignedMinimumOps
      (EStateM Error
        (RationalSignedMinimumObservation Error World Target One Neg Zero R))
      Target One Neg Zero R where
  one target := fun observed =>
    observeRationalSignedMinimumStep (ops.one target)
      (fun result after => { after with oneReturned := some result })
      { observed with oneCalls := observed.oneCalls + 1, oneTarget := some target }
  negate value := fun observed =>
    observeRationalSignedMinimumStep (ops.negate value)
      (fun result after => { after with negateReturned := some result })
      { observed with negateCalls := observed.negateCalls + 1, negateArgument := some value, oneCountAtNegation := some observed.oneCalls }
  zero target := fun observed =>
    observeRationalSignedMinimumStep (ops.zero target)
      (fun result after => { after with zeroReturned := some result })
      { observed with zeroCalls := observed.zeroCalls + 1, zeroTarget := some target, countsAtZero := some (observed.oneCalls, observed.negateCalls) }
  unsafeRational target numerator denominator := fun observed =>
    observeRationalSignedMinimumStep (ops.unsafeRational target numerator denominator)
      (fun result after => { after with returned := some (result, after.world) })
      { observed with constructorCalls := observed.constructorCalls + 1, constructorArguments := some (target, numerator, denominator), countsAtConstruction := some (observed.oneCalls, observed.negateCalls, observed.zeroCalls) }

/-- Independent call bounds, target identity, actual-result dependencies
and prerequisite counts. They exclude replacing one/zero by constants,
negating a different value, evaluating zero before negation, or constructing
with a changed target/value. No numeric property of the callees is assumed.
Source: base/rational.jl:392. -/
def RationalSignedMinimumProvenance
    {Error World Target One Neg Zero R : Type} (target : Target)
    (observed : RationalSignedMinimumObservation Error World Target One Neg Zero R) : Prop :=
  observed.calls = observed.oneCalls + observed.negateCalls +
    observed.zeroCalls + observed.constructorCalls ∧
  observed.oneCalls = 1 ∧ observed.oneTarget = some target ∧
  observed.negateCalls ≤ 1 ∧ observed.zeroCalls ≤ 1 ∧ observed.constructorCalls ≤ 1 ∧
  (match observed.oneReturned with
   | none => observed.negateCalls = 0 ∧ observed.negateArgument = none
   | some value => observed.negateCalls = 1 ∧ observed.negateArgument = some value ∧
       observed.oneCountAtNegation = some 1) ∧
  (match observed.negateReturned with
   | none => observed.zeroCalls = 0 ∧ observed.zeroTarget = none
   | some _ => observed.zeroCalls = 1 ∧ observed.zeroTarget = some target ∧
       observed.countsAtZero = some (1, 1)) ∧
  (match observed.zeroReturned with
   | none => observed.constructorCalls = 0 ∧ observed.constructorArguments = none
   | some denominator => observed.constructorCalls = 1 ∧
       observed.countsAtConstruction = some (1, 1, 1) ∧
       ∃ numerator, observed.negateReturned = some numerator ∧
         observed.constructorArguments = some (target, numerator, denominator))

/-- Full represented-domain Signed minimum invariant for arbitrary valid
Signed target descriptors, selected implementations, changing result types,
errors and worlds. Success is the actual final constructor result/world;
failure is the first selected exception/world and stops at its call index.
No native-only premise, normalized-infinity assumption, arithmetic law or
successful-callee hypothesis is imposed. Source: base/rational.jl:392. -/
def RationalSignedMinimumEffects : Prop :=
  ∀ (Error World Target One Neg Zero R : Type)
    (ops : RationalSignedMinimumOps (EStateM Error World) Target One Neg Zero R)
    (target : Target) (initial : World),
    let observation : RationalSignedMinimumObservation Error World Target One Neg Zero R := {
      world := initial, calls := 0, oneCalls := 0, negateCalls := 0, zeroCalls := 0, constructorCalls := 0, oneTarget := none, oneReturned := none, negateArgument := none, oneCountAtNegation := none, negateReturned := none, zeroTarget := none, countsAtZero := none, zeroReturned := none, constructorArguments := none, countsAtConstruction := none, returned := none, firstFailure := none }
    match rationalSignedMinimum (observeRationalSignedMinimum ops) target observation with
    | .ok result observed =>
        RationalSignedMinimumProvenance target observed ∧
        observed.constructorCalls = 1 ∧
        observed.returned = some (result, observed.world) ∧ observed.firstFailure = none
    | .error error observed =>
        RationalSignedMinimumProvenance target observed ∧ observed.returned = none ∧
        observed.firstFailure = some (error, observed.world, observed.calls)

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational.Models2Group10

/-- Private observations for a two-value extrema construction. First and
Second retain actual selected results without presuming numeric zero/one;
the same observation type serves the Integer minimum and maximum methods.
Source: base/rational.jl:393-394. -/
structure RationalExtremumPairObservation
    (Error World Target First Second R : Type) where
  world : World
  calls : Nat
  firstCalls : Nat
  secondCalls : Nat
  constructorCalls : Nat
  firstTarget : Option Target
  firstReturned : Option First
  secondTarget : Option Target
  firstCountAtSecond : Option Nat
  secondReturned : Option Second
  constructorArguments : Option (Target × First × Second)
  countsAtConstruction : Option (Nat × Nat)
  returned : Option (R × World)
  firstFailure : Option (Error × World × Nat)

/-- Instrument an actual selected operation, including a throwing attempt,
without knowing the surrounding minimum/maximum composition.
Source: base/rational.jl:393-394. -/
def observeRationalExtremumPairStep
    {Error World Target First Second R A : Type}
    (action : EStateM Error World A)
    (record : A → RationalExtremumPairObservation Error World Target First Second R →
      RationalExtremumPairObservation Error World Target First Second R) :
    EStateM Error
      (RationalExtremumPairObservation Error World Target First Second R) A :=
  fun observed =>
    let index := observed.calls + 1
    match action observed.world with
    | .ok value after =>
        .ok value (record value { observed with world := after, calls := index })
    | .error error after =>
        .error error { observed with world := after, calls := index, firstFailure := match observed.firstFailure with
            | none => some (error, after, index)
            | some first => some first }

/-- Independent bounds, original type-descriptor identity, source-order
prerequisites and actual-value dependencies. This inspects private evidence
without supplying or replaying an expected extrema implementation.
Source: base/rational.jl:393-394. -/
def RationalExtremumPairProvenance
    {Error World Target First Second R : Type} (target : Target)
    (observed : RationalExtremumPairObservation Error World Target First Second R) : Prop :=
  observed.calls = observed.firstCalls + observed.secondCalls + observed.constructorCalls ∧
  observed.firstCalls = 1 ∧ observed.firstTarget = some target ∧
  observed.secondCalls ≤ 1 ∧ observed.constructorCalls ≤ 1 ∧
  (match observed.firstReturned with
   | none => observed.secondCalls = 0 ∧ observed.secondTarget = none
   | some _ => observed.secondCalls = 1 ∧ observed.secondTarget = some target ∧
       observed.firstCountAtSecond = some 1) ∧
  (match observed.secondReturned with
   | none => observed.constructorCalls = 0 ∧ observed.constructorArguments = none
   | some second => observed.constructorCalls = 1 ∧
       observed.countsAtConstruction = some (1, 1) ∧
       ∃ first, observed.firstReturned = some first ∧
         observed.constructorArguments = some (target, first, second))

/-- Record selected zero, then one and typed unsafe construction. The
actual implementations can access only the real world, not these counts,
arguments, results or the immutable first-failure index.
Source: base/rational.jl:393. -/
def observeRationalIntegerMinimum {Error World Target Zero One R : Type}
    (ops : RationalIntegerMinimumOps (EStateM Error World) Target Zero One R) :
    RationalIntegerMinimumOps
      (EStateM Error (RationalExtremumPairObservation Error World Target Zero One R))
      Target Zero One R where
  zero target := fun observed =>
    observeRationalExtremumPairStep (ops.zero target)
      (fun result after => { after with firstReturned := some result })
      { observed with firstCalls := observed.firstCalls + 1, firstTarget := some target }
  one target := fun observed =>
    observeRationalExtremumPairStep (ops.one target)
      (fun result after => { after with secondReturned := some result })
      { observed with secondCalls := observed.secondCalls + 1, secondTarget := some target, firstCountAtSecond := some observed.firstCalls }
  unsafeRational target numerator denominator := fun observed =>
    observeRationalExtremumPairStep (ops.unsafeRational target numerator denominator)
      (fun result after => { after with returned := some (result, after.world) })
      { observed with constructorCalls := observed.constructorCalls + 1, constructorArguments := some (target, numerator, denominator), countsAtConstruction := some (observed.firstCalls, observed.secondCalls) }

/-- Every admitted Integer target, selected implementation, actual result
type, exception and mutable world is represented. The fallback minimum
retains zero-before-one ordering, the original descriptor, actual values
and final selected outcome/world, stopping at the first selected failure.
No unsigned/native-only restriction, numeric-zero promise, purity or
callee-correctness law is assumed. Source: base/rational.jl:393. -/
def RationalIntegerMinimumEffects : Prop :=
  ∀ (Error World Target Zero One R : Type)
    (ops : RationalIntegerMinimumOps (EStateM Error World) Target Zero One R)
    (target : Target) (initial : World),
    let observation : RationalExtremumPairObservation Error World Target Zero One R := {
      world := initial, calls := 0, firstCalls := 0, secondCalls := 0, constructorCalls := 0, firstTarget := none, firstReturned := none, secondTarget := none, firstCountAtSecond := none, secondReturned := none, constructorArguments := none, countsAtConstruction := none, returned := none, firstFailure := none }
    match rationalIntegerMinimum (observeRationalIntegerMinimum ops) target observation with
    | .ok result observed =>
        RationalExtremumPairProvenance target observed ∧
        observed.constructorCalls = 1 ∧
        observed.returned = some (result, observed.world) ∧ observed.firstFailure = none
    | .error error observed =>
        RationalExtremumPairProvenance target observed ∧ observed.returned = none ∧
        observed.firstFailure = some (error, observed.world, observed.calls)

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational.Models2Group10

/-- Record selected one, then zero and typed unsafe construction using the
shared private extrema observations. Source: base/rational.jl:394. -/
def observeRationalIntegerMaximum {Error World Target One Zero R : Type}
    (ops : RationalIntegerMaximumOps (EStateM Error World) Target One Zero R) :
    RationalIntegerMaximumOps
      (EStateM Error (RationalExtremumPairObservation Error World Target One Zero R))
      Target One Zero R where
  one target := fun observed =>
    observeRationalExtremumPairStep (ops.one target)
      (fun result after => { after with firstReturned := some result })
      { observed with firstCalls := observed.firstCalls + 1, firstTarget := some target }
  zero target := fun observed =>
    observeRationalExtremumPairStep (ops.zero target)
      (fun result after => { after with secondReturned := some result })
      { observed with secondCalls := observed.secondCalls + 1, secondTarget := some target, firstCountAtSecond := some observed.firstCalls }
  unsafeRational target numerator denominator := fun observed =>
    observeRationalExtremumPairStep (ops.unsafeRational target numerator denominator)
      (fun result after => { after with returned := some (result, after.world) })
      { observed with constructorCalls := observed.constructorCalls + 1, constructorArguments := some (target, numerator, denominator), countsAtConstruction := some (observed.firstCalls, observed.secondCalls) }

/-- Full represented-domain maximum provenance: selected one precedes zero,
both receive the original Integer type descriptor, and typed construction
gets their actual ordered values plus that same descriptor. Actual final
results/errors/worlds and first-error stopping indices are preserved.
No normalized-infinity, native-only, arithmetic, purity or successful-callee
premise is imposed; arbitrary changes of result type remain visible.
Source: base/rational.jl:394. -/
def RationalIntegerMaximumEffects : Prop :=
  ∀ (Error World Target One Zero R : Type)
    (ops : RationalIntegerMaximumOps (EStateM Error World) Target One Zero R)
    (target : Target) (initial : World),
    let observation : RationalExtremumPairObservation Error World Target One Zero R := {
      world := initial, calls := 0, firstCalls := 0, secondCalls := 0, constructorCalls := 0, firstTarget := none, firstReturned := none, secondTarget := none, firstCountAtSecond := none, secondReturned := none, constructorArguments := none, countsAtConstruction := none, returned := none, firstFailure := none }
    match rationalIntegerMaximum (observeRationalIntegerMaximum ops) target observation with
    | .ok result observed =>
        RationalExtremumPairProvenance target observed ∧
        observed.constructorCalls = 1 ∧
        observed.returned = some (result, observed.world) ∧ observed.firstFailure = none
    | .error error observed =>
        RationalExtremumPairProvenance target observed ∧ observed.returned = none ∧
        observed.firstFailure = some (error, observed.world, observed.calls)

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

/-- All raw pairs and selected equality implementations are admitted. One
call receives the stored denominator and actual Int64 one, preserving the
selected unrestricted result/error/world; no Boolean assertion is inserted.
The independent observer is shared with source383. Source: base/rational.jl:396. -/
def RationalIsIntegerProvenance : Prop :=
  ∀ (Error World T R : Type)
    (ops : RationalIsIntegerOps (EStateM Error World) T R)
    (x : Rational T) (initial : World),
    let observation : SingleSelectedObservation Error World (T × JInt .i64) R := {
      world := initial, calls := 0, argument := none, returned := none, firstFailure := none }
    let observedOps : RationalIsIntegerOps
        (EStateM Error (SingleSelectedObservation Error World (T × JInt .i64) R)) T R := {
      equal := fun a b =>
        observeSingleSelectedCall (fun pair : T × JInt .i64 => ops.equal pair.1 pair.2) (a, b) }
    match isintegerRational observedOps x observation with
    | .ok result observed =>
        SingleSelectedSuccess (x.den, JInt.lit .i64 1) result observed
    | .error error observed =>
        SingleSelectedFailure (x.den, JInt.lit .i64 1) error observed

/-- Changing only the stored numerator cannot affect the result, exception
or world. No equality purity law is assumed. Source: base/rational.jl:396. -/
def RationalIsIntegerNumeratorIndependent : Prop :=
  ∀ (Error World T R : Type)
    (ops : RationalIsIntegerOps (EStateM Error World) T R)
    (a b denominator : T) (initial : World),
    isintegerRational ops (⟨a, denominator⟩ : Rational T) initial =
      isintegerRational ops (⟨b, denominator⟩ : Rational T) initial

/-- Registered arbitrary-dispatch provenance and numerator-independence
invariants. Source: base/rational.jl:396. -/
def RationalIsIntegerEffects : Prop :=
  RationalIsIntegerProvenance ∧ RationalIsIntegerNumeratorIndependent

/-- For every native Integer width and raw pair, the stored denominator
alone determines the Boolean result. Unsafe 2/2 is not silently reduced.
Actual installed mixed integer equality is used with no correctness law.
Source: base/rational.jl:396; base/int.jl integer equality. -/
def RationalIsIntegerNative : Prop :=
  ∀ (t : IntTy) (x : Rat t),
    let ops : RationalIsIntegerOps (Except JlError) (JInt t) Bool := {
      equal := fun denominator one => pure (JuliaLean.base.int.eq denominator one) }
    isintegerRational ops x = .ok (decide (x.den.val = 1))

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

/-- Actual native component predicates and actual Bool &, specified by
independent mathematical positive powers of two. Every raw Rational pair
is included; no normalization, positivity or successful-run premise.
Source: base/rational.jl:397; base/intfuncs.jl:624; base/bool.jl:14. -/
def RationalPow2Native : Prop :=
  ∀ (t : IntTy) (x : Rat t),
    let ops : RationalPow2Ops Id (JInt t) Bool Bool := {
      ispow2 := JuliaLean.base.intfuncs.ispow2Bits, bitAnd := JuliaLean.base.bool.andBool }
    ispow2Rational ops x = true ↔
      ∃ numeratorPower denominatorPower : Nat,
        x.num.val = (2 : Int) ^ numeratorPower ∧
        x.den.val = (2 : Int) ^ denominatorPower

/-- A first selected predicate exception retains its exact error/world
before the denominator predicate or &. Source: base/rational.jl:397. -/
def RationalPow2FirstFailure : Prop :=
  ∀ (Error World S Predicate R : Type)
    (ops : RationalPow2Ops (EStateM Error World) S Predicate R)
    (x : Rational S) (initial after : World) (error : Error),
    ops.ispow2 x.num initial = .error error after →
    ispow2Rational ops x initial = .error error after

/-- The second predicate's error is observable for every actual first
result, including false or a non-Bool value. No truth-value condition or
predicate-correctness law may justify short-circuiting this eager &.
Source: base/rational.jl:397. -/
def RationalPow2EagerSecondFailure : Prop :=
  ∀ (Error World S Predicate R : Type)
    (ops : RationalPow2Ops (EStateM Error World) S Predicate R)
    (x : Rational S) (initial afterFirst afterSecond : World)
    (firstResult : Predicate) (error : Error),
    ops.ispow2 x.num initial = .ok firstResult afterFirst →
    ops.ispow2 x.den afterFirst = .error error afterSecond →
    ispow2Rational ops x initial = .error error afterSecond

/-- Private actual predicate arguments/results, & arguments/result and
first-error/world observations, inaccessible to selected implementations.
Source: base/rational.jl:397. -/
structure RationalPow2Observation (Error World S Predicate R : Type) where
  world : World
  predicateCalls : Nat
  andCalls : Nat
  arguments : List S
  predicateResults : List Predicate
  andArguments : Option (Predicate × Predicate)
  predicatesAtAnd : Option Nat
  returned : Option R
  lastWorld : Option World
  firstFailure : Option (Error × World × Nat)

/-- Observe actual selected calls without interpreting predicate values
as Boolean conditions or replacing the selected & implementation.
Source: base/rational.jl:397. -/
def observeRationalPow2Calls {Error World S Predicate R : Type}
    (ops : RationalPow2Ops (EStateM Error World) S Predicate R) :
    RationalPow2Ops
      (EStateM Error (RationalPow2Observation Error World S Predicate R)) S Predicate R where
  ispow2 value := fun observed =>
    let entered := { observed with predicateCalls := observed.predicateCalls + 1, arguments := observed.arguments ++ [value] }
    match ops.ispow2 value observed.world with
    | .ok result after =>
        .ok result { entered with world := after, predicateResults := observed.predicateResults ++ [result], lastWorld := some after }
    | .error error after =>
        .error error { entered with world := after, lastWorld := some after, firstFailure := match observed.firstFailure with
            | none => some (error, after, observed.predicateCalls + observed.andCalls + 1)
            | some first => some first }
  bitAnd numerator denominator := fun observed =>
    let entered := { observed with andCalls := observed.andCalls + 1, andArguments := some (numerator, denominator), predicatesAtAnd := some observed.predicateCalls }
    match ops.bitAnd numerator denominator observed.world with
    | .ok result after =>
        .ok result { entered with world := after, returned := some result, lastWorld := some after }
    | .error error after =>
        .error error { entered with world := after, lastWorld := some after, firstFailure := match observed.firstFailure with
            | none => some (error, after, observed.predicateCalls + observed.andCalls + 1)
            | some first => some first }

/-- Independent bounded counts, original-field order and actual-value
dependencies. Any & call follows two predicates and receives both actual
returned values in order. No expected full trace or truth table for custom
predicate/bitwise dispatch is provided. Source: base/rational.jl:397. -/
def RationalPow2ObservationInvariant {Error World S Predicate R : Type}
    (observed : RationalPow2Observation Error World S Predicate R) (x : Rational S) : Prop :=
  1 ≤ observed.predicateCalls ∧ observed.predicateCalls ≤ 2 ∧ observed.andCalls ≤ 1 ∧
  observed.arguments.length = observed.predicateCalls ∧
  observed.arguments.head? = some x.num ∧
  (observed.predicateCalls = 2 → observed.arguments[1]? = some x.den) ∧
  observed.lastWorld = some observed.world ∧
  (observed.andCalls = 1 → observed.predicatesAtAnd = some 2 ∧
    ∃ numerator denominator,
      observed.predicateResults[0]? = some numerator ∧
      observed.predicateResults[1]? = some denominator ∧
      observed.andArguments = some (numerator, denominator))

/-- Every successful run performs both eager predicates and & and retains
the actual selected final result/world. Every failure is the first actual
selected exception/world at its recorded call index: no fabricated Bool
TypeError or truth-value short circuit is admitted. All raw Rational
fields and selected implementations are quantified without laws.
Source: base/rational.jl:397. -/
def RationalPow2Provenance : Prop :=
  ∀ (Error World S Predicate R : Type)
    (ops : RationalPow2Ops (EStateM Error World) S Predicate R)
    (x : Rational S) (initial : World),
    let observation : RationalPow2Observation Error World S Predicate R := {
      world := initial, predicateCalls := 0, andCalls := 0, arguments := [], predicateResults := [], andArguments := none, predicatesAtAnd := none, returned := none, lastWorld := none, firstFailure := none }
    match ispow2Rational (observeRationalPow2Calls ops) x observation with
    | .ok result observed =>
        RationalPow2ObservationInvariant observed x ∧
        observed.predicateCalls = 2 ∧ observed.andCalls = 1 ∧
        observed.returned = some result ∧ observed.firstFailure = none
    | .error error observed =>
        RationalPow2ObservationInvariant observed x ∧
        ∃ index, observed.firstFailure = some (error, observed.world, index) ∧
          observed.predicateCalls + observed.andCalls = index

/-- Registered independent eager-evaluation, selected-error and actual
argument/result/order/world invariants. Source: base/rational.jl:397. -/
def RationalPow2Effects : Prop :=
  RationalPow2FirstFailure ∧ RationalPow2EagerSecondFailure ∧ RationalPow2Provenance

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

/-- Private observations for numerator-unary-operation/unsafe-constructor
compositions. The actual intermediate carrier need not equal the original
Integer carrier. Selected implementations receive only World.
Source: base/rational.jl:399-400. -/
structure RationalUnaryObservation (Error World S Unary R : Type) where
  world : World
  calls : Nat
  unaryCalls : Nat
  storageCalls : Nat
  unaryArgument : Option S
  unaryResult : Option Unary
  storageArguments : Option (Unary × S)
  unaryCountAtStorage : Option Nat
  returned : Option (R × World)
  firstFailure : Option (Error × World × Nat)

/-- Record one actual selected operation, preserving the first exception's
world and call index. This helper neither computes a unary result nor
knows which source method will use the observation.
Source: base/rational.jl:399-400. -/
def observeRationalUnaryStep {Error World S Unary R A : Type}
    (action : EStateM Error World A)
    (remember : A → RationalUnaryObservation Error World S Unary R →
      RationalUnaryObservation Error World S Unary R) :
    EStateM Error (RationalUnaryObservation Error World S Unary R) A :=
  fun observed =>
    let index := observed.calls + 1
    match action observed.world with
    | .ok result after =>
        .ok result (remember result { observed with world := after, calls := index })
    | .error error after =>
        .error error { observed with world := after, calls := index, firstFailure := match observed.firstFailure with
            | none => some (error, after, index)
            | some first => some first }

/-- Independent count, original-numerator, actual-result and unchanged-
denominator dependencies. Storage cannot precede the completed unary call;
its original denominator may be negative, zero or an aliased handle.
No numeric, type-preservation or normalization law is assumed.
Source: base/rational.jl:399-400. -/
def RationalUnaryObservationInvariant {Error World S Unary R : Type}
    (observed : RationalUnaryObservation Error World S Unary R) (x : Rational S) : Prop :=
  observed.calls = observed.unaryCalls + observed.storageCalls ∧
  observed.unaryCalls = 1 ∧ observed.storageCalls ≤ 1 ∧
  observed.unaryArgument = some x.num ∧
  (match observed.unaryResult with
  | none => observed.storageCalls = 0 ∧ observed.storageArguments = none
  | some numerator => observed.storageCalls = 1 ∧
      observed.unaryCountAtStorage = some 1 ∧
      observed.storageArguments = some (numerator, x.den))

/-- Instrument only the actual selected plus and unsafe-constructor
calls, retaining their original arguments and actual outcomes.
Source: base/rational.jl:399. -/
def observeRationalPlusCalls {Error World S Positive R : Type}
    (ops : RationalPlusOps (EStateM Error World) S Positive R) :
    RationalPlusOps
      (EStateM Error (RationalUnaryObservation Error World S Positive R)) S Positive R where
  plus value := fun observed =>
    observeRationalUnaryStep (ops.plus value)
      (fun result after => { after with unaryResult := some result })
      { observed with unaryCalls := observed.unaryCalls + 1, unaryArgument := some value }
  unsafeRational numerator denominator := fun observed =>
    observeRationalUnaryStep (ops.unsafeRational numerator denominator)
      (fun result after => { after with returned := some (result, after.world) })
      { observed with storageCalls := observed.storageCalls + 1, storageArguments := some (numerator, denominator), unaryCountAtStorage := some observed.unaryCalls }

/-- All raw Rational fields, selected numerator-plus/unsafe-constructor
implementations and result/error/world carriers are quantified. The source
must call unary plus even if a native instance would be identity; success
is the actual selected constructor outcome/world and failure stops at the
first actual error/world/index. Type changes and aliases remain visible.
Source: base/rational.jl:399; base/bool.jl:140. -/
def RationalPlusEffects : Prop :=
  ∀ (Error World S Positive R : Type)
    (ops : RationalPlusOps (EStateM Error World) S Positive R)
    (x : Rational S) (initial : World),
    let observation : RationalUnaryObservation Error World S Positive R := {
      world := initial, calls := 0, unaryCalls := 0, storageCalls := 0, unaryArgument := none, unaryResult := none, storageArguments := none, unaryCountAtStorage := none, returned := none, firstFailure := none }
    match plusRational (observeRationalPlusCalls ops) x observation with
    | .ok result observed =>
        RationalUnaryObservationInvariant observed x ∧ observed.storageCalls = 1 ∧
        observed.returned = some (result, observed.world) ∧ observed.firstFailure = none
    | .error error observed =>
        RationalUnaryObservationInvariant observed x ∧ observed.returned = none ∧
        observed.firstFailure = some (error, observed.world, observed.calls)

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

/-- Observe the actual selected numerator negation and unsafe-constructor
calls using private unary-operation observations. No native overflow rule
or same-component-type assumption is supplied.
Source: base/rational.jl:400. -/
def observeRationalNegateCalls {Error World S Negated R : Type}
    (ops : RationalNegateOps (EStateM Error World) S Negated R) :
    RationalNegateOps
      (EStateM Error (RationalUnaryObservation Error World S Negated R)) S Negated R where
  negate value := fun observed =>
    observeRationalUnaryStep (ops.negate value)
      (fun result after => { after with unaryResult := some result })
      { observed with unaryCalls := observed.unaryCalls + 1, unaryArgument := some value }
  unsafeRational numerator denominator := fun observed =>
    observeRationalUnaryStep (ops.unsafeRational numerator denominator)
      (fun result after => { after with returned := some (result, after.world) })
      { observed with storageCalls := observed.storageCalls + 1, storageArguments := some (numerator, denominator), unaryCountAtStorage := some observed.unaryCalls }

/-- Full represented-domain invariant for the generic Rational negation
body over all raw fields, selected operations and result/error/world
carriers. Actual numerator negation precedes construction with its actual
returned value and original denominator. The final selected result/world
or first selected exception/world/index is preserved. This does not state
a native BitSigned/Unsigned numerical contract for a different overload.
Source: base/rational.jl:400; base/bool.jl:142. -/
def RationalNegateEffects : Prop :=
  ∀ (Error World S Negated R : Type)
    (ops : RationalNegateOps (EStateM Error World) S Negated R)
    (x : Rational S) (initial : World),
    let observation : RationalUnaryObservation Error World S Negated R := {
      world := initial, calls := 0, unaryCalls := 0, storageCalls := 0, unaryArgument := none, unaryResult := none, storageArguments := none, unaryCountAtStorage := none, returned := none, firstFailure := none }
    match negateRational (observeRationalNegateCalls ops) x observation with
    | .ok result observed =>
        RationalUnaryObservationInvariant observed x ∧ observed.storageCalls = 1 ∧
        observed.returned = some (result, observed.world) ∧ observed.firstFailure = none
    | .error error observed =>
        RationalUnaryObservationInvariant observed x ∧ observed.returned = none ∧
        observed.firstFailure = some (error, observed.world, observed.calls)

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError)
open JuliaLean.base.abstractarray.Models1Group1 (TypeAssertion)

/-- Private observations retain the selected zero, actual inequality
arguments and raw tagged condition with its completed world. This makes
a selected error distinguishable from the later local condition/overflow
failure even when both use the same error class.
Source: base/rational.jl:408-411. -/
structure RationalUnsignedNegationObservation
    (World Target S Zero NotBool : Type) where
  world : World
  calls : Nat
  zeroCalls : Nat
  comparisonCalls : Nat
  zeroTarget : Option Target
  zeroReturned : Option Zero
  comparisonArguments : Option (S × Zero)
  zerosAtComparison : Option Nat
  comparisonReturned : Option (TypeAssertion Bool NotBool)
  comparisonWorld : Option World
  firstFailure : Option (ArrayError × World × Nat)

/-- Instrument one actual selected operation, preserving the immutable
first selected failure and its exact call index/world. This helper does
not know the condition branch or manufacture a condition result.
Source: base/rational.jl:408-411. -/
def observeRationalUnsignedNegationStep
    {World Target S Zero NotBool A : Type}
    (action : EStateM ArrayError World A)
    (record : A → RationalUnsignedNegationObservation World Target S Zero NotBool →
      RationalUnsignedNegationObservation World Target S Zero NotBool) :
    EStateM ArrayError
      (RationalUnsignedNegationObservation World Target S Zero NotBool) A :=
  fun observed =>
    let index := observed.calls + 1
    match action observed.world with
    | .ok value after =>
        .ok value (record value { observed with world := after, calls := index })
    | .error error after =>
        .error error { observed with world := after, calls := index, firstFailure := match observed.firstFailure with
            | none => some (error, after, index)
            | some first => some first }

/-- Observe selected zero and != without accessing their arithmetic,
altering their arguments/results or exposing private fields to the callees.
The condition tag is recorded before the source's Bool assertion.
Source: base/rational.jl:408-411. -/
def observeRationalUnsignedNegation {World Target S Zero NotBool : Type}
    (ops : RationalUnsignedNegationOps (EStateM ArrayError World)
      Target S Zero NotBool) :
    RationalUnsignedNegationOps
      (EStateM ArrayError
        (RationalUnsignedNegationObservation World Target S Zero NotBool))
      Target S Zero NotBool where
  zero target := fun observed =>
    observeRationalUnsignedNegationStep (ops.zero target)
      (fun result after => { after with zeroReturned := some result })
      { observed with zeroCalls := observed.zeroCalls + 1, zeroTarget := some target }
  notEqual numerator zero := fun observed =>
    observeRationalUnsignedNegationStep (ops.notEqual numerator zero)
      (fun result after => { after with comparisonReturned := some result, comparisonWorld := some after.world })
      { observed with comparisonCalls := observed.comparisonCalls + 1, comparisonArguments := some (numerator, zero), zerosAtComparison := some observed.zeroCalls }

/-- Independent original-target, original-numerator, count and actual
zero-result dependencies. A selected zero error prevents inequality;
otherwise inequality receives the returned value after that one call.
The raw denominator is unrestricted and unused by these callees.
Source: base/rational.jl:408-411. -/
def RationalUnsignedNegationProvenance {World Target S Zero NotBool : Type}
    (target : Target) (x : Rational S)
    (observed : RationalUnsignedNegationObservation World Target S Zero NotBool) : Prop :=
  observed.calls = observed.zeroCalls + observed.comparisonCalls ∧
  observed.zeroCalls = 1 ∧ observed.zeroTarget = some target ∧
  observed.comparisonCalls ≤ 1 ∧
  match observed.zeroReturned with
  | none => observed.comparisonCalls = 0 ∧ observed.comparisonArguments = none ∧
      observed.comparisonReturned = none
  | some zero => observed.comparisonCalls = 1 ∧
      observed.comparisonArguments = some (x.num, zero) ∧
      observed.zerosAtComparison = some 1

/-- All represented Unsigned types, raw Rational values, selected zero/!=
implementations and worlds are admitted. Success returns the exact original
Rational only after an actual false condition. A true condition raises the
fixed OverflowError; a non-Bool result raises TypeError after its selected
world effects. Any selected failure preserves its first exception/world/
index. No numerical inequality, zero, purity or success law is supplied.
Source: base/rational.jl:408-411,236. -/
def RationalUnsignedNegationEffects : Prop :=
  ∀ (World Target S Zero NotBool : Type)
    (ops : RationalUnsignedNegationOps (EStateM ArrayError World) Target S Zero NotBool)
    (target : Target) (x : Rational S) (initial : World),
    let observation : RationalUnsignedNegationObservation World Target S Zero NotBool := {
      world := initial, calls := 0, zeroCalls := 0, comparisonCalls := 0, zeroTarget := none, zeroReturned := none, comparisonArguments := none, zerosAtComparison := none, comparisonReturned := none, comparisonWorld := none, firstFailure := none }
    match negateUnsignedRational (observeRationalUnsignedNegation ops)
        target x observation with
    | .ok result observed =>
        RationalUnsignedNegationProvenance target x observed ∧ result = x ∧
        observed.comparisonReturned = some (.accepted false) ∧
        observed.comparisonWorld = some observed.world ∧ observed.firstFailure = none
    | .error error observed =>
        RationalUnsignedNegationProvenance target x observed ∧
        (observed.firstFailure = some (error, observed.world, observed.calls) ∨
          (observed.firstFailure = none ∧ observed.comparisonCalls = 1 ∧
            observed.comparisonWorld = some observed.world ∧
            match observed.comparisonReturned with
            | some (.accepted true) =>
                error = .julia (.overflowError "cannot negate unsigned number")
            | some (.rejected _) => error = .showError .typeError
            | _ => False))

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

/-- Observe actual selected wrapping unary minus and unsafe construction
using the private numerator-unary observations introduced for source399.
No ordinary-negation guard or fixed native wrap implementation is assumed.
Source: base/rational.jl:413. -/
def observeRationalWrappingNegation {Error World S Negated R : Type}
    (ops : RationalWrappingNegationOps (EStateM Error World) S Negated R) :
    RationalWrappingNegationOps
      (EStateM Error (RationalUnaryObservation Error World S Negated R)) S Negated R where
  wrappingNegate value := fun observed =>
    observeRationalUnaryStep (ops.wrappingNegate value)
      (fun result after => { after with unaryResult := some result })
      { observed with unaryCalls := observed.unaryCalls + 1, unaryArgument := some value }
  unsafeRational numerator denominator := fun observed =>
    observeRationalUnaryStep (ops.unsafeRational numerator denominator)
      (fun result after => { after with returned := some (result, after.world) })
      { observed with storageCalls := observed.storageCalls + 1, storageArguments := some (numerator, denominator), unaryCountAtStorage := some observed.unaryCalls }

/-- Full represented-domain wrapping-negation provenance over all raw
Integer component values, selected implementations and result/error/world
carriers. The actual changed numerator and original raw denominator reach
construction only after wrapping negation. Success preserves its actual
result/world; failure preserves the first selected exception/world/index.
No same-type, native-only, normalization, arithmetic or purity law is used.
Source: base/rational.jl:413; base/bool.jl:143. -/
def RationalWrappingNegationEffects : Prop :=
  ∀ (Error World S Negated R : Type)
    (ops : RationalWrappingNegationOps (EStateM Error World) S Negated R)
    (x : Rational S) (initial : World),
    let observation : RationalUnaryObservation Error World S Negated R := {
      world := initial, calls := 0, unaryCalls := 0, storageCalls := 0, unaryArgument := none, unaryResult := none, storageArguments := none, unaryCountAtStorage := none, returned := none, firstFailure := none }
    match wrappingNegateRational (observeRationalWrappingNegation ops) x observation with
    | .ok result observed =>
        RationalUnaryObservationInvariant observed x ∧ observed.storageCalls = 1 ∧
        observed.returned = some (result, observed.world) ∧ observed.firstFailure = none
    | .error error observed =>
        RationalUnaryObservationInvariant observed x ∧ observed.returned = none ∧
        observed.firstFailure = some (error, observed.world, observed.calls)

end JuliaLean.Proofs.base.rational.Models2Group10
