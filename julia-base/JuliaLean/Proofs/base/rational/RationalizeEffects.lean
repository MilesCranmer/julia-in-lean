import JuliaLean.Proofs.base.rational.ConversionEffects

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean
open JuliaLean.base.rational.Models2Group10

/-- Private observations of the actual typed scalar call. Keywords is the
original immutable bundle, including every value/handle and keyword name;
the selected callee receives only the underlying mutable World.
Source: base/rational.jl:321; doc/src/manual/functions.md:849-860. -/
structure RationalizeRealDefaultObservation (Error World X Keywords R : Type) where
  world : World
  calls : Nat
  arguments : Option (IntTy × X × Keywords)
  outcome : Option (Except Error R)
  afterCall : Option World

/-- Record exactly the selected call actually entered, without replacing
its keyword processing, tolerance behavior or arithmetic implementation.
Source: base/rational.jl:321. -/
def observeRationalizeRealDefaultCall {Error World X Keywords R : Type}
    (ops : RationalizeRealDefaultOps (EStateM Error World) X Keywords R) :
    RationalizeRealDefaultOps
      (EStateM Error (RationalizeRealDefaultObservation Error World X Keywords R))
      X Keywords R where
  rationalize target x keywords := fun observed =>
    let entered := { observed with calls := observed.calls + 1, arguments := some (target, x, keywords) }
    match ops.rationalize target x keywords observed.world with
    | .ok result after =>
        .ok result { entered with world := after, outcome := some (.ok result), afterCall := some after }
    | .error error after =>
        .error error { entered with world := after, outcome := some (.error error), afterCall := some after }

/-- Independent exactly-once, fixed-target, original-value/keyword and
world invariants. These observations detect dropped or altered keywords,
an incorrect default target, repeated calls and rolled-back effects.
Source: base/rational.jl:321. -/
def RationalizeRealDefaultObservationInvariant {Error World X Keywords R : Type}
    (observed : RationalizeRealDefaultObservation Error World X Keywords R)
    (x : X) (keywords : Keywords) : Prop :=
  observed.calls = 1 ∧ observed.arguments = some (.i64, x, keywords) ∧
  observed.afterCall = some observed.world

/-- Full represented-domain forwarding provenance over every Real input,
valid collected keyword bundle, selected typed scalar implementation and
result/error/world carrier. Both successful and exceptional outcomes are
the actual selected outcome with its exact final world. No numerical,
default-tolerance, supported-keyword or purity law is assumed for the
selected callee. Source: base/rational.jl:321;
doc/src/manual/functions.md:849-860. -/
def RationalizeRealDefaultEffects : Prop :=
  ∀ (Error World X Keywords R : Type)
    (ops : RationalizeRealDefaultOps (EStateM Error World) X Keywords R)
    (x : X) (keywords : Keywords) (initial : World),
    let observation : RationalizeRealDefaultObservation Error World X Keywords R := {
      world := initial, calls := 0, arguments := none, outcome := none, afterCall := none }
    match rationalizeRealDefault (observeRationalizeRealDefaultCall ops)
        x keywords observation with
    | .ok result observed =>
        RationalizeRealDefaultObservationInvariant observed x keywords ∧
        observed.outcome = some (.ok result)
    | .error error observed =>
        RationalizeRealDefaultObservationInvariant observed x keywords ∧
        observed.outcome = some (.error error)

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational.Models2Group10

/-- Real-component rationalization has first refusal on the original
target, component and complete keyword bundle, retaining its error/world.
Source: base/rational.jl:322. -/
def RationalizeComplexFirstFailure : Prop :=
  ∀ (Error World Target Component Keywords Converted R : Type)
    (ops : RationalizeComplexOps (EStateM Error World)
      Target Component Keywords Converted R)
    (target : Target) (z : JuliaLean.base.complex.Complex Component)
    (keywords : Keywords) (initial after : World) (error : Error),
    ops.rationalize target z.re keywords initial = .error error after →
    rationalizeComplexAs ops target z keywords initial = .error error after

/-- Private observations shared by typed/default complex rationalization.
The actual keyword bundles, value handles, scalar results and constructor
result are preserved; selected implementations cannot access these fields.
Source: base/rational.jl:322-323. -/
structure RationalizeComplexObservation
    (Error World Target Component Keywords Converted R : Type) where
  world : World
  scalarCalls : Nat
  constructorCalls : Nat
  scalarArguments : List (Target × Component × Keywords)
  scalarResults : List Converted
  constructorArguments : Option (Converted × Converted)
  scalarCountAtConstruction : Option Nat
  constructedResult : Option R
  lastWorld : Option World
  firstFailure : Option (Error × World × Nat)

/-- Observe each selected scalar call and final constructor once, keeping
its actual arguments, result and world. The first exception's immutable
call index distinguishes a genuine stop from extra calls with no visible
world mutation. No keyword/tolerance/arithmetic behavior is replayed.
Source: base/rational.jl:322-323. -/
def observeRationalizeComplexCalls
    {Error World Target Component Keywords Converted R : Type}
    (ops : RationalizeComplexOps (EStateM Error World)
      Target Component Keywords Converted R) :
    RationalizeComplexOps
      (EStateM Error
        (RationalizeComplexObservation Error World Target Component Keywords Converted R))
      Target Component Keywords Converted R where
  rationalize target component keywords := fun observed =>
    let entered := { observed with scalarCalls := observed.scalarCalls + 1, scalarArguments := observed.scalarArguments ++ [(target, component, keywords)] }
    match ops.rationalize target component keywords observed.world with
    | .ok result after =>
        .ok result { entered with world := after, scalarResults := observed.scalarResults ++ [result], lastWorld := some after }
    | .error error after =>
        .error error { entered with world := after, lastWorld := some after, firstFailure := match observed.firstFailure with
            | none => some (error, after, observed.scalarCalls + observed.constructorCalls + 1)
            | some first => some first }
  construct re im := fun observed =>
    let entered := { observed with constructorCalls := observed.constructorCalls + 1, constructorArguments := some (re, im), scalarCountAtConstruction := some observed.scalarCalls }
    match ops.construct re im observed.world with
    | .ok result after =>
        .ok result { entered with world := after, constructedResult := some result, lastWorld := some after }
    | .error error after =>
        .error error { entered with world := after, lastWorld := some after, firstFailure := match observed.firstFailure with
            | none => some (error, after, observed.scalarCalls + observed.constructorCalls + 1)
            | some first => some first }

/-- Independent call limits, original target/component/keyword identities
and result dependencies. A second scalar call uses the imaginary field and
the same complete keyword payload. Construction requires both scalar calls
and receives their actual returned values in order. The final world is the
last selected call's world. No full expected execution trace, numerical
rationalization law or successful-callee premise is provided.
Source: base/rational.jl:322-323; doc/src/manual/functions.md:849-860. -/
def RationalizeComplexObservationInvariant
    {Error World Target Component Keywords Converted R : Type}
    (observed : RationalizeComplexObservation
      Error World Target Component Keywords Converted R)
    (target : Target) (z : JuliaLean.base.complex.Complex Component)
    (keywords : Keywords) : Prop :=
  1 ≤ observed.scalarCalls ∧ observed.scalarCalls ≤ 2 ∧ observed.constructorCalls ≤ 1 ∧
  observed.scalarArguments.length = observed.scalarCalls ∧
  observed.scalarArguments.head? = some (target, z.re, keywords) ∧
  (observed.scalarCalls = 2 →
    observed.scalarArguments[1]? = some (target, z.im, keywords)) ∧
  observed.lastWorld = some observed.world ∧
  (observed.constructorCalls = 1 → observed.scalarCountAtConstruction = some 2 ∧
    ∃ re im, observed.scalarResults[0]? = some re ∧
      observed.scalarResults[1]? = some im ∧
      observed.constructorArguments = some (re, im))

/-- Full represented-domain provenance over every Integer target,
Complex Real component, collected keyword bundle and selected scalar/
constructor implementation. Success forwards the actual constructor result
after both scalar calls. Any error is the first actual selected exception,
with its world and stopping call index. Mutable component/keyword aliases
and type-changing returns remain represented without correctness laws.
Source: base/rational.jl:322; doc/src/manual/functions.md:849-860. -/
def RationalizeComplexProvenance : Prop :=
  ∀ (Error World Target Component Keywords Converted R : Type)
    (ops : RationalizeComplexOps (EStateM Error World)
      Target Component Keywords Converted R)
    (target : Target) (z : JuliaLean.base.complex.Complex Component)
    (keywords : Keywords) (initial : World),
    let observation : RationalizeComplexObservation
        Error World Target Component Keywords Converted R := {
      world := initial, scalarCalls := 0, constructorCalls := 0, scalarArguments := [], scalarResults := [], constructorArguments := none, scalarCountAtConstruction := none, constructedResult := none, lastWorld := none, firstFailure := none }
    match rationalizeComplexAs (observeRationalizeComplexCalls ops)
        target z keywords observation with
    | .ok result observed =>
        RationalizeComplexObservationInvariant observed target z keywords ∧
        observed.scalarCalls = 2 ∧ observed.constructorCalls = 1 ∧
        observed.constructedResult = some result ∧ observed.firstFailure = none
    | .error error observed =>
        RationalizeComplexObservationInvariant observed target z keywords ∧
        ∃ index, observed.firstFailure = some (error, observed.world, index) ∧
          observed.scalarCalls + observed.constructorCalls = index

/-- Registered independent selected-error and argument/result/keyword/
order/world invariants for typed complex rationalization. No native-only
restriction or scalar-calculation correctness law is assumed.
Source: base/rational.jl:322. -/
def RationalizeComplexEffects : Prop :=
  RationalizeComplexFirstFailure ∧ RationalizeComplexProvenance

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean
open JuliaLean.base.rational.Models2Group10

/-- The real-component call uses the fixed Int64 target and has first
refusal, retaining its selected exception and completed effects before
imaginary rationalization or construction. Source: base/rational.jl:323. -/
def RationalizeComplexDefaultFirstFailure : Prop :=
  ∀ (Error World Component Keywords Converted R : Type)
    (ops : RationalizeComplexOps (EStateM Error World)
      IntTy Component Keywords Converted R)
    (z : JuliaLean.base.complex.Complex Component)
    (keywords : Keywords) (initial after : World) (error : Error),
    ops.rationalize .i64 z.re keywords initial = .error error after →
    rationalizeComplexDefault ops z keywords initial = .error error after

/-- Full represented-domain default-target invariant over all Real
components, collected keyword bundles, selected scalar/constructor code
and result/error/world carriers. Independent observations require Int64
for both scalar calls, the original fields and complete keyword payload,
ordered actual scalar results and construction only afterward. Success
preserves the actual constructor result/world; failure preserves the first
selected error/world and stops at its observed call index. No scalar
rationalization law or native-only premise is assumed.
Source: base/rational.jl:323; doc/src/manual/functions.md:849-860. -/
def RationalizeComplexDefaultProvenance : Prop :=
  ∀ (Error World Component Keywords Converted R : Type)
    (ops : RationalizeComplexOps (EStateM Error World)
      IntTy Component Keywords Converted R)
    (z : JuliaLean.base.complex.Complex Component)
    (keywords : Keywords) (initial : World),
    let observation : RationalizeComplexObservation
        Error World IntTy Component Keywords Converted R := {
      world := initial, scalarCalls := 0, constructorCalls := 0, scalarArguments := [], scalarResults := [], constructorArguments := none, scalarCountAtConstruction := none, constructedResult := none, lastWorld := none, firstFailure := none }
    match rationalizeComplexDefault (observeRationalizeComplexCalls ops)
        z keywords observation with
    | .ok result observed =>
        RationalizeComplexObservationInvariant observed .i64 z keywords ∧
        observed.scalarCalls = 2 ∧ observed.constructorCalls = 1 ∧
        observed.constructedResult = some result ∧ observed.firstFailure = none
    | .error error observed =>
        RationalizeComplexObservationInvariant observed .i64 z keywords ∧
        ∃ index, observed.firstFailure = some (error, observed.world, index) ∧
          observed.scalarCalls + observed.constructorCalls = index

/-- Registered independent default-target, selected-error and private
keyword/argument/result/order/world invariants for the complete source
composition. Source: base/rational.jl:323. -/
def RationalizeComplexDefaultEffects : Prop :=
  RationalizeComplexDefaultFirstFailure ∧ RationalizeComplexDefaultProvenance

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

/-- Private observations for the typed tolerance/default entry. The selected
implementations can change only the real world, not these counters or data
provenance records. A failure's first exception/world/index is immutable.
Source: base/rational.jl:324. -/
structure RationalDefaultToleranceObservation (Error World Target S F Tol R : Type) where
  world : World
  calls : Nat
  floatCalls : Nat
  epsilonCalls : Nat
  rationalizeCalls : Nat
  floatArgument : Option (Rational S)
  floatReturned : Option F
  epsilonArgument : Option F
  epsilonReturned : Option Tol
  rationalizeArguments : Option (Target × Rational S × Tol)
  returned : Option (R × World)
  firstFailure : Option (Error × World × Nat)

/-- Observe an actual selected call, including a throwing attempt and the
mutated world it leaves. This helper does not know the default algorithm.
Source: base/rational.jl:324. -/
def observeRationalDefaultToleranceStep
    {Error World Target S F Tol R A : Type}
    (action : EStateM Error World A)
    (record : A → RationalDefaultToleranceObservation Error World Target S F Tol R →
      RationalDefaultToleranceObservation Error World Target S F Tol R) :
    EStateM Error
      (RationalDefaultToleranceObservation Error World Target S F Tol R) A :=
  fun observed =>
    let index := observed.calls + 1
    match action observed.world with
    | .ok value after =>
        .ok value (record value { observed with world := after, calls := index })
    | .error error after =>
        .error error { observed with world := after, calls := index, firstFailure := match observed.firstFailure with
            | none => some (error, after, index)
            | some first => some first }

/-- Instrument the three selected leaves without changing any value,
dispatch result or real-world effect. Actual inputs are recorded even if
that selected operation throws.
Source: base/rational.jl:324. -/
def observeRationalDefaultTolerance {Error World Target S F Tol R : Type}
    (ops : RationalDefaultToleranceOps (EStateM Error World) Target S F Tol R) :
    RationalDefaultToleranceOps
      (EStateM Error
        (RationalDefaultToleranceObservation Error World Target S F Tol R))
      Target S F Tol R where
  floatValue value := fun observed =>
    observeRationalDefaultToleranceStep (ops.floatValue value)
      (fun result after => { after with floatReturned := some result })
      { observed with floatCalls := observed.floatCalls + 1, floatArgument := some value }
  epsilon converted := fun observed =>
    observeRationalDefaultToleranceStep (ops.epsilon converted)
      (fun result after => { after with epsilonReturned := some result })
      { observed with epsilonCalls := observed.epsilonCalls + 1, epsilonArgument := some converted }
  rationalize target value tolerance := fun observed =>
    observeRationalDefaultToleranceStep (ops.rationalize target value tolerance)
      (fun result after => { after with returned := some (result, after.world) })
      { observed with rationalizeCalls := observed.rationalizeCalls + 1, rationalizeArguments := some (target, value, tolerance) }

/-- Independent demand and data-provenance constraints. A supplied tolerance
forbids both default operations. With no supplied tolerance, later calls
exist precisely when the preceding selected operation returned, and consume
its actual value. This inspects evidence only and never replays a callback.
Source: base/rational.jl:324; doc/src/manual/functions.md:828-830. -/
def RationalDefaultToleranceProvenance
    {Error World Target S F Tol R : Type}
    (target : Target) (value : Rational S) (tolerance : Option Tol)
    (observed : RationalDefaultToleranceObservation Error World Target S F Tol R) : Prop :=
  observed.calls = observed.floatCalls + observed.epsilonCalls + observed.rationalizeCalls ∧
  match tolerance with
  | some supplied =>
      observed.floatCalls = 0 ∧ observed.epsilonCalls = 0 ∧
      observed.floatArgument = none ∧ observed.floatReturned = none ∧
      observed.epsilonArgument = none ∧ observed.epsilonReturned = none ∧
      observed.rationalizeCalls = 1 ∧
      observed.rationalizeArguments = some (target, value, supplied)
  | none =>
      observed.floatCalls = 1 ∧ observed.floatArgument = some value ∧
      (match observed.floatReturned with
       | none => observed.epsilonCalls = 0 ∧ observed.epsilonArgument = none ∧
           observed.epsilonReturned = none
       | some converted => observed.epsilonCalls = 1 ∧
           observed.epsilonArgument = some converted) ∧
      (match observed.epsilonReturned with
       | none => observed.rationalizeCalls = 0 ∧ observed.rationalizeArguments = none
       | some selected => observed.rationalizeCalls = 1 ∧
           observed.rationalizeArguments = some (target, value, selected))

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

/-- Private observations inaccessible to selected implementations; world
alone is exposed to the actual call. Source: base/rational.jl:325. -/
structure RationalizeRationalKeywordsObservation
    (Error World ComponentType S Keywords R : Type) where
  world : World
  calls : Nat
  arguments : Option (ComponentType × Rational S × Keywords)
  returned : Option (R × World)
  firstFailure : Option (Error × World × Nat)

/-- Record actual selected arguments and outcomes without substituting
an expected call result or exposing ghost state to user dispatch.
Source: base/rational.jl:325. -/
def observeRationalizeRationalKeywords
    {Error World ComponentType S Keywords R : Type}
    (ops : RationalizeRationalKeywordsOps (EStateM Error World)
      ComponentType S Keywords R) :
    RationalizeRationalKeywordsOps
      (EStateM Error
        (RationalizeRationalKeywordsObservation Error World ComponentType S Keywords R))
      ComponentType S Keywords R where
  rationalize target value keywords := fun observed =>
    let index := observed.calls + 1
    let entered := { observed with calls := index, arguments := some (target, value, keywords) }
    match ops.rationalize target value keywords observed.world with
    | .ok result after =>
        .ok result { entered with world := after, returned := some (result, after) }
    | .error error after =>
        .error error { entered with world := after, firstFailure := match observed.firstFailure with
            | none => some (error, after, index)
            | some earlier => some earlier }

/-- For all represented Integer component descriptors, raw Rational values,
collected keyword bundles, selected implementations and mutable worlds,
exactly one call receives the original type argument, Rational fields and
keywords. Its actual success value/world or first exception/world/index is
retained. Private count, argument and outcome invariants rule out identity
shortcuts, ignored keywords, inferred targets, repeated calls and rollback,
without asserting a numerical rationalization law or replaying an expected
full execution. Source: base/rational.jl:325;
doc/src/manual/functions.md:849-860. -/
def RationalizeRationalKeywordsEffects : Prop :=
  ∀ (Error World ComponentType S Keywords R : Type)
    (ops : RationalizeRationalKeywordsOps (EStateM Error World)
      ComponentType S Keywords R)
    (componentType : ComponentType) (x : Rational S)
    (keywords : Keywords) (initial : World),
    let observation :
        RationalizeRationalKeywordsObservation Error World ComponentType S Keywords R := {
      world := initial, calls := 0, arguments := none, returned := none, firstFailure := none }
    match rationalizeRationalKeywords (observeRationalizeRationalKeywords ops)
        componentType x keywords observation with
    | .ok result observed =>
        observed.calls = 1 ∧
        observed.arguments = some (componentType, x, keywords) ∧
        observed.returned = some (result, observed.world) ∧
        observed.firstFailure = none
    | .error error observed =>
        observed.calls = 1 ∧
        observed.arguments = some (componentType, x, keywords) ∧
        observed.firstFailure = some (error, observed.world, 1) ∧
        observed.returned = none

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean
open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError)
open JuliaLean.base.abstractarray.Models1Group1 (TypeAssertion)

/-- Private call identities, not values exposed to the selected implementations.
Source: base/rational.jl:326-333. -/
inductive RationalToleranceStage where
  | negative
  | hasMaximum
  | logicalNot
  | minimum
  | maximum
  | lowerBound
  | upperBound
  | constructor
  | floating
  | finite
  | epsilon
  | half
  | enough
  | approximate
  deriving DecidableEq, BEq, Repr

/-- Private provenance and first-failure evidence. Only world is passed to
selected callees; all other data is observer-owned. Actual target descriptors
retain identity and custom metadata independently of the nominal projection.
Source: base/rational.jl:326-333. -/
structure RationalToleranceObservation (World Target S Tol H Min Max F Epsilon Half NotBool R : Type) where
  world : World
  trace : List RationalToleranceStage
  targets : List Target
  values : List (Rational S)
  tolerances : List Tol
  zeroArguments : List (JInt .i64)
  twoArguments : List (JInt .i64)
  lastHasMaximum : Option H
  notUses : List (Option H × H)
  lastMinimum : Option Min
  minimumUses : List (Option Min × Min)
  lastMaximum : Option Max
  maximumUses : List (Option Max × Max)
  lastFloat : Option F
  floatUses : List (Option F × F)
  lastEpsilon : Option Epsilon
  epsilonUses : List (Option Epsilon × Epsilon)
  lastHalf : Option Half
  halfUses : List (Option Half × Half)
  lowerComponents : List S
  upperComponents : List S
  negativeResult : Option Bool
  noMaximumResult : Option Bool
  lowerResult : Option Bool
  upperResults : List Bool
  finiteResult : Option Bool
  enoughResult : Option Bool
  completed : Option (R × World × Nat)
  completion : Option Bool
  firstFailure : Option (ArrayError × World × Nat)
  firstRejected : Option (World × Nat)

/-- Observe an actual selected operation and preserve its effects on both
outcomes. Throwing attempts count, and the first exception is immutable.
Source: base/rational.jl:326-333. -/
def observeRationalToleranceStep {World Target S Tol H Min Max F Epsilon Half NotBool R A : Type}
    (stage : RationalToleranceStage) (action : EStateM ArrayError World A)
    (record : A → RationalToleranceObservation World Target S Tol H Min Max F Epsilon Half NotBool R →
      RationalToleranceObservation World Target S Tol H Min Max F Epsilon Half NotBool R) :
    EStateM ArrayError (RationalToleranceObservation World Target S Tol H Min Max F Epsilon Half NotBool R) A :=
  fun observed =>
    let trace := observed.trace ++ [stage]
    match action observed.world with
    | .ok value after =>
        .ok value (record value { observed with world := after, trace := trace })
    | .error error after =>
        .error error { observed with world := after, trace := trace, firstFailure := match observed.firstFailure with
            | none => some (error, after, trace.length)
            | some first => some first }

/-- Record a successful predicate's Bool payload or the first rejected
condition and its exact world/index, without asserting it inside the observer.
The source model remains responsible for the actual Bool assertion.
Source: base/rational.jl:326-333. -/
def observeRationalToleranceGuard {World Target S Tol H Min Max F Epsilon Half NotBool R : Type}
    (record : Bool → RationalToleranceObservation World Target S Tol H Min Max F Epsilon Half NotBool R →
      RationalToleranceObservation World Target S Tol H Min Max F Epsilon Half NotBool R)
    (value : TypeAssertion Bool NotBool)
    (observed : RationalToleranceObservation World Target S Tol H Min Max F Epsilon Half NotBool R) :
    RationalToleranceObservation World Target S Tol H Min Max F Epsilon Half NotBool R :=
  match value with
  | .accepted flag => record flag observed
  | .rejected _ =>
      { observed with firstRejected := match observed.firstRejected with
          | none => some (observed.world, observed.trace.length)
          | some first => some first }

/-- Instrument actual selected arguments/results; do not replay operations.
Value links compare later operands with the private most recent actual return.
Source: base/rational.jl:326-333. -/
def observeRationalTolerance {World Target S Tol H Min Max F Epsilon Half NotBool R : Type}
    (ops : RationalToleranceOps (EStateM ArrayError World)
      Target S Tol H Min Max F Epsilon Half NotBool R) :
    RationalToleranceOps
      (EStateM ArrayError (RationalToleranceObservation World Target S Tol H Min Max F Epsilon Half NotBool R))
      Target S Tol H Min Max F Epsilon Half NotBool R where
  lessThanZero value zero := fun observed =>
    observeRationalToleranceStep .negative (ops.lessThanZero value zero)
      (observeRationalToleranceGuard (fun flag after => { after with negativeResult := some flag }))
      { observed with values := observed.values ++ [value], zeroArguments := observed.zeroArguments ++ [zero] }
  hasTypeMax target := fun observed =>
    observeRationalToleranceStep .hasMaximum (ops.hasTypeMax target)
      (fun result after => { after with lastHasMaximum := some result })
      { observed with targets := observed.targets ++ [target] }
  logicalNot value := fun observed =>
    observeRationalToleranceStep .logicalNot (ops.logicalNot value)
      (observeRationalToleranceGuard (fun flag after => { after with noMaximumResult := some flag }))
      { observed with notUses := observed.notUses ++ [(observed.lastHasMaximum, value)] }
  minimum target := fun observed =>
    observeRationalToleranceStep .minimum (ops.minimum target)
      (fun result after => { after with lastMinimum := some result })
      { observed with targets := observed.targets ++ [target] }
  maximum target := fun observed =>
    observeRationalToleranceStep .maximum (ops.maximum target)
      (fun result after => { after with lastMaximum := some result })
      { observed with targets := observed.targets ++ [target] }
  lowerBound minimum component := fun observed =>
    observeRationalToleranceStep .lowerBound (ops.lowerBound minimum component)
      (observeRationalToleranceGuard (fun flag after => { after with lowerResult := some flag }))
      { observed with minimumUses := observed.minimumUses ++ [(observed.lastMinimum, minimum)], lowerComponents := observed.lowerComponents ++ [component] }
  upperBound component maximum := fun observed =>
    observeRationalToleranceStep .upperBound (ops.upperBound component maximum)
      (observeRationalToleranceGuard (fun flag after => { after with upperResults := after.upperResults ++ [flag] }))
      { observed with maximumUses := observed.maximumUses ++ [(observed.lastMaximum, maximum)], upperComponents := observed.upperComponents ++ [component] }
  constructTyped target value := fun observed =>
    observeRationalToleranceStep .constructor (ops.constructTyped target value)
      (fun result after => { after with completed := some (result, after.world, after.trace.length), completion := some true })
      { observed with targets := observed.targets ++ [target], values := observed.values ++ [value] }
  floatValue value := fun observed =>
    observeRationalToleranceStep .floating (ops.floatValue value)
      (fun result after => { after with lastFloat := some result })
      { observed with values := observed.values ++ [value] }
  isFinite value := fun observed =>
    observeRationalToleranceStep .finite (ops.isFinite value)
      (observeRationalToleranceGuard (fun flag after => { after with finiteResult := some flag }))
      { observed with floatUses := observed.floatUses ++ [(observed.lastFloat, value)] }
  epsilon value := fun observed =>
    observeRationalToleranceStep .epsilon (ops.epsilon value)
      (fun result after => { after with lastEpsilon := some result })
      { observed with floatUses := observed.floatUses ++ [(observed.lastFloat, value)] }
  divideByTwo epsilon two := fun observed =>
    observeRationalToleranceStep .half (ops.divideByTwo epsilon two)
      (fun result after => { after with lastHalf := some result })
      { observed with epsilonUses := observed.epsilonUses ++ [(observed.lastEpsilon, epsilon)], twoArguments := observed.twoArguments ++ [two] }
  enoughTolerance tolerance half := fun observed =>
    observeRationalToleranceStep .enough (ops.enoughTolerance tolerance half)
      (observeRationalToleranceGuard (fun flag after => { after with enoughResult := some flag }))
      { observed with tolerances := observed.tolerances ++ [tolerance], halfUses := observed.halfUses ++ [(observed.lastHalf, half)] }
  rationalizeFloat target value tolerance := fun observed =>
    observeRationalToleranceStep .approximate (ops.rationalizeFloat target value tolerance)
      (fun result after => { after with completed := some (result, after.world, after.trace.length), completion := some false })
      { observed with targets := observed.targets ++ [target], tolerances := observed.tolerances ++ [tolerance], floatUses := observed.floatUses ++ [(observed.lastFloat, value)] }

/-- Source call budgets, including attempts that throw. These exclude retries
and duplicate evaluations beyond the explicitly repeated source calls.
Source: base/rational.jl:326-333. -/
def RationalToleranceCallBudget : RationalToleranceStage → Nat
  | .maximum | .upperBound => 2
  | .floating => 3
  | _ => 1

/-- Independent demand, literal and argument/result provenance invariants.
All equalities compare observed operands with original input or an actual
preceding return; no callback execution is used as expected output.
Source: base/rational.jl:326-333. -/
def RationalToleranceProvenance {World Target S Tol H Min Max F Epsilon Half NotBool R : Type}
    (target : IntegerTargetView Target) (value : Rational S) (tolerance : Tol)
    (observed : RationalToleranceObservation World Target S Tol H Min Max F Epsilon Half NotBool R) : Prop :=
  (∀ stage, observed.trace.count stage ≤ RationalToleranceCallBudget stage) ∧
  (∀ item ∈ observed.targets, item = target.original) ∧
  (∀ item ∈ observed.values, item = value) ∧
  (∀ item ∈ observed.tolerances, item = tolerance) ∧
  (∀ item ∈ observed.zeroArguments, item = JInt.lit .i64 0) ∧
  (∀ item ∈ observed.twoArguments, item = JInt.lit .i64 2) ∧
  (∀ item ∈ observed.notUses, item.1 = some item.2) ∧
  (∀ item ∈ observed.minimumUses, item.1 = some item.2) ∧
  (∀ item ∈ observed.maximumUses, item.1 = some item.2) ∧
  (∀ item ∈ observed.floatUses, item.1 = some item.2) ∧
  (∀ item ∈ observed.epsilonUses, item.1 = some item.2) ∧
  (∀ item ∈ observed.halfUses, item.1 = some item.2) ∧
  (∀ item ∈ observed.lowerComponents, item = value.num) ∧
  (∃ tail, observed.upperComponents ++ tail = [value.num, value.den]) ∧
  (integerTargetUnsignedProjection [] target.nominalProjection = false →
    observed.trace.count .negative = 0) ∧
  (integerTargetUnsignedProjection [] target.nominalProjection = true →
    observed.trace.head? = some .negative) ∧
  (observed.noMaximumResult = some true →
    observed.trace.count .minimum = 0 ∧ observed.trace.count .maximum = 0 ∧
    observed.trace.count .lowerBound = 0 ∧ observed.trace.count .upperBound = 0) ∧
  (observed.lowerResult = some false → observed.trace.count .maximum = 0 ∧
    observed.trace.count .upperBound = 0) ∧
  (observed.upperResults.head? = some false → observed.trace.count .maximum = 1 ∧
    observed.trace.count .upperBound = 1) ∧
  (observed.trace.count .constructor > 0 →
    observed.trace.count .floating = 0 ∧ observed.trace.count .approximate = 0 ∧
    (observed.noMaximumResult = some true ∨
      (observed.noMaximumResult = some false ∧ observed.lowerResult = some true ∧
        observed.upperResults = [true, true]))) ∧
  (observed.trace.count .floating > 0 →
    observed.noMaximumResult = some false ∧
    (observed.lowerResult = some false ∨ observed.upperResults = [false] ∨
      observed.upperResults = [true, false])) ∧
  (observed.finiteResult = some false → observed.trace.count .floating = 1 ∧
    observed.trace.count .epsilon = 0 ∧ observed.trace.count .half = 0 ∧
    observed.trace.count .enough = 0 ∧ observed.trace.count .approximate = 0) ∧
  (observed.enoughResult = some false → observed.trace.count .floating = 2 ∧
    observed.trace.count .approximate = 0) ∧
  (observed.trace.count .approximate > 0 → observed.finiteResult = some true ∧
    observed.enoughResult = some true ∧ observed.trace.count .floating = 3 ∧
    observed.trace.count .epsilon = 1 ∧ observed.trace.count .half = 1 ∧
    observed.trace.count .constructor = 0)

/-- Independent classification checks for the concrete Core specialization.
Every native signed/unsigned width follows its declared boot hierarchy; Bool,
Signed and Integer are not Unsigned. All custom datatype parameters are
irrelevant when the actual nominal parent is the parameterless Unsigned.
Finally a free variable is not silently replaced by its upper bound, while
the same identity bound by a left UnionAll is universally constrained there.
The custom datatype occurrence keeps the binder invariantly present.

These facts do not use the classifier to calculate their expected answer.
They reject constant flags, native sign mistakes, free-variable upper-bound
shortcuts and ignored binder environments. The separate effects contract
still quantifies over the full declared target and selected-callee domain.
Source: base/boot.jl:263-289; src/subtype.c:1250-1258,1271-1320,1901-2121;
base/rational.jl:327. -/
def IntegerTargetUnsignedClassification : Prop :=
  (∀ type : IntTy,
    integerTargetUnsignedProjection []
      (JuliaLean.base.promotion.primitivePType (.int type)) = !type.signed) ∧
  integerTargetUnsignedProjection []
    (JuliaLean.base.promotion.primitivePType .bool) = false ∧
  integerTargetUnsignedProjection [] JuliaLean.base.promotion.pPromotionSigned = false ∧
  integerTargetUnsignedProjection [] JuliaLean.base.promotion.pPromotionInteger = false ∧
  integerTargetUnsignedProjection [] JuliaLean.base.promotion.pPromotionUnsigned = true ∧
  (∀ (name : JuliaLean.base.promotion.TypeName) (wrapper : String)
      (parameters : List JuliaLean.base.promotion.PType),
    integerTargetUnsignedProjection []
      (.data name wrapper parameters (some JuliaLean.base.promotion.pPromotionUnsigned)) = true) ∧
  (∀ (id : Nat),
    let typeVariableValue : JuliaLean.base.promotion.PType :=
      .typeVar id JuliaLean.base.promotion.pPromotionUnsigned
    let custom : JuliaLean.base.promotion.PType :=
      .data ⟨"Models2Group10", "UserUnsigned"⟩ "UserUnsigned" [typeVariableValue]
        (some JuliaLean.base.promotion.pPromotionUnsigned)
    integerTargetUnsignedProjection [] (.union typeVariableValue custom) = false ∧
    integerTargetUnsignedProjection [] (.unionAll typeVariableValue (.union typeVariableValue custom)) = true)

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational.Models2Group10

/-- Private constructor observations inaccessible to the selected callee.
The original Integer may be a mutable handle; all mutations remain in the
underlying World and the actual argument value/handle is recorded intact.
Source: base/rational.jl:334. -/
structure RationalizeIntegerDefaultObservation (Error World X R : Type) where
  world : World
  calls : Nat
  argument : Option X
  outcome : Option (Except Error R)
  afterCall : Option World

/-- Instrument the actual selected Rational constructor, recording even a
throwing attempt without altering its arguments, result or real world.
This observer has no access to the ignored keyword bundle.
Source: base/rational.jl:334. -/
def observeRationalizeIntegerDefaultCall {Error World X R : Type}
    (ops : RationalizeIntegerDefaultOps (EStateM Error World) X R) :
    RationalizeIntegerDefaultOps
      (EStateM Error (RationalizeIntegerDefaultObservation Error World X R)) X R where
  construct x := fun observed =>
    let entered := { observed with calls := observed.calls + 1, argument := some x }
    match ops.construct x observed.world with
    | .ok result after =>
        .ok result { entered with world := after, outcome := some (.ok result), afterCall := some after }
    | .error error after =>
        .error error { entered with world := after, outcome := some (.error error), afterCall := some after }

/-- Independent original-argument, exactly-once and final-world invariants
for the actual selected constructor call. They do not provide an expected
constructor implementation or assume a numerical/purity/success law.
Source: base/rational.jl:334. -/
def RationalizeIntegerDefaultObservationInvariant {Error World X R : Type}
    (observed : RationalizeIntegerDefaultObservation Error World X R) (x : X) : Prop :=
  observed.calls = 1 ∧ observed.argument = some x ∧
  observed.afterCall = some observed.world

/-- Every Integer value, valid collected keyword bundle and selected
constructor retains the actual selected result or exception and the exact
post-call world. Observation fields are private, so implementations cannot
forge the exactly-once or input/result provenance requirements.
Source: base/rational.jl:334; doc/src/manual/functions.md:849-860. -/
def RationalizeIntegerDefaultProvenance : Prop :=
  ∀ (Error World X Keywords R : Type)
    (ops : RationalizeIntegerDefaultOps (EStateM Error World) X R)
    (x : X) (keywords : Keywords) (initial : World),
    let observation : RationalizeIntegerDefaultObservation Error World X R := {
      world := initial, calls := 0, argument := none, outcome := none, afterCall := none }
    match rationalizeIntegerDefault (observeRationalizeIntegerDefaultCall ops)
        x keywords observation with
    | .ok result observed =>
        RationalizeIntegerDefaultObservationInvariant observed x ∧
        observed.outcome = some (.ok result)
    | .error error observed =>
        RationalizeIntegerDefaultObservationInvariant observed x ∧
        observed.outcome = some (.error error)

/-- Changes to unused collected keywords cannot affect the method's value,
exception or final world when the original Integer and initial world are
the same. Different bundle types, names, values and contained handles are
allowed; keyword collection has already completed before method entry.
This is a two-input independence property, not a copy of the body or a
law about the selected constructor. Source: base/rational.jl:334;
doc/src/manual/functions.md:849-860. -/
def RationalizeIntegerDefaultKeywordIndependence : Prop :=
  ∀ (Error World X R FirstKeywords SecondKeywords : Type)
    (ops : RationalizeIntegerDefaultOps (EStateM Error World) X R)
    (x : X) (first : FirstKeywords) (second : SecondKeywords) (initial : World),
    rationalizeIntegerDefault ops x first initial =
      rationalizeIntegerDefault ops x second initial

/-- Registered full represented-domain constructor provenance and keyword
independence. No restriction to native Integer, Bool or BigInt, and no
correctness law for custom construction is imposed.
Source: base/rational.jl:334. -/
def RationalizeIntegerDefaultEffects : Prop :=
  RationalizeIntegerDefaultProvenance ∧ RationalizeIntegerDefaultKeywordIndependence

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational.Models2Group10

/-- Private observations of one selected call. Actual implementations see
only world and cannot modify the ghost fields. Source: base/rational.jl:383. -/
structure SingleSelectedObservation (Error World Argument Result : Type) where
  world : World
  calls : Nat
  argument : Option Argument
  returned : Option (Result × World)
  firstFailure : Option (Error × World × Nat)

/-- Execute an actual selected call and retain its argument, outcome and
failure index. This helper supplies no expected behavior or callee law.
Source: base/rational.jl:383. -/
def observeSingleSelectedCall {Error World Argument Result : Type}
    (call : Argument → EStateM Error World Result) (argument : Argument) :
    EStateM Error (SingleSelectedObservation Error World Argument Result) Result :=
  fun observed =>
    let index := observed.calls + 1
    let entered := { observed with calls := index, argument := some argument }
    match call argument observed.world with
    | .ok result after =>
        .ok result { entered with world := after, returned := some (result, after) }
    | .error error after =>
        .error error { entered with world := after, firstFailure := match observed.firstFailure with
            | none => some (error, after, index)
            | some earlier => some earlier }

/-- Independent exact-call and success provenance. Source: base/rational.jl:383. -/
def SingleSelectedSuccess {Error World Argument Result : Type}
    (argument : Argument) (result : Result)
    (observed : SingleSelectedObservation Error World Argument Result) : Prop :=
  observed.calls = 1 ∧ observed.argument = some argument ∧
  observed.returned = some (result, observed.world) ∧ observed.firstFailure = none

/-- Independent exact-call and first-error provenance. Source: base/rational.jl:383. -/
def SingleSelectedFailure {Error World Argument Result : Type}
    (argument : Argument) (error : Error)
    (observed : SingleSelectedObservation Error World Argument Result) : Prop :=
  observed.calls = 1 ∧ observed.argument = some argument ∧
  observed.firstFailure = some (error, observed.world, 1) ∧ observed.returned = none

/-- Every represented Integer/Complex-of-Integer input and selected one
implementation is admitted, including changing result types, arbitrary
errors and mutable handles. Exactly one call gets the original value and
its actual outcome/world is preserved. The private invariants detect a
literal-one shortcut, changed argument, retry or rollback without assuming
one is numerically correct or replaying the body as an expected result.
Source: base/rational.jl:383. -/
def IntegerLikeDenominatorEffects : Prop :=
  ∀ (Error World X R : Type)
    (ops : IntegerLikeDenominatorOps (EStateM Error World) X R)
    (x : X) (initial : World),
    let observation : SingleSelectedObservation Error World X R := {
      world := initial, calls := 0, argument := none, returned := none, firstFailure := none }
    let observedOps : IntegerLikeDenominatorOps
        (EStateM Error (SingleSelectedObservation Error World X R)) X R := {
      one := observeSingleSelectedCall ops.one }
    match denominatorIntegerLike observedOps x observation with
    | .ok result observed => SingleSelectedSuccess x result observed
    | .error error observed => SingleSelectedFailure x error observed

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

end JuliaLean.Proofs.base.rational.Models2Group10
