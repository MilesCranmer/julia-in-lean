import JuliaLean.Proofs.base.rational.ComplexDispatch

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError)

/-- Any selected broadcasted failure retains its exact exception and
world, with no materialization afterward. This covers allocation, shape,
indexing or scalar-call failures performed eagerly by custom broadcasting
without imposing any correctness or purity law on that implementation.
Source: base/rational.jl:154; base/broadcast.jl:859. -/
def ArrayExactDivisionPreparationFailure : Prop :=
  ∀ (World A Y B R : Type)
    (ops : ArrayExactDivisionOps (EStateM ArrayError World) A Y B R)
    (array : A) (scalar : Y) (initial after : World) (error : ArrayError),
    ops.broadcasted .exactDivision array scalar initial = .error error after →
    exactDivideArray ops array scalar initial = .error error after

/-- Materialize receives the exact value and world returned by selected
broadcasted. Its exception and final world are retained, whether that value
is a lazy broadcast object, a custom eager object or an array handle.
The hypotheses are observed outcomes, not assumptions about shape or
numerical element behavior. Source: base/rational.jl:154;
base/broadcast.jl:859,921-922. -/
def ArrayExactDivisionMaterializationFailure : Prop :=
  ∀ (World A Y B R : Type)
    (ops : ArrayExactDivisionOps (EStateM ArrayError World) A Y B R)
    (array : A) (scalar : Y) (broadcastValue : B)
    (initial afterPreparation afterMaterialization : World) (error : ArrayError),
    ops.broadcasted .exactDivision array scalar initial =
      .ok broadcastValue afterPreparation →
    ops.materialize broadcastValue afterPreparation =
      .error error afterMaterialization →
    exactDivideArray ops array scalar initial = .error error afterMaterialization

/-- Private observations of original input identities, the actual
intermediate handle, selected materialization outcome, call counts and
worlds. A, B and R remain actual runtime carriers rather than mathematical
lists posing as arrays. Counters are specification observations only.
Source: base/rational.jl:154; base/broadcast.jl:859. -/
structure ArrayExactDivisionObservation (World A Y B R : Type) where
  world : World
  preparationCalls : Nat
  materializationCalls : Nat
  originalArguments : Option (ExactDivisionBroadcastFunction × A × Y)
  preparedValue : Option B
  materializedArgument : Option B
  preparationCountAtMaterialization : Option Nat
  outcome : Option (Except ArrayError R)
  lastWorld : Option World
  failure : Option (ArrayError × World)

/-- Observe the two actual selected calls without giving either method
access to the ghost fields. The operator and both source arguments are
recorded at broadcasted; its actual result is recorded on success.
Materialize records the handle it receives and the preparation count at
entry, then its exact outcome and final world. No call is replayed.
Source: base/rational.jl:154; base/broadcast.jl:859. -/
def observeArrayExactDivisionCalls {World A Y B R : Type}
    (ops : ArrayExactDivisionOps (EStateM ArrayError World) A Y B R) :
    ArrayExactDivisionOps
      (EStateM ArrayError (ArrayExactDivisionObservation World A Y B R))
      A Y B R where
  broadcasted fn array scalar := fun observed =>
    match ops.broadcasted fn array scalar observed.world with
    | .ok value after =>
        .ok value { observed with world := after, preparationCalls := observed.preparationCalls + 1, originalArguments := some (fn, array, scalar), preparedValue := some value, lastWorld := some after }
    | .error error after =>
        .error error { observed with world := after, preparationCalls := observed.preparationCalls + 1, originalArguments := some (fn, array, scalar), lastWorld := some after, failure := some (error, after) }
  materialize value := fun observed =>
    let entered := { observed with
      materializationCalls := observed.materializationCalls + 1, materializedArgument := some value, preparationCountAtMaterialization := some observed.preparationCalls }
    match ops.materialize value observed.world with
    | .ok result after =>
        .ok result { entered with world := after, outcome := some (.ok result), lastWorld := some after }
    | .error error after =>
        .error error { entered with world := after, outcome := some (.error error), lastWorld := some after, failure := some (error, after) }

/-- Independent argument, intermediate-handle, count and order invariants.
Exactly one preparation uses the fixed // function and original arguments;
at most one materialization occurs, after one completed preparation, using
its exact resulting handle. The final world is the last selected call's
world. No complete expected execution trace or array-shape law is supplied.
Source: base/rational.jl:154; base/broadcast.jl:859. -/
def ArrayExactDivisionObservationInvariant {World A Y B R : Type}
    (observed : ArrayExactDivisionObservation World A Y B R)
    (array : A) (scalar : Y) : Prop :=
  observed.preparationCalls = 1 ∧ observed.materializationCalls ≤ 1 ∧
  observed.originalArguments = some (.exactDivision, array, scalar) ∧
  observed.lastWorld = some observed.world ∧
  (observed.materializationCalls = 1 →
    observed.preparationCountAtMaterialization = some 1 ∧
    observed.preparedValue = observed.materializedArgument)

/-- Full represented-domain provenance over arbitrary AbstractArray and
Number handles, broadcast styles, intermediate/result carriers, worlds and
selected implementations. Success comes from the recorded materialize
outcome, with exactly one call to each stage. Every error is an actual
selected error with exactly its world; there is no fabricated error path.

This invariant permits nonstandard axes, custom eager implementations,
mutations and aliases, and scalar or custom output containers. It neither
assumes a shape/allocation law for custom broadcast nor replaces any actual
array with an unbounded Lean list. Selected callees cannot modify the private
observations and are not assumed correct or pure.
Source: base/rational.jl:154; base/broadcast.jl:783-805,859,921-922;
doc/src/manual/interfaces.md:460-484,648-659. -/
def ArrayExactDivisionProvenance : Prop :=
  ∀ (World A Y B R : Type)
    (ops : ArrayExactDivisionOps (EStateM ArrayError World) A Y B R)
    (array : A) (scalar : Y) (initial : World),
    let observation : ArrayExactDivisionObservation World A Y B R := {
      world := initial, preparationCalls := 0, materializationCalls := 0, originalArguments := none, preparedValue := none, materializedArgument := none, preparationCountAtMaterialization := none, outcome := none, lastWorld := none, failure := none }
    match exactDivideArray (observeArrayExactDivisionCalls ops)
        array scalar observation with
    | .ok result observed =>
        ArrayExactDivisionObservationInvariant observed array scalar ∧
        observed.materializationCalls = 1 ∧
        observed.outcome = some (.ok result) ∧ observed.failure = none
    | .error error observed =>
        ArrayExactDivisionObservationInvariant observed array scalar ∧
        observed.failure = some (error, observed.world) ∧
        (observed.materializationCalls = 1 → observed.outcome = some (.error error)) ∧
        (observed.materializationCalls = 0 → observed.outcome = none)

/-- Registered independent selected-error, argument/result/world provenance
and call-order invariants for the actual dotted broadcast composition.
No theorem about arbitrary custom scalar arithmetic or shape is assumed.
Source: base/rational.jl:154; base/broadcast.jl:859. -/
def ArrayExactDivisionEffects : Prop :=
  ArrayExactDivisionPreparationFailure ∧
  ArrayExactDivisionMaterializationFailure ∧ ArrayExactDivisionProvenance

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational.Models2Group10

/-- Specification-only selected-call categories for rational input.
Source: base/rational.jl:167-171. -/
inductive RationalReadCall where
  | component | divide
  deriving DecidableEq, BEq

/-- Private observations of actual IO handles, target descriptors, read
values and final division. The first failure's error, world and call index
are retained immutably; selected implementations receive only World.
Source: base/rational.jl:167-171. -/
structure RationalReadObservation (Error World Stream Target Value R : Type) where
  world : World
  calls : List RationalReadCall
  readArguments : List (Stream × Target)
  readResults : List Value
  divisionArguments : Option (Value × Value)
  returned : Option (R × World)
  firstFailure : Option (Error × World × Nat)

/-- Record one actual selected call, preserving its result, error and
world. Successful results are remembered once; a failure records the
first throw point without replacing earlier failure provenance.
Source: base/rational.jl:167-171. -/
def recordRationalReadCall {Error World Stream Target Value R A : Type}
    (call : RationalReadCall) (action : EStateM Error World A)
    (remember : A → RationalReadObservation Error World Stream Target Value R →
      RationalReadObservation Error World Stream Target Value R) :
    EStateM Error (RationalReadObservation Error World Stream Target Value R) A :=
  fun observed =>
    match action observed.world with
    | .ok result after =>
        .ok result (remember result
          { observed with world := after, calls := observed.calls ++ [call] })
    | .error error after =>
        let failure := match observed.firstFailure with
          | none => some (error, after, observed.calls.length + 1)
          | some first => some first
        .error error { observed with world := after, calls := observed.calls ++ [call], firstFailure := failure }

/-- Observe arguments before each actual call and values after success.
The two reads share the same selected implementation and original mutable
world; observation state cannot be inspected or changed by that implementation.
Source: base/rational.jl:167-171. -/
def observeRationalReadCalls {Error World Stream Target Value R : Type}
    (ops : RationalReadOps (EStateM Error World) Stream Target Value R) :
    RationalReadOps
      (EStateM Error (RationalReadObservation Error World Stream Target Value R))
      Stream Target Value R where
  readComponent stream target := fun observed =>
    recordRationalReadCall .component (ops.readComponent stream target)
      (fun result state => { state with readResults := state.readResults ++ [result] })
      { observed with readArguments := observed.readArguments ++ [(stream, target)] }
  exactDivide numerator denominator := fun observed =>
    recordRationalReadCall .divide (ops.exactDivide numerator denominator)
      (fun result state => { state with returned := some (result, state.world) })
      { observed with divisionArguments := some (numerator, denominator) }

/-- Independent bounds, dependency order and argument provenance. Every
read uses the original handle and component type descriptor. Division is
called at most once, only after both reads, and receives exactly their two
actual successful values in observed order. No numerical read/quotient law
or expected execution is supplied.
Source: base/rational.jl:167-171. -/
def RationalReadInvariant {Error World Stream Target Value R : Type}
    (stream : Stream) (target : Target)
    (observed : RationalReadObservation Error World Stream Target Value R) : Prop :=
  observed.calls.head? = some .component ∧
  observed.calls.count .component ≤ 2 ∧ observed.calls.count .divide ≤ 1 ∧
  observed.readArguments.length = observed.calls.count .component ∧
  (∀ arguments ∈ observed.readArguments, arguments = (stream, target)) ∧
  (∀ before after, observed.calls = before ++ (.divide :: after) →
    before.count .component = 2) ∧
  (match observed.divisionArguments with
  | none => True
  | some (numerator, denominator) => observed.readResults = [numerator, denominator])

/-- For arbitrary stateful IO and Integer read dispatch, raw return types,
quotient methods, worlds and exceptions, reads use the same original stream
and component descriptor, occur at most twice, and precede one final quotient
with their actual numerator/denominator values. Success requires both reads
and division and preserves the final result/world. Failure preserves the
first selected exception/world and its exact call index; no later selected
call is made and no IO consumption is rolled back.

Neither read result nor final quotient is asserted to have a prescribed
type or numerical value. Tagged carriers may preserve arbitrary custom
results. These are independent call and dataflow observations, with no
callee correctness, purity or endianness assumptions.
Source: base/rational.jl:167-171; base/io.jl:237-243. -/
def RationalReadEffects : Prop :=
  ∀ (Error World Stream Target Value R : Type)
    (ops : RationalReadOps (EStateM Error World) Stream Target Value R)
    (stream : Stream) (target : Target) (initial : World),
    let observation : RationalReadObservation Error World Stream Target Value R := {
      world := initial, calls := [], readArguments := [], readResults := [], divisionArguments := none, returned := none, firstFailure := none }
    match readRationalValue (observeRationalReadCalls ops) stream target observation with
    | .ok result observed =>
        RationalReadInvariant stream target observed ∧
        observed.calls.count .component = 2 ∧ observed.calls.count .divide = 1 ∧
        observed.returned = some (result, observed.world) ∧ observed.firstFailure = none
    | .error error observed =>
        RationalReadInvariant stream target observed ∧ observed.returned = none ∧
        ∃ index, observed.firstFailure = some (error, observed.world, index) ∧
          observed.calls.length = index

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean.base.rational
open JuliaLean.base.rational.Models2Group10

/-- Private selected-write observations. The real IO world is the only
state visible to the selected implementation; counts and actual argument,
result and failure records cannot be changed by it.
Source: base/rational.jl:172-174. -/
structure RationalWriteObservation (Error World Stream T R : Type) where
  world : World
  calls : Nat
  arguments : Option (Stream × T × T)
  returned : Option (R × World)
  failure : Option (Error × World)

/-- Observe the actual selected variadic write without splitting it,
changing any value, or losing the mutable world when it throws. Counts
include failing calls, and original arguments are recorded on both outcomes.
Source: base/rational.jl:172-174. -/
def observeRationalWriteCall {Error World Stream T R : Type}
    (ops : RationalWriteOps (EStateM Error World) Stream T R) :
    RationalWriteOps
      (EStateM Error (RationalWriteObservation Error World Stream T R)) Stream T R where
  writeComponents stream numerator denominator := fun observed =>
    match ops.writeComponents stream numerator denominator observed.world with
    | .ok result after =>
        .ok result { observed with world := after, calls := observed.calls + 1, arguments := some (stream, numerator, denominator), returned := some (result, after) }
    | .error error after =>
        .error error { observed with world := after, calls := observed.calls + 1, arguments := some (stream, numerator, denominator), failure := some (error, after) }

/-- For every represented IO handle, Integer component carrier, raw
Rational field pair, selected variadic write, result type, world and error
type, rational output makes exactly one selected call on the original
stream with the stored numerator before the stored denominator. No
normalization or representability premise restricts the field pair.
Success preserves the actual result and world; failure preserves the
exact exception and partial-output world, without a retry or rollback.

These are independent count, field and outcome-provenance invariants. The
selected write is arbitrary: no byte-count, encoding, purity or correctness
law is assumed, and the property does not replay the callback as an expected
output. Any custom write result type is retained without an extra assertion.
Source: base/rational.jl:172-174,361,384; base/io.jl:266-280. -/
def RationalWriteEffects : Prop :=
  ∀ (Error World Stream T R : Type)
    (ops : RationalWriteOps (EStateM Error World) Stream T R)
    (stream : Stream) (value : Rational T) (initial : World),
    let observation : RationalWriteObservation Error World Stream T R := {
      world := initial, calls := 0, arguments := none, returned := none, failure := none }
    match writeRationalValue (observeRationalWriteCall ops) stream value observation with
    | .ok result observed =>
        observed.calls = 1 ∧ observed.arguments = some (stream, value.num, value.den) ∧
        observed.returned = some (result, observed.world) ∧ observed.failure = none
    | .error error observed =>
        observed.calls = 1 ∧ observed.arguments = some (stream, value.num, value.den) ∧
        observed.failure = some (error, observed.world) ∧ observed.returned = none

end JuliaLean.Proofs.base.rational.Models2Group10

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean
open JuliaLean.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError)
open JuliaLean.base.abstractarray.Models1Group1 (TypeAssertion)

/-- Specification-only categories of selected calls in rational parsing.
Source: base/rational.jl:175-187. -/
inductive RationalParseCall where
  | split | length | isone | getindex | startswith | chop
  | parseOriginal | parsePiece | parseChopped | construct
  | divideOriginal | divideChopped
  deriving DecidableEq, BEq

/-- Private observations of actual arguments, values, worlds and failures.
The outer option in a predicate outcome distinguishes no successful return
from a successful non-Bool return; its inner option retains accepted Bool.
Only the original World is passed to selected implementations.
Source: base/rational.jl:175-187. -/
structure RationalParseObservation
    (World Target Text Parts Length Piece Chopped OriginalValue PieceValue
      ChoppedValue R : Type) where
  world : World
  calls : List RationalParseCall
  splitArguments : Option (Text × Char × JInt .i64)
  parts : Option Parts
  lengthArgument : Option Parts
  lengthResult : Option Length
  isoneArgument : Option Length
  oneOutcome : Option (Option Bool)
  indexArguments : List (RationalParseIndexContext × Parts × JInt .i64)
  indexResults : List Piece
  startswithArguments : Option (Piece × Char)
  slashOutcome : Option (Option Bool)
  chopArguments : Option (Piece × JInt .i64 × JInt .i64)
  choppedResult : Option Chopped
  originalParseArguments : Option (Target × Text)
  originalParseResult : Option OriginalValue
  pieceParseArguments : List (Target × Piece)
  pieceParseResults : List PieceValue
  choppedParseArguments : Option (Target × Chopped)
  choppedParseResult : Option ChoppedValue
  constructorArguments : Option (Target × OriginalValue)
  originalDivisionArguments : Option (PieceValue × PieceValue)
  choppedDivisionArguments : Option (PieceValue × ChoppedValue)
  returned : Option (R × World)
  firstFailure : Option (ArrayError × World × Nat)
  rejectedCondition : Option (World × Nat)

/-- Record one selected outcome without replaying the action or exposing
private observations. The first selected failure is immutable and records
the length of the call prefix ending at that throw, including the failed call.
Source: base/rational.jl:175-187. -/
def recordRationalParseCall
    {World Target Text Parts Length Piece Chopped OriginalValue PieceValue
      ChoppedValue R A : Type}
    (call : RationalParseCall) (action : EStateM ArrayError World A)
    (remember : A → RationalParseObservation World Target Text Parts Length
        Piece Chopped OriginalValue PieceValue ChoppedValue R →
      RationalParseObservation World Target Text Parts Length
        Piece Chopped OriginalValue PieceValue ChoppedValue R) :
    EStateM ArrayError (RationalParseObservation World Target Text Parts Length
      Piece Chopped OriginalValue PieceValue ChoppedValue R) A :=
  fun observed =>
    match action observed.world with
    | .ok result after =>
        .ok result (remember result
          { observed with world := after, calls := observed.calls ++ [call] })
    | .error error after =>
        let first := match observed.firstFailure with
          | none => some (error, after, observed.calls.length + 1)
          | some earlier => some earlier
        .error error { observed with world := after, calls := observed.calls ++ [call], firstFailure := first }

/-- Remember an actual predicate result and, for a non-Bool result, the
world/call index where the source's next condition assertion must fail.
No condition is inferred from the selected length or string contents.
Source: base/rational.jl:177,181. -/
def rememberRationalParseCondition
    {World Target Text Parts Length Piece Chopped OriginalValue PieceValue
      ChoppedValue R Invalid : Type}
    (singleton : Bool) (outcome : TypeAssertion Bool Invalid)
    (observed : RationalParseObservation World Target Text Parts Length
      Piece Chopped OriginalValue PieceValue ChoppedValue R) :
    RationalParseObservation World Target Text Parts Length
      Piece Chopped OriginalValue PieceValue ChoppedValue R :=
  let verdict : Option Bool := match outcome with
    | .accepted value => some value
    | .rejected _ => none
  let updated := if singleton then
      { observed with oneOutcome := some verdict }
    else { observed with slashOutcome := some verdict }
  match verdict with
  | some _ => updated
  | none =>
      let first := match updated.rejectedCondition with
        | none => some (updated.world, updated.calls.length)
        | some earlier => some earlier
      { updated with rejectedCondition := first }

/-- Instrument actual selected calls and their raw arguments/results.
The same parsePiece method is reused for unchanged numerator/denominator
fragments. No result is coerced or assigned a numerical correctness law.
Source: base/rational.jl:175-187. -/
def observeRationalParseCalls
    {World Target Text Parts Length Piece Chopped OriginalValue PieceValue ChoppedValue
      NotOne NotSlash R : Type}
    (ops : RationalParseOps (EStateM ArrayError World)
      Target Text Parts Length Piece Chopped OriginalValue PieceValue ChoppedValue
      NotOne NotSlash R) :
    RationalParseOps
      (EStateM ArrayError (RationalParseObservation World Target Text Parts Length
        Piece Chopped OriginalValue PieceValue ChoppedValue R))
      Target Text Parts Length Piece Chopped OriginalValue PieceValue ChoppedValue
      NotOne NotSlash R where
  split text separator limit := fun observed =>
    recordRationalParseCall .split (ops.split text separator limit)
      (fun result state => { state with parts := some result })
      { observed with splitArguments := some (text, separator, limit) }
  length parts := fun observed =>
    recordRationalParseCall .length (ops.length parts)
      (fun result state => { state with lengthResult := some result })
      { observed with lengthArgument := some parts }
  isone value := fun observed =>
    recordRationalParseCall .isone (ops.isone value)
      (rememberRationalParseCondition true)
      { observed with isoneArgument := some value }
  getindex context parts index := fun observed =>
    recordRationalParseCall .getindex (ops.getindex context parts index)
      (fun result state => { state with indexResults := state.indexResults ++ [result] })
      { observed with indexArguments := observed.indexArguments ++ [(context, parts, index)] }
  startswith piece separator := fun observed =>
    recordRationalParseCall .startswith (ops.startswith piece separator)
      (rememberRationalParseCondition false)
      { observed with startswithArguments := some (piece, separator) }
  chop piece head tail := fun observed =>
    recordRationalParseCall .chop (ops.chop piece head tail)
      (fun result state => { state with choppedResult := some result })
      { observed with chopArguments := some (piece, head, tail) }
  parseOriginal target text := fun observed =>
    recordRationalParseCall .parseOriginal (ops.parseOriginal target text)
      (fun result state => { state with originalParseResult := some result })
      { observed with originalParseArguments := some (target, text) }
  parsePiece target piece := fun observed =>
    recordRationalParseCall .parsePiece (ops.parsePiece target piece)
      (fun result state => { state with pieceParseResults := state.pieceParseResults ++ [result] })
      { observed with pieceParseArguments := observed.pieceParseArguments ++ [(target, piece)] }
  parseChopped target piece := fun observed =>
    recordRationalParseCall .parseChopped (ops.parseChopped target piece)
      (fun result state => { state with choppedParseResult := some result })
      { observed with choppedParseArguments := some (target, piece) }
  constructTyped target value := fun observed =>
    recordRationalParseCall .construct (ops.constructTyped target value)
      (fun result state => { state with returned := some (result, state.world) })
      { observed with constructorArguments := some (target, value) }
  divideOriginal numerator denominator := fun observed =>
    recordRationalParseCall .divideOriginal (ops.divideOriginal numerator denominator)
      (fun result state => { state with returned := some (result, state.world) })
      { observed with originalDivisionArguments := some (numerator, denominator) }
  divideChopped numerator denominator := fun observed =>
    recordRationalParseCall .divideChopped (ops.divideChopped numerator denominator)
      (fun result state => { state with returned := some (result, state.world) })
      { observed with choppedDivisionArguments := some (numerator, denominator) }

/-- Independent call limits and branch-sensitive dependency order.
The singleton branch excludes indexing and quotient parsing. Otherwise
both reads precede startswith, optional chop precedes numerator parsing,
and the appropriate denominator parse precedes its final quotient.
Only actual predicate outcomes control these invariants; no string or
callee correctness assumptions or complete expected trace are supplied.
Source: base/rational.jl:175-187. -/
def RationalParseOrderInvariant
    {World Target Text Parts Length Piece Chopped OriginalValue PieceValue ChoppedValue R : Type}
    (observed : RationalParseObservation World Target Text Parts Length
      Piece Chopped OriginalValue PieceValue ChoppedValue R) : Prop :=
  let calls := observed.calls
  calls.head? = some .split ∧ calls.count .split = 1 ∧
  calls.count .length ≤ 1 ∧ calls.count .isone ≤ 1 ∧ calls.count .getindex ≤ 2 ∧
  calls.count .startswith ≤ 1 ∧ calls.count .chop ≤ 1 ∧
  calls.count .parseOriginal ≤ 1 ∧ calls.count .parsePiece ≤ 2 ∧
  calls.count .parseChopped ≤ 1 ∧
  calls.count .construct + calls.count .divideOriginal + calls.count .divideChopped ≤ 1 ∧
  (∀ before after, calls = before ++ (.length :: after) → before.count .split = 1) ∧
  (∀ before after, calls = before ++ (.isone :: after) → before.count .length = 1) ∧
  (∀ before after, calls = before ++ (.parseOriginal :: after) →
    before.count .isone = 1 ∧ observed.oneOutcome = some (some true)) ∧
  (∀ before after, calls = before ++ (.construct :: after) →
    before.count .parseOriginal = 1 ∧ observed.oneOutcome = some (some true)) ∧
  (∀ before after, calls = before ++ (.getindex :: after) →
    before.count .isone = 1 ∧ before.count .startswith = 0 ∧
    observed.oneOutcome = some (some false)) ∧
  (∀ before after, calls = before ++ (.startswith :: after) →
    before.count .getindex = 2 ∧ observed.oneOutcome = some (some false)) ∧
  (∀ before after, calls = before ++ (.chop :: after) →
    before.count .startswith = 1 ∧ before.count .parsePiece = 0 ∧
    observed.slashOutcome = some (some true)) ∧
  (∀ before after, calls = before ++ (.parsePiece :: after) →
    before.count .startswith = 1 ∧
    ((observed.slashOutcome = some (some false) ∧
      before.count .chop = 0 ∧ before.count .parseChopped = 0) ∨
     (observed.slashOutcome = some (some true) ∧
      before.count .chop = 1 ∧ before.count .parsePiece = 0))) ∧
  (∀ before after, calls = before ++ (.parseChopped :: after) →
    before.count .parsePiece = 1 ∧ before.count .chop = 1 ∧
    observed.slashOutcome = some (some true)) ∧
  (∀ before after, calls = before ++ (.divideOriginal :: after) →
    before.count .parsePiece = 2 ∧ observed.slashOutcome = some (some false)) ∧
  (∀ before after, calls = before ++ (.divideChopped :: after) →
    before.count .parsePiece = 1 ∧ before.count .parseChopped = 1 ∧
    observed.slashOutcome = some (some true))

/-- Independent literal, input and intermediate-value provenance. The
original text reaches singleton parsing; every parser and typed constructor
receives the original target. Both indices use the recorded split result,
the explicit inbounds caller context and actual native one/two constants.
All later consumers receive actual observed results, including changed
chop and parse carriers, without normalization or a result-type assertion.
Source: base/rational.jl:175-187. -/
def RationalParseArgumentInvariant
    {World Target Text Parts Length Piece Chopped OriginalValue PieceValue ChoppedValue R : Type}
    (target : Target) (text : Text)
    (observed : RationalParseObservation World Target Text Parts Length
      Piece Chopped OriginalValue PieceValue ChoppedValue R) : Prop :=
  observed.splitArguments = some (text, '/', JInt.lit .i64 2) ∧
  (match observed.lengthArgument with
  | none => True
  | some parts => observed.parts = some parts) ∧
  (match observed.isoneArgument with
  | none => True
  | some count => observed.lengthResult = some count) ∧
  (observed.indexArguments = [] ∨
    ∃ parts, observed.parts = some parts ∧
      (observed.indexArguments = [(.inbounds, parts, JInt.lit .i64 1)] ∨
       observed.indexArguments = [(.inbounds, parts, JInt.lit .i64 1),
         (.inbounds, parts, JInt.lit .i64 2)])) ∧
  (match observed.startswithArguments with
  | none => True
  | some (denominator, separator) =>
      separator = '/' ∧ ∃ numerator, observed.indexResults = [numerator, denominator]) ∧
  (match observed.chopArguments with
  | none => True
  | some (denominator, head, tail) =>
      observed.startswithArguments = some (denominator, '/') ∧
      head = JInt.lit .i64 1 ∧ tail = JInt.lit .i64 0) ∧
  (match observed.originalParseArguments with
  | none => True
  | some (seenTarget, seenText) => seenTarget = target ∧ seenText = text) ∧
  (observed.pieceParseArguments = [] ∨
    ∃ numerator denominator, observed.indexResults = [numerator, denominator] ∧
      (observed.pieceParseArguments = [(target, numerator)] ∨
       (observed.pieceParseArguments = [(target, numerator), (target, denominator)] ∧
        observed.slashOutcome = some (some false)))) ∧
  (match observed.choppedParseArguments with
  | none => True
  | some (seenTarget, seenText) =>
      seenTarget = target ∧ observed.choppedResult = some seenText) ∧
  (match observed.constructorArguments with
  | none => True
  | some (seenTarget, seenValue) =>
      seenTarget = target ∧ observed.originalParseResult = some seenValue) ∧
  (match observed.originalDivisionArguments with
  | none => True
  | some (numerator, denominator) =>
      observed.pieceParseResults = [numerator, denominator]) ∧
  (match observed.choppedDivisionArguments with
  | none => True
  | some (numerator, denominator) =>
      observed.pieceParseResults = [numerator] ∧
      observed.choppedParseResult = some denominator)

/-- A successful return must finish the branch selected by the actual
Boolean outcomes. Each required source stage occurs; branch alternatives
remain excluded by the separate order invariant. This is a completion
and call-count contract, not an expected arithmetic or parse execution.
Source: base/rational.jl:175-187. -/
def RationalParseCompleted
    {World Target Text Parts Length Piece Chopped OriginalValue PieceValue ChoppedValue R : Type}
    (observed : RationalParseObservation World Target Text Parts Length
      Piece Chopped OriginalValue PieceValue ChoppedValue R) : Prop :=
  let calls := observed.calls
  calls.count .length = 1 ∧ calls.count .isone = 1 ∧
  (match observed.oneOutcome with
  | some (some true) => calls.count .parseOriginal = 1 ∧ calls.count .construct = 1
  | some (some false) =>
      calls.count .getindex = 2 ∧ calls.count .startswith = 1 ∧
      (match observed.slashOutcome with
      | some (some true) =>
          calls.count .chop = 1 ∧ calls.count .parsePiece = 1 ∧
          calls.count .parseChopped = 1 ∧ calls.count .divideChopped = 1
      | some (some false) =>
          calls.count .chop = 0 ∧ calls.count .parsePiece = 2 ∧
          calls.count .parseChopped = 0 ∧ calls.count .divideOriginal = 1
      | _ => False)
  | _ => False)

/-- A failure is either the first actual selected exception or the source
Bool assertion immediately after an observed non-Bool predicate result.
Both preserve the exact post-call world and call-prefix length, so no later
selected call is allowed. A selected TypeError remains an ordinary recorded
selected exception; no exception class is inferred from an input value.
Source: base/rational.jl:177,181,175-187. -/
def RationalParseFailureInvariant
    {World Target Text Parts Length Piece Chopped OriginalValue PieceValue ChoppedValue R : Type}
    (error : ArrayError)
    (observed : RationalParseObservation World Target Text Parts Length
      Piece Chopped OriginalValue PieceValue ChoppedValue R) : Prop :=
  match observed.firstFailure with
  | some (firstError, firstWorld, index) =>
      observed.rejectedCondition = none ∧ error = firstError ∧
      observed.world = firstWorld ∧ observed.calls.length = index
  | none =>
      match observed.rejectedCondition with
      | some (assertionWorld, index) =>
          error = .showError .typeError ∧ observed.world = assertionWorld ∧
          observed.calls.length = index
      | none => False

/-- Every selected string/container/parser/constructor/quotient implementation,
represented return carrier and mutable world is included, with no callee
laws. Literal arguments, caller indexing context, target descriptors,
original singleton text and intermediate results retain their provenance.
Counts and dependency order preserve both branch decisions, including
chopping before numerator parsing and parsing the numerator before the
denominator. Success returns exactly the chosen final callee's result and
world; failure retains the first selected error/world or the exact source
condition TypeError, and prevents every later selected call.

The input Text and Target obey the source AbstractString/Integer-component
type-argument representation invariants. There are no normalization,
successful-parser, list-shape, native-indexing or numerical preconditions.
Length and parser results are unasserted; tagged carriers can retain custom
type-changing results. getindex receives caller context, while arbitrary
selected indexing behavior and all its errors remain unrestricted.
Source: base/rational.jl:175-187;
doc/src/devdocs/boundscheck.md:11-36,126. -/
def RationalParseEffects : Prop :=
  ∀ (World Target Text Parts Length Piece Chopped OriginalValue PieceValue ChoppedValue
      NotOne NotSlash R : Type)
    (ops : RationalParseOps (EStateM ArrayError World)
      Target Text Parts Length Piece Chopped OriginalValue PieceValue ChoppedValue
      NotOne NotSlash R)
    (target : Target) (text : Text) (initial : World),
    let observation : RationalParseObservation World Target Text Parts Length
        Piece Chopped OriginalValue PieceValue ChoppedValue R := {
      world := initial, calls := [], splitArguments := none, parts := none, lengthArgument := none, lengthResult := none, isoneArgument := none, oneOutcome := none, indexArguments := [], indexResults := [], startswithArguments := none, slashOutcome := none, chopArguments := none, choppedResult := none, originalParseArguments := none, originalParseResult := none, pieceParseArguments := [], pieceParseResults := [], choppedParseArguments := none, choppedParseResult := none, constructorArguments := none, originalDivisionArguments := none, choppedDivisionArguments := none, returned := none, firstFailure := none, rejectedCondition := none }
    match parseRationalValue (observeRationalParseCalls ops) target text observation with
    | .ok result observed =>
        RationalParseOrderInvariant observed ∧
        RationalParseArgumentInvariant target text observed ∧
        RationalParseCompleted observed ∧
        observed.returned = some (result, observed.world) ∧
        observed.firstFailure = none ∧ observed.rejectedCondition = none
    | .error error observed =>
        RationalParseOrderInvariant observed ∧
        RationalParseArgumentInvariant target text observed ∧
        observed.returned = none ∧ RationalParseFailureInvariant error observed

end JuliaLean.Proofs.base.rational.Models2Group10
