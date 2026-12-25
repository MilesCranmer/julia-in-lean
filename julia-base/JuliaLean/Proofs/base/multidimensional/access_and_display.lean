import JuliaLean.Proofs.base.multidimensional.cartesian_arithmetic

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

/-- Actual runtime calls and their replies. Values can be arbitrary Julia
objects, including mutable references and arbitrary thrown objects. -/
inductive FlattenEvent (Value : Type) where
  | constructor (argument : Value) (reply : Except Value Value)
  | customTail (arguments : List Value) (reply : Except Value Value)
  | splat (iterator : Value) (arguments : List Value) (reply : Except Value Value)

/-- User/runtime operations see only their world. State remains outside the
exception layer, so mutations before a throw remain observable. Option also
allows actual nontermination of a selected call or splat. -/
abbrev FlattenPrimitive (World Value : Type) := ExceptT Value (StateT World Option)

/-- Audit fields are inaccessible to runtime operations. The separate copy of
the last primitive world detects discarded state even on exceptional returns. -/
structure FlattenAudit (World Value : Type) where
  world : World
  events : List (FlattenEvent Value) := []
  lastWorld : Option World := none

abbrev FlattenObserved (World Value : Type) :=
  ExceptT Value (StateT (FlattenAudit World Value) Option)

/-- Instrument one original operation without changing its input, outcome,
or world effects. No property of the operation is assumed. -/
def flattenObserve {World Value A : Type}
    (primitive : FlattenPrimitive World Value A)
    (record : Except Value A → FlattenEvent Value) : FlattenObserved World Value A :=
  ExceptT.mk fun audit => do
    let (reply, nextWorld) ← primitive.run audit.world
    pure (reply,
      { world := nextWorld, events := audit.events ++ [record reply], lastWorld := some nextWorld })

/-- The genuine constructor dispatch and existing Core primitive are observed;
this wrapper supplies neither a flatten algorithm nor a callee correctness law. -/
def flattenObserveOps {World Value : Type}
    (ops : FlattenOps (FlattenPrimitive World Value) Value) :
    FlattenOps (FlattenObserved World Value) Value where
  tupleConstructor := fun value =>
    flattenObserve (ops.tupleConstructor value) (.constructor value)
  recursiveExtension := fun arguments =>
    (ops.recursiveExtension arguments).map fun action =>
      flattenObserve action (.customTail arguments)
  applyIterate := fun iterator arguments =>
    flattenObserve (ops.applyIterate iterator arguments) (.splat iterator arguments)
  coreTuple := ops.coreTuple
  baseIterate := ops.baseIterate
  emptyTuple := ops.emptyTuple

/-- One observed Core splat call. -/
structure FlattenSplatObservation (Value : Type) where
  iterator : Value
  arguments : List Value
  reply : Except Value Value

def flattenConstructorObservations {Value : Type} (events : List (FlattenEvent Value)) :
    List (Value × Except Value Value) :=
  events.filterMap fun event => match event with
    | .constructor argument reply => some (argument, reply)
    | .customTail _ _ => none
    | .splat _ _ _ => none

def flattenTailObservations {Value : Type} (events : List (FlattenEvent Value)) :
    List (List Value × Except Value Value) :=
  events.filterMap fun event => match event with
    | .customTail arguments reply => some (arguments, reply)
    | .constructor _ _ => none
    | .splat _ _ _ => none

def flattenSplatObservations {Value : Type} (events : List (FlattenEvent Value)) :
    List (FlattenSplatObservation Value) :=
  events.filterMap fun event => match event with
    | .constructor _ _ => none
    | .customTail _ _ => none
    | .splat iterator arguments reply => some ⟨iterator, arguments, reply⟩

def flattenEventReply {Value : Type} : FlattenEvent Value → Except Value Value
  | .constructor _ reply => reply
  | .customTail _ reply => reply
  | .splat _ _ reply => reply

/-- Independent indexed data-flow condition for splats. Without a custom tail
call, the last constructor result is the innermost tail; otherwise the actual
custom result is that tail. The remaining original constructor results become
heads in reverse order. Subsequent tails are the immediately preceding splat's
returned value. This tests positional assembly without recomputing flatten or
assuming that any constructor or custom-tail result is a tuple. -/
def FlattenSplatArguments {Value : Type} (tupleFunction iterateFunction : Value)
    (conversions : List (Value × Except Value Value))
    (customTails : List (List Value × Except Value Value))
    (splats : List (FlattenSplatObservation Value)) : Prop :=
  let headCount := match customTails with
    | [] => conversions.length - 1
    | _ :: _ => conversions.length
  ∀ (k : Nat) (call : FlattenSplatObservation Value), splats[k]? = some call →
    call.iterator = iterateFunction ∧
    ∃ (head tail original : Value),
      call.arguments = [tupleFunction, head, tail] ∧
      conversions[headCount - (k + 1)]? = some (original, .ok head) ∧
      (if k = 0 then
         match customTails with
         | [] => ∃ last, conversions.getLast? = some (last, .ok tail)
         | [call] => call.2 = .ok tail
         | _ => False
       else ∃ previous, splats[k - 1]? = some previous ∧ previous.reply = .ok tail)

/-- A terminal observation must retain the source's phase ordering, original
arguments, right-associated data flow, call counts and final mutation. The
failure alternative identifies an actually observed primitive failure rather
than permitting an invented exception or assuming successful callees. -/
def FlattenTerminalObservation {World Value : Type}
    (ops : FlattenOps (FlattenPrimitive World Value) Value)
    (input : List Value) (initial : World) (result : Except Value Value)
    (audit : FlattenAudit World Value) : Prop :=
  let conversions := flattenConstructorObservations audit.events
  let customTails := flattenTailObservations audit.events
  let splats := flattenSplatObservations audit.events
  (conversions.map Prod.fst).IsPrefix input ∧
  customTails.length ≤ 1 ∧
  (∀ arguments reply, customTails = [(arguments, reply)] →
    arguments = input.drop conversions.length ∧
    0 < conversions.length ∧ conversions.length < input.length) ∧
  audit.events =
    (conversions.map fun call => .constructor call.1 call.2) ++
    (customTails.map fun call => .customTail call.1 call.2) ++
    (splats.map fun call => .splat call.iterator call.arguments call.reply) ∧
  splats.length ≤ input.length - 1 ∧
  (splats ≠ [] → customTails = [] → conversions.map Prod.fst = input) ∧
  FlattenSplatArguments ops.coreTuple ops.baseIterate conversions customTails splats ∧
  (∀ event ∈ audit.events, ∀ error,
    flattenEventReply event = .error error →
      audit.events.getLast? = some event ∧ result = .error error) ∧
  (match audit.lastWorld with
   | none => audit.world = initial ∧ audit.events = []
   | some lastWorld => audit.world = lastWorld) ∧
  match result with
  | .ok returned =>
      (∀ event ∈ audit.events, ∃ value, flattenEventReply event = .ok value) ∧
      match customTails with
      | [] =>
          conversions.map Prod.fst = input ∧
          splats.length = input.length - 1 ∧
          match input with
          | [] => returned = ops.emptyTuple ∧ audit.events = []
          | _ :: _ =>
              match splats with
              | [] => ∃ original, conversions.getLast? = some (original, .ok returned)
              | _ :: _ => ∃ call, splats.getLast? = some call ∧ call.reply = .ok returned
      | [_] =>
          splats.length = conversions.length ∧
          ∃ call, splats.getLast? = some call ∧ call.reply = .ok returned
      | _ => False
  | .error error =>
      ∃ event, audit.events.getLast? = some event ∧ flattenEventReply event = .error error

/-- Singleton flatten performs precisely one Tuple dispatch and no splat. It
preserves any successful custom result, including a non-Tuple result, and any
thrown Julia value together with all mutation before that throw. Quantification
includes arbitrary value carriers, worlds, selected callees and their results;
no law of a callee or successful-call hypothesis is assumed. Divergence has no
terminal observation and is allowed by the existing Option boundary.
Source: base/multidimensional.jl:91.
Documentation: doc/src/manual/functions.md:666-715 (splatting arbitrary
iterables); base/multidimensional.jl:87-93 (flattening constructor context). -/
def FlattenSingletonRuntime : Prop :=
  ∀ (World Value : Type) (ops : FlattenOps (FlattenPrimitive World Value) Value)
    (value : Value) (world : World),
    match (flattenSingleton (flattenObserveOps ops) value).run
      ({ world := world } : FlattenAudit World Value) with
    | none => True
    | some (result, audit) =>
        FlattenTerminalObservation ops [value] world result audit

/-- Flatten preserves the original left-to-right Tuple-call sequence, completes
those calls before starting splat iteration, and assembles results from right
to left. A selected custom recursive method receives exactly the unprocessed
tail, between those two phases. Without such a method, success uses every
original field once and makes n-1 splats; with a delegated tail, its c processed
prefix fields cause exactly c splats. Any thrown value is the final observed
operation's error, with its world retained. Splat arguments are related to
observed intermediate values by their original positions, independently of
the model's recursive implementation.

The domain is every constructible Julia input Tuple and all arbitrary Any
field payloads. Custom Tuple results may be non-Tuples, may mutate shared
objects, may throw arbitrary values, or may diverge. The actual Core splat
primitive retains nonstandard iteration and tuple-construction errors; there
is no bound on the flattened output imposed as a caller precondition. No
callee correctness law is assumed. The empty method is a necessary concrete
dependency covered by the zero-arity case of this invariant.
Source: base/multidimensional.jl:90-92.
Documentation: doc/src/manual/functions.md:666-715. -/
def FlattenRecursiveRuntime : Prop :=
  ∀ (World Value : Type) (ops : FlattenOps (FlattenPrimitive World Value) Value)
    (input : FlattenArguments Value) (world : World),
    match (flattenTuple (flattenObserveOps ops) input).run
      ({ world := world } : FlattenAudit World Value) with
    | none => True
    | some (result, audit) =>
        FlattenTerminalObservation ops input.values world result audit

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean.Registry

namespace Models2Group3
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

theorem multidimA_flattenSingleton : FlattenSingletonRuntime := by
  intro World Value ops value world
  unfold flattenSingleton flattenObserveOps flattenObserve
  simp only [ExceptT.run_mk, List.nil_append]
  cases h : (ops.tupleConstructor value).run world with
  | none => trivial
  | some pair =>
    rcases pair with ⟨reply, final⟩
    cases reply <;>
      simp [FlattenTerminalObservation, flattenConstructorObservations,
        flattenTailObservations, flattenSplatObservations, FlattenSplatArguments,
        flattenEventReply]

end Models2Group3

def entriesModels2Group3Flatten : List Entry := [
  { id := "multidimensional-flatten-singleton-runtime",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["flatten(I::Tuple{Any})"],
    statement := "Singleton flatten invokes Tuple once on its sole input field, performs no splat, and preserves arbitrary returned or thrown Julia values and mutation.",
    source := "base/multidimensional.jl:91; base/tuple.jl:453-518",
    status := .proven,
    prop := ``Models2Group3.FlattenSingletonRuntime, thm := some ``Models2Group3.multidimA_flattenSingleton,
    notes := "All Any inputs and arbitrary conversion returns are retained; no tuple-return or conversion-correctness law is assumed." },
  { id := "multidimensional-flatten-recursive-runtime",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["flatten(I::Tuple)"],
    statement := "Flatten converts an input prefix from left to right, delegates any selected custom recursive call exactly the remaining suffix, then assembles actual results by right-associated splats, preserving arguments, terminal errors and mutations.",
    source := "base/multidimensional.jl:90-92; base/boot.jl:1257",
    status := .todo,
    prop := ``Models2Group3.FlattenRecursiveRuntime, thm := none,
    notes := "Covers the necessary empty-tuple source90 dependency and real flattenLoop recursion. Core _apply_iterate is the existing runtime primitive boundary; no flattened-output-size premise or primitive-correctness law is imposed." }
]

end JuliaLean.Proofs.base.multidimensional

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

/-- Every coordinate tuple is an actual finite Julia tuple. -/
def ShowTupleArity (index : CI) : Prop :=
  (index.length : Int) ≤ IntTy.max .i64

/-- Arbitrary thrown Julia values can be represented by E. State and partial
output survive errors; none represents genuine nontermination. -/
abbrev ShowObservationM (E S : Type) := ExceptT E (StateT S Option)

/-- Observable display requests, retaining the original IO reference. -/
inductive ShowCall (IORef : Type) where
  | text (io : IORef) (value : String)
  | integer (io : IORef) (value : I64)
  | join (io : IORef) (index : CI) (delimiter : String)

structure ShowEvent (E IORef V : Type) where
  call : ShowCall IORef
  result : Except E V

abbrev ShowRecord (E S IORef V : Type) := S × S × ShowEvent E IORef V

/-- Record an actual operation's result and before/after states. No assumption
is made about what a print writes, returns, mutates, or throws. -/
def observeShowAction {E S IORef V : Type}
    (action : ShowObservationM E S V) (call : ShowCall IORef) :
    ShowObservationM E (S × List (ShowRecord E S IORef V)) V :=
  ExceptT.mk fun (state, events) =>
    match action.run state with
    | none => none
    | some (result, state') =>
        some (result, (state', events ++ [(state, state', ⟨call, result⟩)]))

/-- Instrument the existing dispatch interface; default join still executes
its concrete tuple loop. Custom operations cannot alter the observer's log. -/
def observeShowOps {E S IORef V : Type}
    (ops : ShowOps (ShowObservationM E S) IORef V) :
    ShowOps (ShowObservationM E (S × List (ShowRecord E S IORef V))) IORef V where
  printString := fun io value =>
    observeShowAction (ops.printString io value) (.text io value)
  printInteger := fun io value =>
    observeShowAction (ops.printInteger io value) (.integer io value)
  selectedJoin := fun io index delimiter =>
    (ops.selectedJoin io index delimiter).map fun action =>
      observeShowAction action (.join io index delimiter)

/-- Independent textual-layout specification by mathematical coordinate
position. No first-flag traversal or join model is used in this expectation.
The selected custom-join path has one join request between the delimiters. -/
def expectedShowCalls {IORef : Type} (customJoin : Bool) (io : IORef) (index : CI) :
    List (ShowCall IORef) :=
  if customJoin then
    [.text io "CartesianIndex(", .join io index ", ", .text io ")"]
  else
    [.text io "CartesianIndex("] ++
    index.zipIdx.flatMap (fun (value, position) =>
      if position = 0 then [.integer io value]
      else [.text io ", ", .integer io value]) ++
    [.text io ")"]

/-- Caller state changes consist exactly of the reached dispatch effects,
including partial output immediately before a throw. -/
def ShowStateThread {S Event : Type} (initial final : S)
    (records : List (S × S × Event)) : Prop :=
  (match records.head? with
   | none => final = initial
   | some record => record.1 = initial) ∧
  (∀ (record : S × S × Event), records.getLast? = some record → final = record.2.1) ∧
  (∀ (k : Nat) (left right : S × S × Event),
    records[k]? = some left → records[k + 1]? = some right → left.2.1 = right.1)

/-- Display requests form an ordered prefix of the documented representation
on the original IO object. Success completes the representation and returns
the final closing print's actual value. Failure is exactly a reached call's
exception, with no subsequent call and no rollback of its mutations. -/
def ShowObservation {E S IORef V : Type}
    (expected : List (ShowCall IORef)) (io : IORef) (initial : S)
    (outcome : Option (Except E V × (S × List (ShowRecord E S IORef V)))) : Prop :=
  match outcome with
  | none => True
  | some (result, (final, records)) =>
      let events := records.map (fun record => record.2.2)
      let calls := events.map (fun event => event.call)
      ShowStateThread initial final records ∧
      (∃ remaining, calls ++ remaining = expected) ∧
      (∀ (k : Nat) (event : ShowEvent E IORef V), events[k]? = some event →
        ∀ error : E, event.result = .error error →
          k + 1 = events.length ∧ result = .error error) ∧
      match result with
      | .ok value =>
          calls = expected ∧
          ∃ before, events = before ++ [⟨.text io ")", .ok value⟩]
      | .error error =>
          ∃ before call, events = before ++ [⟨call, .error error⟩]

/-- Full IO-domain display invariant, including arbitrary custom IO dispatch,
arbitrary returned/thrown values, shared-state mutation, and partial output.
On the Base join path the calls describe exactly the ordered comma-separated
coordinate sequence between CartesianIndex delimiters; a selected custom join
is invoked once with the whole stored coordinate tuple. No law about print or
join is assumed, and IO identity never comes from a print's return value.
Source: base/multidimensional.jl:94-98; base/strings/io.jl:308-317,346-354;
doc/src/manual/types.md:1512-1517,1657-1660. -/
def CartesianShowObservationsCorrect : Prop :=
  ∀ (E S IORef V : Type)
    (ops : ShowOps (ShowObservationM E S) IORef V)
    (io : IORef) (index : CI) (state : S), ShowTupleArity index →
    let expected := expectedShowCalls (ops.selectedJoin io index ", ").isSome io index
    let observed := observeShowOps ops
    ShowObservation expected io state ((showCartesianClosed observed io index).run (state, []))

open JuliaLean.Registry

/-- Append this list to the assigned namespace's entriesModels2Group3. -/
def ShowEntries : List Entry := [
  { id := "multidimensional-cartesian-show-observations",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["show(io::IO, i::CartesianIndex)"],
    statement := "CartesianIndex display uses one original IO reference and ordered display calls: the opening delimiter, comma-separated coordinate prints or one selected custom join, and the closing delimiter. It preserves partial mutations and arbitrary exceptions, stops at the first failed call, and returns the final print's actual result.",
    source := "base/multidimensional.jl:94-98; base/strings/io.jl:308-317,346-354; doc/src/manual/types.md:1512-1517,1657-1660",
    status := .todo,
    prop := ``CartesianShowObservationsCorrect, thm := none,
    notes := "Quantifies over arbitrary IO-selected operations, state, return values, and thrown values with no correctness laws. The public show property depends on showJoinDefault and its real finite tuple loop, giving both necessary helper declarations registered coverage. Only machine-constructible tuple arity is required." }
]

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

/-- Machine-constructible tuple arity; coordinates themselves are unrestricted. -/
def AccessTupleArity {α : Type} (fields : List α) : Prop :=
  (fields.length : Int) ≤ IntTy.max .i64

def AccessIntFits (value : Int) : Prop :=
  IntTy.min .i64 ≤ value ∧ value ≤ IntTy.max .i64

/-- Base exceptions and arbitrary user exception values remain distinguishable. -/
abbrev AccessResult (UserError Value : Type) := Except (Sum Error UserError) Value

/-- Effects can mutate shared state, throw Base or arbitrary custom exceptions,
or fail to terminate. State survives both exception channels. -/
abbrev AccessEffects (State UserError : Type) :=
  ExceptT Error (ExceptT UserError (StateT State Option))

def accessResult {UserError Value : Type} :
    Except UserError (Except Error Value) → AccessResult UserError Value
  | .ok (.ok value) => .ok value
  | .ok (.error error) => .error (.inl error)
  | .error error => .error (.inr error)

def accessRun {State UserError Value : Type}
    (action : AccessEffects State UserError Value) (initial : State) :
    Option (AccessResult UserError Value × State) :=
  (action.run.run initial).map fun (result, final) => (accessResult result, final)

/-- Observations record actual arguments, return/error, and before/after state.
No law is assumed about the observed action. -/
def observeAccessAction {S E Event Value : Type}
    (action : AccessEffects S E Value) (event : AccessResult E Value → Event) :
    AccessEffects (S × List (S × S × Event)) E Value :=
  ExceptT.mk (ExceptT.mk fun (state, events) =>
    match action.run.run state with
    | none => none
    | some (result, state') =>
        some (result, (state', events ++ [(state, state', event (accessResult result))])))

/-- A test interpretation with arbitrary actual return, error, and final state.
This is a concrete callee, not a correctness hypothesis on an unknown callee. -/
def accessReply {S E Value : Type} (reply : AccessResult E Value) (final : S) :
    AccessEffects S E Value :=
  ExceptT.mk (ExceptT.mk fun _ =>
    some ((match reply with
      | .ok value => .ok (.ok value)
      | .error (.inl error) => .ok (.error error)
      | .error (.inr error) => .error error), final))

/-- State can change only through reached calls, including when a call throws. -/
def AccessStateThread {S Event : Type} (initial final : S)
    (records : List (S × S × Event)) : Prop :=
  (match records.head? with
   | none => final = initial
   | some record => record.1 = initial) ∧
  (∀ (record : S × S × Event), records.getLast? = some record → final = record.2.1) ∧
  (∀ (k : Nat) (left right : S × S × Event),
    records[k]? = some left → records[k + 1]? = some right → left.2.1 = right.1)

/-- Independent coordinate/error contract: success names a one-based input
position, bounds failure means a representable position outside that interval,
and InexactError means conversion to native Int is impossible. -/
def NumericalCoordinateOutcome {E Other : Type} (fields : CI) (subscript : Int)
    (answer : AccessResult E (Sum I64 Other)) : Prop :=
  match answer with
  | .ok (.inl value) =>
      ∃ position : Nat, (position : Int) + 1 = subscript ∧ fields[position]? = some value
  | .ok (.inr _) => False
  | .error (.inl .boundsError) =>
      AccessIntFits subscript ∧ (subscript < 1 ∨ (fields.length : Int) < subscript)
  | .error (.inl (.inexactError name)) => name = "Int64" ∧ ¬AccessIntFits subscript
  | .error _ => False

inductive CoordinateEvent (E B P C O : Type) where
  | custom (fields : CI) (index : C) (result : AccessResult E (Sum I64 O))
  | size (reference : B) (result : AccessResult E (JInt .i32))
  | data (reference : B) (result : AccessResult E P)
  | limb (pointer : P) (result : AccessResult E (JInt .u64))

def coordinateEventError {E B P C O : Type} : CoordinateEvent E B P C O → Option (Sum Error E)
  | .custom _ _ (.error error) => some error
  | .size _ (.error error) => some error
  | .data _ (.error error) => some error
  | .limb _ (.error error) => some error
  | _ => none

def observeAccessOps {S E B P C O : Type}
    (ops : AccessOps (AccessEffects S E) B P C O) :
    AccessOps (AccessEffects (S × List (S × S × CoordinateEvent E B P C O)) E)
      B P C O where
  bigReads := {
    readSize := fun reference => observeAccessAction (ops.bigReads.readSize reference) (.size reference)
    readData := fun reference => observeAccessAction (ops.bigReads.readData reference) (.data reference)
    loadLimb := fun pointer => observeAccessAction (ops.bigReads.loadLimb pointer) (.limb pointer) }
  customGetindex := fun fields index =>
    observeAccessAction (ops.customGetindex fields index) (.custom fields index)

/-- BigInt accesses keep the original reference and use only a pointer just
read from that reference. No custom-index method is reached on this Base path.
At most six primitive reads occur; conversion and bounds errors are separate. -/
def BigCoordinateObservation {E B P C O : Type} (reference : B) (fields : CI)
    (events : List (CoordinateEvent E B P C O))
    (answer : AccessResult E (Sum I64 O)) : Prop :=
  events.length ≤ 6 ∧
  (∀ (k : Nat) (event : CoordinateEvent E B P C O), events[k]? = some event →
    match event with
    | .custom _ _ _ => False
    | .size actual _ => actual = reference
    | .data actual _ => actual = reference
    | .limb pointer _ =>
        ∃ previous : Nat, previous + 1 = k ∧
          events[previous]? = some (.data reference (.ok pointer))) ∧
  (match answer with
   | .ok (.inl value) => value ∈ fields
   | .ok (.inr _) => False
   | .error (.inl .boundsError) => True
   | .error (.inl (.inexactError name)) =>
       name = "Int64" ∨ ∃ event ∈ events,
         coordinateEventError event = some (.inl (.inexactError name))
   | .error error => ∃ event ∈ events, coordinateEventError event = some error)

/-- Every Integer subtype is included. Native branches have no interface
effects and satisfy the numerical position/error invariant. BigInt preserves
primitive-read provenance, first failure, and state. A custom tuple-index
method is called exactly once with the original tuple/subscript and preserves
its arbitrary value, exception, and mutation. No callee laws are assumed.
Source: base/multidimensional.jl:105; base/tuple.jl:33-34;
base/gmp.jl:369-370,396-407; doc/src/manual/arrays.md:800-820. -/
def CoordinateAccessObservations : Prop :=
  ∀ (S E B P C O : Type) (ops : AccessOps (AccessEffects S E) B P C O)
    (fields : CI) (index : IntegerArgument B C) (initial : S),
    AccessTupleArity fields →
    match accessRun (coordinateGet (observeAccessOps ops) fields index) (initial, []) with
    | none => True
    | some (answer, (final, records)) =>
        let events := records.map (fun record => record.2.2)
        AccessStateThread initial final records ∧
        (∀ (k : Nat) (event : CoordinateEvent E B P C O), events[k]? = some event →
          ∀ error : Sum Error E, coordinateEventError event = some error →
            k + 1 = events.length ∧ answer = .error error) ∧
        (match index with
         | .bits _ value => records = [] ∧ NumericalCoordinateOutcome fields value.val answer
         | .bool value => records = [] ∧
             NumericalCoordinateOutcome fields (if value then 1 else 0) answer
         | .big reference => BigCoordinateObservation reference fields events answer
         | .custom value => events = [.custom fields value answer])

def primitiveAccessOps : AccessOps Result Empty Empty Empty Empty where
  bigReads := { readSize := Empty.elim, readData := Empty.elim, loadLimb := Empty.elim }
  customGetindex := fun _ impossible => nomatch impossible

def primitiveSubscriptValue : IntegerArgument Empty Empty → Int
  | .bits _ value => value.val
  | .bool value => if value then 1 else 0
  | .big impossible => nomatch impossible
  | .custom impossible => nomatch impossible

/-- All Bool and BitInteger subscripts, including every extremum and the
rank-zero tuple, terminate with the exact coordinate or the required error.
InexactError takes precedence over BoundsError for an unrepresentable index.
Source: base/multidimensional.jl:105; base/tuple.jl:33-34. -/
def PrimitiveCoordinateAccessCorrect : Prop :=
  ∀ (fields : CI) (index : IntegerArgument Empty Empty), AccessTupleArity fields →
    NumericalCoordinateOutcome (E := Empty) fields (primitiveSubscriptValue index)
      ((coordinateGet primitiveAccessOps fields index).mapError Sum.inl)

/-- A normalized concrete GMP value for a numerical specification. Allocated
capacity can exceed the used limbs; only the used limbs matter here. The
signed size is a real Cint and the count is bounded by positive Cint capacity. -/
structure CoordinateBigCell where
  size : JInt .i32
  limbs : List (JInt .u64)

def CoordinateBigCell.Valid (cell : CoordinateBigCell) : Prop :=
  cell.size.val.natAbs = cell.limbs.length ∧
  (cell.limbs.length : Int) ≤ IntTy.max .i32 ∧
  ∀ limb : JInt .u64, cell.limbs.getLast? = some limb → 0 < limb.val

/-- Positional base-2^64 interpretation, independent of conversion code. -/
def coordinateMagnitude : List (JInt .u64) → Int
  | [] => 0
  | limb :: rest => limb.val + (2 : Int) ^ 64 * coordinateMagnitude rest

def CoordinateBigCell.value (cell : CoordinateBigCell) : Int :=
  (if cell.size.val < 0 then -1 else 1) * coordinateMagnitude cell.limbs

/-- Concrete immutable memory snapshot for the numerical property. General
mutable and aliased BigInt references remain covered by the observation property.
The otherwise invalid empty load has an explicit exception, never a zero limb. -/
def concreteBigAccessOps : AccessOps Result CoordinateBigCell CoordinateBigCell Empty Empty where
  bigReads := {
    readSize := fun cell => .ok cell.size
    readData := fun cell => .ok cell
    loadLimb := fun cell =>
      match cell.limbs.head? with
      | some limb => .ok limb
      | none => .error .undefRefError }
  customGetindex := fun _ impossible => nomatch impossible

/-- Every constructible normalized BigInt subscript, including multiple limbs,
is interpreted by its mathematical value. Huge values fail conversion before
tuple bounds; no native-size restriction is imposed on the BigInt value.
Source: base/multidimensional.jl:105; base/tuple.jl:34;
base/gmp.jl:68-71,369-370,396-407. -/
def BigIntegerCoordinateAccessCorrect : Prop :=
  ∀ (fields : CI) (index : CoordinateBigCell), AccessTupleArity fields → index.Valid →
    NumericalCoordinateOutcome (E := Empty) fields index.value
      ((coordinateGet concreteBigAccessOps fields (.big index)).mapError Sum.inl)

/-- Any returning custom-index method remains returning, for all possible
return types, exception values, and state mutations. This supplements the
arbitrary-action trace invariant with termination on a concrete total callee.
Source: base/multidimensional.jl:105. -/
def CustomCoordinateRepliesPreserved : Prop :=
  ∀ (S E C O : Type) (fields : CI) (index : C) (initial final : S)
    (reply : AccessResult E (Sum I64 O)), AccessTupleArity fields →
    let ops : AccessOps (AccessEffects S E) Empty Empty C O := {
      bigReads := { readSize := Empty.elim, readData := Empty.elim, loadLimb := Empty.elim }
      customGetindex := fun _ _ => accessReply reply final }
    accessRun (coordinateGet ops fields (.custom index)) initial = some (reply, final)

theorem CustomCoordinateRepliesPreserved_proven : CustomCoordinateRepliesPreserved := by
  intro S E C O fields index initial final reply _
  cases reply with
  | ok value => rfl
  | error err => cases err <;> rfl

inductive GetDefaultEvent (E A D V : Type) where
  | call (array : A) (index : CI) (default : D) (result : AccessResult E V)

def observeGetOps {S E A D V : Type} (ops : GetOps (AccessEffects S E) A D V) :
    GetOps (AccessEffects (S × List (S × S × GetDefaultEvent E A D V)) E) A D V where
  get := fun array index default =>
    observeAccessAction (ops.get array index default) (.call array index default)

/-- Full AbstractArray domain, with no rank, indexing-origin, return-type, or
callee-correctness restriction. The single observed call has the original
array handle, field tuple, and default. Its result, either exception channel,
and mutations survive without extra wrapper actions.
Source: base/multidimensional.jl:108; doc/src/manual/arrays.md:800-820;
doc/src/manual/interfaces.md:214-223. -/
def GetDefaultDispatchObservations : Prop :=
  ∀ (S E A D V : Type) (ops : GetOps (AccessEffects S E) A D V)
    (array : A) (index : CI) (default : D) (initial : S), AccessTupleArity index →
    match accessRun (cartesianGetDefault (observeGetOps ops) array index default) (initial, []) with
    | none => True
    | some (answer, (final, records)) =>
        AccessStateThread initial final records ∧
        records.map (fun record => record.2.2) = [.call array index default answer]

theorem GetDefaultDispatchObservations_proven : GetDefaultDispatchObservations := by
  intro S E A D V ops array index default initial _
  unfold cartesianGetDefault observeGetOps observeAccessAction accessRun
  simp only [ExceptT.run_mk, List.nil_append]
  cases (ops.get array index default).run.run initial with
  | none => trivial
  | some p =>
      rcases p with ⟨res, final⟩
      refine ⟨⟨rfl, ?_, ?_⟩, rfl⟩
      · intro r hr; injection hr with hr; subst hr; rfl
      · intro k l r hl hr; cases k with
        | zero => cases hr
        | succ k => cases hl

/-- All possible total custom get methods represented by arbitrary return or
exception values and arbitrary final states terminate transparently. Defaults
and result values have independent types, so no result coercion is hidden.
Source: base/multidimensional.jl:108. -/
def GetDefaultRepliesPreserved : Prop :=
  ∀ (S E A D V : Type) (array : A) (index : CI) (default : D)
    (initial final : S) (reply : AccessResult E V), AccessTupleArity index →
    let ops : GetOps (AccessEffects S E) A D V := {
      get := fun _ _ _ => accessReply reply final }
    accessRun (cartesianGetDefault ops array index default) initial = some (reply, final)

theorem GetDefaultRepliesPreserved_proven : GetDefaultRepliesPreserved := by
  intro S E A D V array index default initial final reply _
  cases reply with
  | ok value => rfl
  | error err => cases err <;> rfl

open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies

/-- Independent machine extent: OneTo retains its stored stop; other range
counts are congruent to their mathematical cardinality, including overflow. -/
def GetAxisExtent (axis : OrdinalRange64) (extent : I64) : Prop :=
  match axis with
  | .oneTo value => extent = value.stop
  | .unit _ | .stepped _ =>
      (extent.val - (rangeCardinality axis : Int)) % ((2 : Int) ^ 64) = 0

def GetRegionAddress (array : Region64) (index : CI) : Prop :=
  array.length = index.length ∧
  ∀ (position : Nat) (axis : OrdinalRange64) (subscript : I64),
    array[position]? = some axis → index[position]? = some subscript →
    ∃ extent : I64, GetAxisExtent axis extent ∧
      (subscript.val - 1) % ((2 : Int) ^ 64) < extent.val % ((2 : Int) ^ 64)

/-- A concrete Base instantiation of the open array call, using the installed
tagged CartesianIndices tuple-get implementation. Rank agreement is the actual
domain of this concrete specialization; the generic companion property covers
every rank and every other AbstractArray dispatch. Negative unchecked OneTo
stops and full-width lazy ranges remain in this domain.
Source: base/multidimensional.jl:108,400-408; base/abstractarray.jl:1638-1639. -/
def GetDefaultConcreteRegionCorrect : Prop :=
  ∀ (D : Type) (array : Region64) (index : CI) (default : D),
    AccessTupleArity array → (∀ axis ∈ array, RangeConstructible axis) →
    array.length = index.length →
    let ops : GetOps RegionResult Region64 D (Sum CI D) := {
      get := regionGetDefaultSameRank }
    match cartesianGetDefault ops array index default with
    | .ok (.inr value) => value = default ∧ ¬GetRegionAddress array index
    | .ok (.inl result) =>
        GetRegionAddress array index ∧ result.length = array.length ∧
        ∀ (position : Nat) (axis : OrdinalRange64) (subscript : I64),
          array[position]? = some axis → index[position]? = some subscript →
          ∃ coordinate : I64, result[position]? = some coordinate ∧
            (coordinate.val - ((rangeFirst axis).val +
              (subscript.val - 1) * (rangeStep axis).val)) % ((2 : Int) ^ 64) = 0
    | .error _ => False

theorem coordinatewise_iff_forall {A B : Type} (R : A → B → Prop) (xs : List A) (ys : List B) :
    Models1Group5.Coordinatewise R xs ys ↔
      xs.length = ys.length ∧ ∀ (k : Nat) a b, xs[k]? = some a → ys[k]? = some b → R a b := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil =>
          simp only [Models1Group5.Coordinatewise, List.length_nil, true_and]
          constructor
          · intro _ k _ _ hk _
            cases hk
          · intro _
            trivial
      | cons y ys =>
          simp only [Models1Group5.Coordinatewise, List.length_nil, List.length_cons]
          exact ⟨False.elim, fun h => by omega⟩
  | cons x xs ih =>
      cases ys with
      | nil =>
          simp only [Models1Group5.Coordinatewise, List.length_cons, List.length_nil]
          exact ⟨False.elim, fun h => by omega⟩
      | cons y ys =>
          simp only [Models1Group5.Coordinatewise, List.length_cons, ih]
          constructor
          · rintro ⟨hxy, hlen, hrest⟩
            refine ⟨by omega, ?_⟩
            intro k a b ha hb
            cases k with
            | zero => injection ha with ha; injection hb with hb; subst ha hb; exact hxy
            | succ k => exact hrest k a b ha hb
          · rintro ⟨hlen, hall⟩
            refine ⟨hall 0 x y rfl rfl, by omega, ?_⟩
            intro k a b ha hb
            exact hall (k + 1) a b ha hb

theorem getRegionAddress_iff (array : Models1Group5.Region64) (index : CI) :
    Models2Group3.GetRegionAddress array index ↔ Models1Group5.MachineRegionAddress array index := by
  unfold Models2Group3.GetRegionAddress Models1Group5.MachineRegionAddress
  rw [coordinatewise_iff_forall]
  rfl

set_option maxRecDepth 4096 in
theorem getDefaultConcreteRegionCorrect_proven :
    Models2Group3.GetDefaultConcreteRegionCorrect := by
  intro D array index default harity hconst hlen
  have hdom : Models1Group5.RegionDomain array := ⟨harity, hconst⟩
  have h := Models1Group5.Topic9.Models1G5RegionGetDefault_proven D array index default hdom hlen
  unfold Models2Group3.cartesianGetDefault
  dsimp only
  cases hr : Models1Group5.regionGetDefaultSameRank array index default with
  | error e => rw [hr] at h; exact h
  | ok res =>
      rw [hr] at h
      cases res with
      | inr val =>
          exact ⟨h.1, fun haddr => h.2 ((getRegionAddress_iff array index).mp haddr)⟩
      | inl coords =>
          exact ⟨(getRegionAddress_iff array index).mpr h.1, h.2⟩

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean.Registry

/-- Proposed entries to concatenate into the group's single final entries list. -/
def entriesModels2Group3Access : List Entry := [
  { id := "multidimensional-cartesian-coordinate-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["getindex(index::CartesianIndex, i::Integer)"],
    statement := "Coordinate indexing preserves primitive-read provenance, tuple/subscript arguments, state mutations, and the first Base or arbitrary user exception; concrete integer branches obey exact numerical position/error invariants and custom tuple-index dispatch is called once.",
    source := "base/multidimensional.jl:105; base/tuple.jl:33-34; base/gmp.jl:369-370,396-407; doc/src/manual/arrays.md:800-820",
    status := .todo, prop := ``Models2Group3.CoordinateAccessObservations, thm := none,
    notes := "All Integer tags and arbitrary stateful custom methods/memory reads are quantified without callee laws. Covers tupleGetBigInteger through the public coordinateGet dependency." },
  { id := "multidimensional-cartesian-primitive-coordinate-access", juliaFile := "base/multidimensional.jl",
    juliaFns := ["getindex(index::CartesianIndex, i::Integer)"],
    statement := "For every Bool or BitInteger subscript, coordinate indexing returns the original one-based coordinate, raises BoundsError for a representable invalid position, or raises Int64 InexactError before bounds for an unrepresentable subscript.",
    source := "base/multidimensional.jl:105; base/tuple.jl:33-34", status := .todo,
    prop := ``Models2Group3.PrimitiveCoordinateAccessCorrect, thm := none },
  { id := "multidimensional-cartesian-bigint-coordinate-access", juliaFile := "base/multidimensional.jl",
    juliaFns := ["getindex(index::CartesianIndex, i::Integer)"],
    statement := "Every normalized constructible BigInt subscript has exact mathematical coordinate semantics, with Int64 conversion failure preceding bounds; all limb counts and signed values are admitted.",
    source := "base/multidimensional.jl:105; base/tuple.jl:34; base/gmp.jl:68-71,369-370,396-407",
    status := .todo, prop := ``Models2Group3.BigIntegerCoordinateAccessCorrect, thm := none,
    notes := "Concrete GMP memory snapshot instantiation; the companion observation property retains arbitrary mutable/aliased reads. Only actual Cint capacity and normalization invariants are required." },
  { id := "multidimensional-cartesian-custom-coordinate-replies", juliaFile := "base/multidimensional.jl",
    juliaFns := ["getindex(index::CartesianIndex, i::Integer)"],
    statement := "A returning custom tuple-index method preserves every possible native or nonnative result, Base or custom exception, and state mutation; the wrapper does not invent nontermination.",
    source := "base/multidimensional.jl:105", status := .proven,
    prop := ``Models2Group3.CustomCoordinateRepliesPreserved, thm := some ``Models2Group3.CustomCoordinateRepliesPreserved_proven },
  { id := "multidimensional-cartesian-get-default-dispatch", juliaFile := "base/multidimensional.jl",
    juliaFns := ["Base.get(A::AbstractArray, I::CartesianIndex, default)"],
    statement := "Get-with-default makes one tuple-get call with the original array, coordinates, and default, preserving arbitrary return/error and state effects for every array dispatch and indexing origin.",
    source := "base/multidimensional.jl:108; doc/src/manual/arrays.md:800-820; doc/src/manual/interfaces.md:214-223",
    status := .proven, prop := ``Models2Group3.GetDefaultDispatchObservations, thm := some ``Models2Group3.GetDefaultDispatchObservations_proven,
    notes := "No rank equality, conventional-axis assumption, return-type restriction, or callee-correctness law. The array, default, and returned-value types are independent." },
  { id := "multidimensional-cartesian-get-default-replies", juliaFile := "base/multidimensional.jl",
    juliaFns := ["Base.get(A::AbstractArray, I::CartesianIndex, default)"],
    statement := "Every possible return or exception from a total selected tuple-get method is preserved together with its final state, with no coercion to the default's type.",
    source := "base/multidimensional.jl:108", status := .proven,
    prop := ``Models2Group3.GetDefaultRepliesPreserved, thm := some ``Models2Group3.GetDefaultRepliesPreserved_proven },
  { id := "multidimensional-cartesian-get-default-region", juliaFile := "base/multidimensional.jl",
    juliaFns := ["Base.get(A::AbstractArray, I::CartesianIndex, default)"],
    statement := "For same-rank concrete CartesianIndices arrays, get returns the unchanged default exactly outside the machine address domain, and otherwise returns coordinates satisfying the independent affine geometry modulo 2^64.",
    source := "base/multidimensional.jl:108,400-408; base/abstractarray.jl:1638-1639",
    status := .proven, prop := ``Models2Group3.GetDefaultConcreteRegionCorrect, thm := some ``Models2Group3.getDefaultConcreteRegionCorrect_proven,
    notes := "Installed concrete Base tuple-get implementation; no lazy-range cardinality or no-overflow restriction. Companion arbitrary-dispatch property covers other arrays, ranks, and offset indexing." }
]

end JuliaLean.Proofs.base.multidimensional


namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

abbrev RegionMapped (R V N : Type) := Sum (List (RegionShowField R V)) N

/-- Calls visible at the actual dispatch and existing runtime boundaries. -/
inductive RegionShowEvent (IO R V N Return Error : Type) where
  | print (io : IO) (text : String) (reply : Except Error Return)
  | transform (range : R) (reply : Except Error (RegionShowField R V))
  | map (ranges : List (RegionShowRange R)) (reply : Except Error (RegionMapped R V N))
  | splat (head : RegionShowField R V) (tail : N)
      (reply : Except Error (List (RegionShowField R V)))
  | valueShow (io : IO) (mapped : RegionMapped R V N) (reply : Except Error Return)
  | direct (io : IO) (ranges : List (RegionShowRange R)) (reply : Except Error Return)

abbrev RegionShowPrimitive (World Error : Type) := ExceptT Error (StateT World Option)

/-- Audit data is inaccessible to selected user operations. State outside
Except retains mutation even when an arbitrary Julia object is thrown. -/
structure RegionShowAudit (World IO R V N Return Error : Type) where
  world : World
  events : List (RegionShowEvent IO R V N Return Error) := []
  lastWorld : Option World := none

abbrev RegionShowObserved (World IO R V N Return Error : Type) :=
  ExceptT Error (StateT (RegionShowAudit World IO R V N Return Error) Option)

def regionShowObserve {World IO R V N Return Error A : Type}
    (action : RegionShowPrimitive World Error A)
    (record : Except Error A → RegionShowEvent IO R V N Return Error) :
    RegionShowObserved World IO R V N Return Error A :=
  ExceptT.mk fun audit => do
    let (reply, nextWorld) ← action.run audit.world
    pure (reply,
      { world := nextWorld, events := audit.events ++ [record reply], lastWorld := some nextWorld })

/-- Instrument original callees without laws on their values or effects. -/
def regionShowObserveOps {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return) :
    RegionShowOps (RegionShowObserved World IO R V N Return Error) IO R V N Return where
  printString := fun io text => regionShowObserve (ops.printString io text) (.print io text)
  showMapped := fun io mapped => regionShowObserve (ops.showMapped io mapped) (.valueShow io mapped)
  transform := fun range => (ops.transform range).map fun action =>
    regionShowObserve action (.transform range)
  mapSelected := fun _ ranges => (ops.mapSelected (regionShowTransform ops) ranges).map fun action =>
    regionShowObserve action (.map ranges)
  applyIterateOther := fun head tail =>
    regionShowObserve (ops.applyIterateOther head tail) (.splat head tail)
  showSelected := fun io ranges => (ops.showSelected io ranges).map fun action =>
    regionShowObserve action (.direct io ranges)

structure RegionPrintCall (IO Return Error : Type) where
  io : IO
  text : String
  reply : Except Error Return

structure RegionSplatCall (R V N Error : Type) where
  head : RegionShowField R V
  tail : N
  reply : Except Error (List (RegionShowField R V))

structure RegionValueShowCall (IO R V N Return Error : Type) where
  io : IO
  mapped : RegionMapped R V N
  reply : Except Error Return

def regionPrintCalls {IO R V N Return Error : Type}
    (events : List (RegionShowEvent IO R V N Return Error)) :
    List (RegionPrintCall IO Return Error) :=
  events.filterMap fun event => match event with
    | .print io text reply => some ⟨io, text, reply⟩
    | _ => none

def regionTransformCalls {IO R V N Return Error : Type}
    (events : List (RegionShowEvent IO R V N Return Error)) :
    List (R × Except Error (RegionShowField R V)) :=
  events.filterMap fun event => match event with
    | .transform range reply => some (range, reply)
    | _ => none

def regionMapCalls {IO R V N Return Error : Type}
    (events : List (RegionShowEvent IO R V N Return Error)) :
    List (List (RegionShowRange R) × Except Error (RegionMapped R V N)) :=
  events.filterMap fun event => match event with
    | .map ranges reply => some (ranges, reply)
    | _ => none

def regionSplatCalls {IO R V N Return Error : Type}
    (events : List (RegionShowEvent IO R V N Return Error)) :
    List (RegionSplatCall R V N Error) :=
  events.filterMap fun event => match event with
    | .splat head tail reply => some ⟨head, tail, reply⟩
    | _ => none

def regionValueShowCalls {IO R V N Return Error : Type}
    (events : List (RegionShowEvent IO R V N Return Error)) :
    List (RegionValueShowCall IO R V N Return Error) :=
  events.filterMap fun event => match event with
    | .valueShow io mapped reply => some ⟨io, mapped, reply⟩
    | _ => none

def regionReplyError {Error A : Type} : Except Error A → Option Error
  | .ok _ => none
  | .error error => some error

def regionShowEventError {IO R V N Return Error : Type} :
    RegionShowEvent IO R V N Return Error → Option Error
  | .print _ _ reply => regionReplyError reply
  | .transform _ reply => regionReplyError reply
  | .map _ reply => regionReplyError reply
  | .splat _ _ reply => regionReplyError reply
  | .valueShow _ _ reply => regionReplyError reply
  | .direct _ _ reply => regionReplyError reply

/-- Julia's terminal arities give the possible map call depths directly.
The independent search concerns only static selected-method metadata; it
never executes a mapper or duplicates its recursive implementation. -/
def regionMapSelectedDepth {m : Type → Type} [Monad m] {IO R V N Return : Type}
    (ops : RegionShowOps m IO R V N Return) (input : List (RegionShowRange R)) : Option Nat :=
  let lastDepth := if input.length < 32 then input.length - 3 else 0
  (List.range (lastDepth + 1)).find? fun depth =>
    regionShowHasOther (input.drop depth) &&
      (ops.mapSelected (regionShowTransform ops) (input.drop depth)).isSome

/-- Selected element operations in source position order. -/
def regionSelectedTransforms {m : Type → Type} {IO R V N Return : Type}
    (ops : RegionShowOps m IO R V N Return) (input : List (RegionShowRange R)) : List R :=
  input.filterMap fun range => match range with
    | .stored _ => none
    | .other value => if (ops.transform value).isSome then some value else none

/-- Positional projection of expected display fields. OneTo is specified by
its stored stop, not by a model call. Other native tags retain their identity;
custom results come from their observed replies, with no correctness law.
The j-th custom reply is used at the j-th selected original position. -/
def regionExpectedFields {m : Type → Type} {IO R V N Return Error : Type}
    (ops : RegionShowOps m IO R V N Return) (input : List (RegionShowRange R))
    (conversions : List (R × Except Error (RegionShowField R V))) :
    Option (List (RegionShowField R V)) :=
  (List.range input.length).mapM fun position => do
    let range ← input[position]?
    match range with
    | .stored (.oneTo value) => return .integer value.stop
    | .stored value => return .stored value
    | .other value =>
        if (ops.transform value).isSome then
          let reply ← conversions[(regionSelectedTransforms ops (input.take position)).length]?
          match reply.2 with
          | .ok returned => some returned
          | .error _ => none
        else return .range value

/-- Independent concatenation specification. A custom tuple-map result keeps
its complete fields; a non-Tuple at the outermost call remains a non-Tuple.
Only a non-Tuple delegated tail has an actual runtime splat, and the untouched
outer prefix is prepended to that runtime's returned fields. -/
def regionExpectedMapped {m : Type → Type} [Monad m] {IO R V N Return Error : Type}
    (ops : RegionShowOps m IO R V N Return) (input : List (RegionShowRange R))
    (conversions : List (R × Except Error (RegionShowField R V)))
    (maps : List (List (RegionShowRange R) × Except Error (RegionMapped R V N)))
    (splats : List (RegionSplatCall R V N Error)) : Option (RegionMapped R V N) := do
  match regionMapSelectedDepth ops input with
  | none => return .inl (← regionExpectedFields ops input conversions)
  | some depth =>
      let initialPart ← regionExpectedFields ops (input.take depth) conversions
      match maps with
      | [(_, .ok mapped)] =>
          if depth = 0 then return mapped
          match mapped with
          | .inl fields => return .inl (initialPart ++ fields)
          | .inr _ =>
              match splats with
              | [call] =>
                  match call.reply with
                  | .ok fields => return .inl (initialPart.take (depth - 1) ++ fields)
                  | .error _ => none
              | _ => none
      | _ => none

/-- Observable phase, argument, call-count, value-flow, exception, and mutation
invariant. It does not demand any formatting law from an arbitrary IO method.
It does demand the exact fixed delimiter strings and original IO identity,
full ordered transform completion, correct OneTo stops, and exact returned
values before and after any selected custom map method. -/
def RegionShowTerminal {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (input : List (RegionShowRange R)) (initial : World)
    (result : Except Error Return) (audit : RegionShowAudit World IO R V N Return Error) : Prop :=
  let prints := regionPrintCalls audit.events
  let conversions := regionTransformCalls audit.events
  let maps := regionMapCalls audit.events
  let splats := regionSplatCalls audit.events
  let shows := regionValueShowCalls audit.events
  let depth := regionMapSelectedDepth ops input
  let initialPart := match depth with | none => input | some n => input.take n
  1 ≤ prints.length ∧ prints.length ≤ 2 ∧
  (∀ call, prints[0]? = some call → call.io = io ∧ call.text = "CartesianIndices(") ∧
  (∀ call, prints[1]? = some call → call.io = io ∧ call.text = ")") ∧
  maps.length ≤ 1 ∧ splats.length ≤ 1 ∧ shows.length ≤ 1 ∧
  (conversions.map Prod.fst).IsPrefix (regionSelectedTransforms ops initialPart) ∧
  (∀ arguments reply, maps = [(arguments, reply)] →
    ∃ n, depth = some n ∧ arguments = input.drop n ∧
      conversions.map Prod.fst = regionSelectedTransforms ops initialPart) ∧
  (∀ call, splats = [call] →
    ∃ n arguments values,
      depth = some n ∧ 0 < n ∧
      maps = [(arguments, .ok (.inr call.tail))] ∧
      regionExpectedFields ops initialPart conversions = some values ∧
      values[n - 1]? = some call.head) ∧
  (∀ call, shows = [call] →
    call.io = io ∧
    conversions.map Prod.fst = regionSelectedTransforms ops initialPart ∧
    regionExpectedMapped ops input conversions maps splats = some call.mapped ∧
    (match depth with
     | none => maps = [] ∧ splats = []
     | some n => ∃ arguments mapped,
         maps = [(arguments, .ok mapped)] ∧
         (match mapped with
          | .inl _ => splats = []
          | .inr _ => if n = 0 then splats = [] else splats.length = 1))) ∧
  (1 < prints.length → shows.length = 1) ∧
  audit.events =
    ((prints.take 1).map fun call => .print call.io call.text call.reply) ++
    (conversions.map fun call => .transform call.1 call.2) ++
    (maps.map fun call => .map call.1 call.2) ++
    (splats.map fun call => .splat call.head call.tail call.reply) ++
    (shows.map fun call => .valueShow call.io call.mapped call.reply) ++
    ((prints.drop 1).map fun call => .print call.io call.text call.reply) ∧
  (∀ event ∈ audit.events, ∀ error,
    regionShowEventError event = some error →
      audit.events.getLast? = some event ∧ result = .error error) ∧
  (match audit.lastWorld with
   | none => audit.world = initial ∧ audit.events = []
   | some lastWorld => audit.world = lastWorld) ∧
  (match result with
   | .ok returned =>
       prints.length = 2 ∧ shows.length = 1 ∧
       (∀ event ∈ audit.events, regionShowEventError event = none) ∧
       ∃ closing, prints[1]? = some closing ∧ closing.reply = .ok returned
   | .error error =>
       ∃ event, audit.events.getLast? = some event ∧ regionShowEventError event = some error)

/-- Every formed region, including zero-rank, offset/custom ranges, and every
machine-representable tuple arity, obeys the display data-flow invariant.
OneTo's stored stop is distinguished from UnitRange(1,n). All selected calls
are arbitrary: they may mutate shared references, return any value, throw any
object, or diverge. Success/error are examined without imposing a callee law.
The >=32 temporary-array abstraction is the installed tuple-map boundary;
only a selected non-Tuple map tail uses the existing Core splat boundary.
Source: base/multidimensional.jl:315-319,320-321.
Documentation: base/multidimensional.jl:213-293 (CartesianIndices preserves
its component ranges); doc/src/manual/types.md:964-1008 (tuple order/types). -/
def RegionShowRuntime : Prop :=
  ∀ (World IO R V N Return Error : Type)
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (ranges : RegionShowArguments R) (world : World),
    match (showRegion (regionShowObserveOps ops) io ranges).run
      ({ world := world } : RegionShowAudit World IO R V N Return Error) with
    | none => True
    | some (result, audit) => RegionShowTerminal ops io ranges.values world result audit

/-- MIME text/plain selects two-argument show exactly once. A selected method
receives the identical IO and region fields, preserves its arbitrary return
and thrown object, and keeps its final state; the installed fallback obeys
RegionShowRuntime's full delimiter, mapping, tag, and failure invariant.
No assertion that show returns nothing is introduced.
Source: base/multidimensional.jl:322. -/
def RegionPlainShowRuntime : Prop :=
  ∀ (World IO R V N Return Error : Type)
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (ranges : RegionShowArguments R) (world : World),
    match (showRegionPlain (regionShowObserveOps ops) io ranges).run
      ({ world := world } : RegionShowAudit World IO R V N Return Error) with
    | none => True
    | some (result, audit) =>
        match ops.showSelected io ranges.values with
        | none => RegionShowTerminal ops io ranges.values world result audit
        | some _ =>
            audit.events = [.direct io ranges.values result] ∧
            audit.lastWorld = some audit.world

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean.Registry

def entriesModels2Group3RegionShow : List Entry := [
  { id := "multidimensional-region-show-runtime",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["show(io::IO, iter::CartesianIndices)"],
    statement := "Region display prints its fixed opening delimiter, performs the ordered range transformation and selected tuple-map dispatch, shows that actual result, and prints its closing delimiter on the same IO reference. OneTo fields become their stored stops while other native range tags retain identity. Selected results, first errors, final mutation, and the final print's return are preserved.",
    source := "base/multidimensional.jl:315-321; base/tuple.jl:358-401",
    status := .todo, prop := ``Models2Group3.RegionShowRuntime, thm := none,
    notes := "All machine-constructible ranks and arbitrary custom dispatch/state/exception results. Covers regionShowTransform, regionShowMapOps, and tupleMapDispatch including selected recursive tails. Retains installed tuple-map temporary-array abstraction; only a non-Tuple selected tail uses the existing Core applyIterate primitive projection." },
  { id := "multidimensional-region-plain-show-runtime",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["show(io::IO, ::MIME\"text/plain\", iter::CartesianIndices)"],
    statement := "MIME text/plain dispatches once to two-argument show with the identical IO and region. A selected user show preserves its arbitrary result, thrown object, and state; the installed fallback satisfies the complete region display tag, order, delimiter, mapping, and failure invariant.",
    source := "base/multidimensional.jl:322",
    status := .todo, prop := ``Models2Group3.RegionPlainShowRuntime, thm := none,
    notes := "No assertion that a custom show returns nothing, no formatting law for arbitrary IO, and no callee correctness premise." }
]

end JuliaLean.Proofs.base.multidimensional
