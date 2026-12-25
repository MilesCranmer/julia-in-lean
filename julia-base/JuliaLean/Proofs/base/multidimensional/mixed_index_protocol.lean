import JuliaLean.Proofs.base.multidimensional.partition_contracts

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean JuliaLean.base.multidimensional JuliaLean.Registry
namespace Models1Group6
/-!
Independent mixed-index value-level invariants. Success/error/state
laws cover all represented integer tags, custom results, states and operations.
No conversion correctness, injectivity or purity law is assumed. The recording
instance is a concrete permitted custom extension for observing order/failure.
-/

/-! These independent invariants concern the partial value-level mixed-index
model. They do not assert that Julia can construct an aggregate tuple larger
than its native arity limit, or that tuple construction cannot fail before a
later enclosing operation. The source928 inventory row remains blocked. -/
namespace MixedIndices

open JuliaLean.base.multidimensional.Models1Group6

/-- State outside Except retains the state reached before an exception. This
is an observation monad for independent properties, not an extra model callee.
-/
abbrev Effects (State Value : Type) := ExceptT Error (StateM State) Value

/-- Observe a computation's returned value/error together with final state. -/
def observe {State Value : Type} (action : Effects State Value) (initial : State) :
    Except Error Value × State :=
  ExceptT.run action initial

/-- Independent output-slot contribution of a documented input type: an
Integer selects one scalar slot and a CartesianIndex expands to its rank.
These mathematical Nats count tuple/type positions, not Julia machine arithmetic.
Source: base/indices.jl:274-278; base/multidimensional.jl:928,932-935. -/
def Arity {BigRef Custom : Type} : MixedIndex BigRef Custom → Nat
  | .integer _ => 1
  | .cartesian coordinates => coordinates.length

/-- Every successful selected Base mixed conversion has the documented number
of output tuple slots. This includes array-valued custom conversion results:
each occupies one slot. The whole protocol input domain is quantified, with no
assumed conversion law; the next property supplies a nonvacuous failure/effect
contract. Both the source928 body and complete inherited Base dispatch satisfy
the invariant. Source: base/indices.jl:274-278; multidimensional.jl:928,932-935.
-/
def SuccessArity : Prop :=
  ∀ (State ARef BigRef Ptr Custom Value : Type)
    (runtime : MixedIndexRuntime (Effects State) ARef BigRef Ptr Custom Value)
    (array : MixedArray ARef) (indices : List (MixedIndex BigRef Custom))
    (initial final : State) (output : List Value),
    (observe (toIndicesMixedClosed runtime array indices) initial = (.ok output, final) ∨
     observe (toIndicesMixedDispatch runtime array indices) initial = (.ok output, final)) →
    output.length = (indices.map Arity).sum

/-- Appending more indices after an already failing prefix cannot change the
exception or the state reached at failure. This quantifies over all custom
effects and mutable BigInt read behaviors, rather than assuming purity or a
conversion law. It detects evaluating any later suffix after the first error.
Both source928's selected body and its outer Base dispatch obey the law.
Source: base/indices.jl:322-323; base/multidimensional.jl:928,932-935.
-/
def FailurePrefix : Prop :=
  ∀ (State ARef BigRef Ptr Custom Value : Type)
    (runtime : MixedIndexRuntime (Effects State) ARef BigRef Ptr Custom Value)
    (array : MixedArray ARef) (earlier suffix : List (MixedIndex BigRef Custom))
    (initial final : State) (error : Error),
    (observe (toIndicesMixedClosed runtime array earlier) initial = (.error error, final) →
      observe (toIndicesMixedClosed runtime array (earlier ++ suffix)) initial =
        (.error error, final)) ∧
    (observe (toIndicesMixedDispatch runtime array earlier) initial = (.error error, final) →
      observe (toIndicesMixedDispatch runtime array (earlier ++ suffix)) initial =
        (.error error, final))

/-- The original all-machine-Int tuple is unchanged by the more-specific outer
method and causes no runtime effect. `encodeInt` is used only as the supplied
representation embedding; no decoding/injectivity property is assumed.
Arbitrary custom array/index operations and BigInt state are quantified but
must never be invoked in this dispatch case. Source: base/indices.jl:319.
-/
def MachineIntBypass : Prop :=
  ∀ (State ARef BigRef Ptr Custom Value : Type)
    (runtime : MixedIndexRuntime (Effects State) ARef BigRef Ptr Custom Value)
    (array : MixedArray ARef) (values : CI) (initial : State),
    observe (toIndicesMixedDispatch runtime array
      (values.map (fun value => MixedIndex.integer (MixedInteger.bits .i64 value)))) initial =
      (.ok (values.map runtime.encodeInt), initial)

/-- Mixed Integer/Cartesian conversion has no bounds or shape dependence:
replacing the dimensional-indices tuple changes neither result/error nor final
state, for every possible custom runtime protocol. This is a relational
invariance statement, not an equality to a copy of the implementation body.
Source: base/indices.jl:297,306,321-323; multidimensional.jl:928,932-935.
-/
def AxesIrrelevance : Prop :=
  ∀ (State ARef BigRef Ptr Custom Value Axis : Type)
    (runtime : MixedIndexRuntime (Effects State) ARef BigRef Ptr Custom Value)
    (array : MixedArray ARef) (indices : List (MixedIndex BigRef Custom))
    (leftAxes rightAxes : List Axis) (initial : State),
    observe (toIndicesMixedAux runtime array leftAxes indices) initial =
      observe (toIndicesMixedAux runtime array rightAxes indices) initial

/-- The independent tuple expansion described by the CartesianIndex indexing
example in base/indices.jl:300-301. It names expected runtime conversion inputs;
it performs no conversion and has no effect/error implementation.
-/
def ExpandedInputs {BigRef Custom : Type} (indices : List (MixedIndex BigRef Custom)) :
    List (MixedInteger BigRef Custom) :=
  indices.flatMap fun input =>
    match input with
    | .integer value => [value]
    | .cartesian coordinates => coordinates.map (MixedInteger.bits .i64)

/-- Concrete documented custom-array extension for observing sequencing. Each
conversion records its original tagged input, then optionally fails at a chosen
zero-based call ordinal; otherwise it returns the valid machine-Int index zero.
The state is retained even when that custom conversion throws. Ordinary BigInt
or custom-one-argument fallbacks deliberately fail if the model incorrectly
invokes them despite the selected custom-array overload. This is an executable
test protocol, not a supplied correctness law.
Source extension boundary: base/indices.jl:232-243,274-282.
-/
def RecordingRuntime {BigRef Custom : Type} (failAt : Option Nat) (failure : Error) :
    MixedIndexRuntime (Effects (List (MixedInteger BigRef Custom)))
      Unit BigRef Unit Custom I64 where
  encodeInt := id
  bigInteger := {
    readSize := fun _ => throw (.methodError "unexpected BigInt size read")
    readData := fun _ => throw (.methodError "unexpected BigInt pointer read")
    loadLimb := fun _ => throw (.methodError "unexpected BigInt limb load") }
  customInteger := fun _ => throw (.methodError "unexpected one-argument fallback")
  extension := fun _ input => some do
    let previous ← get
    set (previous ++ [input])
    if failAt = some previous.length then throw failure
    return int 0

/-- Every input in a mixed tuple reaches custom scalar conversion in its
documented expanded order, including original machine Int values and coordinates
after a zero-dimensional CartesianIndex. A chosen failing call is the final
observed call, with its recorded state retained. Success returns one index zero
per observed conversion. This checks arbitrary input tuples, all integer tags,
every possible failure ordinal and every exception class, using a concrete
allowed custom extension instead of a correctness assumption.
Source: base/indices.jl:274-282,300-301; multidimensional.jl:928,932-935.
-/
def ConversionOrderAndFailure : Prop :=
  ∀ (BigRef Custom : Type) (indices : List (MixedIndex BigRef Custom))
    (failAt : Option Nat) (failure : Error),
    let expected := ExpandedInputs indices
    let actual := observe
      (toIndicesMixedClosed (RecordingRuntime failAt failure) (.other ()) indices) []
    match failAt with
    | some ordinal =>
        if ordinal < expected.length then
          actual = (.error failure, expected.take (ordinal + 1))
        else
          actual = (.ok (List.replicate expected.length (int 0)), expected)
    | none => actual = (.ok (List.replicate expected.length (int 0)), expected)

end MixedIndices

namespace RefValueProjection

open JuliaLean.base.multidimensional.Models1Group6.RefValueProjection

/-- Read a computation's exact success/error and final shared field store. -/
def observe {Handle Element Extra UserError Value : Type}
    (action : Effects Handle Element Extra UserError Value)
    (initial : Heap Handle Element Extra) :
    Except (Error ⊕ UserError) Value × Heap Handle Element Extra :=
  ExceptT.run action initial

/-- The zero-dimensional native RefValue getter exposes the value currently in
its actual shared cell, or UndefRefError for an undefined reference slot, and
leaves every field and the rest of the world unchanged. The expected value is
an observation of the input heap, not a rerun of the getter implementation.
Only the declared native typed-field projection is covered; the full Ref
signature remains blocked for other subtypes and custom dispatch.
Source: base/multidimensional.jl:1992; base/refvalue.jl:59; refpointer.jl:6-26. -/
def ReadCorrect : Prop :=
  ∀ (Handle Element Extra UserError : Type) (reference : Handle)
    (initial : Heap Handle Element Extra),
    let actual := observe (getIndexZero (UserError := UserError) reference) initial
    actual.2 = initial ∧
    match initial.fields reference with
    | none => actual.1 = .error (.inl .undefRefError)
    | some value => actual.1 = .ok value

/-- Observe the actual selected conversion once, only for a value outside the
field's declared type. This is not a supplied conversion-correctness law: raw
wrong-type returns, arbitrary user errors and all world changes are retained.
The typed case observes no conversion action.
Source: base/Base_compiler.jl:60-64. -/
def ConversionObservation {Handle Element Extra UserError Other : Type}
    (convert : Other → Effects Handle Element Extra UserError (Input Element Other))
    (input : Input Element Other) (initial : Heap Handle Element Extra) :
    Except (Error ⊕ UserError) (Input Element Other) × Heap Handle Element Extra :=
  match input with
  | .typed _ => (.ok input, initial)
  | .other other => observe (convert other) initial

/-- A native zero-dimensional RefValue assignment returns the same reference
identity and changes exactly its shared field to the converted typed payload.
All other fields and external state are exactly as the actual conversion left
them, so alias mutation during conversion is preserved. A conversion exception
passes through unchanged with its state; a wrong-type conversion result raises
TypeError before the final store, with those same prior effects retained.

The contract quantifies over every raw input and every actual conversion action,
including mutations before failure. It uses pointwise heap obligations instead
of the model's functional store update and assumes neither successful conversion
nor a correctness/alias-separation law. It is a promise of the explicit native
RefValue projection; the full Ref method remains blocked.
Source: base/multidimensional.jl:1993; base/refvalue.jl:60;
base/Base_compiler.jl:60-64. -/
def WriteCorrect : Prop :=
  ∀ (Handle Element Extra UserError Other : Type) [DecidableEq Handle]
    (convert : Other → Effects Handle Element Extra UserError (Input Element Other))
    (reference : Handle) (input : Input Element Other) (initial : Heap Handle Element Extra),
    let converted := ConversionObservation convert input initial
    let actual := observe (setIndexZero convert reference input) initial
    match converted.1 with
    | .error error => actual.1 = .error error ∧ actual.2 = converted.2
    | .ok (.other _) => actual.1 = .error (.inl .typeError) ∧ actual.2 = converted.2
    | .ok (.typed value) =>
        actual.1 = .ok reference ∧
        actual.2.fields reference = some value ∧
        (∀ alias, alias = reference → actual.2.fields alias = some value) ∧
        (∀ other, other ≠ reference → actual.2.fields other = converted.2.fields other) ∧
        actual.2.extra = converted.2.extra

end RefValueProjection


/-- Independent aggregate observation of the ordered Core.isa tests. A false
result allows scanning to continue; a true result or an exception is decisive.
This reference is not a recursive implementation of `union_split` and does
not invoke the caller's function. Since the Core test is a pure primitive,
precomputing its result list in the specification introduces no state effects. -/
def UnionSplitFirstObservation {E X T : Type}
    (isaPrimitive : X → T → Except E Bool) (x : X) (hints : List T) :
    Option (Except E Bool) :=
  (hints.map (isaPrimitive x)).find? (fun observation => match observation with
    | .ok false => false
    | _ => true)

/-- Full effect-polymorphic union-splitting protocol. Across every runtime
exception domain, every caller-supplied function and every constructed hint
and argument tuple, the first decisive Core.isa observation determines whether
the helper propagates that exception or performs exactly the original function
application. A true observation hides later invalid hints; exhaustion calls
with the original x and intact args. No correctness, success or purity law is
assumed for function application, and no type-test correctness law is assumed.

Quantifying over the effect container retains state, IO, custom exceptions and
partial/nonterminating computations represented by that container. The only
input-size premise is the actual machine-size limit on Julia tuple arity.
Source: base/multidimensional.jl:2060-2084. -/
def UnionSplitProtocol : Prop :=
  ∀ (m : Type → Type) [Monad m] (E F X T Args O : Type) [MonadExceptOf E m]
    (isaPrimitive : X → T → Except E Bool)
    (applyFunction : F → X → Args → m O)
    (f : F) (x : X) (hints : List T) (args : Args),
    (hints.length : Int) ≤ IntTy.max .i64 →
    JuliaLean.base.multidimensional.Models1Group6.unionSplitClosed
      isaPrimitive applyFunction f x hints args =
      match UnionSplitFirstObservation isaPrimitive x hints with
      | some (.error error) => (throw error : m O)
      | _ => applyFunction f x args

/-- Explicit state-and-exception specialization of the full protocol. A
reached Core.isa error leaves the incoming state untouched. Otherwise the
result and final state are exactly those of one original function call,
including its final state when the call throws. Arbitrary state can record
heap mutation, IO traces and the number/order/arguments of function calls, so
this statement detects duplicated calls, changed arguments and lost effects.
It includes the assigned empty-tuple method as the empty-hints instance.
Source: base/multidimensional.jl:2077-2084. -/
def UnionSplitStateProtocol : Prop :=
  ∀ (E S F X T Args O : Type)
    (isaPrimitive : X → T → Except E Bool)
    (applyFunction : F → X → Args → EStateM E S O)
    (f : F) (x : X) (hints : List T) (args : Args) (initial : S),
    (hints.length : Int) ≤ IntTy.max .i64 →
    (JuliaLean.base.multidimensional.Models1Group6.unionSplitClosed
      isaPrimitive applyFunction f x hints args) initial =
      match UnionSplitFirstObservation isaPrimitive x hints with
      | some (.error error) => EStateM.Result.error error initial
      | _ => applyFunction f x args initial


end Models1Group6

section

namespace Models1Group6.Topic9Group19

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.Proofs.base.multidimensional.Models1Group6


theorem unionSplit_firstObservation
    (m : Type → Type) [Monad m] (E F X T Args O : Type) [MonadExceptOf E m]
    (isaPrimitive : X → T → Except E Bool)
    (applyFunction : F → X → Args → m O)
    (f : F) (x : X) (hints : List T) (args : Args) :
    unionSplitClosed isaPrimitive applyFunction f x hints args =
      match UnionSplitFirstObservation isaPrimitive x hints with
      | some (.error error) => (throw error : m O)
      | _ => applyFunction f x args := by
  induction hints with
  | nil => rfl
  | cons hint rest ih =>
      cases h : isaPrimitive x hint with
      | error error =>
          simp only [unionSplitClosed, h, UnionSplitFirstObservation,
            List.map_cons, List.find?_cons]
      | ok result =>
          cases result with
          | false =>
              simpa only [unionSplitClosed, h, UnionSplitFirstObservation,
                List.map_cons, List.find?_cons] using ih
          | true =>
              simp only [unionSplitClosed, h, UnionSplitFirstObservation,
                List.map_cons, List.find?_cons]


theorem Models1G6UnionSplitProtocol_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.UnionSplitProtocol := by
  intro m inst E F X T Args O instExcept isaPrimitive applyFunction f x hints args _
  exact unionSplit_firstObservation m E F X T Args O isaPrimitive applyFunction f x hints args


theorem Models1G6UnionSplitStateProtocol_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.UnionSplitStateProtocol := by
  intro E S F X T Args O isaPrimitive applyFunction f x hints args initial _
  have h := unionSplit_firstObservation (EStateM E S) E F X T Args O
    isaPrimitive applyFunction f x hints args
  have applied := congrArg (fun action : EStateM E S O => action initial) h
  cases observation : UnionSplitFirstObservation isaPrimitive x hints with
  | none => simpa only [observation] using applied
  | some result =>
      cases result with
      | error error =>
          have ht : (throw error : EStateM E S O) initial =
              EStateM.Result.error error initial := rfl
          simpa only [observation, ht] using applied
      | ok value => simpa only [observation] using applied


theorem refRead_observation (Handle Element Extra UserError : Type)
    (reference : Handle)
    (initial : JuliaLean.base.multidimensional.Models1Group6.RefValueProjection.Heap Handle Element Extra) :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.RefValueProjection.observe
      (JuliaLean.base.multidimensional.Models1Group6.RefValueProjection.getIndexZero
        (UserError := UserError) reference) initial =
    ((match initial.fields reference with
      | none => Except.error (Sum.inl Error.undefRefError)
      | some value => Except.ok value), initial) := by
  change (match initial.fields reference with
    | none => fun state => (Except.error (Sum.inl Error.undefRefError), state)
    | some value => fun state => (Except.ok value, state)) initial = _
  cases initial.fields reference <;> rfl


theorem Models1G6RefvalueRead_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.RefValueProjection.ReadCorrect := by
  intro Handle Element Extra UserError reference initial
  have actual := refRead_observation Handle Element Extra UserError reference initial
  dsimp only
  rw [actual]
  cases initial.fields reference <;> exact ⟨rfl, rfl⟩


theorem refWrite_observation (Handle Element Extra UserError Other : Type)
    [DecidableEq Handle]
    (convert : Other → JuliaLean.base.multidimensional.Models1Group6.RefValueProjection.Effects
      Handle Element Extra UserError
        (JuliaLean.base.multidimensional.Models1Group6.RefValueProjection.Input Element Other))
    (reference : Handle)
    (input : JuliaLean.base.multidimensional.Models1Group6.RefValueProjection.Input Element Other)
    (initial : JuliaLean.base.multidimensional.Models1Group6.RefValueProjection.Heap Handle Element Extra) :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.RefValueProjection.observe
      (JuliaLean.base.multidimensional.Models1Group6.RefValueProjection.setIndexZero
        convert reference input) initial =
    match JuliaLean.Proofs.base.multidimensional.Models1Group6.RefValueProjection.ConversionObservation
      convert input initial with
    | (.error error, final) => (.error error, final)
    | (.ok (.other _), final) => (.error (.inl .typeError), final)
    | (.ok (.typed value), final) =>
        (.ok reference, { final with fields := fun handle =>
          if handle = reference then some value else final.fields handle }) := by
  cases input with
  | typed value => rfl
  | other other =>
      simp only [JuliaLean.Proofs.base.multidimensional.Models1Group6.RefValueProjection.observe,
        JuliaLean.Proofs.base.multidimensional.Models1Group6.RefValueProjection.ConversionObservation,
        JuliaLean.base.multidimensional.Models1Group6.RefValueProjection.setIndexZero,
        JuliaLean.base.multidimensional.Models1Group6.RefValueProjection.setDefault,
        ExceptT.run, Bind.bind, ExceptT.bind, ExceptT.mk, StateT.bind,
        ExceptT.bindCont]
      cases h : convert other initial with
      | mk result final =>
          cases result with
          | error error => rfl
          | ok value => cases value <;> rfl


theorem Models1G6RefvalueWrite_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.RefValueProjection.WriteCorrect := by
  intro Handle Element Extra UserError Other inst convert reference input initial
  have actual := refWrite_observation Handle Element Extra UserError Other
    convert reference input initial
  dsimp only
  rw [actual]
  cases observation :
      JuliaLean.Proofs.base.multidimensional.Models1Group6.RefValueProjection.ConversionObservation
        convert input initial with
  | mk result final =>
      cases result with
      | error error => exact ⟨rfl, rfl⟩
      | ok value =>
          cases value with
          | other other => exact ⟨rfl, rfl⟩
          | typed element =>
              refine ⟨rfl, ?_, ?_, ?_, rfl⟩
              · exact if_pos rfl
              · intro alias equality
                exact if_pos equality
              · intro other different
                exact if_neg different


theorem mixedAux_expanded {m : Type → Type} [Monad m] [LawfulMonad m]
    [MonadExceptOf Error m] {ARef BigRef Ptr Custom V Axis : Type}
    (runtime : MixedIndexRuntime m ARef BigRef Ptr Custom V) (array : MixedArray ARef)
    (axes : List Axis) (indices : List (MixedIndex BigRef Custom)) :
    toIndicesMixedAux runtime array axes indices =
      (MixedIndices.ExpandedInputs indices).mapM (toIndexMixedClosed runtime array) := by
  induction indices generalizing axes with
  | nil => simp only [toIndicesMixedAux, MixedIndices.ExpandedInputs,
      List.flatMap_nil, List.mapM_nil, JuliaLean.base.indices.to_indices_A_inds_Tuple0]
  | cons input rest ih =>
      cases input with
      | integer input =>
          simp only [toIndicesMixedAux, MixedIndices.ExpandedInputs, List.flatMap_cons,
            List.singleton_append, List.mapM_cons, ih]
      | cartesian coordinates =>
          simp only [toIndicesMixedAux, MixedIndices.ExpandedInputs, List.flatMap_cons,
            List.mapM_append, List.mapM_map, ih, Function.comp_def]


theorem recordingStep_run {BigRef Custom : Type} (failAt : Option Nat) (failure : Error)
    (input : MixedInteger BigRef Custom) (previous : List (MixedInteger BigRef Custom)) :
    (toIndexMixedClosed (MixedIndices.RecordingRuntime failAt failure) (.other ()) input)
      previous =
      if failAt = some previous.length then (.error failure, previous ++ [input])
      else (.ok (int 0), previous ++ [input]) := by
  change (if failAt = some previous.length then
      fun state => (Except.error failure, state)
    else fun state => (Except.ok (int 0), state)) (previous ++ [input]) = _
  split <;> rfl


theorem recordingMap_success {BigRef Custom : Type} (failAt : Option Nat) (failure : Error)
    (inputs previous : List (MixedInteger BigRef Custom))
    (noFailure : ∀ ordinal, previous.length ≤ ordinal →
      ordinal < previous.length + inputs.length → failAt ≠ some ordinal) :
    (inputs.mapM (toIndexMixedClosed (MixedIndices.RecordingRuntime failAt failure) (.other ())))
      previous = (.ok (List.replicate inputs.length (int 0)), previous ++ inputs) := by
  induction inputs generalizing previous with
  | nil =>
      rw [List.mapM_nil]
      simp only [List.length_nil, List.replicate_zero, List.append_nil]
      rfl
  | cons input rest ih =>
      have noFirst : failAt ≠ some previous.length :=
        noFailure previous.length (Nat.le_refl _) (by simp only [List.length_cons]; omega)
      have noRest : ∀ ordinal, (previous ++ [input]).length ≤ ordinal →
          ordinal < (previous ++ [input]).length + rest.length → failAt ≠ some ordinal := by
        intro ordinal lower upper
        apply noFailure ordinal
        · simp only [List.length_append, List.length_singleton] at lower
          omega
        · simp only [List.length_append, List.length_singleton] at upper
          simp only [List.length_cons]
          omega
      rw [List.mapM_cons]
      simp only [Bind.bind, ExceptT.bind, ExceptT.mk, StateT.bind, ExceptT.bindCont,
        recordingStep_run, if_neg noFirst]
      rw [ih (previous ++ [input]) noRest]
      simp only [List.length_cons, List.replicate_succ, List.append_assoc,
        List.singleton_append]
      rfl


theorem recordingMap_failure {BigRef Custom : Type} (failAt : Option Nat) (failure : Error)
    (inputs previous : List (MixedInteger BigRef Custom)) (ordinal : Nat)
    (selected : failAt = some (previous.length + ordinal)) (inside : ordinal < inputs.length) :
    (inputs.mapM (toIndexMixedClosed (MixedIndices.RecordingRuntime failAt failure) (.other ())))
      previous = (.error failure, previous ++ inputs.take (ordinal + 1)) := by
  induction inputs generalizing previous ordinal with
  | nil => simp only [List.length_nil] at inside; omega
  | cons input rest ih =>
      cases ordinal with
      | zero =>
          have atFirst : failAt = some previous.length := by
            simpa only [Nat.add_zero] using selected
          rw [List.mapM_cons]
          simp only [Bind.bind, ExceptT.bind, ExceptT.mk, StateT.bind, ExceptT.bindCont,
            recordingStep_run, if_pos atFirst, List.take_succ_cons, List.take_zero]
          rfl
      | succ ordinal =>
          have noFirst : failAt ≠ some previous.length := by
            intro h
            rw [selected] at h
            have equal := Option.some.inj h
            omega
          have atRest : failAt = some ((previous ++ [input]).length + ordinal) := by
            rw [selected]
            congr 1
            simp only [List.length_append, List.length_singleton]
            omega
          have insideRest : ordinal < rest.length := by
            simp only [List.length_cons] at inside
            omega
          rw [List.mapM_cons]
          simp only [Bind.bind, ExceptT.bind, ExceptT.mk, StateT.bind, ExceptT.bindCont,
            recordingStep_run, if_neg noFirst]
          rw [ih (previous ++ [input]) ordinal atRest insideRest]
          simp only [List.take_succ_cons, List.append_assoc, List.singleton_append]
          rfl


theorem Models1G6MixedIndicesOrder_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.MixedIndices.ConversionOrderAndFailure := by
  intro BigRef Custom indices failAt failure
  dsimp only
  simp only [MixedIndices.observe, toIndicesMixedClosed, mixedAux_expanded, ExceptT.run]
  cases failAt with
  | none =>
      have success := recordingMap_success (BigRef := BigRef) (Custom := Custom) none failure
        (MixedIndices.ExpandedInputs indices) [] (by
          intro ordinal _ _
          intro impossible
          cases impossible)
      simpa only [List.nil_append] using success
  | some ordinal =>
      dsimp only
      split
      next inside =>
        have failureRun := recordingMap_failure (BigRef := BigRef) (Custom := Custom)
          (some ordinal) failure (MixedIndices.ExpandedInputs indices) [] ordinal
          (by simp only [List.length_nil, Nat.zero_add]) inside
        simpa only [List.nil_append] using failureRun
      next outside =>
        have success := recordingMap_success (BigRef := BigRef) (Custom := Custom)
          (some ordinal) failure (MixedIndices.ExpandedInputs indices) [] (by
            intro call _ upper equality
            have same := Option.some.inj equality
            simp only [List.length_nil, Nat.zero_add] at upper
            omega)
        simpa only [List.nil_append] using success

end Models1Group6.Topic9Group19

end
end JuliaLean.Proofs.base.multidimensional
