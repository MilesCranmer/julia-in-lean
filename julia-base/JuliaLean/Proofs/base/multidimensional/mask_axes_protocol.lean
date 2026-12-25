import JuliaLean.Proofs.base.multidimensional.except_decidability

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean JuliaLean.base.multidimensional JuliaLean.Registry
namespace Models1Group6

namespace MaskAxesProtocol

open JuliaLean.base.multidimensional.Models1Group6

/-- State remains observable when an operation returns an exception. -/
abbrev Effects (State Value : Type) := ExceptT Error (StateM State) Value

/-- Observe both the exact return/error and the state reached by a computation. -/
def observe {State Value : Type} (action : Effects State Value) (initial : State) :
    Except Error Value × State :=
  ExceptT.run action initial

/-- Lift an actual runtime action while preserving an independent axes-call
counter. This observer executes the action itself, not an assumed law about it.
-/
def preserveCounter {State Value : Type} (action : Effects State Value) :
    Effects (State × Nat) Value :=
  ExceptT.mk fun state =>
    let (result, final) := observe action state.1
    (result, (final, state.2))

/-- Record invocation of the actual axes action, including a failing action. -/
def countAxes {State Value : Type} (action : Effects State Value) :
    Effects (State × Nat) Value :=
  ExceptT.mk fun state =>
    let (result, final) := observe action state.1
    (result, (final, state.2 + 1))

/-- Preserve every underlying equality/custom-missing action and its effects
while leaving the independent axes-call counter unchanged. -/
def counterRuntime {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other) :
    MaskAxesRuntime (Effects (State × Nat)) Axis TypeTag Other where
  equal := fun left right => preserveCounter (runtime.equal left right)
  missingExtension := fun value => (runtime.missingExtension value).map preserveCounter

/-- Public source918 invokes axes(I) once, even when that call or later equality
fails. If axes itself fails, its exception and final state pass through exactly.
A non-Tuple result raises the helper dispatch MethodError with that same state.
The property covers every tuple and every effectful runtime implementation;
no state-purity or conversion/equality premise is used.
Source: base/multidimensional.jl:918.
-/
def AxesObservedOnce : Prop :=
  ∀ (State Axis TypeTag Other NonTuple : Type) [DecidableEq TypeTag]
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (inds : MaskAxisTuple Axis TypeTag)
    (axesAction : Effects State (MaskAxesObservation Axis TypeTag NonTuple)) (initial : State),
    let actual := observe
      (checkindexMaskTupleValue (counterRuntime runtime) inds (countAxes axesAction)) (initial, 0)
    actual.2.2 = 1 ∧
    match observe axesAction initial with
    | (.error error, final) => actual = (.error error, (final, 1))
    | (.ok (.other _), final) =>
        actual = (.error (.methodError "_check_boolean_axes"), (final, 1))
    | (.ok (.tuple _), _) => True

/-- A completed runtime call together with its exact outcome and resulting
state. Native Boolean-context checks do not appear as custom calls.
-/
inductive Event (State Axis TypeTag Other : Type) where
  | equal (left right : MaskAxisOperand Axis TypeTag)
      (result : Except Error (MaskTruth Other)) (stateAfter : State)
  | isMissing (value : MaskTruth Other)
      (result : Except Error (MaskTruth Other)) (stateAfter : State)

/-- The state reached immediately after a recorded runtime operation. -/
def stateAfter {State Axis TypeTag Other : Type} : Event State Axis TypeTag Other → State
  | .equal _ _ _ state => state
  | .isMissing _ _ state => state

/-- Record the actual equality result and state, including errors. -/
def recordEquality {State Axis TypeTag Other : Type}
    (left right : MaskAxisOperand Axis TypeTag) (action : Effects State (MaskTruth Other)) :
    Effects (State × List (Event State Axis TypeTag Other)) (MaskTruth Other) :=
  ExceptT.mk fun state =>
    let (result, final) := observe action state.1
    (result, (final, state.2 ++ [.equal left right result final]))

/-- Record an actual selected custom ismissing call, including its error state. -/
def recordIsMissing {State Axis TypeTag Other : Type}
    (value : MaskTruth Other) (action : Effects State (MaskTruth Other)) :
    Effects (State × List (Event State Axis TypeTag Other)) (MaskTruth Other) :=
  ExceptT.mk fun state =>
    let (result, final) := observe action state.1
    (result, (final, state.2 ++ [.isMissing value result final]))

/-- Transparent instrumentation: each actual runtime operation is executed
once, and its actual result/effects are retained. No correctness assumption is
supplied to the checked method.
-/
def tracingRuntime {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other) :
    MaskAxesRuntime (Effects (State × List (Event State Axis TypeTag Other)))
      Axis TypeTag Other where
  equal := fun left right => recordEquality left right (runtime.equal left right)
  missingExtension := fun value =>
    (runtime.missingExtension value).map (recordIsMissing value)

/-- Expected axis-comparison requests, from tuple pairing followed by trailing
mask axes against the native singleton. If mask axes run out, the pairing ends
and no trailing singleton comparisons are possible. This is a static request
list, with no effect, exception, or recursive implementation.
Source: base/multidimensional.jl:919-920.
-/
def PlannedComparisons {Axis TypeTag : Type}
    (inds axes : MaskAxisTuple Axis TypeTag) :
    List (MaskAxisOperand Axis TypeTag × MaskAxisOperand Axis TypeTag) :=
  (inds.fields.zip axes.fields).map
      (fun pair => (.observed pair.1, .observed pair.2)) ++
    (axes.fields.drop inds.fields.length).map
      (fun field => (.observed field, maskOneToOne))

/-- Equality requests projected from an observed runtime trace. -/
def EqualityCalls {State Axis TypeTag Other : Type}
    (events : List (Event State Axis TypeTag Other)) :
    List (MaskAxisOperand Axis TypeTag × MaskAxisOperand Axis TypeTag) :=
  events.filterMap fun event =>
    match event with
    | .equal left right _ _ => some (left, right)
    | .isMissing _ _ _ => none

/-- Independent truth-context table for an observed call. A result here marks
an irrevocable stop: false, a native TypeError, or the exact external exception.
This is a finite table on completed observations, not a traversal algorithm.
In a trailing context, every raw value first receives its genuinely selected
ismissing call, if any; otherwise the concrete identity default is used.
-/
def TerminalObservation {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other) :
    Event State Axis TypeTag Other → Option (Except Error (Option Bool))
  | .equal _ _ (.error error) _ => some (.error error)
  | .isMissing _ (.error error) _ => some (.error error)
  | .equal _ (.observed _) (.ok value) _ =>
      match value with
      | .bool true => none
      | .bool false => some (.ok (some false))
      | .missing | .other _ => some (.error .typeError)
  | .equal _ (.native _) (.ok value) _ =>
      match runtime.missingExtension value with
      | some _ => none
      | none =>
          match value with
          | .bool true | .missing => none
          | .bool false => some (.ok (some false))
          | .other _ => some (.error .typeError)
  | .isMissing _ (.ok (.bool true)) _ => none
  | .isMissing value (.ok (.bool false)) _ =>
      match value with
      | .bool true => none
      | .bool false => some (.ok (some false))
      | .missing | .other _ => some (.error .typeError)
  | .isMissing _ (.ok .missing) _ => some (.error .typeError)
  | .isMissing _ (.ok (.other _)) _ => some (.error .typeError)

/-- A true trace contains true equality results and only false missing tests of
those true Bool values. Selected Bool ismissing overloads may have effects. -/
def AllEqualTrue {State Axis TypeTag Other : Type}
    (events : List (Event State Axis TypeTag Other)) : Prop :=
  ∀ event ∈ events,
    match event with
    | .equal _ _ result _ => result = .ok (.bool true)
    | .isMissing value result _ =>
        value = .bool true ∧ result = .ok (.bool false)

/-- A successful Missing result has a concrete missing-identity observation or
a selected custom ismissing result of true. Leading comparisons are true;
trailing comparison results are unrestricted raw successful values. Every
selected ismissing result is Bool. The terminating-observation table separately
rules out false/type-error/error outcomes in this successful trace.
-/
def MissingEvidence {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (events : List (Event State Axis TypeTag Other)) : Prop :=
  (∀ event ∈ events,
    match event with
    | .equal _ (.observed _) result _ => result = .ok (.bool true)
    | .equal _ (.native _) result _ => ∃ value, result = .ok value
    | .isMissing _ result _ => ∃ value, result = .ok (.bool value)) ∧
  ∃ event ∈ events,
    match event with
    | .equal _ (.native _) (.ok .missing) _ =>
        match runtime.missingExtension .missing with
        | none => True
        | some _ => False
    | .isMissing _ (.ok (.bool true)) _ => True
    | _ => False

/-- Full raw-result/effect trace contract at the inherited runtime boundary.

Comparison calls form a prefix of the static documented pairing. Every
terminating observation is the last call and fixes both result and final state.
Custom ismissing is invoked exactly after an eligible trailing raw value,
and never for a leading Boolean context. Success, Missing, false, external
errors, native TypeError, and source tuple BoundsError have independent trace
evidence. All mutable state must be the state of the last executed runtime
operation, or the original state when there were no such calls.

The property quantifies over the complete protocol, including arbitrary custom
effects and raw return values, without a correctness law. It is falsified by
the old false-on-exhaustion dispatcher, Bool-only Missing handling, reordered
comparisons, evaluation after false/error, or discarded error-state updates.
Source: base/multidimensional.jl:918-920; anyall.jl:203-220,238-257.
-/
def CompleteTrace : Prop :=
  ∀ (State Axis TypeTag Other : Type) [DecidableEq TypeTag]
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (inds axes : MaskAxisTuple Axis TypeTag) (initial : State),
    let (result, finalAndEvents) := observe
      (checkBooleanAxesRaw (tracingRuntime runtime) inds axes) (initial, [])
    let final := finalAndEvents.1
    let events := finalAndEvents.2
    let calls := EqualityCalls events
    let planned := PlannedComparisons inds axes
    calls = planned.take calls.length ∧ calls.length ≤ planned.length ∧
    final = (match events.getLast? with | none => initial | some event => stateAfter event) ∧
    (∀ before event after expected,
      events = before ++ event :: after →
      TerminalObservation runtime event = some expected →
      after = [] ∧ result = expected ∧ final = stateAfter event) ∧
    (∀ before left native value after previous,
      events = before ++ Event.equal left (.native native) (.ok value) previous :: after →
      match runtime.missingExtension value with
      | none => True
      | some _ => ∃ observed next rest,
          after = Event.isMissing value observed next :: rest) ∧
    (∀ before value observed next after,
      events = before ++ Event.isMissing value observed next :: after →
      ∃ earlier left native previous,
        before = earlier ++ [Event.equal left (.native native) (.ok value) previous] ∧
        (match runtime.missingExtension value with | none => False | some _ => True)) ∧
    match result with
    | .ok (some true) =>
        inds.fields.length ≤ axes.fields.length ∧ calls = planned ∧ AllEqualTrue events
    | .ok none =>
        inds.fields.length ≤ axes.fields.length ∧ calls = planned ∧ MissingEvidence runtime events
    | .ok (some false) =>
        ∃ event, events.getLast? = some event ∧
          TerminalObservation runtime event = some (.ok (some false))
    | .error error =>
        (∃ event, events.getLast? = some event ∧
          TerminalObservation runtime event = some (.error error)) ∨
        (error = .boundsError ∧ axes.fields.length < inds.fields.length ∧
          calls = planned ∧ AllEqualTrue events)

end MaskAxesProtocol


/-!
Independent source903 contract for recursive Boolean-mask dispatch.
The full represented effect/error/raw-result protocol is quantified. Selected
extensions are observed actions, never assumed correctness laws.
-/

namespace LogicalMaskProtocol

open JuliaLean.base.multidimensional.Models1Group6

abbrev Effects (State Value : Type) := MaskAxesProtocol.Effects State Value

/-- Exactly one reached external entry point: a selected custom checkindex
action, or axes on the terminal native Boolean-array receiver. -/
inductive Request (MaskRef : Type) where
  | extension (receiver : BooleanMaskRef MaskRef)
  | axes (reference : MaskRef)

/-- Execute an actual runtime action without changing the request trace. -/
def preserveRequests {State MaskRef Value : Type} (action : Effects State Value) :
    Effects (State × List (Request MaskRef)) Value :=
  ExceptT.mk fun state =>
    let (result, final) := MaskAxesProtocol.observe action state.1
    (result, (final, state.2))

/-- Record the exact reached receiver while preserving the action's raw result,
error and final state. Failing actions still contribute their single request. -/
def recordAction {State MaskRef Value : Type} (request : Request MaskRef)
    (action : Effects State Value) : Effects (State × List (Request MaskRef)) Value :=
  ExceptT.mk fun state =>
    let (result, final) := MaskAxesProtocol.observe action state.1
    (result, (final, state.2 ++ [request]))

/-- Preserve every actual axis equality and selected ismissing action. -/
def tracingAxisRuntime {State MaskRef Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other) :
    MaskAxesRuntime (Effects (State × List (Request MaskRef))) Axis TypeTag Other where
  equal := fun left right => preserveRequests (runtime.equal left right)
  missingExtension := fun value => (runtime.missingExtension value).map preserveRequests

/-- Observe the actual selected custom checkindex action or terminal axes call,
without modifying selection, ordinary Base dispatch, results or effects. -/
def tracingRuntime {State MaskRef Axis TypeTag Other NonTuple : Type}
    (runtime : LogicalMaskRuntime (Effects State) MaskRef Axis TypeTag Other NonTuple) :
    LogicalMaskRuntime (Effects (State × List (Request MaskRef)))
      MaskRef Axis TypeTag Other NonTuple where
  axisRuntime := tracingAxisRuntime runtime.axisRuntime
  axes := fun reference => recordAction (.axes reference) (runtime.axes reference)
  extension := fun inds receiver =>
    (runtime.extension inds receiver).map (fun action => recordAction (.extension receiver) action)

/-- Static immutable receiver ancestry, including the final non-LogicalIndex
Boolean array. This mathematical list is an observation of field structure;
no Julia list/array/tuple of this path is constructed by the model. -/
def ReceiverPath {MaskRef : Type} : BooleanMaskRef MaskRef → List (BooleanMaskRef MaskRef)
  | receiver@(.terminal _) => [receiver]
  | receiver@(.logical _ mask _) => receiver :: ReceiverPath mask

/-- Last actual Boolean-array reference in the immutable field chain. -/
def TerminalReference {MaskRef : Type} : BooleanMaskRef MaskRef → MaskRef
  | .terminal reference => reference
  | .logical _ mask _ => TerminalReference mask

/-- Independently select custom methods from a static ancestor list. Filtering
and taking its first entry identifies which actual action is reached; later
actions are not executed by this observation. No correct-result law is supplied.
-/
def SelectedActions {State MaskRef Axis TypeTag Other NonTuple : Type}
    (runtime : LogicalMaskRuntime (Effects State) MaskRef Axis TypeTag Other NonTuple)
    (inds : MaskAxisTuple Axis TypeTag) (mask : BooleanMaskRef MaskRef) :
    List (BooleanMaskRef MaskRef × Effects State (MaskTruth Other)) :=
  (ReceiverPath mask).filterMap fun receiver =>
    (runtime.extension inds receiver).map (fun action => (receiver, action))

/-- Source903 ignores its outer cached count and forwards through the actual
Boolean-mask dispatch chain. The first genuinely selected custom action is
executed once and its exact raw value/error and final state are returned. If
there is no selected extension on the chain, axes is called once on the terminal
non-LogicalIndex mask, and no intermediate logical mask is treated as that
terminal array. An axes error or non-Tuple result has the exact specified
exception and retained final state.

All receiver shapes, nested counts, raw values, errors, mutable states, actual
extension actions and malformed axes results are included. Changing the outer
cache changes neither dispatch nor observations. A selected custom method may
inspect a nested receiver's cache, so no false blanket independence claim is
made about nested counts. The expected receiver is computed from a static path
and first-match selection, not by rerunning the recursive model algorithm.
Source: base/multidimensional.jl:834-837,903,918-920;
base/abstractarray.jl:731-750.
-/
def MaskReferenceAndCacheIndependence : Prop :=
  ∀ (State MaskRef Axis TypeTag Other NonTuple : Type) [DecidableEq TypeTag]
    (runtime : LogicalMaskRuntime (Effects State) MaskRef Axis TypeTag Other NonTuple)
    (inds : MaskAxisTuple Axis TypeTag)
    (logical : LogicalIndex (BooleanMaskRef MaskRef))
    (replacementCount : I64) (initial : State),
    let traced := tracingRuntime runtime
    let actual := MaskAxesProtocol.observe
      (checkindexLogicalTupleValue traced inds logical) (initial, [])
    let replaced : LogicalIndex (BooleanMaskRef MaskRef) := ⟨logical.mask, replacementCount⟩
    actual = MaskAxesProtocol.observe
      (checkindexLogicalTupleValue traced inds replaced) (initial, []) ∧
    match (SelectedActions runtime inds logical.mask).head? with
    | some (receiver, action) =>
        let result := MaskAxesProtocol.observe action initial
        actual = (result.1, (result.2, [.extension receiver]))
    | none =>
        let reference := TerminalReference logical.mask
        actual.2.2 = [.axes reference] ∧
        match MaskAxesProtocol.observe (runtime.axes reference) initial with
        | (.error error, final) => actual = (.error error, (final, [.axes reference]))
        | (.ok (.other _), final) =>
            actual = (.error (.methodError "_check_boolean_axes"), (final, [.axes reference]))
        | (.ok (.tuple _), _) => True

end LogicalMaskProtocol



/-- The type predicate for removing a zero-dimensional Cartesian index. -/
def RetainIndexItem {Other : Type} :
    JuliaLean.base.multidimensional.Models1Group6.IndexItem Other → Bool
  | .cartesian [] => false
  | _ => true

/-- The internal zero-dimensional-elision pass is a stable filter: it removes
exactly CartesianIndex{0}, preserves all other values and their order, and
handles these indices anywhere in a heterogeneous tuple.
Source: base/multidimensional.jl:929 and base/indices.jl:314-315. -/
def DropZeroDimStableFilter : Prop :=
  ∀ (Other : Type)
    (indices : List (JuliaLean.base.multidimensional.Models1Group6.IndexItem Other)),
    JuliaLean.base.multidimensional.Models1Group6.dropZeroDim indices =
      indices.filter RetainIndexItem

end Models1Group6
section

namespace Models1Group6.Topic9

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6

theorem Models1G6DropZeroDimensional_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.DropZeroDimStableFilter := by
  intro Other indices
  induction indices with
  | nil => rfl
  | cons head rest ih =>
    cases head with
    | other value =>
      simpa only [Models1Group6.dropZeroDim,
        JuliaLean.Proofs.base.multidimensional.Models1Group6.RetainIndexItem,
        List.filter_cons, Bool.true_eq, if_true] using congrArg (List.cons (IndexItem.other value)) ih
    | cartesian coordinates =>
      cases coordinates with
      | nil =>
        simpa only [Models1Group6.dropZeroDim,
          JuliaLean.base.multidimensional.dropZeroDim,
          JuliaLean.Proofs.base.multidimensional.Models1Group6.RetainIndexItem,
          List.filter_cons, Bool.false_eq_true, if_false] using ih
      | cons first tail =>
        simpa only [Models1Group6.dropZeroDim,
          JuliaLean.Proofs.base.multidimensional.Models1Group6.RetainIndexItem,
          List.filter_cons, Bool.true_eq, if_true] using
          congrArg (List.cons (IndexItem.cartesian (first :: tail))) ih

end Models1Group6.Topic9

namespace Models1Group6.Topic9

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6

def pr_preserve {State Extra Value : Type} (action : JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.Effects State Value) :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.Effects (State × Extra) Value :=
  ExceptT.mk fun state =>
    let (result, final) := ExceptT.run action state.1
    (result, (final, state.2))

theorem pr_preserve_pure {State Extra Value : Type} (value : Value) :
    pr_preserve (Extra := Extra) (pure value : JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.Effects State Value) = pure value := by
  rfl

theorem pr_preserve_bind {State Extra Value Result : Type}
    (action : JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.Effects State Value) (next : Value → JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.Effects State Result) :
    pr_preserve (Extra := Extra) (action >>= next) =
      (pr_preserve action >>= fun value => pr_preserve (next value)) := by
  funext state
  rcases state with ⟨state, extra⟩
  cases h : ExceptT.run action state with
  | mk result final =>
    simp only [ExceptT.run] at h
    cases result <;>
      simp only [pr_preserve, ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind,
        ExceptT.bindCont, StateT.bind, Pure.pure, StateT.pure, h]

def pr_preserveRuntime {State Extra Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.Effects State) Axis TypeTag Other) :
    MaskAxesRuntime (JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.Effects (State × Extra)) Axis TypeTag Other where
  equal := fun left right => pr_preserve (runtime.equal left right)
  missingExtension := fun value => (runtime.missingExtension value).map pr_preserve

theorem pr_preserve_requireBool {State Extra Other : Type} (value : MaskTruth Other) :
    maskRequireBool (m := JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.Effects (State × Extra)) value =
      pr_preserve (maskRequireBool (m := JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.Effects State) value) := by
  cases value <;> rfl

theorem pr_preserve_isMissing {State Extra Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.Effects State) Axis TypeTag Other) (value : MaskTruth Other) :
    maskIsMissing (pr_preserveRuntime (Extra := Extra) runtime) value =
      pr_preserve (maskIsMissing runtime value) := by
  cases h : runtime.missingExtension value with
  | none =>
    cases value <;> simp only [maskIsMissing, pr_preserveRuntime, h, Option.map_none] <;> rfl
  | some action => simp only [maskIsMissing, pr_preserveRuntime, h, Option.map_some]

theorem pr_preserve_allRecursive {State Extra Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.Effects State) Axis TypeTag Other)
    (predicate : MaskAxisField Axis TypeTag → JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.Effects State (MaskTruth Other))
    (fields : List (MaskAxisField Axis TypeTag)) (anymissing : Bool) :
    maskAllTupleRecursive (pr_preserveRuntime (Extra := Extra) runtime)
      (fun field => pr_preserve (predicate field)) anymissing fields =
      pr_preserve (maskAllTupleRecursive runtime predicate anymissing fields) := by
  induction fields generalizing anymissing with
  | nil => rfl
  | cons field rest ih =>
    simp only [maskAllTupleRecursive, pr_preserve_bind, pr_preserve_requireBool,
      pr_preserve_isMissing]
    congr 1
    funext value
    congr 1
    funext missingValue
    congr 1
    funext missing
    cases missing <;> simp only [Bool.false_eq_true, if_false, if_true]
    · simp only [pr_preserve_bind]
      congr 1
      funext valueIsTrue
      cases valueIsTrue <;> simp only [Bool.false_eq_true, if_false, if_true,
        ih, pr_preserve_pure]
    · exact ih true

end Models1Group6.Topic9

namespace Models1Group6.Topic9

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6

theorem pr_preserve_allLoopAux {State Extra Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.Effects State) Axis TypeTag Other)
    (predicate : MaskAxisField Axis TypeTag → JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.Effects State (MaskTruth Other))
    (fields remaining : List (MaskAxisField Axis TypeTag)) (anymissing : Bool) (index : I64) :
    maskAllTupleLoop.loop (pr_preserveRuntime (Extra := Extra) runtime)
      (fun field => pr_preserve (predicate field)) fields anymissing index remaining =
      pr_preserve (maskAllTupleLoop.loop runtime predicate fields anymissing index remaining) := by
  induction remaining generalizing anymissing index with
  | nil =>
    simp only [maskAllTupleLoop.loop]
    split <;> rfl
  | cons field rest ih =>
    simp only [maskAllTupleLoop.loop]
    split
    · rfl
    · simp only [pr_preserve_bind, pr_preserve_requireBool, pr_preserve_isMissing]
      congr 1
      funext value
      congr 1
      funext missingValue
      congr 1
      funext missing
      cases missing <;> simp only [Bool.false_eq_true, if_false, if_true]
      · simp only [pr_preserve_bind]
        congr 1
        funext valueIsTrue
        cases valueIsTrue <;> simp only [Bool.false_eq_true, if_false, if_true,
          ih, pr_preserve_pure]
      · exact ih true _

theorem pr_preserve_allLoop {State Extra Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.Effects State) Axis TypeTag Other)
    (predicate : MaskAxisField Axis TypeTag → JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.Effects State (MaskTruth Other))
    (fields : List (MaskAxisField Axis TypeTag)) :
    maskAllTupleLoop (pr_preserveRuntime (Extra := Extra) runtime)
      (fun field => pr_preserve (predicate field)) fields =
      pr_preserve (maskAllTupleLoop runtime predicate fields) := by
  exact pr_preserve_allLoopAux runtime predicate fields fields false (int 1)

theorem pr_preserve_all {State Extra Axis TypeTag Other : Type} [DecidableEq TypeTag]
    (runtime : MaskAxesRuntime (JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.Effects State) Axis TypeTag Other)
    (predicate : MaskAxisField Axis TypeTag → JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.Effects State (MaskTruth Other))
    (fields : List (MaskAxisField Axis TypeTag)) :
    maskAllTuple (pr_preserveRuntime (Extra := Extra) runtime)
      (fun field => pr_preserve (predicate field)) fields =
      pr_preserve (maskAllTuple runtime predicate fields) := by
  unfold maskAllTuple
  split
  · exact pr_preserve_allLoop runtime predicate fields
  · exact pr_preserve_allRecursive runtime predicate fields false

theorem pr_preserve_axesAux {State Extra Axis TypeTag Other : Type} [DecidableEq TypeTag]
    (runtime : MaskAxesRuntime (JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.Effects State) Axis TypeTag Other)
    (inds axes : List (MaskAxisField Axis TypeTag)) :
    checkBooleanAxesRawAux (pr_preserveRuntime (Extra := Extra) runtime) inds axes =
      pr_preserve (checkBooleanAxesRawAux runtime inds axes) := by
  induction inds generalizing axes with
  | nil => exact pr_preserve_all runtime _ axes
  | cons axis rest ih =>
    cases axes with
    | nil => rfl
    | cons other axes =>
      simp only [checkBooleanAxesRawAux, pr_preserveRuntime, pr_preserve_bind,
        pr_preserve_requireBool]
      congr 1
      funext value
      congr 1
      funext equal
      cases equal with
      | false => rfl
      | true => exact ih axes

theorem pr_preserve_axes {State Extra Axis TypeTag Other : Type} [DecidableEq TypeTag]
    (runtime : MaskAxesRuntime (JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.Effects State) Axis TypeTag Other)
    (inds axes : MaskAxisTuple Axis TypeTag) :
    checkBooleanAxesRaw (pr_preserveRuntime (Extra := Extra) runtime) inds axes =
      pr_preserve (checkBooleanAxesRaw runtime inds axes) :=
  pr_preserve_axesAux runtime inds.fields axes.fields

end Models1Group6.Topic9

namespace Models1Group6.Topic9

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6

namespace pr_Axes

open JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol

theorem observed {State Axis TypeTag Other NonTuple : Type} [DecidableEq TypeTag]
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (inds : MaskAxisTuple Axis TypeTag)
    (action : Effects State (MaskAxesObservation Axis TypeTag NonTuple))
    (initial : State) (counter : Nat) :
    observe (checkindexMaskTupleValue (counterRuntime runtime) inds (countAxes action))
      (initial, counter) =
      match observe action initial with
      | (.error error, final) => (.error error, (final, counter + 1))
      | (.ok (.other _), final) =>
          (.error (.methodError "_check_boolean_axes"), (final, counter + 1))
      | (.ok (.tuple axes), final) =>
          let result := observe (checkBooleanAxesRaw runtime inds axes) final
          (result.1, (result.2, counter + 1)) := by
  have hRuntime : counterRuntime runtime = pr_preserveRuntime runtime := rfl
  rw [hRuntime]
  unfold checkindexMaskTupleValue
  have hAxes : ∀ axes, checkBooleanAxesRaw (pr_preserveRuntime (Extra := Nat) runtime) inds axes =
      pr_preserve (checkBooleanAxesRaw runtime inds axes) := fun axes => pr_preserve_axes runtime inds axes
  simp only [hAxes]
  cases h : observe action initial with
  | mk result final =>
    cases result with
    | error error =>
      simp only [observe, countAxes, pr_preserve, ExceptT.run, ExceptT.mk,
        Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind, Pure.pure,
        ExceptT.pure, StateT.pure] at h ⊢
      rw [h]
      rfl
    | ok value =>
      cases value <;>
        simp only [observe, countAxes, pr_preserve, ExceptT.run, ExceptT.mk,
          Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind, Pure.pure,
          ExceptT.pure, StateT.pure] at h ⊢ <;>
        rw [h] <;> rfl

end pr_Axes

theorem Models1G6MaskAxesObservation_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.AxesObservedOnce := by
  intro State Axis TypeTag Other NonTuple inst runtime inds action initial
  dsimp only
  rw [pr_Axes.observed]
  cases h : JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.observe
      action initial with
  | mk result final =>
    cases result with
    | error error => exact ⟨rfl, rfl⟩
    | ok value =>
      cases value with
      | other value => exact ⟨rfl, rfl⟩
      | tuple axes => exact ⟨rfl, True.intro⟩

end Models1Group6.Topic9

namespace Models1Group6.Topic9

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6

namespace pr_LogicalMask

open JuliaLean.Proofs.base.multidimensional.Models1Group6.LogicalMaskProtocol

theorem dispatch {State MaskRef Axis TypeTag Other NonTuple : Type} [DecidableEq TypeTag]
    (runtime : LogicalMaskRuntime (Effects State) MaskRef Axis TypeTag Other NonTuple)
    (inds : MaskAxisTuple Axis TypeTag) (mask : BooleanMaskRef MaskRef) :
    checkindexBooleanMaskValue (tracingRuntime runtime) inds mask =
      match (SelectedActions runtime inds mask).head? with
      | some (receiver, action) => recordAction (.extension receiver) action
      | none => do
          let result ← checkindexMaskTupleValue (tracingAxisRuntime runtime.axisRuntime) inds
            (recordAction (.axes (TerminalReference mask)) (runtime.axes (TerminalReference mask)))
          return logicalMaskBaseResult result := by
  induction mask with
  | terminal reference =>
    cases h : runtime.extension inds (.terminal reference) with
    | none =>
      simp only [checkindexBooleanMaskValue, tracingRuntime, h, Option.map_none,
        SelectedActions, ReceiverPath, List.filterMap_cons, List.filterMap_nil,
        List.head?_nil, TerminalReference]
    | some action =>
      simp only [checkindexBooleanMaskValue, tracingRuntime, h, Option.map_some,
        SelectedActions, ReceiverPath, List.filterMap_cons, List.filterMap_nil,
        List.head?_cons]
  | logical reference child count ih =>
    cases h : runtime.extension inds (.logical reference child count) with
    | none =>
      simpa only [checkindexBooleanMaskValue, tracingRuntime, h, Option.map_none,
        SelectedActions, ReceiverPath, List.filterMap_cons, TerminalReference] using ih
    | some action =>
      simp only [checkindexBooleanMaskValue, tracingRuntime, h, Option.map_some,
        SelectedActions, ReceiverPath, List.filterMap_cons, List.head?_cons]

theorem terminal {State MaskRef Axis TypeTag Other NonTuple : Type} [DecidableEq TypeTag]
    (runtime : LogicalMaskRuntime (Effects State) MaskRef Axis TypeTag Other NonTuple)
    (inds : MaskAxisTuple Axis TypeTag) (reference : MaskRef) (initial : State) :
    let actual := JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.observe
      (do
        let result ← checkindexMaskTupleValue (tracingAxisRuntime runtime.axisRuntime) inds
          (recordAction (.axes reference) (runtime.axes reference))
        pure (logicalMaskBaseResult (Other := Other) result)) (initial, [])
    actual.2.2 = [.axes reference] ∧
    match JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.observe
        (runtime.axes reference) initial with
    | (.error error, final) => actual = (.error error, (final, [.axes reference]))
    | (.ok (.other _), final) =>
        actual = (.error (.methodError "_check_boolean_axes"), (final, [.axes reference]))
    | (.ok (.tuple _), _) => True := by
  have hRuntime : tracingAxisRuntime (MaskRef := MaskRef) runtime.axisRuntime =
      pr_preserveRuntime runtime.axisRuntime := rfl
  rw [hRuntime]
  unfold checkindexMaskTupleValue
  have hAxes : ∀ axes, checkBooleanAxesRaw
      (pr_preserveRuntime (Extra := List (Request MaskRef)) runtime.axisRuntime) inds axes =
        pr_preserve (checkBooleanAxesRaw runtime.axisRuntime inds axes) :=
    fun axes => pr_preserve_axes runtime.axisRuntime inds axes
  simp only [hAxes]
  cases h : JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.observe
      (runtime.axes reference) initial with
  | mk result final =>
    cases result with
    | error error =>
      simp only [JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.observe,
        recordAction, pr_preserve, ExceptT.run, ExceptT.mk,
        Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind, Pure.pure,
        ExceptT.pure, StateT.pure] at h ⊢
      rw [h]
      exact ⟨rfl, rfl⟩
    | ok value =>
      cases value with
      | other value =>
        simp only [JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.observe,
          recordAction, pr_preserve, ExceptT.run, ExceptT.mk,
          Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind, Pure.pure,
          ExceptT.pure, StateT.pure] at h ⊢
        rw [h]
        exact ⟨rfl, rfl⟩
      | tuple axes =>
        simp only [JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.observe,
          recordAction, pr_preserve, ExceptT.run, ExceptT.mk,
          Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind, Pure.pure,
          ExceptT.pure, StateT.pure] at h ⊢
        rw [h]
        simp only [List.nil_append]
        generalize haxis : checkBooleanAxesRaw runtime.axisRuntime inds axes final = pair
        rcases pair with ⟨outcome, final'⟩
        cases outcome <;> exact ⟨rfl, True.intro⟩

end pr_LogicalMask

theorem Models1G6LogicalMaskReference_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.LogicalMaskProtocol.MaskReferenceAndCacheIndependence := by
  intro State MaskRef Axis TypeTag Other NonTuple inst runtime inds logical replacementCount initial
  constructor
  · rfl
  · change
      match (JuliaLean.Proofs.base.multidimensional.Models1Group6.LogicalMaskProtocol.SelectedActions
          runtime inds logical.mask).head? with
      | some (receiver, action) => _
      | none => _
    rw [show checkindexLogicalTupleValue
        (JuliaLean.Proofs.base.multidimensional.Models1Group6.LogicalMaskProtocol.tracingRuntime runtime)
        inds logical = _ from pr_LogicalMask.dispatch runtime inds logical.mask]
    cases h : (JuliaLean.Proofs.base.multidimensional.Models1Group6.LogicalMaskProtocol.SelectedActions
        runtime inds logical.mask).head? with
    | some selected =>
      rcases selected with ⟨receiver, action⟩
      rfl
    | none =>
      exact pr_LogicalMask.terminal runtime inds _ initial

end Models1Group6.Topic9




namespace Models1Group6.Topic9

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6

def pr_loopIndex {Axis TypeTag : Type}
    (total remaining : List (MaskAxisField Axis TypeTag)) : I64 :=
  JInt.wrap .i64 (((total.length - remaining.length : Nat) : Int) + 1)

theorem pr_natInt_val (n : Nat) (h : (n : Int) ≤ IntTy.max .i64) :
    (int (n : Int)).val = (n : Int) := by
  change wrapInt .i64 (n : Int) = (n : Int)
  apply wrapInt_of_inRange
  constructor
  · have hmin : IntTy.min .i64 ≤ 0 := by decide
    omega
  · exact h

theorem pr_loop_guard_cons {Axis TypeTag : Type}
    (total : List (MaskAxisField Axis TypeTag)) (field : MaskAxisField Axis TypeTag)
    (rest : List (MaskAxisField Axis TypeTag))
    (ht : (total.length : Int) ≤ IntTy.max .i64)
    (hr : (field :: rest).length ≤ total.length) :
    (JuliaLean.base.int.le (int 1) (pr_loopIndex total (field :: rest)) &&
      JuliaLean.base.int.le (pr_loopIndex total (field :: rest)) (int (total.length : Int))) = true := by
  have hi : (pr_loopIndex total (field :: rest)).val =
      (((total.length - (field :: rest).length : Nat) : Int) + 1) := by
    change wrapInt .i64 (((total.length - (field :: rest).length : Nat) : Int) + 1) = _
    apply wrapInt_of_inRange
    constructor
    · have : IntTy.min .i64 ≤ 0 := by decide
      omega
    · simp only [List.length_cons] at hr ⊢
      omega
  rw [JuliaLean.Proofs.base.int.le_eq, JuliaLean.Proofs.base.int.le_eq, pr_natInt_val _ ht, hi]
  have one : (int 1).val = 1 := by decide
  rw [one]
  have hlow : 1 ≤ (((total.length - (field :: rest).length : Nat) : Int) + 1) := by omega
  have hhigh : (((total.length - (field :: rest).length : Nat) : Int) + 1) ≤
      (total.length : Int) := by simp only [List.length_cons] at hr ⊢; omega
  simp only [hlow, hhigh, decide_true, Bool.and_self]

theorem pr_loop_guard_nil {Axis TypeTag : Type}
    (total : List (MaskAxisField Axis TypeTag))
    (ht : (total.length : Int) ≤ IntTy.max .i64) :
    (JuliaLean.base.int.le (int 1) (pr_loopIndex total []) &&
      JuliaLean.base.int.le (pr_loopIndex total []) (int (total.length : Int))) = false := by
  rw [JuliaLean.Proofs.base.int.le_eq, JuliaLean.Proofs.base.int.le_eq, pr_natInt_val _ ht]
  have one : (int 1).val = 1 := by decide
  rw [one]
  by_cases below : (total.length : Int) < IntTy.max .i64
  · have hi : (pr_loopIndex total []).val = (total.length : Int) + 1 := by
      change wrapInt .i64 _ = _
      simp only [List.length_nil, Nat.sub_zero]
      apply wrapInt_of_inRange
      constructor
      · have : IntTy.min .i64 ≤ 0 := by decide
        omega
      · omega
    rw [hi]
    have hnot : ¬ ((total.length : Int) + 1 ≤ (total.length : Int)) := by omega
    simp only [hnot, decide_false, Bool.and_false]
  · have top : (total.length : Int) = IntTy.max .i64 := by omega
    have hi : (pr_loopIndex total []).val = IntTy.min .i64 := by
      change wrapInt .i64 _ = _
      simp only [List.length_nil, Nat.sub_zero, top]
      decide
    rw [hi]
    have hnot : ¬ (1 ≤ IntTy.min .i64) := by decide
    simp only [hnot, decide_false, Bool.false_and]

theorem pr_loop_next {Axis TypeTag : Type}
    (total : List (MaskAxisField Axis TypeTag)) (field : MaskAxisField Axis TypeTag)
    (rest : List (MaskAxisField Axis TypeTag))
    (hr : (field :: rest).length ≤ total.length) :
    JuliaLean.base.int.add (pr_loopIndex total (field :: rest)) (int 1) =
      pr_loopIndex total rest := by
  apply Subtype.ext
  rw [JuliaLean.base.int.add, JuliaLean.Proofs.base.int.add_int_val]
  have one : (int 1).val = 1 := by decide
  rw [one]
  change wrapInt .i64 (wrapInt .i64 _ + 1) = wrapInt .i64 _
  rw [JuliaLean.Proofs.base.int.wrapInt_add_left]
  congr 1
  simp only [List.length_cons] at hr ⊢
  omega

theorem pr_loop_recursive {m : Type → Type} [Monad m] [MonadExceptOf Error m]
    {Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime m Axis TypeTag Other)
    (predicate : MaskAxisField Axis TypeTag → m (MaskTruth Other))
    (total remaining : List (MaskAxisField Axis TypeTag)) (anymissing : Bool)
    (ht : (total.length : Int) ≤ IntTy.max .i64)
    (hr : remaining.length ≤ total.length) :
    maskAllTupleLoop.loop runtime predicate total anymissing (pr_loopIndex total remaining) remaining =
      maskAllTupleRecursive runtime predicate anymissing remaining := by
  induction remaining generalizing anymissing with
  | nil =>
    simp only [maskAllTupleLoop.loop, pr_loop_guard_nil total ht,
      Bool.false_eq_true, if_false, maskAllTupleRecursive]
  | cons field rest ih =>
    have ih' : ∀ flag, maskAllTupleLoop.loop runtime predicate total flag
        (pr_loopIndex total rest) rest = maskAllTupleRecursive runtime predicate flag rest :=
      fun flag => ih flag (by simp only [List.length_cons] at hr; omega)
    simp only [maskAllTupleLoop.loop, pr_loop_guard_cons total field rest ht hr,
      Bool.not_true, Bool.false_eq_true, if_false, pr_loop_next total field rest hr,
      ih', maskAllTupleRecursive]

theorem pr_allLoop_recursive {m : Type → Type} [Monad m] [MonadExceptOf Error m]
    {Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime m Axis TypeTag Other)
    (predicate : MaskAxisField Axis TypeTag → m (MaskTruth Other))
    (fields : List (MaskAxisField Axis TypeTag))
    (ht : (fields.length : Int) ≤ IntTy.max .i64) :
    maskAllTupleLoop runtime predicate fields = maskAllTupleRecursive runtime predicate false fields := by
  have hi : pr_loopIndex fields fields = int 1 := by
    simp only [pr_loopIndex, Nat.sub_self, Int.natCast_zero, Int.zero_add]
    rfl
  have h := pr_loop_recursive runtime predicate fields fields false ht (Nat.le_refl _)
  rw [hi] at h
  exact h

theorem pr_all_recursive {m : Type → Type} [Monad m] [MonadExceptOf Error m]
    {Axis TypeTag Other : Type} [DecidableEq TypeTag]
    (runtime : MaskAxesRuntime m Axis TypeTag Other)
    (predicate : MaskAxisField Axis TypeTag → m (MaskTruth Other))
    (fields : List (MaskAxisField Axis TypeTag))
    (ht : (fields.length : Int) ≤ IntTy.max .i64) :
    maskAllTuple runtime predicate fields = maskAllTupleRecursive runtime predicate false fields := by
  unfold maskAllTuple
  split
  · exact pr_allLoop_recursive runtime predicate fields ht
  · rfl


def pr_axesRecursive {m : Type → Type} [Monad m] [MonadExceptOf Error m]
    {Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime m Axis TypeTag Other) :
    List (MaskAxisField Axis TypeTag) → List (MaskAxisField Axis TypeTag) → m (Option Bool)
  | [], axes => maskAllTupleRecursive runtime
      (fun axis => runtime.equal (.observed axis) maskOneToOne) false axes
  | _ :: _, [] => throw .boundsError
  | axis :: rest, other :: axes => do
      let equal ← runtime.equal (.observed axis) (.observed other)
      if ← maskRequireBool equal then pr_axesRecursive runtime rest axes
      else return some false

theorem pr_axes_recursive {m : Type → Type} [Monad m] [MonadExceptOf Error m]
    {Axis TypeTag Other : Type} [DecidableEq TypeTag]
    (runtime : MaskAxesRuntime m Axis TypeTag Other)
    (inds axes : List (MaskAxisField Axis TypeTag))
    (ht : (axes.length : Int) ≤ IntTy.max .i64) :
    checkBooleanAxesRawAux runtime inds axes = pr_axesRecursive runtime inds axes := by
  induction inds generalizing axes with
  | nil => exact pr_all_recursive runtime _ axes ht
  | cons axis rest ih =>
    cases axes with
    | nil => rfl
    | cons other axes =>
      have ht' : (axes.length : Int) ≤ IntTy.max .i64 := by
        simp only [List.length_cons] at ht
        omega
      simp only [checkBooleanAxesRawAux, pr_axesRecursive, ih axes ht']

end Models1Group6.Topic9



namespace Models1Group6.Topic9.pr_TraceLists

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol

theorem split_append_event {α : Type} (left right before : List α)
    (event : α) (after : List α)
    (h : left ++ right = before ++ event :: after) :
    (∃ leftBefore leftAfter,
      left = leftBefore ++ event :: leftAfter ∧ before = leftBefore ∧
        after = leftAfter ++ right) ∨
    (∃ rightBefore, before = left ++ rightBefore ∧
      right = rightBefore ++ event :: after) := by
  induction left generalizing before with
  | nil => exact .inr ⟨before, rfl, h⟩
  | cons head left ih =>
    cases before with
    | nil =>
      have hc := List.cons.inj h
      exact .inl ⟨[], left, congrArg (fun value => value :: left) hc.1,
        rfl, hc.2.symm⟩
    | cons first before =>
      have hc := List.cons.inj h
      rcases ih before hc.2 with hleft | hright
      · obtain ⟨leftBefore, leftAfter, hleft, hbefore, hafter⟩ := hleft
        exact .inl ⟨head :: leftBefore, leftAfter,
          congrArg (List.cons head) hleft,
          (congrArg (fun value => value :: before) hc.1.symm).trans
            (congrArg (List.cons head) hbefore), hafter⟩
      · obtain ⟨rightBefore, hbefore, hright⟩ := hright
        exact .inr ⟨rightBefore,
          (congrArg (fun value => value :: before) hc.1.symm).trans
            (congrArg (List.cons head) hbefore), hright⟩

def Custom {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (events : List (Event State Axis TypeTag Other)) : Prop :=
  (∀ before left native value after previous,
    events = before ++ Event.equal left (.native native) (.ok value) previous :: after →
    match runtime.missingExtension value with
    | none => True
    | some _ => ∃ observed next rest,
        after = Event.isMissing value observed next :: rest) ∧
  (∀ before value observed next after,
    events = before ++ Event.isMissing value observed next :: after →
    ∃ earlier left native previous,
      before = earlier ++ [Event.equal left (.native native) (.ok value) previous] ∧
      (match runtime.missingExtension value with | none => False | some _ => True))

def Nonterminal {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (events : List (Event State Axis TypeTag Other)) : Prop :=
  ∀ event ∈ events, TerminalObservation runtime event = none

def Stops {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (events : List (Event State Axis TypeTag Other))
    (result : Except Error (Option Bool)) (final : State) : Prop :=
  ∀ before event after expected,
    events = before ++ event :: after →
    TerminalObservation runtime event = some expected →
    after = [] ∧ result = expected ∧ final = stateAfter event

theorem Custom_nil {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other) : Custom runtime [] := by
  constructor
  · intro before left native value after previous h
    have hn := congrArg List.length h
    simp only [List.length_nil, List.length_append, List.length_cons] at hn
    omega
  · intro before value observed next after h
    have hn := congrArg List.length h
    simp only [List.length_nil, List.length_append, List.length_cons] at hn
    omega

theorem Custom_append {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (left right : List (Event State Axis TypeTag Other))
    (hleft : Custom runtime left) (hright : Custom runtime right) :
    Custom runtime (left ++ right) := by
  constructor
  · intro before operand native value after previous h
    rcases split_append_event left right before
        (.equal operand (.native native) (.ok value) previous) after h with hl | hr
    · obtain ⟨leftBefore, leftAfter, hparts, _, hafter⟩ := hl
      have hstep := hleft.1 leftBefore operand native value leftAfter previous hparts
      cases hext : runtime.missingExtension value with
      | none => simp only [hext]
      | some action =>
        simp only [hext] at hstep ⊢
        obtain ⟨observed, next, rest, hrest⟩ := hstep
        refine ⟨observed, next, rest ++ right, ?_⟩
        rw [hafter, hrest]
        rfl
    · obtain ⟨rightBefore, _, hparts⟩ := hr
      exact hright.1 rightBefore operand native value after previous hparts
  · intro before value observed next after h
    rcases split_append_event left right before
        (.isMissing value observed next) after h with hl | hr
    · obtain ⟨leftBefore, leftAfter, hparts, hbefore, _⟩ := hl
      obtain ⟨earlier, operand, native, previous, hprevious, hext⟩ :=
        hleft.2 leftBefore value observed next leftAfter hparts
      exact ⟨earlier, operand, native, previous, hbefore.trans hprevious, hext⟩
    · obtain ⟨rightBefore, hbefore, hparts⟩ := hr
      obtain ⟨earlier, operand, native, previous, hprevious, hext⟩ :=
        hright.2 rightBefore value observed next after hparts
      refine ⟨left ++ earlier, operand, native, previous, ?_, hext⟩
      rw [hbefore, hprevious, List.append_assoc]

theorem Nonterminal_nil {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other) :
    Nonterminal runtime [] := by
  intro event hmem
  cases hmem

theorem Nonterminal_append {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (left right : List (Event State Axis TypeTag Other)) :
    Nonterminal runtime (left ++ right) ↔
      Nonterminal runtime left ∧ Nonterminal runtime right := by
  constructor
  · intro h
    constructor
    · intro event hmem
      exact h event (List.mem_append.mpr (.inl hmem))
    · intro event hmem
      exact h event (List.mem_append.mpr (.inr hmem))
  · rintro ⟨hl, hr⟩ event hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact hl event hmem
    · exact hr event hmem

theorem Stops_nil {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (result : Except Error (Option Bool)) (final : State) :
    Stops runtime [] result final := by
  intro before event after expected h _
  have hn := congrArg List.length h
  simp only [List.length_nil, List.length_append, List.length_cons] at hn
  omega

theorem Stops_append {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (left right : List (Event State Axis TypeTag Other))
    (result : Except Error (Option Bool)) (final : State)
    (hleft : Nonterminal runtime left) (hright : Stops runtime right result final) :
    Stops runtime (left ++ right) result final := by
  intro before event after expected h hterminal
  rcases split_append_event left right before event after h with hl | hr
  · obtain ⟨leftBefore, leftAfter, hparts, _, _⟩ := hl
    have hmem : event ∈ left := by simp [hparts]
    have hnon := hleft event hmem
    rw [hnon] at hterminal
    cases hterminal
  · obtain ⟨rightBefore, _, hparts⟩ := hr
    exact hright rightBefore event after expected hparts hterminal

theorem EqualityCalls_append {State Axis TypeTag Other : Type}
    (left right : List (Event State Axis TypeTag Other)) :
    EqualityCalls (left ++ right) = EqualityCalls left ++ EqualityCalls right := by
  simp only [EqualityCalls, List.filterMap_append]

theorem AllEqualTrue_nil {State Axis TypeTag Other : Type} :
    AllEqualTrue ([] : List (Event State Axis TypeTag Other)) := by
  intro event hmem
  cases hmem

theorem AllEqualTrue_append {State Axis TypeTag Other : Type}
    (left right : List (Event State Axis TypeTag Other)) :
    AllEqualTrue (left ++ right) ↔ AllEqualTrue left ∧ AllEqualTrue right := by
  constructor
  · intro h
    constructor
    · intro event hmem
      exact h event (List.mem_append.mpr (.inl hmem))
    · intro event hmem
      exact h event (List.mem_append.mpr (.inr hmem))
  · rintro ⟨hl, hr⟩ event hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact hl event hmem
    · exact hr event hmem

def MissingValid {State Axis TypeTag Other : Type}
    (events : List (Event State Axis TypeTag Other)) : Prop :=
  ∀ event ∈ events,
    match event with
    | .equal _ (.observed _) result _ => result = .ok (.bool true)
    | .equal _ (.native _) result _ => ∃ value, result = .ok value
    | .isMissing _ result _ => ∃ value, result = .ok (.bool value)

def MissingWitness {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (events : List (Event State Axis TypeTag Other)) : Prop :=
  ∃ event ∈ events,
    match event with
    | .equal _ (.native _) (.ok .missing) _ =>
        match runtime.missingExtension .missing with
        | none => True
        | some _ => False
    | .isMissing _ (.ok (.bool true)) _ => True
    | _ => False

theorem MissingEvidence_iff {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (events : List (Event State Axis TypeTag Other)) :
    MissingEvidence runtime events ↔ MissingValid events ∧ MissingWitness runtime events :=
  Iff.rfl

theorem MissingValid_nil {State Axis TypeTag Other : Type} :
    MissingValid ([] : List (Event State Axis TypeTag Other)) := by
  intro event hmem
  cases hmem

theorem MissingValid_append {State Axis TypeTag Other : Type}
    (left right : List (Event State Axis TypeTag Other)) :
    MissingValid (left ++ right) ↔ MissingValid left ∧ MissingValid right := by
  constructor
  · intro h
    constructor
    · intro event hmem
      exact h event (List.mem_append.mpr (.inl hmem))
    · intro event hmem
      exact h event (List.mem_append.mpr (.inr hmem))
  · rintro ⟨hl, hr⟩ event hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact hl event hmem
    · exact hr event hmem

theorem MissingWitness_append {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (left right : List (Event State Axis TypeTag Other)) :
    MissingWitness runtime (left ++ right) ↔
      MissingWitness runtime left ∨ MissingWitness runtime right := by
  constructor
  · rintro ⟨event, hmem, hw⟩
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact .inl ⟨event, hmem, hw⟩
    · exact .inr ⟨event, hmem, hw⟩
  · rintro (⟨event, hmem, hw⟩ | ⟨event, hmem, hw⟩)
    · exact ⟨event, List.mem_append.mpr (.inl hmem), hw⟩
    · exact ⟨event, List.mem_append.mpr (.inr hmem), hw⟩

theorem MissingEvidence_append {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (left right : List (Event State Axis TypeTag Other)) :
    MissingEvidence runtime (left ++ right) ↔
      MissingValid left ∧ MissingValid right ∧
        (MissingWitness runtime left ∨ MissingWitness runtime right) := by
  rw [MissingEvidence_iff, MissingValid_append, MissingWitness_append]
  exact and_assoc

theorem MissingEvidence_append_right {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (left right : List (Event State Axis TypeTag Other))
    (hl : MissingValid left) (hr : MissingEvidence runtime right) :
    MissingEvidence runtime (left ++ right) := by
  rw [MissingEvidence_iff] at hr
  exact (MissingEvidence_append runtime left right).mpr ⟨hl, hr.1, .inr hr.2⟩

end Models1Group6.Topic9.pr_TraceLists



namespace Models1Group6.Topic9

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol

namespace pr_Trace

inductive Step where
  | next (missing : Bool)
  | stop

def leadingMeaning {Other : Type} : MaskTruth Other → Except Error Step
  | .bool true => .ok (.next false)
  | .bool false => .ok .stop
  | .missing | .other _ => .error .typeError

def defaultMissing {Other : Type} : MaskTruth Other → MaskTruth Other
  | .missing => .bool true
  | .bool _ | .other _ => .bool false

def trailingMeaning {Other : Type} (value : MaskTruth Other) :
    MaskTruth Other → Except Error Step
  | .bool true => .ok (.next true)
  | .bool false => leadingMeaning value
  | .missing | .other _ => .error .typeError

def atomicObserved {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (left right : MaskAxisOperand Axis TypeTag) (initial : State) :
    Except Error Step × (State × List (Event State Axis TypeTag Other)) :=
  let (result, middle) := observe (runtime.equal left right) initial
  match result with
  | .error error => (.error error, (middle, [.equal left right (.error error) middle]))
  | .ok value =>
      match right with
      | .observed _ =>
          (leadingMeaning value, (middle, [.equal left right (.ok value) middle]))
      | .native _ =>
          match runtime.missingExtension value with
          | none =>
              (trailingMeaning value (defaultMissing value),
                (middle, [.equal left right (.ok value) middle]))
          | some action =>
              let (missing, final) := observe action middle
              (missing.bind (trailingMeaning value),
                (final, [.equal left right (.ok value) middle,
                  .isMissing value missing final]))

inductive Chunk {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other) :
    (MaskAxisOperand Axis TypeTag × MaskAxisOperand Axis TypeTag) →
    Except Error Step → State → List (Event State Axis TypeTag Other) → Prop where
  | equalityError (left right : MaskAxisOperand Axis TypeTag) (error : Error) (final : State) :
      Chunk runtime (left, right) (.error error) final [.equal left right (.error error) final]
  | paired (left : MaskAxisOperand Axis TypeTag) (right : MaskAxisField Axis TypeTag)
      (value : MaskTruth Other) (final : State) :
      Chunk runtime (left, .observed right) (leadingMeaning value) final
        [.equal left (.observed right) (.ok value) final]
  | fallback (left : MaskAxisOperand Axis TypeTag) (right : JuliaLean.base.indices.BaseRange)
      (value : MaskTruth Other) (final : State)
      (hSelection : runtime.missingExtension value = none) :
      Chunk runtime (left, .native right) (trailingMeaning value (defaultMissing value)) final
        [.equal left (.native right) (.ok value) final]
  | selected (left : MaskAxisOperand Axis TypeTag) (right : JuliaLean.base.indices.BaseRange)
      (value : MaskTruth Other) (middle : State) (action : Effects State (MaskTruth Other))
      (missing : Except Error (MaskTruth Other)) (final : State)
      (hSelection : runtime.missingExtension value = some action) :
      Chunk runtime (left, .native right) (missing.bind (trailingMeaning value)) final
        [.equal left (.native right) (.ok value) middle, .isMissing value missing final]

theorem atomic_chunk {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (left right : MaskAxisOperand Axis TypeTag) (initial : State) :
    let actual := atomicObserved runtime left right initial
    Chunk runtime (left, right) actual.1 actual.2.1 actual.2.2 := by
  unfold atomicObserved
  cases h : observe (runtime.equal left right) initial with
  | mk result middle =>
    cases result with
    | error error => exact .equalityError left right error middle
    | ok value =>
      cases right with
      | observed right => exact .paired left right value middle
      | native right =>
        cases hs : runtime.missingExtension value with
        | none => simpa only [hs] using (Chunk.fallback left right value middle hs)
        | some action =>
          cases hm : observe action middle with
          | mk missing final =>
            simpa only [hs, hm] using (Chunk.selected left right value middle action missing final hs)

theorem observed_next_false {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (left : MaskAxisOperand Axis TypeTag) (right : MaskAxisField Axis TypeTag)
    (initial final : State) (events : List (Event State Axis TypeTag Other)) (missing : Bool)
    (h : atomicObserved runtime left (.observed right) initial =
      (.ok (.next missing), (final, events))) : missing = false := by
  unfold atomicObserved at h
  cases he : observe (runtime.equal left (.observed right)) initial with
  | mk result middle =>
    simp only [he] at h
    cases result with
    | error error => cases h
    | ok value =>
      cases value with
      | bool value =>
        cases value with
        | false => cases h
        | true => exact (Step.next.inj (Except.ok.inj (Prod.mk.inj h).1)).symm
      | missing => cases h
      | other value => cases h

def finish (result : Except Error Step) : Option (Except Error (Option Bool)) :=
  match result with
  | .error error => some (.error error)
  | .ok .stop => some (.ok (some false))
  | .ok (.next _) => none


inductive TrailingRun {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other) :
    Bool → List (MaskAxisField Axis TypeTag) → State →
    Except Error (Option Bool) → State → List (Event State Axis TypeTag Other) → Prop where
  | done (missing : Bool) (initial : State) :
      TrailingRun runtime missing [] initial (.ok (maskAllDone missing)) initial []
  | error (missing : Bool) (field : MaskAxisField Axis TypeTag)
      (rest : List (MaskAxisField Axis TypeTag)) (initial final : State)
      (events : List (Event State Axis TypeTag Other)) (error : Error)
      (chunk : Chunk runtime (.observed field, maskOneToOne) (.error error) final events) :
      TrailingRun runtime missing (field :: rest) initial (.error error) final events
  | stop (missing : Bool) (field : MaskAxisField Axis TypeTag)
      (rest : List (MaskAxisField Axis TypeTag)) (initial final : State)
      (events : List (Event State Axis TypeTag Other))
      (chunk : Chunk runtime (.observed field, maskOneToOne) (.ok .stop) final events) :
      TrailingRun runtime missing (field :: rest) initial (.ok (some false)) final events
  | next (missing seen : Bool) (field : MaskAxisField Axis TypeTag)
      (rest : List (MaskAxisField Axis TypeTag)) (initial middle final : State)
      (first events : List (Event State Axis TypeTag Other)) (result : Except Error (Option Bool))
      (chunk : Chunk runtime (.observed field, maskOneToOne) (.ok (.next seen)) middle first)
      (tail : TrailingRun runtime (missing || seen) rest middle result final events) :
      TrailingRun runtime missing (field :: rest) initial result final (first ++ events)

inductive AxesRun {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other) :
    List (MaskAxisField Axis TypeTag) → List (MaskAxisField Axis TypeTag) → State →
    Except Error (Option Bool) → State → List (Event State Axis TypeTag Other) → Prop where
  | trailing (axes : List (MaskAxisField Axis TypeTag)) (initial final : State)
      (result : Except Error (Option Bool)) (events : List (Event State Axis TypeTag Other))
      (tail : TrailingRun runtime false axes initial result final events) :
      AxesRun runtime [] axes initial result final events
  | exhausted (axis : MaskAxisField Axis TypeTag)
      (rest : List (MaskAxisField Axis TypeTag)) (initial : State) :
      AxesRun runtime (axis :: rest) [] initial (.error .boundsError) initial []
  | error (left right : MaskAxisField Axis TypeTag)
      (inds axes : List (MaskAxisField Axis TypeTag)) (initial final : State)
      (events : List (Event State Axis TypeTag Other)) (error : Error)
      (chunk : Chunk runtime (.observed left, .observed right) (.error error) final events) :
      AxesRun runtime (left :: inds) (right :: axes) initial (.error error) final events
  | stop (left right : MaskAxisField Axis TypeTag)
      (inds axes : List (MaskAxisField Axis TypeTag)) (initial final : State)
      (events : List (Event State Axis TypeTag Other))
      (chunk : Chunk runtime (.observed left, .observed right) (.ok .stop) final events) :
      AxesRun runtime (left :: inds) (right :: axes) initial (.ok (some false)) final events
  | next (left right : MaskAxisField Axis TypeTag)
      (inds axes : List (MaskAxisField Axis TypeTag)) (initial middle final : State)
      (first events : List (Event State Axis TypeTag Other)) (result : Except Error (Option Bool))
      (chunk : Chunk runtime (.observed left, .observed right) (.ok (.next false)) middle first)
      (tail : AxesRun runtime inds axes middle result final events) :
      AxesRun runtime (left :: inds) (right :: axes) initial result final (first ++ events)

def trailingPlan {Axis TypeTag : Type} (axes : List (MaskAxisField Axis TypeTag)) :
    List (MaskAxisOperand Axis TypeTag × MaskAxisOperand Axis TypeTag) :=
  axes.map fun axis => (.observed axis, maskOneToOne)

def axesPlan {Axis TypeTag : Type}
    (inds axes : List (MaskAxisField Axis TypeTag)) :
    List (MaskAxisOperand Axis TypeTag × MaskAxisOperand Axis TypeTag) :=
  (inds.zip axes).map (fun pair => (.observed pair.1, .observed pair.2)) ++
    (axes.drop inds.length).map (fun axis => (.observed axis, maskOneToOne))


def replay {State Axis TypeTag Other : Type}
    (next : Bool → State → List (Event State Axis TypeTag Other) →
      Except Error (Option Bool) × (State × List (Event State Axis TypeTag Other)))
    (actual : Except Error Step × (State × List (Event State Axis TypeTag Other)))
    (history : List (Event State Axis TypeTag Other)) :
    Except Error (Option Bool) × (State × List (Event State Axis TypeTag Other)) :=
  match actual.1 with
  | .error error => (.error error, (actual.2.1, history ++ actual.2.2))
  | .ok .stop => (.ok (some false), (actual.2.1, history ++ actual.2.2))
  | .ok (.next seen) => next seen actual.2.1 (history ++ actual.2.2)

theorem paired_observe {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (left right : MaskAxisField Axis TypeTag)
    (inds axes : List (MaskAxisField Axis TypeTag)) (initial : State)
    (history : List (Event State Axis TypeTag Other)) :
    observe (pr_axesRecursive (tracingRuntime runtime) (left :: inds) (right :: axes))
      (initial, history) =
      replay (fun _ state events =>
        observe (pr_axesRecursive (tracingRuntime runtime) inds axes) (state, events))
        (atomicObserved runtime (.observed left) (.observed right) initial) history := by
  cases he : observe (runtime.equal (.observed left) (.observed right)) initial with
  | mk result middle =>
    simp only [observe, ExceptT.run] at he
    cases result with
    | error error =>
      simp [pr_axesRecursive, tracingRuntime, recordEquality, atomicObserved, replay,
        observe, ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
        StateT.bind, Pure.pure, ExceptT.pure, StateT.pure, he]
    | ok value =>
      cases value with
      | bool value =>
        cases value <;>
          simp [pr_axesRecursive, tracingRuntime, recordEquality, atomicObserved, replay,
            observe, ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
            StateT.bind, Pure.pure, ExceptT.pure, StateT.pure, he, leadingMeaning, maskRequireBool]
      | missing =>
        simp [pr_axesRecursive, tracingRuntime, recordEquality, atomicObserved, replay,
          observe, ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
          StateT.bind, Pure.pure, ExceptT.pure, StateT.pure, he, leadingMeaning, maskRequireBool]
        rfl
      | other value =>
        simp [pr_axesRecursive, tracingRuntime, recordEquality, atomicObserved, replay,
          observe, ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
          StateT.bind, Pure.pure, ExceptT.pure, StateT.pure, he, leadingMeaning, maskRequireBool]
        rfl


theorem observe_pure {State Value : Type} (value : Value) (initial : State) :
    observe (pure value : Effects State Value) initial = (.ok value, initial) := rfl

theorem observe_throw {State Value : Type} (error : Error) (initial : State) :
    observe (throw error : Effects State Value) initial = (.error error, initial) := rfl

theorem observe_bind {State Value Result : Type} (action : Effects State Value)
    (next : Value → Effects State Result) (initial : State) :
    observe (action >>= next) initial =
      match observe action initial with
      | (.error error, final) => (.error error, final)
      | (.ok value, final) => observe (next value) final := by
  cases h : observe action initial with
  | mk result final =>
    cases result <;> simp only [observe, ExceptT.run, ExceptT.mk, Bind.bind,
      ExceptT.bind, ExceptT.bindCont, StateT.bind, Pure.pure, StateT.pure] at h ⊢ <;>
      rw [h] <;> rfl

theorem record_equality {State Axis TypeTag Other : Type}
    (left right : MaskAxisOperand Axis TypeTag) (action : Effects State (MaskTruth Other))
    (initial : State) (history : List (Event State Axis TypeTag Other)) :
    observe (recordEquality left right action) (initial, history) =
      let result := observe action initial
      (result.1, (result.2, history ++ [.equal left right result.1 result.2])) := by
  cases h : observe action initial with
  | mk result final =>
    simp only [observe, recordEquality, ExceptT.run, ExceptT.mk] at h ⊢
    rw [h]

theorem record_missing {State Axis TypeTag Other : Type}
    (value : MaskTruth Other) (action : Effects State (MaskTruth Other))
    (initial : State) (history : List (Event State Axis TypeTag Other)) :
    observe (recordIsMissing value action) (initial, history) =
      let result := observe action initial
      (result.1, (result.2, history ++ [.isMissing value result.1 result.2])) := by
  cases h : observe action initial with
  | mk result final =>
    simp only [observe, recordIsMissing, ExceptT.run, ExceptT.mk] at h ⊢
    rw [h]

theorem trailing_observe {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (field : MaskAxisField Axis TypeTag) (rest : List (MaskAxisField Axis TypeTag))
    (missing : Bool) (initial : State) (history : List (Event State Axis TypeTag Other)) :
    observe (maskAllTupleRecursive (tracingRuntime runtime)
      (fun axis => (tracingRuntime runtime).equal (.observed axis) maskOneToOne)
      missing (field :: rest)) (initial, history) =
      replay (fun seen state events => observe
        (maskAllTupleRecursive (tracingRuntime runtime)
          (fun axis => (tracingRuntime runtime).equal (.observed axis) maskOneToOne)
          (missing || seen) rest) (state, events))
        (atomicObserved runtime (.observed field) maskOneToOne initial) history := by
  cases he : observe (runtime.equal (.observed field) maskOneToOne) initial with
  | mk result middle =>
    simp only [maskOneToOne] at he
    cases result with
    | error error =>
      simp [maskAllTupleRecursive, tracingRuntime, observe_bind, observe_pure,
        observe_throw, record_equality, atomicObserved, replay, maskOneToOne, he]
    | ok value =>
      cases hs : runtime.missingExtension value with
      | none =>
        cases value with
        | bool value =>
          cases value <;>
            simp [maskAllTupleRecursive, tracingRuntime, observe_bind, observe_pure,
              observe_throw, record_equality, record_missing, atomicObserved, replay,
              he, hs, maskOneToOne, maskIsMissing, maskRequireBool, leadingMeaning,
              trailingMeaning, defaultMissing, Except.bind, List.append_assoc]
        | missing =>
          simp [maskAllTupleRecursive, tracingRuntime, observe_bind, observe_pure,
            observe_throw, record_equality, record_missing, atomicObserved, replay,
            he, hs, maskOneToOne, maskIsMissing, maskRequireBool, leadingMeaning,
            trailingMeaning, defaultMissing, Except.bind, List.append_assoc]
        | other value =>
          simp [maskAllTupleRecursive, tracingRuntime, observe_bind, observe_pure,
            observe_throw, record_equality, record_missing, atomicObserved, replay,
            he, hs, maskOneToOne, maskIsMissing, maskRequireBool, leadingMeaning,
            trailingMeaning, defaultMissing, Except.bind, List.append_assoc]
      | some action =>
        cases hm : observe action middle with
        | mk result final =>
          cases result with
          | error error =>
            simp [maskAllTupleRecursive, tracingRuntime, observe_bind, observe_pure,
              observe_throw, record_equality, record_missing, atomicObserved, replay,
              he, hs, hm, maskOneToOne, maskIsMissing, maskRequireBool, leadingMeaning,
              trailingMeaning, defaultMissing, Except.bind, List.append_assoc]
          | ok observed =>
            cases value with
            | bool value =>
              cases value <;> cases observed with
              | bool observed =>
                cases observed <;>
                  simp [maskAllTupleRecursive, tracingRuntime, observe_bind, observe_pure,
                    observe_throw, record_equality, record_missing, atomicObserved, replay,
                    he, hs, hm, maskOneToOne, maskIsMissing, maskRequireBool, leadingMeaning,
                    trailingMeaning, defaultMissing, Except.bind, List.append_assoc]
              | missing =>
                simp [maskAllTupleRecursive, tracingRuntime, observe_bind, observe_pure,
                  observe_throw, record_equality, record_missing, atomicObserved, replay,
                  he, hs, hm, maskOneToOne, maskIsMissing, maskRequireBool, leadingMeaning,
                  trailingMeaning, defaultMissing, Except.bind, List.append_assoc]
              | other observed =>
                simp [maskAllTupleRecursive, tracingRuntime, observe_bind, observe_pure,
                  observe_throw, record_equality, record_missing, atomicObserved, replay,
                  he, hs, hm, maskOneToOne, maskIsMissing, maskRequireBool, leadingMeaning,
                  trailingMeaning, defaultMissing, Except.bind, List.append_assoc]
            | missing =>
              cases observed with
              | bool observed =>
                cases observed <;>
                  simp [maskAllTupleRecursive, tracingRuntime, observe_bind, observe_pure,
                    observe_throw, record_equality, record_missing, atomicObserved, replay,
                    he, hs, hm, maskOneToOne, maskIsMissing, maskRequireBool, leadingMeaning,
                    trailingMeaning, defaultMissing, Except.bind, List.append_assoc]
              | missing =>
                simp [maskAllTupleRecursive, tracingRuntime, observe_bind, observe_pure,
                  observe_throw, record_equality, record_missing, atomicObserved, replay,
                  he, hs, hm, maskOneToOne, maskIsMissing, maskRequireBool, leadingMeaning,
                  trailingMeaning, defaultMissing, Except.bind, List.append_assoc]
              | other observed =>
                simp [maskAllTupleRecursive, tracingRuntime, observe_bind, observe_pure,
                  observe_throw, record_equality, record_missing, atomicObserved, replay,
                  he, hs, hm, maskOneToOne, maskIsMissing, maskRequireBool, leadingMeaning,
                  trailingMeaning, defaultMissing, Except.bind, List.append_assoc]
            | other value =>
              cases observed with
              | bool observed =>
                cases observed <;>
                  simp [maskAllTupleRecursive, tracingRuntime, observe_bind, observe_pure,
                    observe_throw, record_equality, record_missing, atomicObserved, replay,
                    he, hs, hm, maskOneToOne, maskIsMissing, maskRequireBool, leadingMeaning,
                    trailingMeaning, defaultMissing, Except.bind, List.append_assoc]
              | missing =>
                simp [maskAllTupleRecursive, tracingRuntime, observe_bind, observe_pure,
                  observe_throw, record_equality, record_missing, atomicObserved, replay,
                  he, hs, hm, maskOneToOne, maskIsMissing, maskRequireBool, leadingMeaning,
                  trailingMeaning, defaultMissing, Except.bind, List.append_assoc]
              | other observed =>
                simp [maskAllTupleRecursive, tracingRuntime, observe_bind, observe_pure,
                  observe_throw, record_equality, record_missing, atomicObserved, replay,
                  he, hs, hm, maskOneToOne, maskIsMissing, maskRequireBool, leadingMeaning,
                  trailingMeaning, defaultMissing, Except.bind, List.append_assoc]


def trailingAction {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (missing : Bool) (fields : List (MaskAxisField Axis TypeTag)) :
    Effects (State × List (Event State Axis TypeTag Other)) (Option Bool) :=
  maskAllTupleRecursive (tracingRuntime runtime)
    (fun axis => (tracingRuntime runtime).equal (.observed axis) maskOneToOne) missing fields

theorem trailing_run {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (fields : List (MaskAxisField Axis TypeTag)) (missing : Bool)
    (initial : State) (history : List (Event State Axis TypeTag Other)) :
    ∃ result final events,
      observe (trailingAction runtime missing fields) (initial, history) =
        (result, (final, history ++ events)) ∧
      TrailingRun runtime missing fields initial result final events := by
  induction fields generalizing missing initial history with
  | nil =>
    exact ⟨.ok (maskAllDone missing), initial, [], by
      simp only [trailingAction, maskAllTupleRecursive, observe_pure, List.append_nil],
      .done missing initial⟩
  | cons field rest ih =>
    cases ha : atomicObserved runtime (.observed field) maskOneToOne initial with
    | mk step ending =>
      rcases ending with ⟨middle, first⟩
      have hc : Chunk runtime (.observed field, maskOneToOne) step middle first := by
        simpa only [ha] using atomic_chunk runtime (.observed field) maskOneToOne initial
      cases step with
      | error error =>
        refine ⟨.error error, middle, first, ?_, .error missing field rest initial middle first error hc⟩
        unfold trailingAction
        rw [trailing_observe, ha]
        rfl
      | ok step =>
        cases step with
        | stop =>
          refine ⟨.ok (some false), middle, first, ?_, .stop missing field rest initial middle first hc⟩
          unfold trailingAction
          rw [trailing_observe, ha]
          rfl
        | next seen =>
          obtain ⟨result, final, events, heq, hrun⟩ := ih (missing || seen) middle (history ++ first)
          refine ⟨result, final, first ++ events, ?_,
            .next missing seen field rest initial middle final first events result hc hrun⟩
          unfold trailingAction
          rw [trailing_observe, ha]
          simpa only [replay, trailingAction, List.append_assoc] using heq

theorem axes_run {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (inds axes : List (MaskAxisField Axis TypeTag))
    (initial : State) (history : List (Event State Axis TypeTag Other)) :
    ∃ result final events,
      observe (pr_axesRecursive (tracingRuntime runtime) inds axes) (initial, history) =
        (result, (final, history ++ events)) ∧
      AxesRun runtime inds axes initial result final events := by
  induction inds generalizing axes initial history with
  | nil =>
    obtain ⟨result, final, events, heq, hrun⟩ := trailing_run runtime axes false initial history
    exact ⟨result, final, events, heq, .trailing axes initial final result events hrun⟩
  | cons left inds ih =>
    cases axes with
    | nil =>
      refine ⟨.error .boundsError, initial, [], ?_, .exhausted left inds initial⟩
      simp only [pr_axesRecursive, observe_throw, List.append_nil]
    | cons right axes =>
      cases ha : atomicObserved runtime (.observed left) (.observed right) initial with
      | mk step ending =>
        rcases ending with ⟨middle, first⟩
        have hc : Chunk runtime (.observed left, .observed right) step middle first := by
          simpa only [ha] using atomic_chunk runtime (.observed left) (.observed right) initial
        cases step with
        | error error =>
          refine ⟨.error error, middle, first, ?_, .error left right inds axes initial middle first error hc⟩
          rw [paired_observe, ha]
          rfl
        | ok step =>
          cases step with
          | stop =>
            refine ⟨.ok (some false), middle, first, ?_, .stop left right inds axes initial middle first hc⟩
            rw [paired_observe, ha]
            rfl
          | next seen =>
            have hs := observed_next_false runtime (.observed left) right initial middle first seen ha
            subst seen
            obtain ⟨result, final, events, heq, hrun⟩ := ih axes middle (history ++ first)
            refine ⟨result, final, first ++ events, ?_,
              .next left right inds axes initial middle final first events result hc hrun⟩
            rw [paired_observe, ha]
            simpa only [replay, List.append_assoc] using heq

end pr_Trace

end Models1Group6.Topic9



namespace Models1Group6.Topic9.pr_Trace

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol

variable {State Axis TypeTag Other : Type}
variable {runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other}
variable {request : MaskAxisOperand Axis TypeTag × MaskAxisOperand Axis TypeTag}
variable {status : Except Error Step} {final : State}
variable {events : List (Event State Axis TypeTag Other)}

theorem chunk_split_singleton {α : Type} (only : α)
    (before : List α) (event : α) (after : List α)
    (h : [only] = before ++ event :: after) :
    before = [] ∧ event = only ∧ after = [] := by
  have hn := congrArg List.length h
  simp only [List.length_append, List.length_cons, List.length_nil] at hn
  have hb : before = [] := List.length_eq_zero_iff.mp (by omega)
  have ha : after = [] := List.length_eq_zero_iff.mp (by omega)
  subst before
  subst after
  exact ⟨rfl, (List.cons.inj h).1.symm, rfl⟩

theorem chunk_split_pair {α : Type} (first last : α)
    (before : List α) (event : α) (after : List α)
    (h : [first, last] = before ++ event :: after) :
    (before = [] ∧ event = first ∧ after = [last]) ∨
    (before = [first] ∧ event = last ∧ after = []) := by
  cases before with
  | nil =>
    have hc := List.cons.inj h
    exact .inl ⟨rfl, hc.1.symm, hc.2.symm⟩
  | cons head before =>
    have hc := List.cons.inj h
    obtain ⟨hb, he, ha⟩ := chunk_split_singleton last before event after hc.2
    subst before
    exact .inr ⟨congrArg (fun value => [value]) hc.1.symm, he, ha⟩

theorem chunk_stops_single (event : Event State Axis TypeTag Other)
    (result : Except Error (Option Bool)) (final : State)
    (hterminal : TerminalObservation runtime event = some result)
    (hstate : stateAfter event = final) :
    pr_TraceLists.Stops runtime [event] result final := by
  intro before observed after expected hsplit hterm
  obtain ⟨hb, he, ha⟩ := chunk_split_singleton event before observed after hsplit
  subst observed
  exact ⟨ha, Option.some.inj (hterminal.symm.trans hterm), hstate.symm⟩

theorem chunk_leading_meaning (left : MaskAxisOperand Axis TypeTag)
    (right : MaskAxisField Axis TypeTag) (value : MaskTruth Other) (final : State) :
    TerminalObservation runtime (.equal left (.observed right) (.ok value) final) =
      finish (leadingMeaning value) := by
  cases value with
  | bool value => cases value <;> rfl
  | missing => rfl
  | other value => rfl

theorem chunk_fallback_meaning (left : MaskAxisOperand Axis TypeTag)
    (right : JuliaLean.base.indices.BaseRange) (value : MaskTruth Other) (final : State)
    (hselection : runtime.missingExtension value = none) :
    TerminalObservation runtime (.equal left (.native right) (.ok value) final) =
      finish (trailingMeaning value (defaultMissing value)) := by
  cases value with
  | bool value => cases value <;> simp only [TerminalObservation, hselection,
      trailingMeaning, defaultMissing, leadingMeaning, finish]
  | missing => simp only [TerminalObservation, hselection,
      trailingMeaning, defaultMissing, leadingMeaning, finish]
  | other value => simp only [TerminalObservation, hselection,
      trailingMeaning, defaultMissing, leadingMeaning, finish]

theorem chunk_selected_meaning (value : MaskTruth Other)
    (missing : Except Error (MaskTruth Other)) (final : State) :
    TerminalObservation runtime (.isMissing value missing final) =
      finish (missing.bind (trailingMeaning value)) := by
  cases missing with
  | error error => rfl
  | ok observed =>
    cases observed with
    | bool observed =>
      cases observed with
      | true => rfl
      | false =>
        cases value with
        | bool value => cases value <;> rfl
        | missing => rfl
        | other value => rfl
    | missing => rfl
    | other observed => rfl

theorem chunk_calls (h : Chunk runtime request status final events) :
    EqualityCalls events = [request] := by
  cases h <;> rfl

theorem chunk_last (h : Chunk runtime request status final events) :
    ∃ event, events.getLast? = some event ∧ stateAfter event = final := by
  cases h <;> exact ⟨_, rfl, rfl⟩

theorem chunk_certificate (h : Chunk runtime request status final events) :
    ∃ front last, events = front ++ [last] ∧ stateAfter last = final ∧
      pr_TraceLists.Nonterminal runtime front ∧
      TerminalObservation runtime last = finish status := by
  cases h with
  | equalityError left right error final =>
    exact ⟨[], .equal left right (.error error) final, rfl, rfl,
      pr_TraceLists.Nonterminal_nil runtime, rfl⟩
  | paired left right value final =>
    exact ⟨[], .equal left (.observed right) (.ok value) final, rfl, rfl,
      pr_TraceLists.Nonterminal_nil runtime, chunk_leading_meaning left right value final⟩
  | fallback left right value final hselection =>
    exact ⟨[], .equal left (.native right) (.ok value) final, rfl, rfl,
      pr_TraceLists.Nonterminal_nil runtime,
      chunk_fallback_meaning left right value final hselection⟩
  | selected left right value middle action missing final hselection =>
    refine ⟨[.equal left (.native right) (.ok value) middle],
      .isMissing value missing final, rfl, rfl, ?_, chunk_selected_meaning value missing final⟩
    intro event hmem
    have he := List.mem_singleton.mp hmem
    subst event
    cases value with
    | bool value => cases value <;> simp only [TerminalObservation, hselection]
    | missing => simp only [TerminalObservation, hselection]
    | other value => simp only [TerminalObservation, hselection]

theorem chunk_custom_single (left right : MaskAxisOperand Axis TypeTag)
    (result : Except Error (MaskTruth Other)) (final : State)
    (hselection : ∀ native value, right = .native native → result = .ok value →
      runtime.missingExtension value = none) :
    pr_TraceLists.Custom runtime [.equal left right result final] := by
  constructor
  · intro before operand native value after previous h
    obtain ⟨hb, he, ha⟩ := chunk_split_singleton
      (Event.equal left right result final) before
      (.equal operand (.native native) (.ok value) previous) after h
    cases he
    rw [hselection native value rfl rfl]
    trivial
  · intro before value observed next after h
    obtain ⟨hb, he, ha⟩ := chunk_split_singleton
      (Event.equal left right result final) before (.isMissing value observed next) after h
    cases he

theorem chunk_custom_selected (left : MaskAxisOperand Axis TypeTag)
    (right : JuliaLean.base.indices.BaseRange) (value : MaskTruth Other)
    (middle : State) (action : Effects State (MaskTruth Other))
    (missing : Except Error (MaskTruth Other)) (final : State)
    (hselection : runtime.missingExtension value = some action) :
    pr_TraceLists.Custom runtime
      [.equal left (.native right) (.ok value) middle, .isMissing value missing final] := by
  constructor
  · intro before operand native selected after previous h
    rcases chunk_split_pair
        (Event.equal left (.native right) (.ok value) middle)
        (.isMissing value missing final) before
        (.equal operand (.native native) (.ok selected) previous) after h with hf | hl
    · obtain ⟨hb, he, ha⟩ := hf
      cases he
      rw [hselection]
      exact ⟨missing, final, [], ha⟩
    · obtain ⟨hb, he, ha⟩ := hl
      cases he
  · intro before selected observed next after h
    rcases chunk_split_pair
        (Event.equal left (.native right) (.ok value) middle)
        (.isMissing value missing final) before (.isMissing selected observed next) after h with hf | hl
    · obtain ⟨hb, he, ha⟩ := hf
      cases he
    · obtain ⟨hb, he, ha⟩ := hl
      cases he
      refine ⟨[], left, right, middle, hb, ?_⟩
      simp only [hselection]

theorem chunk_custom (h : Chunk runtime request status final events) :
    pr_TraceLists.Custom runtime events := by
  cases h with
  | equalityError left right error final =>
    apply chunk_custom_single
    intro native value hright hresult
    cases hresult
  | paired left right value final =>
    apply chunk_custom_single
    intro native selected hright hresult
    cases hright
  | fallback left right value final hselection =>
    apply chunk_custom_single
    intro native selected hright hresult
    cases hright
    cases hresult
    exact hselection
  | selected left right value middle action missing final hselection =>
    exact chunk_custom_selected left right value middle action missing final hselection

theorem chunk_next_evidence (h : Chunk runtime request status final events)
    (seen : Bool) (hstatus : status = .ok (.next seen)) :
    pr_TraceLists.MissingValid events ∧
      (seen = false → AllEqualTrue events) ∧
      (seen = true → pr_TraceLists.MissingWitness runtime events) := by
  cases h with
  | equalityError left right error final => cases hstatus
  | paired left right value final =>
    cases value with
    | bool value =>
      cases value with
      | false => cases hstatus
      | true =>
        have hs := Step.next.inj (Except.ok.inj hstatus)
        subst seen
        simp [pr_TraceLists.MissingValid, AllEqualTrue, pr_TraceLists.MissingWitness]
    | missing => cases hstatus
    | other value => cases hstatus
  | fallback left right value final hselection =>
    cases value with
    | bool value =>
      cases value with
      | false => cases hstatus
      | true =>
        have hs := Step.next.inj (Except.ok.inj hstatus)
        subst seen
        simp [pr_TraceLists.MissingValid, AllEqualTrue, pr_TraceLists.MissingWitness, hselection]
    | missing =>
      have hs := Step.next.inj (Except.ok.inj hstatus)
      subst seen
      simp [pr_TraceLists.MissingValid, AllEqualTrue, pr_TraceLists.MissingWitness, hselection]
    | other value => cases hstatus
  | selected left right value middle action missing final hselection =>
    cases missing with
    | error error => cases hstatus
    | ok observed =>
      cases observed with
      | bool observed =>
        cases observed with
        | true =>
          have hs := Step.next.inj (Except.ok.inj hstatus)
          subst seen
          refine ⟨?_, ?_, ?_⟩
          · intro event hmem
            rcases List.mem_cons.mp hmem with he | hmem
            · subst event
              exact ⟨value, rfl⟩
            · have he := List.mem_singleton.mp hmem
              subst event
              exact ⟨true, rfl⟩
          · intro hfalse
            cases hfalse
          · intro _
            exact ⟨.isMissing value (.ok (.bool true)) final, by simp, trivial⟩
        | false =>
          cases value with
          | bool value =>
            cases value with
            | false => cases hstatus
            | true =>
              have hs := Step.next.inj (Except.ok.inj hstatus)
              subst seen
              simp [pr_TraceLists.MissingValid, AllEqualTrue, pr_TraceLists.MissingWitness]
          | missing => cases hstatus
          | other value => cases hstatus
      | missing => cases hstatus
      | other observed => cases hstatus

theorem chunk_next {seen : Bool}
    (h : Chunk runtime request (.ok (.next seen)) final events) :
    pr_TraceLists.Nonterminal runtime events ∧ pr_TraceLists.MissingValid events ∧
      (seen = false → AllEqualTrue events) ∧
      (seen = true → pr_TraceLists.MissingWitness runtime events) := by
  refine ⟨?_, chunk_next_evidence h seen rfl⟩
  obtain ⟨front, last, hevents, hstate, hprefix, hmeaning⟩ := chunk_certificate h
  rw [hevents]
  apply (pr_TraceLists.Nonterminal_append runtime front [last]).mpr
  refine ⟨hprefix, ?_⟩
  intro event hmem
  have he := List.mem_singleton.mp hmem
  subst event
  exact hmeaning

theorem chunk_terminal {expected : Except Error (Option Bool)}
    (h : Chunk runtime request status final events)
    (hfinish : finish status = some expected) :
    (∃ event, events.getLast? = some event ∧
      TerminalObservation runtime event = some expected ∧ stateAfter event = final) ∧
    pr_TraceLists.Stops runtime events expected final := by
  obtain ⟨front, last, hevents, hstate, hprefix, hmeaning⟩ := chunk_certificate h
  have hterminal := hmeaning.trans hfinish
  constructor
  · refine ⟨last, ?_, hterminal, hstate⟩
    rw [hevents]
    exact List.getLast?_concat
  · rw [hevents]
    exact pr_TraceLists.Stops_append runtime front [last] expected final hprefix
      (chunk_stops_single last expected final hterminal hstate)

end Models1Group6.Topic9.pr_Trace



namespace Models1Group6.Topic9

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol

namespace pr_Trace

open pr_TraceLists

def Common {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (plan : List (MaskAxisOperand Axis TypeTag × MaskAxisOperand Axis TypeTag))
    (initial : State) (result : Except Error (Option Bool)) (final : State)
    (events : List (Event State Axis TypeTag Other)) : Prop :=
  EqualityCalls events = plan.take (EqualityCalls events).length ∧
  (EqualityCalls events).length ≤ plan.length ∧
  final = (match events.getLast? with | none => initial | some event => stateAfter event) ∧
  Stops runtime events result final ∧ Custom runtime events

theorem common_nil {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (initial : State) (result : Except Error (Option Bool)) :
    Common runtime [] initial result initial [] := by
  exact ⟨rfl, Nat.le_refl 0, rfl, Stops_nil runtime result initial, Custom_nil runtime⟩

theorem common_terminal {State Axis TypeTag Other : Type}
    {runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other}
    {request : MaskAxisOperand Axis TypeTag × MaskAxisOperand Axis TypeTag}
    {status : Except Error Step} {initial final : State}
    {events : List (Event State Axis TypeTag Other)}
    {rest : List (MaskAxisOperand Axis TypeTag × MaskAxisOperand Axis TypeTag)}
    {result : Except Error (Option Bool)}
    (hc : Chunk runtime request status final events) (hf : finish status = some result) :
    Common runtime (request :: rest) initial result final events := by
  obtain ⟨⟨event, hlast, _, hfinal⟩, hstops⟩ := chunk_terminal hc hf
  refine ⟨?_, ?_, ?_, hstops, chunk_custom hc⟩
  · rw [chunk_calls hc]
    rfl
  · rw [chunk_calls hc]
    simp only [List.length_singleton, List.length_cons, List.length_nil]
    omega
  · rw [hlast]
    exact hfinal.symm

theorem common_next {State Axis TypeTag Other : Type}
    {runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other}
    {request : MaskAxisOperand Axis TypeTag × MaskAxisOperand Axis TypeTag}
    {seen : Bool} {initial middle final : State}
    {first events : List (Event State Axis TypeTag Other)}
    {rest : List (MaskAxisOperand Axis TypeTag × MaskAxisOperand Axis TypeTag)}
    {result : Except Error (Option Bool)}
    (hc : Chunk runtime request (.ok (.next seen)) middle first)
    (ht : Common runtime rest middle result final events) :
    Common runtime (request :: rest) initial result final (first ++ events) := by
  rcases ht with ⟨hprefix, hlength, hstate, hstops, hcustom⟩
  have hcalls : EqualityCalls (first ++ events) = request :: EqualityCalls events := by
    rw [EqualityCalls_append, chunk_calls hc]
    rfl
  refine ⟨?_, ?_, ?_, Stops_append runtime first events result final (chunk_next hc).1 hstops,
    Custom_append runtime first events (chunk_custom hc) hcustom⟩
  · rw [hcalls]
    change request :: EqualityCalls events = request :: rest.take (EqualityCalls events).length
    exact congrArg (List.cons request) hprefix
  · rw [hcalls]
    simp only [List.length_cons]
    omega
  · rw [List.getLast?_append]
    cases hlast : events.getLast? with
    | none =>
      have hfinal : final = middle := by simpa only [hlast] using hstate
      obtain ⟨event, hevent, hmiddle⟩ := chunk_last hc
      change final = match first.getLast? with | none => initial | some event => stateAfter event
      rw [hevent]
      exact hfinal.trans hmiddle.symm
    | some event =>
      change final = stateAfter event
      simpa only [hlast] using hstate

theorem axesPlan_cons {Axis TypeTag : Type}
    (left right : MaskAxisField Axis TypeTag)
    (inds axes : List (MaskAxisField Axis TypeTag)) :
    axesPlan (left :: inds) (right :: axes) =
      (.observed left, .observed right) :: axesPlan inds axes := rfl

theorem trailing_common {State Axis TypeTag Other : Type}
    {runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other}
    {missing : Bool} {fields : List (MaskAxisField Axis TypeTag)}
    {initial final : State} {result : Except Error (Option Bool)}
    {events : List (Event State Axis TypeTag Other)}
    (run : TrailingRun runtime missing fields initial result final events) :
    Common runtime (trailingPlan fields) initial result final events := by
  induction run with
  | done missing initial => exact common_nil _ _ _
  | error missing field rest initial final events error hc => exact common_terminal hc rfl
  | stop missing field rest initial final events hc => exact common_terminal hc rfl
  | next missing seen field rest initial middle final first events result hc tail ih =>
    exact common_next hc ih

theorem axes_common {State Axis TypeTag Other : Type}
    {runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other}
    {inds axes : List (MaskAxisField Axis TypeTag)} {initial final : State}
    {result : Except Error (Option Bool)} {events : List (Event State Axis TypeTag Other)}
    (run : AxesRun runtime inds axes initial result final events) :
    Common runtime (axesPlan inds axes) initial result final events := by
  induction run with
  | trailing axes initial final result events tail => exact trailing_common tail
  | exhausted axis rest initial => exact common_nil _ _ _
  | error left right inds axes initial final events error hc =>
    rw [axesPlan_cons]
    exact common_terminal hc rfl
  | stop left right inds axes initial final events hc =>
    rw [axesPlan_cons]
    exact common_terminal hc rfl
  | next left right inds axes initial middle final first events result hc tail ih =>
    rw [axesPlan_cons]
    exact common_next hc ih


def LastTerminal {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (events : List (Event State Axis TypeTag Other)) (result : Except Error (Option Bool)) : Prop :=
  ∃ event, events.getLast? = some event ∧ TerminalObservation runtime event = some result

theorem last_from_chunk {State Axis TypeTag Other : Type}
    {runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other}
    {request : MaskAxisOperand Axis TypeTag × MaskAxisOperand Axis TypeTag}
    {status : Except Error Step} {final : State} {events : List (Event State Axis TypeTag Other)}
    {result : Except Error (Option Bool)}
    (hc : Chunk runtime request status final events) (hf : finish status = some result) :
    LastTerminal runtime events result := by
  obtain ⟨⟨event, hlast, hterminal, _⟩, _⟩ := chunk_terminal hc hf
  exact ⟨event, hlast, hterminal⟩

theorem last_append {State Axis TypeTag Other : Type}
    {runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other}
    (first : List (Event State Axis TypeTag Other))
    {events : List (Event State Axis TypeTag Other)} {result : Except Error (Option Bool)}
    (ht : LastTerminal runtime events result) : LastTerminal runtime (first ++ events) result := by
  obtain ⟨event, hlast, hterminal⟩ := ht
  refine ⟨event, ?_, hterminal⟩
  rw [List.getLast?_append, hlast]
  rfl

def TrailingResult {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (missing : Bool) (fields : List (MaskAxisField Axis TypeTag))
    (result : Except Error (Option Bool)) (events : List (Event State Axis TypeTag Other)) : Prop :=
  match result with
  | .ok (some true) =>
      missing = false ∧ EqualityCalls events = trailingPlan fields ∧ AllEqualTrue events
  | .ok none =>
      EqualityCalls events = trailingPlan fields ∧ MissingValid events ∧
        (missing = true ∨ MissingWitness runtime events)
  | .ok (some false) => LastTerminal runtime events (.ok (some false))
  | .error error => LastTerminal runtime events (.error error)

theorem trailing_result {State Axis TypeTag Other : Type}
    {runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other}
    {missing : Bool} {fields : List (MaskAxisField Axis TypeTag)}
    {initial final : State} {result : Except Error (Option Bool)}
    {events : List (Event State Axis TypeTag Other)}
    (run : TrailingRun runtime missing fields initial result final events) :
    TrailingResult runtime missing fields result events := by
  induction run with
  | done missing initial =>
    cases missing with
    | false => exact ⟨rfl, rfl, AllEqualTrue_nil⟩
    | true => exact ⟨rfl, MissingValid_nil, .inl rfl⟩
  | error missing field rest initial final events error hc => exact last_from_chunk hc rfl
  | stop missing field rest initial final events hc => exact last_from_chunk hc rfl
  | next missing seen field rest initial middle final first events result hc tail ih =>
    have hcalls : EqualityCalls (first ++ events) =
        (.observed field, maskOneToOne) :: EqualityCalls events := by
      rw [EqualityCalls_append, chunk_calls hc]
      rfl
    cases result with
    | error error => exact last_append first ih
    | ok value =>
      cases value with
      | none =>
        rcases ih with ⟨htcalls, htvalid, hmissing⟩
        refine ⟨?_, (MissingValid_append first events).mpr ⟨(chunk_next hc).2.1, htvalid⟩, ?_⟩
        · rw [hcalls, htcalls]
          rfl
        · rcases hmissing with hmissing | hwitness
          · have hflags : missing = true ∨ seen = true := by
              cases missing with
              | true => exact .inl rfl
              | false =>
                cases seen with
                | true => exact .inr rfl
                | false => cases hmissing
            rcases hflags with hfirst | hseen
            · exact .inl hfirst
            · exact .inr ((MissingWitness_append runtime first events).mpr
                (.inl ((chunk_next hc).2.2.2 hseen)))
          · exact .inr ((MissingWitness_append runtime first events).mpr (.inr hwitness))
      | some value =>
        cases value with
        | false => exact last_append first ih
        | true =>
          rcases ih with ⟨hflags, htcalls, httrue⟩
          have hs : missing = false ∧ seen = false := by
            cases missing with
            | true => cases hflags
            | false =>
              cases seen with
              | true => cases hflags
              | false => exact ⟨rfl, rfl⟩
          refine ⟨hs.1, ?_, (AllEqualTrue_append first events).mpr
            ⟨(chunk_next hc).2.2.1 hs.2, httrue⟩⟩
          rw [hcalls, htcalls]
          rfl


def AxesResult {State Axis TypeTag Other : Type}
    (runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other)
    (inds axes : List (MaskAxisField Axis TypeTag))
    (result : Except Error (Option Bool)) (events : List (Event State Axis TypeTag Other)) : Prop :=
  match result with
  | .ok (some true) =>
      inds.length ≤ axes.length ∧ EqualityCalls events = axesPlan inds axes ∧ AllEqualTrue events
  | .ok none =>
      inds.length ≤ axes.length ∧ EqualityCalls events = axesPlan inds axes ∧ MissingEvidence runtime events
  | .ok (some false) => LastTerminal runtime events (.ok (some false))
  | .error error =>
      LastTerminal runtime events (.error error) ∨
        (error = .boundsError ∧ axes.length < inds.length ∧
          EqualityCalls events = axesPlan inds axes ∧ AllEqualTrue events)

theorem axes_result {State Axis TypeTag Other : Type}
    {runtime : MaskAxesRuntime (Effects State) Axis TypeTag Other}
    {inds axes : List (MaskAxisField Axis TypeTag)} {initial final : State}
    {result : Except Error (Option Bool)} {events : List (Event State Axis TypeTag Other)}
    (run : AxesRun runtime inds axes initial result final events) :
    AxesResult runtime inds axes result events := by
  induction run with
  | trailing axes initial final result events tail =>
    have ht := trailing_result tail
    cases result with
    | error error => exact .inl ht
    | ok value =>
      cases value with
      | none =>
        rcases ht with ⟨hcalls, hvalid, hwitness⟩
        have hw : MissingWitness runtime events := by
          rcases hwitness with impossible | hw
          · cases impossible
          · exact hw
        exact ⟨Nat.zero_le _, hcalls, ⟨hvalid, hw⟩⟩
      | some value =>
        cases value with
        | false => exact ht
        | true => exact ⟨Nat.zero_le _, ht.2.1, ht.2.2⟩
  | exhausted axis rest initial =>
    refine .inr ⟨rfl, ?_, rfl, AllEqualTrue_nil⟩
    simp only [List.length_nil, List.length_cons]
    omega
  | error left right inds axes initial final events error hc => exact .inl (last_from_chunk hc rfl)
  | stop left right inds axes initial final events hc => exact last_from_chunk hc rfl
  | next left right inds axes initial middle final first events result hc tail ih =>
    have hcalls : EqualityCalls (first ++ events) =
        (.observed left, .observed right) :: EqualityCalls events := by
      rw [EqualityCalls_append, chunk_calls hc]
      rfl
    have hfirst : AllEqualTrue first := (chunk_next hc).2.2.1 rfl
    cases result with
    | error error =>
      rcases ih with hlast | ⟨herr, hshort, htcalls, httrue⟩
      · exact .inl (last_append first hlast)
      · refine .inr ⟨herr, ?_, ?_, (AllEqualTrue_append first events).mpr ⟨hfirst, httrue⟩⟩
        · simp only [List.length_cons]
          omega
        · rw [hcalls, htcalls, axesPlan_cons]
    | ok value =>
      cases value with
      | none =>
        rcases ih with ⟨hbound, htcalls, hmissing⟩
        refine ⟨?_, ?_, MissingEvidence_append_right runtime first events (chunk_next hc).2.1 hmissing⟩
        · simp only [List.length_cons]
          omega
        · rw [hcalls, htcalls, axesPlan_cons]
      | some value =>
        cases value with
        | false => exact last_append first ih
        | true =>
          rcases ih with ⟨hbound, htcalls, httrue⟩
          refine ⟨?_, ?_, (AllEqualTrue_append first events).mpr ⟨hfirst, httrue⟩⟩
          · simp only [List.length_cons]
            omega
          · rw [hcalls, htcalls, axesPlan_cons]

end pr_Trace

theorem Models1G6MaskAxesProtocol_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group6.MaskAxesProtocol.CompleteTrace := by
  intro State Axis TypeTag Other inst runtime inds axes initial
  obtain ⟨result, final, events, heq, hrun⟩ :=
    pr_Trace.axes_run runtime inds.fields axes.fields initial []
  have hactual : observe (checkBooleanAxesRaw (tracingRuntime runtime) inds axes) (initial, []) =
      (result, (final, events)) := by
    unfold checkBooleanAxesRaw
    rw [pr_axes_recursive (tracingRuntime runtime) inds.fields axes.fields axes.lengthFits]
    simpa only [List.nil_append] using heq
  dsimp only
  rw [hactual]
  dsimp only
  rcases pr_Trace.axes_common hrun with ⟨hprefix, hlength, hstate, hstops, hcustom⟩
  exact ⟨hprefix, hlength, hstate, hstops, hcustom.1, hcustom.2, pr_Trace.axes_result hrun⟩

end Models1Group6.Topic9

end

end JuliaLean.Proofs.base.multidimensional
