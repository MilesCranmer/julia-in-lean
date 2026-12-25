import JuliaLean.Proofs.base.complex.evaluation.recursive_conversions
import JuliaLean.Proofs.base.complex.evaluation.field_destructuring

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.base.complex JuliaLean.base.complex.Models2Group9

abbrev ExpBaseTrace (E Ref V State : Type) :=
  State × List (RootReceipt E (FieldHeap Ref V × State))

/-- Observe actual selected calls over the shared field heap and arbitrary
auxiliary state.  Heap reads remain the closed native primitive's state reads. -/
def expBaseObserve {E Ref V State A : Type} (label : String)
    (action : FieldM E Ref V State A) : FieldM E Ref V (ExpBaseTrace E Ref V State) A :=
  fun heap (state, history) =>
    match action.run heap state with
    | none => none
    | some ((outcome, nextHeap), nextState) =>
        let receipt : RootReceipt E (FieldHeap Ref V × State) :=
          { label, detail := ""
            failure := match outcome with | .ok _ => none | .error error => some error
            before := (heap, state), after := (nextHeap, nextState) }
        some ((outcome, nextHeap), (nextState, history ++ [receipt]))

def expBaseObservedOps {E Ref V State Tag Target : Type}
    (ops : ExponentialBaseOps (FieldM E Ref V State) V Tag Target) :
    ExponentialBaseOps (FieldM E Ref V (ExpBaseTrace E Ref V State)) V Tag Target where
  floatValue := fun value => expBaseObserve "float" (ops.floatValue value)
  real := fun value => expBaseObserve "real" (ops.real value)
  imag := fun value => expBaseObserve "imag" (ops.imag value)
  same := ops.same
  scalarExponential := fun value => expBaseObserve "exponential" (ops.scalarExponential value)
  floatType := fun tag => expBaseObserve "floatType" (ops.floatType tag)
  convert := fun target literal => expBaseObserve ("convert:" ++ toString literal.val)
    (ops.convert target literal)
  logarithm := fun value => expBaseObserve "log" (ops.logarithm value)
  multiply := fun left right => expBaseObserve "multiply" (ops.multiply left right)
  sincos := fun value => expBaseObserve "sincos" (ops.sincos value)
  iterate :=
    { first := fun value index => expBaseObserve ("iterate:" ++ toString index.val)
        (ops.iterate.first value index)
      next := fun value index state => expBaseObserve ("iterate:" ++ toString index.val)
        (ops.iterate.next value index state) }
  construct := fun re im => expBaseObserve "construct" (ops.construct re im)

def expBaseObservation {E Ref V State A : Type}
    (observed : Option ((Except (Error E) A × FieldHeap Ref V) × ExpBaseTrace E Ref V State)) :
    Option (Except (Error E) A × RootWorld E (FieldHeap Ref V × State)) :=
  observed.map (fun ((outcome, heap), (state, history)) => (outcome, ((heap, state), history)))

/-- Complete successful call histories have one scalar exponential leaf, one
float/real prefix for every recursive frame, and one ordered post-exponential
suffix for every frame.  The literal and both native iteration indices occur
in the labels taken from the actual arguments supplied to those selected calls.
This is a call-tree invariant, not a second computation of any numeric result. -/
def ExpBaseCallTree (base : Int) (labels : List String) : Prop :=
  ∃ depth : Nat,
    let opening := (List.replicate (depth + 1) ["float", "real"]).flatten
    let ending := ["imag", "floatType", "convert:" ++ toString base, "log", "multiply",
      "sincos", "iterate:1", "iterate:2", "multiply", "multiply", "construct"]
    labels = opening ++ ["exponential"] ++ (List.replicate (depth + 1) ending).flatten

def ExpBaseObservationAudit {E Ref V State : Type} (base : Int)
    (initialHeap : FieldHeap Ref V) (initialState : State)
    (observed : Option ((Except (Error E) V × FieldHeap Ref V) × ExpBaseTrace E Ref V State)) : Prop :=
  let projected := expBaseObservation observed
  RootRecursiveAudit "float" ["construct"]
    (fun error last => FieldLocalError error ∧
      (last.label = "iterate:1" ∨ last.label = "iterate:2"))
    (initialHeap, initialState) projected ∧
  match projected with
  | none => True
  | some (outcome, (_, history)) =>
      let labels := history.map (fun receipt => receipt.label)
      match outcome with
      | .ok _ => ExpBaseCallTree base labels
      | .error _ => ∃ suffix, ExpBaseCallTree base (labels ++ suffix)

/-- All original type tags, inputs, getter results, selected arithmetic,
iterator effects and mutable heaps are included.  Same-method recursion remains
actual recursion, and malformed unpacking returns preserve Core's exact error
classes and post-iterator state.  The fixed base is native Int2 in every frame.
Invariant: base/complex.jl:775-781. -/
def Exponential2ComplexEffects : Prop :=
  ∀ (E Ref V State Tag Target : Type) (view : V → FieldDescriptor Ref V)
      (ops : ExponentialBaseOps (FieldM E Ref V State) V Tag Target)
      (t : Tag) (z : Complex V) (heap : FieldHeap Ref V) (state : State),
    ExpBaseObservationAudit 2 heap state
      ((exponential2Complex (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (FieldHeap Ref V) (StateT (ExpBaseTrace E Ref V State) Option))
          (ε := Error E)) view (expBaseObservedOps ops) t z).run heap (state, []))

/-- Base-ten exponential has the same independent recursive call-tree/error
contract and passes actual native Int10 to conversion at every depth.
Invariant: base/complex.jl:783-789. -/
def Exponential10ComplexEffects : Prop :=
  ∀ (E Ref V State Tag Target : Type) (view : V → FieldDescriptor Ref V)
      (ops : ExponentialBaseOps (FieldM E Ref V State) V Tag Target)
      (t : Tag) (z : Complex V) (heap : FieldHeap Ref V) (state : State),
    ExpBaseObservationAudit 10 heap state
      ((exponential10Complex (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (FieldHeap Ref V) (StateT (ExpBaseTrace E Ref V State) Option))
          (ε := Error E)) view (expBaseObservedOps ops) t z).run heap (state, []))

/-- An actual same-method cycle through float/real cannot silently acquire a
fuel-bound error or a successful value.  Other selected callees are arbitrary
and are unreachable before the next recursive entry.
Invariant: base/complex.jl:775-789. -/
def ExponentialBaseCycleDiverges : Prop :=
  ∀ (E Ref State Target : Type) (view : Bool → FieldDescriptor Ref Bool)
      (ops : ExponentialBaseOps (FieldM E Ref Bool State) Bool Unit Target)
      (heap : FieldHeap Ref Bool) (state : State),
    let z : Complex Bool := ⟨false, false⟩
    let looping := { ops with
      floatValue := fun _ => pure true
      real := fun _ => pure true
      same := fun value => if value then some ((), z) else none }
    ((exponential2Complex (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT (FieldHeap Ref Bool) (StateT State Option)) (ε := Error E))
      view looping () z).run heap state = none) ∧
    ((exponential10Complex (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT (FieldHeap Ref Bool) (StateT State Option)) (ε := Error E))
      view looping () z).run heap state = none)

end JuliaLean.Proofs.base.complex.Models2Group9


namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.base.complex JuliaLean.base.complex.Models2Group9

inductive LogArgument (Tag V : Type) where
  | value (value : V)
  | complex (value : Complex V)
  | typeTag (tag : Tag)
  | integer (value : JInt .i64)
  | float64 (value : JuliaLean.Float.F64)

inductive LogObservedResult (V Other : Type) where
  | value (value : V)
  | predicate (value : PredicateValue Other)

structure LogReceipt (E Ref Tag V Other State : Type) where
  label : String
  arguments : List (LogArgument Tag V)
  outcome : Except (Error E) (LogObservedResult V Other)
  beforeHeap : FieldHeap Ref V
  afterHeap : FieldHeap Ref V
  beforeState : State
  afterState : State

/-- Observe each actual selected callee once; recursive calls are implemented
by the model and are not substituted with observer callbacks. -/
def LogObserve {E Ref Tag V Other State A : Type} (label : String)
    (arguments : List (LogArgument Tag V)) (pack : A → LogObservedResult V Other)
    (action : FieldM E Ref V State A) :
    FieldM E Ref V (State × List (LogReceipt E Ref Tag V Other State)) A :=
  fun heap (state, history) =>
    match action.run heap state with
    | none => none
    | some ((outcome, finalHeap), finalState) =>
        let receipt : LogReceipt E Ref Tag V Other State :=
          { label, arguments, outcome := outcome.map pack
            beforeHeap := heap, afterHeap := finalHeap
            beforeState := state, afterState := finalState }
        some ((outcome, finalHeap), (finalState, history ++ [receipt]))

def LogObservedOps {E Ref Tag V Other State : Type}
    (ops : LogComplexOps (FieldM E Ref V State) Tag V Other) :
    LogComplexOps (FieldM E Ref V (State × List (LogReceipt E Ref Tag V Other State))) Tag V Other where
  float := fun z => LogObserve "float" [.complex z] .value (ops.float z)
  real := fun value => LogObserve "real" [.value value] .value (ops.real value)
  typeOf := ops.typeOf
  convert := fun tag number => LogObserve "convert" [.typeTag tag, .integer number] .value (ops.convert tag number)
  divide := fun a b => LogObserve "divide" [.value a, .value b] .value (ops.divide a b)
  sameLog := ops.sameLog
  logOther := fun value => LogObserve "log" [.value value] .value (ops.logOther value)
  reim := fun value => LogObserve "reim" [.value value] .value (ops.reim value)
  ssqs := fun x y => LogObserve "ssqs" [.value x, .value y] .value (ops.ssqs x y)
  iteration :=
    { first := fun value index => LogObserve "indexed_first" [.value value, .integer index] .value
        (ops.iteration.first value index)
      next := fun value index state => LogObserve "indexed_next" [.value value, .integer index, .value state] .value
        (ops.iteration.next value index state) }
  abs := fun value => LogObserve "abs" [.value value] .value (ops.abs value)
  less := fun a b => LogObserve "less" [.value a, .value b] .predicate (ops.less a b)
  equalZero := fun value zero => LogObserve "equalZero" [.value value, .integer zero] .predicate (ops.equalZero value zero)
  halfLess := fun half value => LogObserve "halfLess" [.float64 half, .value value] .predicate (ops.halfLess half value)
  lessEqual := fun a b => LogObserve "lessEqual" [.value a, .value b] .predicate (ops.lessEqual a b)
  multiply := fun a b => LogObserve "multiply" [.value a, .value b] .value (ops.multiply a b)
  subtractInt := fun value one => LogObserve "subtractInt" [.value value, .integer one] .value (ops.subtractInt value one)
  addInt := fun value one => LogObserve "addInt" [.value value, .integer one] .value (ops.addInt value one)
  add := fun a b => LogObserve "add" [.value a, .value b] .value (ops.add a b)
  log1p := fun value => LogObserve "log1p" [.value value] .value (ops.log1p value)
  divideInt := fun value two => LogObserve "divideInt" [.value value, .integer two] .value (ops.divideInt value two)
  angle := fun value => LogObserve "angle" [.value value] .value (ops.angle value)
  construct := fun real imag => LogObserve "construct" [.value real, .value imag] .value (ops.construct real imag)

def LogValueAt {E Ref Tag V Other State : Type}
    (history : List (LogReceipt E Ref Tag V Other State)) (index : Nat) : Option V := do
  let receipt ← history[index]?
  match receipt.outcome with
  | .ok (.value value) => some value
  | _ => none

def LogCallAt {E Ref Tag V Other State : Type}
    (history : List (LogReceipt E Ref Tag V Other State)) (index : Nat)
    (label : String) (arguments : List (LogArgument Tag V)) : Prop :=
  ∃ receipt, history[index]? = some receipt ∧ receipt.label = label ∧ receipt.arguments = arguments

/-- Ordered opening and actual conversion data flow, before the first
possible recursive log selection.  The first real query's actual runtime type
supplies every conversion tag; both conversion results reach the first divide.
The invariant observes calls and data, not scalar arithmetic laws. -/
def LogOpening {E Ref Tag V Other State : Type} (typeOf : V → Tag)
    (original : Complex V) (history : List (LogReceipt E Ref Tag V Other State)) : Prop :=
  (history.map (fun receipt => receipt.label)).take 7 =
    ["float", "real", "convert", "convert", "divide", "convert", "convert"].take (min 7 history.length) ∧
  LogCallAt history 0 "float" [.complex original] ∧
  (∀ value, LogValueAt history 0 = some value → LogCallAt history 1 "real" [.value value]) ∧
  (∀ value, LogValueAt history 1 = some value →
    (∀ receipt, history[2]? = some receipt → receipt.arguments = [.typeTag (typeOf value), .integer (JInt.lit .i64 5)]) ∧
    (∀ receipt, history[3]? = some receipt → receipt.arguments = [.typeTag (typeOf value), .integer (JInt.lit .i64 4)]) ∧
    (∀ receipt, history[5]? = some receipt → receipt.arguments = [.typeTag (typeOf value), .integer (JInt.lit .i64 3)]) ∧
    (∀ receipt, history[6]? = some receipt → receipt.arguments = [.typeTag (typeOf value), .integer (JInt.lit .i64 2)])) ∧
  (∀ receipt, history[4]? = some receipt → ∃ five four,
    LogValueAt history 2 = some five ∧ LogValueAt history 3 = some four ∧
    receipt.arguments = [.value five, .value four])

/-- Every literal argument retains its native Julia type and exact value at
all recursion depths.  Arbitrary selected callees need not obey algebraic laws. -/
def LogLiteralArguments {E Ref Tag V Other State : Type}
    (history : List (LogReceipt E Ref Tag V Other State)) : Prop :=
  ∀ receipt ∈ history,
    match receipt.label with
    | "convert" => ∃ tag number, receipt.arguments = [.typeTag tag, .integer number] ∧
        number.val ∈ [2, 3, 4, 5]
    | "equalZero" => ∃ value, receipt.arguments = [.value value, .integer (JInt.lit .i64 0)]
    | "halfLess" => ∃ value, receipt.arguments = [.float64 Fl64.half, .value value]
    | "subtractInt" => ∃ value, receipt.arguments = [.value value, .integer (JInt.lit .i64 1)]
    | "addInt" => ∃ value, receipt.arguments = [.value value, .integer (JInt.lit .i64 1)]
    | "divideInt" => ∃ value, receipt.arguments = [.value value, .integer (JInt.lit .i64 2)]
    | "indexed_first" => ∃ value, receipt.arguments = [.value value, .integer (JInt.lit .i64 1)]
    | "indexed_next" => ∃ value state, receipt.arguments = [.value value, .integer (JInt.lit .i64 2), .value state]
    | _ => True

def LogStateChain {E Ref Tag V Other State : Type}
    (initialHeap finalHeap : FieldHeap Ref V) (initialState finalState : State) :
    List (LogReceipt E Ref Tag V Other State) → Prop
  | [] => initialHeap = finalHeap ∧ initialState = finalState
  | receipt :: rest => receipt.beforeHeap = initialHeap ∧ receipt.beforeState = initialState ∧
      LogStateChain receipt.afterHeap finalHeap receipt.afterState finalState rest

def LogFailure {E Ref Tag V Other State : Type}
    (receipt : LogReceipt E Ref Tag V Other State) : Option (Error E) :=
  match receipt.outcome with | .error error => some error | .ok _ => none

/-- Local failures occur only at the actual Boolean use or fixed field read;
all other thrown values must be the exact exception of a selected callee. -/
def LogLocalError {E Ref Tag V Other State : Type}
    (error : Error E) (last : LogReceipt E Ref Tag V Other State) : Prop :=
  (error = .typeError "log Boolean condition" ∧
    last.label ∈ ["less", "equalZero", "halfLess", "lessEqual"] ∧
    ∃ value, last.outcome = .ok (.predicate (.other value))) ∨
  (last.label ∈ ["indexed_first", "indexed_next"] ∧ FieldLocalError error)

/-- Completed full-method executions retain the actual initial dataflow,
all native literals, complete mutation accounting, terminal first exceptions,
and the final selected constructor's exact return object.  Nested inherited
log calls obey the same algorithm; no recursive callback is supplied. -/
def LogExecutionAudit {E Ref Tag V Other State : Type}
    (typeOf : V → Tag) (original : Complex V) (heap : FieldHeap Ref V) (state : State)
    (observed : Option ((Except (Error E) V × FieldHeap Ref V) ×
      (State × List (LogReceipt E Ref Tag V Other State)))) : Prop :=
  match observed with
  | none => True
  | some ((outcome, finalHeap), (finalState, history)) =>
      LogOpening typeOf original history ∧ LogLiteralArguments history ∧
      LogStateChain heap finalHeap state finalState history ∧
      match outcome with
      | .ok value => (∀ receipt ∈ history, LogFailure receipt = none) ∧
          ∃ last, history.getLast? = some last ∧ last.label = "construct" ∧ last.outcome = .ok (.value value)
      | .error error => ∃ earlier last, history = earlier ++ [last] ∧
          (∀ receipt ∈ earlier, LogFailure receipt = none) ∧
          (LogFailure last = some error ∨
            (LogFailure last = none ∧ LogLocalError error last))

/-- Totality here describes termination, not correctness.  It is used only
in a conclusion excluding fabricated divergence for a finite no-reentry path. -/
def LogTotal {E Ref V State A : Type} (action : FieldM E Ref V State A) : Prop :=
  ∀ heap state, ∃ observed, action.run heap state = some observed

def LogCalleesTotal {E Ref Tag V Other State : Type}
    (ops : LogComplexOps (FieldM E Ref V State) Tag V Other) : Prop :=
  (∀ z, LogTotal (ops.float z)) ∧ (∀ value, LogTotal (ops.real value)) ∧
  (∀ tag number, LogTotal (ops.convert tag number)) ∧ (∀ a b, LogTotal (ops.divide a b)) ∧
  (∀ value, LogTotal (ops.logOther value)) ∧ (∀ value, LogTotal (ops.reim value)) ∧
  (∀ x y, LogTotal (ops.ssqs x y)) ∧
  (∀ value index, LogTotal (ops.iteration.first value index)) ∧
  (∀ value index state, LogTotal (ops.iteration.next value index state)) ∧
  (∀ value, LogTotal (ops.abs value)) ∧ (∀ a b, LogTotal (ops.less a b)) ∧
  (∀ value zero, LogTotal (ops.equalZero value zero)) ∧
  (∀ half value, LogTotal (ops.halfLess half value)) ∧ (∀ a b, LogTotal (ops.lessEqual a b)) ∧
  (∀ a b, LogTotal (ops.multiply a b)) ∧ (∀ value one, LogTotal (ops.subtractInt value one)) ∧
  (∀ value one, LogTotal (ops.addInt value one)) ∧ (∀ a b, LogTotal (ops.add a b)) ∧
  (∀ value, LogTotal (ops.log1p value)) ∧ (∀ value two, LogTotal (ops.divideInt value two)) ∧
  (∀ value, LogTotal (ops.angle value)) ∧ (∀ real imag, LogTotal (ops.construct real imag))

/-- Independent full-domain invariant over every selected callee and heap,
including type-changing conversions/getters, recursive log selection, malformed
reim/ssqs iterator results, mutation, exceptions, and divergence.  If dispatch
never reselects this source method and all callees terminate, this finite body
cannot invent divergence.  No scalar or callee correctness law is assumed.
Invariant: base/complex.jl:653-674. -/
def LogComplexRecursiveEffects : Prop :=
  ∀ (E Ref Tag V Other State : Type)
      (ops : LogComplexOps (FieldM E Ref V State) Tag V Other)
      (view : V → FieldDescriptor Ref V) (original : Complex V)
      (heap : FieldHeap Ref V) (state : State),
    let observed := (logComplexFull (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT (FieldHeap Ref V)
          (StateT (State × List (LogReceipt E Ref Tag V Other State)) Option)) (ε := Error E))
      view (LogObservedOps ops) original).run heap (state, [])
    LogExecutionAudit ops.typeOf original heap state observed ∧
      (observed = none → ¬ ((∀ value, ops.sameLog value = none) ∧ LogCalleesTotal ops))

/-- A reachable custom conversion may return the original Complex at the
literal-two call, reselecting log(::Complex) indefinitely before reim or angle.
False represents a custom Real atom and true the enclosing Complex; their
runtime type tags are distinct Bool tags.  Arbitrary remaining selected calls
are unreached, so they cannot fabricate a recursive result or exception.
Invariant: base/complex.jl:653-674. -/
def LogComplexRecursiveCycle : Prop :=
  ∀ (E Ref Other State : Type)
      (ops : LogComplexOps (FieldM E Ref Bool State) Bool Bool Other)
      (view : Bool → FieldDescriptor Ref Bool) (heap : FieldHeap Ref Bool) (state : State),
    let original : Complex Bool := ⟨false, false⟩
    let cyclic : LogComplexOps (FieldM E Ref Bool State) Bool Bool Other :=
      { ops with
        float := fun _ => pure false
        real := fun _ => pure false
        typeOf := id
        convert := fun _ number => pure (decide (number.val = 2))
        divide := fun _ _ => pure false
        sameLog := fun value => if value then some original else none }
    (logComplexFull (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT (FieldHeap Ref Bool) (StateT State Option)) (ε := Error E))
      view cyclic original).run heap state = none


/-- Native Bool short circuits suppress every later selected guard call.
The remaining callees are arbitrary, including throwing or divergent ones;
these concrete selected-predicate instances impose no correctness laws.
Invariant: base/complex.jl:668. -/
def LogNearUnitShortCircuits : Prop :=
  ∀ (E Ref Tag V Other State : Type)
      (ops : LogComplexOps (FieldM E Ref V State) Tag V Other)
      (k beta rho t1 t2 product : V) (heap : FieldHeap Ref V) (state : State),
    let firstFalse := { ops with equalZero := fun _ _ => pure (.boolean false) }
    let secondFalse := { ops with
      equalZero := fun _ _ => pure (.boolean true)
      multiply := fun _ _ => pure product
      halfLess := fun _ _ => pure (.boolean false) }
    let comparisonTrue := { ops with
      equalZero := fun _ _ => pure (.boolean true)
      multiply := fun _ _ => pure product
      halfLess := fun _ _ => pure (.boolean true)
      lessEqual := fun _ _ => pure (.boolean true) }
    (logNearUnit (E := E) firstFalse k beta rho t1 t2).run heap state =
      some ((.ok false, heap), state) ∧
    (logNearUnit (E := E) secondFalse k beta rho t1 t2).run heap state =
      some ((.ok false, heap), state) ∧
    (logNearUnit (E := E) comparisonTrue k beta rho t1 t2).run heap state =
      some ((.ok true, heap), state)

end JuliaLean.Proofs.base.complex.Models2Group9
