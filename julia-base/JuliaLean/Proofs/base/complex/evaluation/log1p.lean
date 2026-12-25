import JuliaLean.Proofs.base.complex.foundations

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.base.complex JuliaLean.Float
open JuliaLean.base.complex.Models2Group9

abbrev Log1pReopenedState (Ref V State : Type) := FieldHeap Ref V × State
abbrev Log1pReopenedM (E Ref V State A : Type) :=
  ExceptT (Error E) (StateT (Log1pReopenedState Ref V State) Option) A

scoped instance Log1pReopenedHeapState {E Ref V State : Type} :
    MonadStateOf (FieldHeap Ref V) (Log1pReopenedM E Ref V State) where
  get := fun state => some (.ok state.1, state)
  set heap := fun state => some (.ok (), (heap, state.2))
  modifyGet f := fun state =>
    let (value, heap) := f state.1
    some (.ok value, (heap, state.2))

inductive Log1pReopenedArgument (A Tag V : Type) where
  | input (z : Complex A)
  | value (value : V)
  | typeTag (tag : Tag)
  | nativeInt (value : JInt .i64)
  | float64 (value : F64)

inductive Log1pReopenedObservedResult (V Other : Type) where
  | value (value : V)
  | predicate (value : PredicateValue Other)

structure Log1pReopenedReceipt (E Ref A Tag V Other State : Type) where
  label : String
  arguments : List (Log1pReopenedArgument A Tag V)
  outcome : Except (Error E) (Log1pReopenedObservedResult V Other)
  before : Log1pReopenedState Ref V State
  after : Log1pReopenedState Ref V State

abbrev Log1pReopenedHistory (E Ref A Tag V Other State : Type) :=
  List (Log1pReopenedReceipt E Ref A Tag V Other State)

/-- Records actual arguments, outcomes and the shared heap/user states.  The
selected callee can mutate those states but cannot modify the isolated log. -/
def Log1pReopenedObserve {E Ref A Tag V Other State X : Type}
    (label : String) (arguments : List (Log1pReopenedArgument A Tag V))
    (encode : X → Log1pReopenedObservedResult V Other)
    (action : Log1pReopenedM E Ref V State X) :
    Log1pReopenedM E Ref V (State × Log1pReopenedHistory E Ref A Tag V Other State) X :=
  fun (heap, (state, history)) =>
    match action (heap, state) with
    | none => none
    | some (outcome, (heapAfter, stateAfter)) =>
        let receipt : Log1pReopenedReceipt E Ref A Tag V Other State :=
          { label, arguments, outcome := outcome.map encode,
            before := (heap, state), after := (heapAfter, stateAfter) }
        some (outcome, (heapAfter, (stateAfter, history ++ [receipt])))

/-- Unrestricted selected operations, with actual type-tagged runtime values.
The fixed pi argument of convertPi is inherent in that specialized target. -/
def Log1pReopenedObservedOps {E Ref A Tag Other State : Type} {Value : Tag → Type}
    (ops : Log1pReopenedOps (Log1pReopenedM E Ref (Log1pValue Value) State) A Tag Other Value) :
    Log1pReopenedOps
      (Log1pReopenedM E Ref (Log1pValue Value)
        (State × Log1pReopenedHistory E Ref A Tag (Log1pValue Value) Other State))
      A Tag Other Value where
  reim := fun z => Log1pReopenedObserve "reim" [.input z]
    Log1pReopenedObservedResult.value (ops.reim z)
  isfinite := fun value => Log1pReopenedObserve "isfinite" [.value value]
    Log1pReopenedObservedResult.predicate (ops.isfinite value)
  isinf := fun value => Log1pReopenedObserve "isinf" [.value value]
    Log1pReopenedObservedResult.predicate (ops.isinf value)
  isnan := fun value => Log1pReopenedObserve "isnan" [.value value]
    Log1pReopenedObservedResult.predicate (ops.isnan value)
  logOriginal := fun z => Log1pReopenedObserve "logOriginal" [.input z]
    Log1pReopenedObservedResult.value (ops.logOriginal z)
  floatType := fun tag => Log1pReopenedObserve "floatType" [.typeTag tag]
    Log1pReopenedObservedResult.value (ops.floatType tag)
  one := fun value => Log1pReopenedObserve "one" [.value value]
    Log1pReopenedObservedResult.value (ops.one value)
  addOriginal := fun value z => Log1pReopenedObserve "addOriginal" [.value value, .input z]
    Log1pReopenedObservedResult.value (ops.addOriginal value z)
  equalInt := fun value literal => Log1pReopenedObserve "equalInt" [.value value, .nativeInt literal]
    Log1pReopenedObservedResult.predicate (ops.equalInt value literal)
  convertOriginal := fun tag z => Log1pReopenedObserve "convertOriginal" [.typeTag tag, .input z]
    Log1pReopenedObservedResult.value (ops.convertOriginal tag z)
  real := fun value => Log1pReopenedObserve "real" [.value value]
    Log1pReopenedObservedResult.value (ops.real value)
  lessEqualInt := fun value literal => Log1pReopenedObserve "lessEqualInt" [.value value, .nativeInt literal]
    Log1pReopenedObservedResult.predicate (ops.lessEqualInt value literal)
  log := fun value => Log1pReopenedObserve "log" [.value value]
    Log1pReopenedObservedResult.value (ops.log value)
  subtractInt := fun value literal => Log1pReopenedObserve "subtractInt" [.value value, .nativeInt literal]
    Log1pReopenedObservedResult.value (ops.subtractInt value literal)
  divideOriginal := fun z value => Log1pReopenedObserve "divideOriginal" [.input z, .value value]
    Log1pReopenedObservedResult.value (ops.divideOriginal z value)
  multiply := fun x y => Log1pReopenedObserve "multiply" [.value x, .value y]
    Log1pReopenedObservedResult.value (ops.multiply x y)
  construct := fun x y => Log1pReopenedObserve "construct" [.value x, .value y]
    Log1pReopenedObservedResult.value (ops.construct x y)
  fromFloat := fun tag literal => Log1pReopenedObserve "fromFloat" [.typeTag tag, .float64 literal]
    Log1pReopenedObservedResult.value (ops.fromFloat tag literal)
  greaterInt := fun value literal => Log1pReopenedObserve "greaterInt" [.value value, .nativeInt literal]
    Log1pReopenedObservedResult.predicate (ops.greaterInt value literal)
  zeroType := fun tag => Log1pReopenedObserve "zeroType" [.typeTag tag]
    Log1pReopenedObservedResult.value (ops.zeroType tag)
  convertPi := fun tag => Log1pReopenedObserve "convertPi" [.typeTag tag]
    Log1pReopenedObservedResult.value (ops.convertPi tag)
  copysign := fun x y => Log1pReopenedObserve "copysign" [.value x, .value y]
    Log1pReopenedObservedResult.value (ops.copysign x y)
  iterations := {
    first := fun value index => Log1pReopenedObserve "indexedFirst" [.value value, .nativeInt index]
      Log1pReopenedObservedResult.value (ops.iterations.first value index)
    next := fun value index state => Log1pReopenedObserve "indexedNext"
      [.value value, .nativeInt index, .value state]
      Log1pReopenedObservedResult.value (ops.iterations.next value index state) }

def Log1pReopenedFailure {E Ref A Tag V Other State : Type}
    (receipt : Log1pReopenedReceipt E Ref A Tag V Other State) : Option (Error E) :=
  match receipt.outcome with | .error error => some error | .ok _ => none

def Log1pReopenedStateChain {E Ref A Tag V Other State : Type}
    (initial final : Log1pReopenedState Ref V State) :
    Log1pReopenedHistory E Ref A Tag V Other State → Prop
  | [] => final = initial
  | receipt :: rest => receipt.before = initial ∧ Log1pReopenedStateChain receipt.after final rest

def Log1pReopenedValueAt {E Ref A Tag V Other State : Type}
    (history : Log1pReopenedHistory E Ref A Tag V Other State) (index : Nat) : Option V :=
  match history[index]? with
  | some receipt => match receipt.outcome with | .ok (.value value) => some value | _ => none
  | none => none

def Log1pReopenedPredicateAt {E Ref A Tag V Other State : Type}
    (history : Log1pReopenedHistory E Ref A Tag V Other State) (index : Nat) : Option (PredicateValue Other) :=
  match history[index]? with
  | some receipt => match receipt.outcome with | .ok (.predicate value) => some value | _ => none
  | none => none

def Log1pReopenedCallAt {E Ref A Tag V Other State : Type}
    (history : Log1pReopenedHistory E Ref A Tag V Other State) (index : Nat)
    (label : String) (arguments : List (Log1pReopenedArgument A Tag V)) : Prop :=
  ∃ receipt, history[index]? = some receipt ∧ receipt.label = label ∧ receipt.arguments = arguments

/-- A completed call sequence is a prefix of a finite permitted receipt word.
This specification inspects calls; it never reruns or assumes laws for callees. -/
def Log1pReopenedWord {E Ref A Tag V Other State : Type}
    (outcome : Except (Error E) V)
    (history : Log1pReopenedHistory E Ref A Tag V Other State)
    (expected : List (String × List (Log1pReopenedArgument A Tag V))) : Prop :=
  history.length ≤ expected.length ∧
    history.map (fun receipt => (receipt.label, receipt.arguments)) = expected.take history.length ∧
    (∀ value, outcome = .ok value → history.length = expected.length)

/-- Selected reim precedes both indexed-iteration calls on its actual result.
Concrete getfield behavior is covered by the helper's registered invariant. -/
def Log1pReopenedOpening {E Ref A Tag V Other State : Type}
    (z : Complex A) (history : Log1pReopenedHistory E Ref A Tag V Other State) : Prop :=
  match Log1pReopenedValueAt history 0 with
  | none => history.map (fun receipt => (receipt.label, receipt.arguments)) = [("reim", [.input z])]
  | some components =>
      ∃ state : V,
        let expected : List (String × List (Log1pReopenedArgument A Tag V)) :=
          [("reim", [.input z]), ("indexedFirst", [.value components, .nativeInt (JInt.lit .i64 1)]),
           ("indexedNext", [.value components, .nativeInt (JInt.lit .i64 2), .value state])]
        (history.map (fun receipt => (receipt.label, receipt.arguments))).take 3 =
          expected.take history.length ∧ history ≠ []

/-- Finite-input receipt language: float(T) is delayed until after component
checks, typeof(u) is its actual tag, and the correction calls log, subtraction,
selected complex division and multiplication in that order.  Every operand
comes from the recorded actual earlier result, not an assumed numerical value. -/
def Log1pReopenedFiniteWord {E Ref A Tag V Other State : Type}
    (typeOf : V → Tag) (t : Tag) (z : Complex A)
    (outcome : Except (Error E) V)
    (history : Log1pReopenedHistory E Ref A Tag V Other State) : Prop :=
  ∃ floated one u real logarithm denominator ratio : V,
    (∀ value, Log1pReopenedValueAt history 0 = some value → floated = value) ∧
    (∀ value, Log1pReopenedValueAt history 1 = some value → one = value) ∧
    (∀ value, Log1pReopenedValueAt history 2 = some value → u = value) ∧
    (∀ value, Log1pReopenedValueAt history 4 = some value → real = value) ∧
    (∀ value, Log1pReopenedValueAt history 6 = some value → logarithm = value) ∧
    (∀ value, Log1pReopenedValueAt history 7 = some value → denominator = value) ∧
    (∀ value, Log1pReopenedValueAt history 8 = some value → ratio = value) ∧
    let initialWord : List (String × List (Log1pReopenedArgument A Tag V)) :=
      [("floatType", [.typeTag t]), ("one", [.value floated]),
       ("addOriginal", [.value one, .input z]),
       ("equalInt", [.value u, .nativeInt (JInt.lit .i64 1)])]
    let suffix : List (String × List (Log1pReopenedArgument A Tag V)) :=
      match Log1pReopenedPredicateAt history 3 with
      | some (.boolean true) => [("convertOriginal", [.typeTag (typeOf u), .input z])]
      | _ =>
          [("real", [.value u]), ("lessEqualInt", [.value real, .nativeInt (JInt.lit .i64 0)]),
           ("log", [.value u])] ++
          match Log1pReopenedPredicateAt history 5 with
          | some (.boolean true) => []
          | _ => [("subtractInt", [.value u, .nativeInt (JInt.lit .i64 1)]),
                  ("divideOriginal", [.input z, .value denominator]),
                  ("multiply", [.value logarithm, .value ratio])]
    Log1pReopenedWord outcome history (initialWord ++ suffix)

/-- Nonfinite-input receipt language, preserving T(Inf) before the inner
comparison, exact zero versus Irrational-pi conversion selection, and both
original T constructor calls in the nonfinite-imaginary case. -/
def Log1pReopenedNonfiniteWord {E Ref A Tag V Other State : Type}
    (t : Tag) (zr zi : V) (finiteImaginary : Bool)
    (outcome : Except (Error E) V)
    (history : Log1pReopenedHistory E Ref A Tag V Other State) : Prop :=
  ∃ real magnitude imag : V,
    (∀ value, Log1pReopenedValueAt history 0 = some value → real = value) ∧
    (∀ value, Log1pReopenedValueAt history 2 = some value → magnitude = value) ∧
    (∀ value, Log1pReopenedValueAt history (if finiteImaginary then 3 else 1) = some value → imag = value) ∧
    if finiteImaginary then
      let magnitudeCall := match Log1pReopenedPredicateAt history 1 with
        | some (.boolean true) => "zeroType"
        | _ => "convertPi"
      Log1pReopenedWord outcome history
        [("fromFloat", [.typeTag t, .float64 (F64.inf false)]),
         ("greaterInt", [.value zr, .nativeInt (JInt.lit .i64 0)]),
         (magnitudeCall, [.typeTag t]), ("copysign", [.value magnitude, .value zi]),
         ("construct", [.value real, .value imag])]
    else
      Log1pReopenedWord outcome history
        [("fromFloat", [.typeTag t, .float64 (F64.inf false)]),
         ("fromFloat", [.typeTag t, .float64 F64.nan]),
         ("construct", [.value real, .value imag])]

/-- Outer branch gates operate on the original extracted components.  In
particular no float(T), one, addition or logarithm may precede those tests. -/
def Log1pReopenedGates {E Ref A Tag V Other State : Type}
    (typeOf : V → Tag) (t : Tag) (z : Complex A)
    (outcome : Except (Error E) V)
    (history : Log1pReopenedHistory E Ref A Tag V Other State) : Prop :=
  ∀ (first : Log1pReopenedReceipt E Ref A Tag V Other State), history[3]? = some first →
    ∃ zr zi : V,
      first.label = "isfinite" ∧ first.arguments = [.value zr] ∧
      match first.outcome with
      | .error _ | .ok (.predicate (.other _)) => True
      | .ok (.value _) => False
      | .ok (.predicate (.boolean true)) =>
          ∃ second, history[4]? = some second ∧ second.label = "isinf" ∧ second.arguments = [.value zi] ∧
            match second.outcome with
            | .error _ | .ok (.predicate (.other _)) => True
            | .ok (.value _) => False
            | .ok (.predicate (.boolean true)) =>
                Log1pReopenedWord outcome (history.drop 5) [("logOriginal", [.input z])]
            | .ok (.predicate (.boolean false)) =>
                Log1pReopenedFiniteWord typeOf t z outcome (history.drop 5)
      | .ok (.predicate (.boolean false)) =>
          ∃ second, history[4]? = some second ∧ second.label = "isnan" ∧ second.arguments = [.value zr] ∧
            match second.outcome with
            | .error _ | .ok (.predicate (.other _)) => True
            | .ok (.value _) => False
            | .ok (.predicate (.boolean true)) =>
                Log1pReopenedWord outcome (history.drop 5) [("construct", [.value zr, .value zr])]
            | .ok (.predicate (.boolean false)) =>
                ∃ third, history[5]? = some third ∧ third.label = "isfinite" ∧ third.arguments = [.value zi] ∧
                  match third.outcome with
                  | .error _ | .ok (.predicate (.other _)) => True
                  | .ok (.value _) => False
                  | .ok (.predicate (.boolean finiteImaginary)) =>
                      Log1pReopenedNonfiniteWord t zr zi finiteImaginary outcome (history.drop 6)

def Log1pReopenedPredicateFailure {E Ref A Tag V Other State : Type}
    (receipt : Log1pReopenedReceipt E Ref A Tag V Other State) : Prop :=
  receipt.label ∈ ["isfinite", "isinf", "isnan", "equalInt", "lessEqualInt", "greaterInt"] ∧
    ∃ value, receipt.outcome = .ok (.predicate (.other value))

def Log1pReopenedLocalFailure {E Ref A Tag V Other State : Type}
    (last : Log1pReopenedReceipt E Ref A Tag V Other State) (error : Error E) : Prop :=
  ((last.label = "indexedFirst" ∨ last.label = "indexedNext") ∧
    (∃ value, last.outcome = .ok (.value value)) ∧
    (error = .typeError "getglobal" ∨ error = .jl .boundsError ∨ error = .undefRefError)) ∨
  (Log1pReopenedPredicateFailure last ∧ error = .typeError "log1p Boolean condition")

/-- Observations conserve both mutable heap and auxiliary state, stop at the
first selected exception or fixed local error, and return only the final
actual selected result.  Non-Bool conditions fail immediately after their
predicate, before any call belonging to a later branch. -/
def Log1pReopenedAudit {E Ref A Tag V Other State : Type}
    (typeOf : V → Tag) (t : Tag) (z : Complex A)
    (initial : Log1pReopenedState Ref V State)
    (observed : Option (Except (Error E) V ×
      Log1pReopenedState Ref V (State × Log1pReopenedHistory E Ref A Tag V Other State))) : Prop :=
  match observed with
  | none => True
  | some (outcome, (heap, (state, history))) =>
      Log1pReopenedOpening z history ∧
      Log1pReopenedStateChain initial (heap, state) history ∧
      Log1pReopenedGates typeOf t z outcome history ∧
      (∀ index receipt, history[index]? = some receipt → Log1pReopenedPredicateFailure receipt →
        history.length = index + 1 ∧ outcome = .error (.typeError "log1p Boolean condition")) ∧
      match outcome with
      | .ok value =>
          (∀ receipt ∈ history, Log1pReopenedFailure receipt = none) ∧
          ∃ last, history.getLast? = some last ∧ last.outcome = .ok (.value value) ∧
            last.label ∈ ["logOriginal", "convertOriginal", "log", "construct", "multiply"]
      | .error error =>
          ∃ earlier last, history = earlier ++ [last] ∧
            (∀ receipt ∈ earlier, Log1pReopenedFailure receipt = none) ∧ (heap, state) = last.after ∧
            (Log1pReopenedFailure last = some error ∨
              (Log1pReopenedFailure last = none ∧ Log1pReopenedLocalFailure last error))

def Log1pReopenedCallTotal {E Ref V State X : Type}
    (action : Log1pReopenedM E Ref V State X) : Prop :=
  ∀ state, action state ≠ none

/-- Totality permits arbitrary returned values, throws and state changes; it
supplies no callee correctness law. -/
def Log1pReopenedCallsTotal {E Ref A Tag Other State : Type} {Value : Tag → Type}
    (ops : Log1pReopenedOps (Log1pReopenedM E Ref (Log1pValue Value) State) A Tag Other Value) : Prop :=
  (∀ z, Log1pReopenedCallTotal (ops.reim z)) ∧
  (∀ value, Log1pReopenedCallTotal (ops.isfinite value)) ∧
  (∀ value, Log1pReopenedCallTotal (ops.isinf value)) ∧
  (∀ value, Log1pReopenedCallTotal (ops.isnan value)) ∧
  (∀ z, Log1pReopenedCallTotal (ops.logOriginal z)) ∧
  (∀ tag, Log1pReopenedCallTotal (ops.floatType tag)) ∧
  (∀ value, Log1pReopenedCallTotal (ops.one value)) ∧
  (∀ value z, Log1pReopenedCallTotal (ops.addOriginal value z)) ∧
  (∀ value literal, Log1pReopenedCallTotal (ops.equalInt value literal)) ∧
  (∀ tag z, Log1pReopenedCallTotal (ops.convertOriginal tag z)) ∧
  (∀ value, Log1pReopenedCallTotal (ops.real value)) ∧
  (∀ value literal, Log1pReopenedCallTotal (ops.lessEqualInt value literal)) ∧
  (∀ value, Log1pReopenedCallTotal (ops.log value)) ∧
  (∀ value literal, Log1pReopenedCallTotal (ops.subtractInt value literal)) ∧
  (∀ z value, Log1pReopenedCallTotal (ops.divideOriginal z value)) ∧
  (∀ x y, Log1pReopenedCallTotal (ops.multiply x y)) ∧
  (∀ x y, Log1pReopenedCallTotal (ops.construct x y)) ∧
  (∀ tag literal, Log1pReopenedCallTotal (ops.fromFloat tag literal)) ∧
  (∀ value literal, Log1pReopenedCallTotal (ops.greaterInt value literal)) ∧
  (∀ tag, Log1pReopenedCallTotal (ops.zeroType tag)) ∧
  (∀ tag, Log1pReopenedCallTotal (ops.convertPi tag)) ∧
  (∀ x y, Log1pReopenedCallTotal (ops.copysign x y)) ∧
  (∀ value index, Log1pReopenedCallTotal (ops.iterations.first value index)) ∧
  (∀ value index state, Log1pReopenedCallTotal (ops.iterations.next value index state))

/-- Independent full-domain log1p call-order and state invariant.  It checks
original-component branch gates, actual runtime typeof used for conversion,
exact correction division dispatch and evaluation order, nonfinite branches,
first failures and return provenance.  With total selected targets, this
finite source body introduces no divergence.  All callee results and errors
remain arbitrary; no logarithm or arithmetic law is assumed.
Julia source: base/complex.jl:757-773; base/tuple.jl:161-172. -/
def Log1pReopenedEvaluationAudit : Prop :=
  ∀ (E Ref A Tag Other State : Type) (Value : Tag → Type)
      (view : Log1pValue Value → FieldDescriptor Ref (Log1pValue Value))
      (ops : Log1pReopenedOps (Log1pReopenedM E Ref (Log1pValue Value) State) A Tag Other Value)
      (t : Tag) (z : Complex A) (heap : FieldHeap Ref (Log1pValue Value)) (state : State),
    let observed := (log1pComplexReopened (E := E) view (Log1pReopenedObservedOps ops) t z)
      (heap, (state, []))
    Log1pReopenedAudit (fun value => value.1) t z (heap, state) observed ∧
      (Log1pReopenedCallsTotal ops → observed ≠ none)


private theorem nov21StateBindRun {E S A B : Type}
    (action : ExceptT E (StateT S Option) A)
    (next : A → ExceptT E (StateT S Option) B) (state : S) :
    (action >>= next) state =
      match action state with
      | none => none
      | some (.error error, after) => some (.error error, after)
      | some (.ok value, after) => next value after := by
  cases h : action state with
  | none => simp [bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run,
      ExceptT.pure, StateT.bind, StateT.pure, Option.bind, h]
  | some outcome =>
      obtain ⟨result, final⟩ := outcome
      cases result <;> simp [bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
        ExceptT.run, ExceptT.pure, StateT.bind, StateT.pure, Option.bind, h]

private theorem nov21StateBindAssocRun {E S A B C : Type}
    (action : ExceptT E (StateT S Option) A)
    (next : A → ExceptT E (StateT S Option) B)
    (last : B → ExceptT E (StateT S Option) C) (state : S) :
    ((action >>= next) >>= last) state =
      (action >>= fun value => next value >>= last) state := by
  cases h : action state with
  | none => simp [nov21StateBindRun, h]
  | some result =>
      obtain ⟨outcome, after⟩ := result
      cases outcome <;> simp [nov21StateBindRun, h]

private theorem nov21StatePureBindRun {E S A B : Type}
    (value : A) (next : A → ExceptT E (StateT S Option) B) (state : S) :
    ((pure value : ExceptT E (StateT S Option) A) >>= next) state = next value state := rfl

private theorem nov21StatePureRun {E S A : Type} (value : A) (state : S) :
    (pure value : ExceptT E (StateT S Option) A) state = some (.ok value, state) := rfl

private theorem nov21StateThrowRun {E S A : Type} (error : E) (state : S) :
    (throwThe E error : ExceptT E (StateT S Option) A) state = some (.error error, state) := rfl

private theorem nov21StateThrowBindRun {E S A B : Type} (error : E)
    (next : A → ExceptT E (StateT S Option) B) (state : S) :
    ((throwThe E error : ExceptT E (StateT S Option) A) >>= next) state =
      some (.error error, state) := rfl

private theorem nov21StateIteRun {E S A : Type} (condition : Prop) [Decidable condition]
    (yes no : ExceptT E (StateT S Option) A) (state : S) :
    (if condition then yes else no) state = if condition then yes state else no state := by
  by_cases h : condition <;> simp [h]

private def log1pFieldIndex : FieldIndex → Nat
  | .first => 0
  | .second => 1

private theorem nov21Log1pFieldBindRun {E Ref V S A : Type}
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex)
    (next : V → Log1pReopenedM E Ref V S A) (heap : FieldHeap Ref V) (state : S) :
    ((getfieldFixed (E := E) view value index >>= next) (heap, state)) =
      match view value with
      | .moduleValue => some (.error (.typeError "getglobal"), (heap, state))
      | .immutableValue storage =>
          match storage.slots[log1pFieldIndex index]? with
          | none => some (.error (.jl .boundsError), (heap, state))
          | some .nullReference => some (.error .undefRefError, (heap, state))
          | some (.value actual) => next actual (heap, state)
      | .mutableValue ref =>
          match (heap.objects ref).slots[log1pFieldIndex index]? with
          | none => some (.error (.jl .boundsError), (heap, state))
          | some .nullReference => some (.error .undefRefError, (heap, state))
          | some (.value actual) => next actual (heap, state) := by
  have hget : (getThe (FieldHeap Ref V) : Log1pReopenedM E Ref V S (FieldHeap Ref V))
      (heap, state) = some (.ok heap, (heap, state)) := rfl
  cases hv : view value with
  | moduleValue => simp only [getfieldFixed, hv]; rfl
  | immutableValue storage =>
      cases index <;> simp only [getfieldFixed, hv, log1pFieldIndex, nov21StateBindAssocRun, nov21StateBindRun,
        nov21StatePureRun, nov21StatePureBindRun]
      · cases hs : storage.slots[0]? with
        | none => simp only [hs]; rfl
        | some slot => cases slot <;> simp only [hs] <;> rfl
      · cases hs : storage.slots[1]? with
        | none => simp only [hs]; rfl
        | some slot => cases slot <;> simp only [hs] <;> rfl
  | mutableValue ref =>
      cases index <;> simp only [getfieldFixed, hv, log1pFieldIndex, nov21StateBindAssocRun, nov21StateBindRun,
        nov21StatePureRun, nov21StatePureBindRun, hget]
      · cases hs : (heap.objects ref).slots[0]? with
        | none => simp only [hs]; rfl
        | some slot => cases slot <;> simp only [hs] <;> rfl
      · cases hs : (heap.objects ref).slots[1]? with
        | none => simp only [hs]; rfl
        | some slot => cases slot <;> simp only [hs] <;> rfl

private theorem nov21Log1pObserveBindRun {E Ref A Tag V Other S X B : Type}
    (label : String) (arguments : List (Log1pReopenedArgument A Tag V))
    (encode : X → Log1pReopenedObservedResult V Other)
    (action : Log1pReopenedM E Ref V S X)
    (next : X → Log1pReopenedM E Ref V
      (S × Log1pReopenedHistory E Ref A Tag V Other S) B)
    (heap : FieldHeap Ref V) (state : S) (history : Log1pReopenedHistory E Ref A Tag V Other S) :
    (Log1pReopenedObserve label arguments encode action >>= next) (heap, (state, history)) =
      match action (heap, state) with
      | none => none
      | some (.error error, (afterHeap, afterState)) =>
          some (.error error, (afterHeap, (afterState,
            history ++ [⟨label, arguments, .error error, (heap, state), (afterHeap, afterState)⟩])))
      | some (.ok value, (afterHeap, afterState)) =>
          next value (afterHeap, (afterState,
            history ++ [⟨label, arguments, .ok (encode value), (heap, state), (afterHeap, afterState)⟩])) := by
  rw [nov21StateBindRun]
  cases h : action (heap, state) with
  | none => simp [Log1pReopenedObserve, Except.map, h]
  | some result =>
      obtain ⟨outcome, afterHeap, afterState⟩ := result
      cases outcome <;> simp [Log1pReopenedObserve, Except.map, h]

private theorem nov21Log1pObserveRun {E Ref A Tag V Other S X : Type}
    (label : String) (arguments : List (Log1pReopenedArgument A Tag V))
    (encode : X → Log1pReopenedObservedResult V Other)
    (action : Log1pReopenedM E Ref V S X)
    (heap : FieldHeap Ref V) (state : S) (history : Log1pReopenedHistory E Ref A Tag V Other S) :
    Log1pReopenedObserve label arguments encode action (heap, (state, history)) =
      match action (heap, state) with
      | none => none
      | some (outcome, (afterHeap, afterState)) =>
          some (outcome, (afterHeap, (afterState,
            history ++ [⟨label, arguments, outcome.map encode, (heap, state), (afterHeap, afterState)⟩]))) := rfl

private def log1pSlotResult {E V : Type} : Option (FieldSlot V) → Except (Error E) V
  | none => .error (.jl .boundsError)
  | some .nullReference => .error .undefRefError
  | some (.value value) => .ok value

private def log1pFieldResult {E Ref V : Type} (heap : FieldHeap Ref V)
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex) : Except (Error E) V :=
  match view value with
  | .moduleValue => .error (.typeError "getglobal")
  | .immutableValue storage => log1pSlotResult storage.slots[log1pFieldIndex index]?
  | .mutableValue ref => log1pSlotResult (heap.objects ref).slots[log1pFieldIndex index]?

private theorem log1pFieldResultError {E Ref V : Type} (heap : FieldHeap Ref V)
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex) (error : Error E)
    (h : log1pFieldResult heap view value index = .error error) : (error = .typeError "getglobal" ∨ error = .jl .boundsError ∨ error = .undefRefError) := by
  unfold log1pFieldResult at h
  split at h
  · cases h; simp
  all_goals
    unfold log1pSlotResult at h
    split at h
    · cases h; simp
    · cases h; simp
    · cases h

private theorem log1pFieldResultBind {E Ref V S A : Type}
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex)
    (next : V → Log1pReopenedM E Ref V S A) (heap : FieldHeap Ref V) (state : S) :
    (getfieldFixed (E := E) view value index >>= next) (heap, state) =
      match log1pFieldResult (E := E) heap view value index with
      | .error error => some (.error error, (heap, state))
      | .ok actual => next actual (heap, state) := by
  rw [nov21Log1pFieldBindRun]
  unfold log1pFieldResult
  split
  · rfl
  all_goals
    unfold log1pSlotResult
    split <;> rfl

local macro "nov21_log1p_steps" : tactic => `(tactic|
  (repeat' (first
    | rw [nov21StateBindAssocRun]
    | rw [nov21StatePureBindRun]
    | rw [nov21StatePureRun]
    | rw [nov21StateThrowBindRun]
    | rw [nov21StateThrowRun]
    | (rw [nov21Log1pObserveBindRun]; split)
    | (rw [nov21Log1pObserveRun]; split)
    | (rw [log1pFieldResultBind]; split)
    | rw [nov21StateIteRun]
    | split
    | (rename Bool => flag; cases flag <;> simp only [Bool.false_eq_true, Bool.true_eq_false,
        false_or, or_false, true_or, or_true, if_true, if_false, eq_self]))))

private theorem log1pErrorFromLast {E Ref A Tag V Other State : Type}
    (final : Log1pReopenedState Ref V State) (error : Error E)
    (history : Log1pReopenedHistory E Ref A Tag V Other State) (hne : history ≠ [])
    (hprior : ∀ receipt ∈ history.dropLast, Log1pReopenedFailure receipt = none)
    (hfinal : final = (history.getLast hne).after)
    (hlast : Log1pReopenedFailure (history.getLast hne) = some error ∨
      (Log1pReopenedFailure (history.getLast hne) = none ∧
        Log1pReopenedLocalFailure (history.getLast hne) error)) :
    ∃ earlier last, history = earlier ++ [last] ∧
      (∀ receipt ∈ earlier, Log1pReopenedFailure receipt = none) ∧ final = last.after ∧
      (Log1pReopenedFailure last = some error ∨
        (Log1pReopenedFailure last = none ∧ Log1pReopenedLocalFailure last error)) :=
  ⟨history.dropLast, history.getLast hne, (List.dropLast_concat_getLast hne).symm,
    hprior, hfinal, hlast⟩

local macro "nov21_log1p_last" : tactic => `(tactic|
  (first
   | (solve
       | simp [Log1pReopenedFailure, List.mem_cons, Except.map] <;>
           exact ⟨_, rfl, rfl, by simp⟩)
   | (refine log1pErrorFromLast _ _ _ (by simp) ?_ ?_ ?_
      · simp [Log1pReopenedFailure, List.mem_cons, Except.map]
      · rfl
      · simp [Log1pReopenedFailure, Log1pReopenedLocalFailure,
          Log1pReopenedPredicateFailure, Except.map] <;>
          first | (exact log1pFieldResultError _ _ _ _ _ (by assumption)) | rfl)))

private theorem log1pReceiptCons {A : Type} (head : A) (tail : List A) (P : Nat → A → Prop) :
    (∀ i a, (head :: tail)[i]? = some a → P i a) ↔
      P 0 head ∧ ∀ i a, tail[i]? = some a → P (i + 1) a := by
  constructor
  · intro h
    exact ⟨h 0 head rfl, fun i a hi => h (i + 1) a hi⟩
  · intro h i a hi
    cases i with
    | zero =>
        have he : head = a := Option.some.inj hi
        cases he
        exact h.1
    | succ i => exact h.2 i a hi

private theorem log1pReceiptNil {A : Type} (P : Nat → A → Prop) :
    (∀ i a, ([] : List A)[i]? = some a → P i a) ↔ True := by
  simp


local macro "nov21_finish_log1p_audit" : tactic => `(tactic|
  (dsimp only [Log1pReopenedAudit]
   first
   | exact True.intro
   | (refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [Log1pReopenedOpening, Log1pReopenedValueAt]
      · simp [Log1pReopenedStateChain, Except.map]
      · simp_all [Log1pReopenedGates, Log1pReopenedFiniteWord,
          Log1pReopenedNonfiniteWord, Log1pReopenedWord, Log1pReopenedValueAt,
          Log1pReopenedPredicateAt, Except.map]
      · simp only [List.nil_append, List.cons_append, log1pReceiptCons, log1pReceiptNil]
        simp_all [Log1pReopenedPredicateFailure, Except.map]
      · nov21_log1p_last)))

theorem Log1pReopenedEvaluationAuditReasonable_proven :
    Log1pReopenedEvaluationAudit := by
  intro E Ref A Tag Other State Value view ops t z heap state
  constructor
  · unfold log1pComplexReopened
    dsimp only [Log1pReopenedObservedOps, destructureTwo, log1pCondition]
    rw [nov21Log1pObserveBindRun]
    split
    · trivial
    · nov21_finish_log1p_audit
    · rename_i components afterHeap afterState hfirst
      letI : Inhabited (Log1pValue Value) := ⟨components⟩
      nov21_log1p_steps
      all_goals try (rename (Except (Error E) (Log1pValue Value)) => returned; cases returned)
      all_goals try contradiction
      all_goals first | exact True.intro | nov21_finish_log1p_audit
  · unfold log1pComplexReopened
    dsimp only [Log1pReopenedObservedOps, destructureTwo, log1pCondition]
    nov21_log1p_steps
    all_goals
      intro htotal hnone
      simp only [Log1pReopenedCallsTotal, Log1pReopenedCallTotal] at htotal
      first | contradiction | grind

theorem Log1pReopenedEvaluationAudit_proven : Log1pReopenedEvaluationAudit :=
  Log1pReopenedEvaluationAuditReasonable_proven

end JuliaLean.Proofs.base.complex.Models2Group9
