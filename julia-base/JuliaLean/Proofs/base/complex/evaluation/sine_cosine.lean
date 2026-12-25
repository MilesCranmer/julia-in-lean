import JuliaLean.Proofs.base.complex.foundations

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.base.complex JuliaLean.Float
open JuliaLean.base.complex.Models2Group9

abbrev TrigReopenedState (Ref V State : Type) := FieldHeap Ref V × State
abbrev TrigReopenedM (E Ref V State A : Type) :=
  ExceptT (Error E) (StateT (TrigReopenedState Ref V State) Option) A

scoped instance TrigReopenedHeapState {E Ref V State : Type} :
    MonadStateOf (FieldHeap Ref V) (TrigReopenedM E Ref V State) where
  get := fun state => some (.ok state.1, state)
  set heap := fun state => some (.ok (), (heap, state.2))
  modifyGet f := fun state =>
    let (value, heap) := f state.1
    some (.ok value, (heap, state.2))

inductive TrigReopenedArgument (A Tag V Other : Type) where
  | input (z : Complex A)
  | value (value : V)
  | typeTag (tag : Tag)
  | nativeInt (value : JInt .i64)
  | float64 (value : F64)
  | other (value : Other)

inductive TrigReopenedObservedResult (V Other : Type) where
  | value (value : V)
  | predicate (value : PredicateValue Other)

structure TrigReopenedReceipt (E Ref A Tag V Other State : Type) where
  label : String
  arguments : List (TrigReopenedArgument A Tag V Other)
  outcome : Except (Error E) (TrigReopenedObservedResult V Other)
  before : TrigReopenedState Ref V State
  after : TrigReopenedState Ref V State

abbrev TrigReopenedHistory (E Ref A Tag V Other State : Type) :=
  List (TrigReopenedReceipt E Ref A Tag V Other State)

/-- Observe actual selected calls and the shared current field heap.  Callees
can mutate the heap and user state but cannot change the isolated history. -/
def TrigReopenedObserve {E Ref A Tag V Other State X : Type}
    (label : String) (arguments : List (TrigReopenedArgument A Tag V Other))
    (encode : X → TrigReopenedObservedResult V Other)
    (action : TrigReopenedM E Ref V State X) :
    TrigReopenedM E Ref V (State × TrigReopenedHistory E Ref A Tag V Other State) X :=
  fun (heap, (state, history)) =>
    match action (heap, state) with
    | none => none
    | some (outcome, (heapAfter, stateAfter)) =>
        let receipt : TrigReopenedReceipt E Ref A Tag V Other State :=
          { label, arguments, outcome := outcome.map encode,
            before := (heap, state), after := (heapAfter, stateAfter) }
        some (outcome, (heapAfter, (stateAfter, history ++ [receipt])))

/-- Instrument every arbitrary selected target without assuming any result,
constructor, predicate or transcendental correctness law. -/
def TrigReopenedObservedOps {E Ref A Tag V Other State : Type}
    (ops : TrigReopenedOps (TrigReopenedM E Ref V State) A Tag V Other) :
    TrigReopenedOps
      (TrigReopenedM E Ref V (State × TrigReopenedHistory E Ref A Tag V Other State))
      A Tag V Other where
  floatType := fun tag => TrigReopenedObserve "floatType" [.typeTag tag]
    TrigReopenedObservedResult.value (ops.floatType tag)
  reim := fun z => TrigReopenedObserve "reim" [.input z]
    TrigReopenedObservedResult.value (ops.reim z)
  equalZero := fun value zero => TrigReopenedObserve "equalZero" [.value value, .nativeInt zero]
    TrigReopenedObservedResult.predicate (ops.equalZero value zero)
  isfinite := fun value => TrigReopenedObserve "isfinite" [.value value]
    TrigReopenedObservedResult.predicate (ops.isfinite value)
  notOther := fun value => TrigReopenedObserve "notOther" [.other value]
    TrigReopenedObservedResult.predicate (ops.notOther value)
  isinf := fun value => TrigReopenedObserve "isinf" [.value value]
    TrigReopenedObservedResult.predicate (ops.isinf value)
  isnan := fun value => TrigReopenedObserve "isnan" [.value value]
    TrigReopenedObservedResult.predicate (ops.isnan value)
  callFloat := fun f value => TrigReopenedObserve "callFloat" [.value f, .value value]
    TrigReopenedObservedResult.value (ops.callFloat f value)
  callFloatLiteral := fun f literal => TrigReopenedObserve "callFloatLiteral" [.value f, .float64 literal]
    TrigReopenedObservedResult.value (ops.callFloatLiteral f literal)
  zero := fun value => TrigReopenedObserve "zero" [.value value]
    TrigReopenedObservedResult.value (ops.zero value)
  sinh := fun value => TrigReopenedObserve "sinh" [.value value]
    TrigReopenedObservedResult.value (ops.sinh value)
  cosh := fun value => TrigReopenedObserve "cosh" [.value value]
    TrigReopenedObservedResult.value (ops.cosh value)
  sincos := fun value => TrigReopenedObserve "sincos" [.value value]
    TrigReopenedObservedResult.value (ops.sincos value)
  multiply := fun x y => TrigReopenedObserve "multiply" [.value x, .value y]
    TrigReopenedObservedResult.value (ops.multiply x y)
  flipsign := fun x y => TrigReopenedObserve "flipsign" [.value x, .value y]
    TrigReopenedObservedResult.value (ops.flipsign x y)
  negate := fun value => TrigReopenedObserve "negate" [.value value]
    TrigReopenedObservedResult.value (ops.negate value)
  construct := fun x y => TrigReopenedObserve "construct" [.value x, .value y]
    TrigReopenedObservedResult.value (ops.construct x y)
  iterations := {
    first := fun value index => TrigReopenedObserve "indexedFirst" [.value value, .nativeInt index]
      TrigReopenedObservedResult.value (ops.iterations.first value index)
    next := fun value index state => TrigReopenedObserve "indexedNext"
      [.value value, .nativeInt index, .value state]
      TrigReopenedObservedResult.value (ops.iterations.next value index state) }

def TrigReopenedFailure {E Ref A Tag V Other State : Type}
    (receipt : TrigReopenedReceipt E Ref A Tag V Other State) : Option (Error E) :=
  match receipt.outcome with | .error error => some error | .ok _ => none

def TrigReopenedStateChain {E Ref A Tag V Other State : Type}
    (initial final : TrigReopenedState Ref V State) :
    TrigReopenedHistory E Ref A Tag V Other State → Prop
  | [] => final = initial
  | receipt :: rest => receipt.before = initial ∧ TrigReopenedStateChain receipt.after final rest

def TrigReopenedValueAt {E Ref A Tag V Other State : Type}
    (history : TrigReopenedHistory E Ref A Tag V Other State) (index : Nat) : Option V :=
  match history[index]? with
  | some receipt => match receipt.outcome with | .ok (.value value) => some value | _ => none
  | none => none

def TrigReopenedPredicateAt {E Ref A Tag V Other State : Type}
    (history : TrigReopenedHistory E Ref A Tag V Other State) (index : Nat) : Option (PredicateValue Other) :=
  match history[index]? with
  | some receipt => match receipt.outcome with | .ok (.predicate value) => some value | _ => none
  | none => none

/-- Permitted call words are complete on success and may end at a failure.
Expected arguments come only from actual receipts and original inputs. -/
def TrigReopenedWord {E Ref A Tag V Other State : Type}
    (outcome : Except (Error E) V)
    (history : TrigReopenedHistory E Ref A Tag V Other State)
    (expected : List (String × List (TrigReopenedArgument A Tag V Other))) : Prop :=
  history.length ≤ expected.length ∧
    history.map (fun receipt => (receipt.label, receipt.arguments)) = expected.take history.length ∧
    (∀ value, outcome = .ok value → history.length = expected.length)

/-- float(T) is first, then reim of the original value and its two selected
iterator calls.  This prefix also covers empty result carriers with a throwing
first call.  Exact field reads are covered by the registered unpack helper. -/
def TrigReopenedOpening {E Ref A Tag V Other State : Type}
    (t : Tag) (z : Complex A) (history : TrigReopenedHistory E Ref A Tag V Other State) : Prop :=
  match TrigReopenedValueAt history 0 with
  | none => history.map (fun receipt => (receipt.label, receipt.arguments)) = [("floatType", [.typeTag t])]
  | some _ =>
      match TrigReopenedValueAt history 1 with
      | none => history.map (fun receipt => (receipt.label, receipt.arguments)) =
          [("floatType", [.typeTag t]), ("reim", [.input z])]
      | some components =>
          ∃ state : V,
            let expected : List (String × List (TrigReopenedArgument A Tag V Other)) :=
              [("floatType", [.typeTag t]), ("reim", [.input z]),
               ("indexedFirst", [.value components, .nativeInt (JInt.lit .i64 1)]),
               ("indexedNext", [.value components, .nativeInt (JInt.lit .i64 2), .value state])]
            (history.map (fun receipt => (receipt.label, receipt.arguments))).take 4 =
              expected.take history.length

/-- Mathematical slot-membership observation, independent of the executable
getfield helper.  Mutable objects use the exact recorded post-call heap. -/
def TrigReopenedStoredValue {Ref V : Type}
    (view : V → FieldDescriptor Ref V) (heap : FieldHeap Ref V)
    (object : V) (index : Nat) (value : V) : Prop :=
  match view object with
  | .moduleValue => False
  | .immutableValue storage => storage.slots[index]? = some (.value value)
  | .mutableValue reference => (heap.objects reference).slots[index]? = some (.value value)

/-- Once unpacking has completed, its values and forwarded iterator state
must occur in the actual returned objects' recorded field stores. -/
def TrigReopenedUnpackedAt {E Ref A Tag V Other State : Type}
    (view : V → FieldDescriptor Ref V)
    (history : TrigReopenedHistory E Ref A Tag V Other State)
    (index : Nat) (iterable firstValue secondValue : V) : Prop :=
  ∃ first firstObject second secondObject iteratorState,
    history[index]? = some first ∧ first.outcome = .ok (.value firstObject) ∧
    first.arguments = [.value iterable, .nativeInt (JInt.lit .i64 1)] ∧
    TrigReopenedStoredValue view first.after.1 firstObject 0 firstValue ∧
    TrigReopenedStoredValue view first.after.1 firstObject 1 iteratorState ∧
    history[index + 1]? = some second ∧ second.outcome = .ok (.value secondObject) ∧
    second.arguments = [.value iterable, .nativeInt (JInt.lit .i64 2), .value iteratorState] ∧
    TrigReopenedStoredValue view second.after.1 secondObject 0 secondValue

/-- The zero-real branches preserve the first constructor argument before
any nested predicate/conversion for the second argument. -/
def TrigReopenedZeroRealWord {E Ref A Tag V Other State : Type}
    (cosine : Bool) (floated zr zi : V) (outcome : Except (Error E) V)
    (history : TrigReopenedHistory E Ref A Tag V Other State) : Prop :=
  let received := fun index => (TrigReopenedValueAt history index).getD zr
  if cosine then
    let tail : List (String × List (TrigReopenedArgument A Tag V Other)) :=
      match TrigReopenedPredicateAt history 1 with
      | some (.boolean true) => [("callFloat", [.value floated, .value zr]),
                                ("construct", [.value (received 0), .value (received 2)])]
      | _ => [("callFloat", [.value floated, .value zr]),
              ("flipsign", [.value (received 2), .value zi]), ("negate", [.value (received 3)]),
              ("construct", [.value (received 0), .value (received 4)])]
    TrigReopenedWord outcome history ([("cosh", [.value zi]), ("isnan", [.value zi])] ++ tail)
  else
    TrigReopenedWord outcome history
      [("callFloat", [.value floated, .value zr]), ("sinh", [.value zi]),
       ("construct", [.value (received 0), .value (received 1)])]

/-- Zero-imaginary exceptional branches retain F(NaN) before the cosine's
isnan test and its selected zero(F) or conversion/sign/negation sequence. -/
def TrigReopenedZeroImagWord {E Ref A Tag V Other State : Type}
    (cosine : Bool) (floated zr zi : V) (outcome : Except (Error E) V)
    (history : TrigReopenedHistory E Ref A Tag V Other State) : Prop :=
  let received := fun index => (TrigReopenedValueAt history index).getD zr
  if cosine then
    let tail : List (String × List (TrigReopenedArgument A Tag V Other)) :=
      match TrigReopenedPredicateAt history 1 with
      | some (.boolean true) => [("zero", [.value floated]),
                                ("construct", [.value (received 0), .value (received 2)])]
      | _ => [("callFloat", [.value floated, .value zi]),
              ("flipsign", [.value (received 2), .value zr]), ("negate", [.value (received 3)]),
              ("construct", [.value (received 0), .value (received 4)])]
    TrigReopenedWord outcome history
      ([("callFloatLiteral", [.value floated, .float64 F64.nan]), ("isnan", [.value zr])] ++ tail)
  else
    TrigReopenedWord outcome history
      [("callFloatLiteral", [.value floated, .float64 F64.nan]),
       ("callFloat", [.value floated, .value zi]), ("construct", [.value (received 0), .value (received 1)])]

/-- Repeated constructor-target calls are separate observable effects.  The
actual returned F is reused, while Inf/NaN remain fixed Float64 arguments. -/
def TrigReopenedExceptionalWord {E Ref A Tag V Other State : Type}
    (cosine infiniteImaginary : Bool) (floated zi : V) (outcome : Except (Error E) V)
    (history : TrigReopenedHistory E Ref A Tag V Other State) : Prop :=
  let received := fun index => (TrigReopenedValueAt history index).getD zi
  let firstLiteral := if cosine && infiniteImaginary then F64.inf false else F64.nan
  let secondCall : String × List (TrigReopenedArgument A Tag V Other) :=
    if !cosine && infiniteImaginary then ("callFloat", [.value floated, .value zi])
    else ("callFloatLiteral", [.value floated, .float64 F64.nan])
  TrigReopenedWord outcome history
    [("callFloatLiteral", [.value floated, .float64 firstLiteral]), secondCall,
     ("construct", [.value (received 0), .value (received 1)])]

/-- The finite branch preserves sincos/unpacking and the two products in
constructor-argument order.  Cosine explicitly requires negate(s), then
sinh(zi), then multiply; reassociation to negate(product) violates this word. -/
def TrigReopenedFiniteWord {E Ref A Tag V Other State : Type}
    (view : V → FieldDescriptor Ref V)
    (cosine : Bool) (zr zi : V) (outcome : Except (Error E) V)
    (history : TrigReopenedHistory E Ref A Tag V Other State) : Prop :=
  ∃ s c iterationState : V,
    let received := fun index => (TrigReopenedValueAt history index).getD zr
    let initialWord : List (String × List (TrigReopenedArgument A Tag V Other)) :=
      [("sincos", [.value zr]),
       ("indexedFirst", [.value (received 0), .nativeInt (JInt.lit .i64 1)]),
       ("indexedNext", [.value (received 0), .nativeInt (JInt.lit .i64 2), .value iterationState]),
       ("cosh", [.value zi]), ("multiply", [.value (if cosine then c else s), .value (received 3)])]
    let tail : List (String × List (TrigReopenedArgument A Tag V Other)) :=
      if cosine then
        [("negate", [.value s]), ("sinh", [.value zi]),
         ("multiply", [.value (received 5), .value (received 6)]),
         ("construct", [.value (received 4), .value (received 7)])]
      else
        [("sinh", [.value zi]), ("multiply", [.value c, .value (received 5)]),
         ("construct", [.value (received 4), .value (received 6)])]
    TrigReopenedWord outcome history (initialWord ++ tail) ∧
      (history[3]?.isSome = true → TrigReopenedUnpackedAt view history 1 (received 0) s c)

/-- Original imaginary-component predicates retain short-circuit order. -/
def TrigReopenedNonfiniteGate {E Ref A Tag V Other State : Type}
    (cosine : Bool) (floated zr zi : V) (outcome : Except (Error E) V)
    (history : TrigReopenedHistory E Ref A Tag V Other State) : Prop :=
  ∃ first, history[0]? = some first ∧ first.label = "equalZero" ∧
    first.arguments = [.value zi, .nativeInt (JInt.lit .i64 0)] ∧
    match first.outcome with
    | .error _ | .ok (.predicate (.other _)) => True
    | .ok (.value _) => False
    | .ok (.predicate (.boolean true)) =>
        TrigReopenedZeroImagWord cosine floated zr zi outcome (history.drop 1)
    | .ok (.predicate (.boolean false)) =>
        ∃ second, history[1]? = some second ∧ second.label = "isinf" ∧ second.arguments = [.value zi] ∧
          match second.outcome with
          | .error _ | .ok (.predicate (.other _)) => True
          | .ok (.value _) => False
          | .ok (.predicate (.boolean infiniteImaginary)) =>
              TrigReopenedExceptionalWord cosine infiniteImaginary floated zi outcome (history.drop 2)

/-- Final Boolean gate after native or selected !. -/
def TrigReopenedAfterFinite {E Ref A Tag V Other State : Type}
    (view : V → FieldDescriptor Ref V)
    (cosine nonfinite : Bool) (floated zr zi : V) (outcome : Except (Error E) V)
    (history : TrigReopenedHistory E Ref A Tag V Other State) : Prop :=
  if nonfinite then TrigReopenedNonfiniteGate cosine floated zr zi outcome history
  else TrigReopenedFiniteWord view cosine zr zi outcome history

/-- Non-Bool isfinite results invoke selected ! before condition rejection.
Native Bool results use closed negation, and cannot trigger that callback. -/
def TrigReopenedMainGate {E Ref A Tag V Other State : Type}
    (view : V → FieldDescriptor Ref V)
    (cosine : Bool) (floated : V) (outcome : Except (Error E) V)
    (history : TrigReopenedHistory E Ref A Tag V Other State) : Prop :=
  ∀ (first : TrigReopenedReceipt E Ref A Tag V Other State), history[4]? = some first →
    ∃ zr zi : V,
      first.label = "equalZero" ∧ first.arguments = [.value zr, .nativeInt (JInt.lit .i64 0)] ∧
      (∃ iterable, TrigReopenedValueAt history 1 = some iterable ∧
        TrigReopenedUnpackedAt view history 2 iterable zr zi) ∧
      match first.outcome with
      | .error _ | .ok (.predicate (.other _)) => True
      | .ok (.value _) => False
      | .ok (.predicate (.boolean true)) =>
          TrigReopenedZeroRealWord cosine floated zr zi outcome (history.drop 5)
      | .ok (.predicate (.boolean false)) =>
          ∃ finite, history[5]? = some finite ∧ finite.label = "isfinite" ∧ finite.arguments = [.value zr] ∧
            match finite.outcome with
            | .error _ => True
            | .ok (.value _) => False
            | .ok (.predicate (.boolean value)) =>
                TrigReopenedAfterFinite view cosine (!value) floated zr zi outcome (history.drop 6)
            | .ok (.predicate (.other value)) =>
                ∃ negation, history[6]? = some negation ∧ negation.label = "notOther" ∧
                  negation.arguments = [.other value] ∧
                  match negation.outcome with
                  | .error _ | .ok (.predicate (.other _)) => True
                  | .ok (.value _) => False
                  | .ok (.predicate (.boolean nonfinite)) =>
                      TrigReopenedAfterFinite view cosine nonfinite floated zr zi outcome (history.drop 7)

/-- isfinite itself is deliberately excluded: a non-Bool there first goes
through selected !.  All listed results are immediately used as conditions. -/
def TrigReopenedPredicateFailure {E Ref A Tag V Other State : Type}
    (receipt : TrigReopenedReceipt E Ref A Tag V Other State) : Prop :=
  receipt.label ∈ ["equalZero", "isinf", "isnan", "notOther"] ∧
    ∃ value, receipt.outcome = .ok (.predicate (.other value))

def TrigReopenedLocalFailure {E Ref A Tag V Other State : Type}
    (last : TrigReopenedReceipt E Ref A Tag V Other State) (error : Error E) : Prop :=
  ((last.label = "indexedFirst" ∨ last.label = "indexedNext") ∧
    (∃ value, last.outcome = .ok (.value value)) ∧
    (error = .typeError "getglobal" ∨ error = .jl .boundsError ∨ error = .undefRefError)) ∨
  (TrigReopenedPredicateFailure last ∧ error = .typeError "complex sin/cos Boolean condition")

/-- Both complete methods retain the exact first failure, state, caller
condition boundary and terminal constructor result. -/
def TrigReopenedAudit {E Ref A Tag V Other State : Type}
    (view : V → FieldDescriptor Ref V)
    (cosine : Bool) (t : Tag) (z : Complex A) (initial : TrigReopenedState Ref V State)
    (observed : Option (Except (Error E) V ×
      TrigReopenedState Ref V (State × TrigReopenedHistory E Ref A Tag V Other State))) : Prop :=
  match observed with
  | none => True
  | some (outcome, (heap, (state, history))) =>
      TrigReopenedOpening t z history ∧ TrigReopenedStateChain initial (heap, state) history ∧
      (∀ floated, TrigReopenedValueAt history 0 = some floated →
        TrigReopenedMainGate view cosine floated outcome history) ∧
      (∀ index receipt, history[index]? = some receipt → TrigReopenedPredicateFailure receipt →
        history.length = index + 1 ∧ outcome = .error (.typeError "complex sin/cos Boolean condition")) ∧
      match outcome with
      | .ok value =>
          (∀ receipt ∈ history, TrigReopenedFailure receipt = none) ∧
          ∃ last, history.getLast? = some last ∧ last.label = "construct" ∧ last.outcome = .ok (.value value)
      | .error error =>
          ∃ earlier last, history = earlier ++ [last] ∧
            (∀ receipt ∈ earlier, TrigReopenedFailure receipt = none) ∧ (heap, state) = last.after ∧
            (TrigReopenedFailure last = some error ∨
              (TrigReopenedFailure last = none ∧ TrigReopenedLocalFailure last error))

def TrigReopenedCallTotal {E Ref V State X : Type}
    (action : TrigReopenedM E Ref V State X) : Prop := ∀ state, action state ≠ none

/-- Arbitrary successful values, exceptions and state changes are total
outcomes.  Only divergence is excluded by this conditional progress premise. -/
def TrigReopenedCallsTotal {E Ref A Tag V Other State : Type}
    (ops : TrigReopenedOps (TrigReopenedM E Ref V State) A Tag V Other) : Prop :=
  (∀ tag, TrigReopenedCallTotal (ops.floatType tag)) ∧
  (∀ z, TrigReopenedCallTotal (ops.reim z)) ∧
  (∀ value zero, TrigReopenedCallTotal (ops.equalZero value zero)) ∧
  (∀ value, TrigReopenedCallTotal (ops.isfinite value)) ∧
  (∀ value, TrigReopenedCallTotal (ops.notOther value)) ∧
  (∀ value, TrigReopenedCallTotal (ops.isinf value)) ∧
  (∀ value, TrigReopenedCallTotal (ops.isnan value)) ∧
  (∀ f value, TrigReopenedCallTotal (ops.callFloat f value)) ∧
  (∀ f literal, TrigReopenedCallTotal (ops.callFloatLiteral f literal)) ∧
  (∀ value, TrigReopenedCallTotal (ops.zero value)) ∧
  (∀ value, TrigReopenedCallTotal (ops.sinh value)) ∧
  (∀ value, TrigReopenedCallTotal (ops.cosh value)) ∧
  (∀ value, TrigReopenedCallTotal (ops.sincos value)) ∧
  (∀ x y, TrigReopenedCallTotal (ops.multiply x y)) ∧
  (∀ x y, TrigReopenedCallTotal (ops.flipsign x y)) ∧
  (∀ value, TrigReopenedCallTotal (ops.negate value)) ∧
  (∀ x y, TrigReopenedCallTotal (ops.construct x y)) ∧
  (∀ value index, TrigReopenedCallTotal (ops.iterations.first value index)) ∧
  (∀ value index state, TrigReopenedCallTotal (ops.iterations.next value index state))

/-- Complete-domain effect and branch invariant shared by the two source
bodies.  No callee correctness law is assumed.  Success requires a complete
permitted receipt word, errors retain precise state and throw boundaries, and
total selected targets imply that the finite caller introduces no divergence.
Julia source: base/complex.jl:905-940. -/
def TrigReopenedEvaluationAudit (cosine : Bool) : Prop :=
  ∀ (E Ref A Tag V Other State : Type)
      (view : V → FieldDescriptor Ref V)
      (ops : TrigReopenedOps (TrigReopenedM E Ref V State) A Tag V Other)
      (t : Tag) (z : Complex A) (heap : FieldHeap Ref V) (state : State),
    let observed := (if cosine then cosComplexReopened (E := E) view (TrigReopenedObservedOps ops) t z
                     else sinComplexReopened (E := E) view (TrigReopenedObservedOps ops) t z)
      (heap, (state, []))
    TrigReopenedAudit view cosine t z (heap, state) observed ∧
      (TrigReopenedCallsTotal ops → observed ≠ none)

/-- Full generic sine source ordering, branch gates, literal/actual arguments,
heap/error preservation and no new divergence. Julia source: base/complex.jl:905-920. -/
def SineReopenedEvaluationAudit : Prop := TrigReopenedEvaluationAudit false

/-- Full generic cosine source ordering, including negate(s) before sinh and
multiplication, with arbitrary returned types/errors/state.
Julia source: base/complex.jl:923-940. -/
def CosineReopenedEvaluationAudit : Prop := TrigReopenedEvaluationAudit true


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

private def trigFieldIndex : FieldIndex → Nat
  | .first => 0
  | .second => 1

private theorem nov21TrigFieldBindRun {E Ref V S A : Type}
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex)
    (next : V → TrigReopenedM E Ref V S A) (heap : FieldHeap Ref V) (state : S) :
    ((getfieldFixed (E := E) view value index >>= next) (heap, state)) =
      match view value with
      | .moduleValue => some (.error (.typeError "getglobal"), (heap, state))
      | .immutableValue storage =>
          match storage.slots[trigFieldIndex index]? with
          | none => some (.error (.jl .boundsError), (heap, state))
          | some .nullReference => some (.error .undefRefError, (heap, state))
          | some (.value actual) => next actual (heap, state)
      | .mutableValue ref =>
          match (heap.objects ref).slots[trigFieldIndex index]? with
          | none => some (.error (.jl .boundsError), (heap, state))
          | some .nullReference => some (.error .undefRefError, (heap, state))
          | some (.value actual) => next actual (heap, state) := by
  have hget : (getThe (FieldHeap Ref V) : TrigReopenedM E Ref V S (FieldHeap Ref V))
      (heap, state) = some (.ok heap, (heap, state)) := rfl
  cases hv : view value with
  | moduleValue => simp only [getfieldFixed, hv]; rfl
  | immutableValue storage =>
      cases index <;> simp only [getfieldFixed, hv, trigFieldIndex, nov21StateBindAssocRun, nov21StateBindRun,
        nov21StatePureRun, nov21StatePureBindRun]
      · cases hs : storage.slots[0]? with
        | none => simp only [hs]; rfl
        | some slot => cases slot <;> simp only [hs] <;> rfl
      · cases hs : storage.slots[1]? with
        | none => simp only [hs]; rfl
        | some slot => cases slot <;> simp only [hs] <;> rfl
  | mutableValue ref =>
      cases index <;> simp only [getfieldFixed, hv, trigFieldIndex, nov21StateBindAssocRun, nov21StateBindRun,
        nov21StatePureRun, nov21StatePureBindRun, hget]
      · cases hs : (heap.objects ref).slots[0]? with
        | none => simp only [hs]; rfl
        | some slot => cases slot <;> simp only [hs] <;> rfl
      · cases hs : (heap.objects ref).slots[1]? with
        | none => simp only [hs]; rfl
        | some slot => cases slot <;> simp only [hs] <;> rfl

private theorem nov21TrigObserveBindRun {E Ref A Tag V Other S X B : Type}
    (label : String) (arguments : List (TrigReopenedArgument A Tag V Other))
    (encode : X → TrigReopenedObservedResult V Other)
    (action : TrigReopenedM E Ref V S X)
    (next : X → TrigReopenedM E Ref V
      (S × TrigReopenedHistory E Ref A Tag V Other S) B)
    (heap : FieldHeap Ref V) (state : S) (history : TrigReopenedHistory E Ref A Tag V Other S) :
    (TrigReopenedObserve label arguments encode action >>= next) (heap, (state, history)) =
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
  | none => simp [TrigReopenedObserve, h]
  | some result =>
      obtain ⟨outcome, afterHeap, afterState⟩ := result
      cases outcome <;> simp [TrigReopenedObserve, Except.map, h]

private theorem nov21TrigObserveRun {E Ref A Tag V Other S X : Type}
    (label : String) (arguments : List (TrigReopenedArgument A Tag V Other))
    (encode : X → TrigReopenedObservedResult V Other)
    (action : TrigReopenedM E Ref V S X)
    (heap : FieldHeap Ref V) (state : S) (history : TrigReopenedHistory E Ref A Tag V Other S) :
    TrigReopenedObserve label arguments encode action (heap, (state, history)) =
      match action (heap, state) with
      | none => none
      | some (outcome, (afterHeap, afterState)) =>
          some (outcome, (afterHeap, (afterState,
            history ++ [⟨label, arguments, outcome.map encode, (heap, state), (afterHeap, afterState)⟩]))) := rfl

private def trigSlotResult {E V : Type} : Option (FieldSlot V) → Except (Error E) V
  | none => .error (.jl .boundsError)
  | some .nullReference => .error .undefRefError
  | some (.value value) => .ok value

private def trigFieldResult {E Ref V : Type} (heap : FieldHeap Ref V)
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex) : Except (Error E) V :=
  match view value with
  | .moduleValue => .error (.typeError "getglobal")
  | .immutableValue storage => trigSlotResult storage.slots[trigFieldIndex index]?
  | .mutableValue ref => trigSlotResult (heap.objects ref).slots[trigFieldIndex index]?

private theorem trigFieldResultError {E Ref V : Type} (heap : FieldHeap Ref V)
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex) (error : Error E)
    (h : trigFieldResult heap view value index = .error error) : (error = .typeError "getglobal" ∨ error = .jl .boundsError ∨ error = .undefRefError) := by
  unfold trigFieldResult at h
  split at h
  · cases h; simp
  all_goals
    unfold trigSlotResult at h
    split at h
    · cases h; simp
    · cases h; simp
    · cases h

private theorem trigFieldResultStored {E Ref V : Type} (heap : FieldHeap Ref V)
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex) (actual : V)
    (h : trigFieldResult (E := E) heap view value index = .ok actual) :
    TrigReopenedStoredValue view heap value (trigFieldIndex index) actual := by
  cases hv : view value with
  | moduleValue => simp [trigFieldResult, hv] at h
  | immutableValue storage =>
      have hs : storage.slots[trigFieldIndex index]? = some (.value actual) := by
        simp only [trigFieldResult, hv] at h
        cases hd : storage.slots[trigFieldIndex index]? with
        | none => simp [trigSlotResult, hd] at h
        | some slot => cases slot <;> simp_all [trigSlotResult]
      simpa [TrigReopenedStoredValue, hv] using hs
  | mutableValue ref =>
      have hs : (heap.objects ref).slots[trigFieldIndex index]? = some (.value actual) := by
        simp only [trigFieldResult, hv] at h
        cases hd : (heap.objects ref).slots[trigFieldIndex index]? with
        | none => simp [trigSlotResult, hd] at h
        | some slot => cases slot <;> simp_all [trigSlotResult]
      simpa [TrigReopenedStoredValue, hv] using hs

local macro "trig_finish_stored" : tactic => `(tactic|
  (repeat' (first
    | rfl
    | assumption
    | (apply trigFieldResultStored _ _ _ .first _; assumption)
    | (apply trigFieldResultStored _ _ _ .second _; assumption)
    | (apply And.intro)
    | (apply Exists.intro))))

private theorem trigFieldResultBind {E Ref V S A : Type}
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex)
    (next : V → TrigReopenedM E Ref V S A) (heap : FieldHeap Ref V) (state : S) :
    (getfieldFixed (E := E) view value index >>= next) (heap, state) =
      match trigFieldResult (E := E) heap view value index with
      | .error error => some (.error error, (heap, state))
      | .ok actual => next actual (heap, state) := by
  rw [nov21TrigFieldBindRun]
  unfold trigFieldResult
  split
  · rfl
  all_goals
    unfold trigSlotResult
    split <;> rfl

local macro "nov21_trig_steps" : tactic => `(tactic|
  (repeat' (first
    | rw [nov21StateBindAssocRun]
    | rw [nov21StatePureBindRun]
    | rw [nov21StatePureRun]
    | rw [nov21StateThrowBindRun]
    | rw [nov21StateThrowRun]
    | (rw [nov21TrigObserveBindRun]; split)
    | (rw [nov21TrigObserveRun]; split)
    | (rw [trigFieldResultBind]; split)
    | rw [nov21StateIteRun]
    | split
    | (rename Bool => flag; cases flag <;> simp only [Bool.false_eq_true, Bool.true_eq_false,
        false_or, or_false, true_or, or_true, if_true, if_false, eq_self]))))

private theorem trigErrorFromLast {E Ref A Tag V Other State : Type}
    (final : TrigReopenedState Ref V State) (error : Error E)
    (history : TrigReopenedHistory E Ref A Tag V Other State) (hne : history ≠ [])
    (hprior : ∀ receipt ∈ history.dropLast, TrigReopenedFailure receipt = none)
    (hfinal : final = (history.getLast hne).after)
    (hlast : TrigReopenedFailure (history.getLast hne) = some error ∨
      (TrigReopenedFailure (history.getLast hne) = none ∧
        TrigReopenedLocalFailure (history.getLast hne) error)) :
    ∃ earlier last, history = earlier ++ [last] ∧
      (∀ receipt ∈ earlier, TrigReopenedFailure receipt = none) ∧ final = last.after ∧
      (TrigReopenedFailure last = some error ∨
        (TrigReopenedFailure last = none ∧ TrigReopenedLocalFailure last error)) :=
  ⟨history.dropLast, history.getLast hne, (List.dropLast_concat_getLast hne).symm,
    hprior, hfinal, hlast⟩

local macro "nov21_trig_last" : tactic => `(tactic|
  (first
   | (solve
       | simp [TrigReopenedFailure, List.mem_cons, Except.map] <;>
           exact ⟨_, rfl, rfl, rfl⟩)
   | (refine trigErrorFromLast _ _ _ (by simp) ?_ ?_ ?_
      · simp [TrigReopenedFailure, List.mem_cons, Except.map]
      · rfl
      · simp [TrigReopenedFailure, TrigReopenedLocalFailure,
          TrigReopenedPredicateFailure, Except.map] <;>
          first | (exact trigFieldResultError _ _ _ _ _ (by assumption)) | rfl)))

private theorem trigReceiptCons {A : Type} (head : A) (tail : List A) (P : Nat → A → Prop) :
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

private theorem trigReceiptNil {A : Type} (P : Nat → A → Prop) :
    (∀ i a, ([] : List A)[i]? = some a → P i a) ↔ True := by
  simp


local macro "nov21_finish_trig_audit" : tactic => `(tactic|
  (dsimp only [TrigReopenedAudit]
   first
   | exact True.intro
   | (refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [TrigReopenedOpening, TrigReopenedValueAt]
      · simp [TrigReopenedStateChain, Except.map]
      · simp_all [TrigReopenedMainGate, TrigReopenedAfterFinite,
          TrigReopenedNonfiniteGate, TrigReopenedZeroRealWord,
          TrigReopenedZeroImagWord, TrigReopenedExceptionalWord,
          TrigReopenedFiniteWord, TrigReopenedWord, TrigReopenedUnpackedAt,
          TrigReopenedValueAt, TrigReopenedPredicateAt, Except.map] <;> trig_finish_stored
      · simp only [List.nil_append, List.cons_append, trigReceiptCons, trigReceiptNil]
        simp_all [TrigReopenedPredicateFailure, Except.map]
      · nov21_trig_last)))

theorem SineReopenedEvaluationAuditReasonable_proven :
    TrigReopenedEvaluationAudit false := by
  intro E Ref A Tag V Other State view ops t z heap state
  change TrigReopenedAudit view false t z (heap, state)
      ((sinComplexReopened (E := E) view (TrigReopenedObservedOps ops) t z) (heap, (state, []))) ∧
    (TrigReopenedCallsTotal ops →
      (sinComplexReopened (E := E) view (TrigReopenedObservedOps ops) t z) (heap, (state, [])) ≠ none)
  constructor
  · unfold sinComplexReopened
    dsimp only [TrigReopenedObservedOps, destructureTwo, trigReopenedCondition, trigReopenedNot]
    rw [nov21TrigObserveBindRun]
    split
    · trivial
    · nov21_finish_trig_audit
    · rename_i floated afterHeap afterState hfirst
      letI : Inhabited V := ⟨floated⟩
      nov21_trig_steps
      all_goals try (rename (Except (Error E) V) => returned; cases returned)
      all_goals try contradiction
      all_goals first | exact True.intro | nov21_finish_trig_audit
  · unfold sinComplexReopened
    dsimp only [TrigReopenedObservedOps, destructureTwo, trigReopenedCondition, trigReopenedNot]
    nov21_trig_steps
    all_goals
      intro htotal hnone
      simp only [TrigReopenedCallsTotal, TrigReopenedCallTotal] at htotal
      grind

theorem SineReopenedEvaluationAudit_proven : SineReopenedEvaluationAudit :=
  SineReopenedEvaluationAuditReasonable_proven

theorem CosineReopenedEvaluationAuditReasonable_proven :
    TrigReopenedEvaluationAudit true := by
  intro E Ref A Tag V Other State view ops t z heap state
  change TrigReopenedAudit view true t z (heap, state)
      ((cosComplexReopened (E := E) view (TrigReopenedObservedOps ops) t z) (heap, (state, []))) ∧
    (TrigReopenedCallsTotal ops →
      (cosComplexReopened (E := E) view (TrigReopenedObservedOps ops) t z) (heap, (state, [])) ≠ none)
  constructor
  · unfold cosComplexReopened
    dsimp only [TrigReopenedObservedOps, destructureTwo, trigReopenedCondition, trigReopenedNot]
    rw [nov21TrigObserveBindRun]
    split
    · trivial
    · nov21_finish_trig_audit
    · rename_i floated afterHeap afterState hfirst
      letI : Inhabited V := ⟨floated⟩
      nov21_trig_steps
      all_goals try (rename (Except (Error E) V) => returned; cases returned)
      all_goals try contradiction
      all_goals first | exact True.intro | nov21_finish_trig_audit
  · unfold cosComplexReopened
    dsimp only [TrigReopenedObservedOps, destructureTwo, trigReopenedCondition, trigReopenedNot]
    nov21_trig_steps
    all_goals
      intro htotal hnone
      simp only [TrigReopenedCallsTotal, TrigReopenedCallTotal] at htotal
      grind

theorem CosineReopenedEvaluationAudit_proven : CosineReopenedEvaluationAudit :=
  CosineReopenedEvaluationAuditReasonable_proven

end JuliaLean.Proofs.base.complex.Models2Group9
