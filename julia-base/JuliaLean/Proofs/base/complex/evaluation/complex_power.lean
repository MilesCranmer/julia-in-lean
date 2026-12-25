import JuliaLean.Proofs.base.complex.evaluation.field_destructuring

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.base.complex JuliaLean.base.complex.Models2Group9

inductive CPowArgument (Tag V Other : Type) where
  | value (value : V)
  | typeTag (tag : Tag)
  | integer (value : JInt .i64)
  | int32 (value : JInt .i32)
  | float64 (value : JuliaLean.Float.F64)
  | predicate (value : PredicateValue Other)
  | complexType (value : ComplexTy Tag)

inductive CPowObservedResult (V Other : Type) where
  | value (value : V)
  | predicate (value : PredicateValue Other)

structure CPowReceipt (E Ref Tag V Other State : Type) where
  label : String
  arguments : List (CPowArgument Tag V Other)
  outcome : Except (Error E) (CPowObservedResult V Other)
  beforeHeap : FieldHeap Ref V
  afterHeap : FieldHeap Ref V
  beforeState : State
  afterState : State

/-- Each selected action runs once on the same heap and user state. -/
def CPowObserve {E Ref Tag V Other State A : Type} (label : String)
    (arguments : List (CPowArgument Tag V Other)) (pack : A → CPowObservedResult V Other)
    (action : FieldM E Ref V State A) :
    FieldM E Ref V (State × List (CPowReceipt E Ref Tag V Other State)) A :=
  fun heap (state, history) =>
    match action.run heap state with
    | none => none
    | some ((outcome, finalHeap), finalState) =>
        let receipt : CPowReceipt E Ref Tag V Other State :=
          { label, arguments, outcome := outcome.map pack
            beforeHeap := heap, afterHeap := finalHeap
            beforeState := state, afterState := finalState }
        some ((outcome, finalHeap), (finalState, history ++ [receipt]))

def CPowObservedOps {E Ref Tag V Other Rejected State : Type}
    (ops : CPowFullOps (FieldM E Ref V State) Tag V Other Rejected) :
    CPowFullOps (FieldM E Ref V (State × List (CPowReceipt E Ref Tag V Other State))) Tag V Other Rejected where
  floatValue := fun value => CPowObserve "floatValue" [.value value] .value (ops.floatValue value)
  floatType := fun tag => CPowObserve "floatType" [.typeTag tag] .value (ops.floatType tag)
  isreal := fun value => CPowObserve "isreal" [.value value] .predicate (ops.isreal value)
  real := fun value => CPowObserve "real" [.value value] .value (ops.real value)
  imag := fun value => CPowObserve "imag" [.value value] .value (ops.imag value)
  isinteger := fun value => CPowObserve "isinteger" [.value value] .predicate (ops.isinteger value)
  abs := fun value => CPowObserve "abs" [.value value] .value (ops.abs value)
  lessInt32 := fun value number => CPowObserve "lessInt32" [.value value, .int32 number] .predicate (ops.lessInt32 value number)
  iszero := fun value => CPowObserve "iszero" [.value value] .predicate (ops.iszero value)
  zero := fun value => CPowObserve "zero" [.value value] .value (ops.zero value)
  one := fun value => CPowObserve "one" [.value value] .value (ops.one value)
  copysign := fun a b => CPowObserve "copysign" [.value a, .value b] .value (ops.copysign a b)
  flipsign := fun a b => CPowObserve "flipsign" [.value a, .value b] .value (ops.flipsign a b)
  construct := fun a b => CPowObserve "construct" [.value a, .value b] .value (ops.construct a b)
  convertInt := fun value => CPowObserve "convertInt" [.value value] .value (ops.convertInt value)
  lessInt := fun value number => CPowObserve "lessInt" [.value value, .integer number] .predicate (ops.lessInt value number)
  greaterInt := fun value number => CPowObserve "greaterInt" [.value value, .integer number] .predicate (ops.greaterInt value number)
  fromFloat := fun value number => CPowObserve "fromFloat" [.value value, .float64 number] .value (ops.fromFloat value number)
  inverse := fun value => CPowObserve "inverse" [.value value] .value (ops.inverse value)
  negate := fun value => CPowObserve "negate" [.value value] .value (ops.negate value)
  powerBySquaring := fun a b => CPowObserve "powerBySquaring" [.value a, .value b] .value (ops.powerBySquaring a b)
  iseven := fun value => CPowObserve "iseven" [.value value] .predicate (ops.iseven value)
  signbit := fun value => CPowObserve "signbit" [.value value] .predicate (ops.signbit value)
  andOther := fun a b => CPowObserve "andOther" [.predicate a, .predicate b] .predicate (ops.andOther a b)
  ifelse := fun condition a b => CPowObserve "ifelse" [.predicate condition, .value a, .value b] .value (ops.ifelse condition a b)
  publicComplexOne := fun value => CPowObserve "publicComplexOne" [.value value] .value (ops.publicComplexOne value)
  publicComplexTwo := fun a b => CPowObserve "publicComplexTwo" [.value a, .value b] .value (ops.publicComplexTwo a b)
  power := fun a b => CPowObserve "power" [.value a, .value b] .value (ops.power a b)
  cospi := fun value => CPowObserve "cospi" [.value value] .value (ops.cospi value)
  sinpi := fun value => CPowObserve "sinpi" [.value value] .value (ops.sinpi value)
  isfinite := fun value => CPowObserve "isfinite" [.value value] .predicate (ops.isfinite value)
  zeroComplexType := fun target => CPowObserve "zeroComplexType" [.complexType target] .value (ops.zeroComplexType target)
  angle := fun value => CPowObserve "angle" [.value value] .value (ops.angle value)
  reim := fun value => CPowObserve "reim" [.value value] .value (ops.reim value)
  callPi := fun value => CPowObserve "callPi" [.value value] .value (ops.callPi value)
  log := fun value => CPowObserve "log" [.value value] .value (ops.log value)
  floatmax := fun value => CPowObserve "floatmax" [.value value] .value (ops.floatmax value)
  subtract := fun a b => CPowObserve "subtract" [.value a, .value b] .value (ops.subtract a b)
  less := fun a b => CPowObserve "less" [.value a, .value b] .predicate (ops.less a b)
  multiply := fun a b => CPowObserve "multiply" [.value a, .value b] .value (ops.multiply a b)
  exp := fun value => CPowObserve "exp" [.value value] .value (ops.exp value)
  add := fun a b => CPowObserve "add" [.value a, .value b] .value (ops.add a b)
  cis := fun value => CPowObserve "cis" [.value value] .value (ops.cis value)
  isaReal := ops.isaReal
  complexParameter := ops.complexParameter
  iterations :=
    { first := fun value index => CPowObserve "indexed_first" [.value value, .integer index] .value
        (ops.iterations.first value index)
      next := fun value index state => CPowObserve "indexed_next" [.value value, .integer index, .value state] .value
        (ops.iterations.next value index state) }

def CPowValueAt {E Ref Tag V Other State : Type}
    (history : List (CPowReceipt E Ref Tag V Other State)) (index : Nat) : Option V := do
  let receipt ← history[index]?
  match receipt.outcome with | .ok (.value value) => some value | _ => none

def CPowCallAt {E Ref Tag V Other State : Type}
    (history : List (CPowReceipt E Ref Tag V Other State)) (index : Nat)
    (label : String) (arguments : List (CPowArgument Tag V Other)) : Prop :=
  ∃ receipt, history[index]? = some receipt ∧ receipt.label = label ∧ receipt.arguments = arguments

/-- The original operands are floated separately before the original T is
floated, and the first predicate consumes the actual second float result. -/
def CPowOpening {E Ref Tag V Other State : Type} (t : Tag) (z p : V)
    (history : List (CPowReceipt E Ref Tag V Other State)) : Prop :=
  (history.map (fun receipt => receipt.label)).take 4 =
    ["floatValue", "floatValue", "floatType", "isreal"].take (min 4 history.length) ∧
  CPowCallAt history 0 "floatValue" [.value z] ∧
  (∀ receipt, history[1]? = some receipt → receipt.arguments = [.value p]) ∧
  (∀ receipt, history[2]? = some receipt → receipt.arguments = [.typeTag t]) ∧
  (∀ receipt, history[3]? = some receipt → ∃ floated,
    CPowValueAt history 1 = some floated ∧ receipt.arguments = [.value floated])

/-- Native literals retain their exact Julia types.  Every Tf operation
receives the actual result of float(T), not a substituted fixed float type.
The unchecked convert(Int,pr) result cannot be rejected by this caller before
the next source isreal(z) call. -/
def CPowArguments {E Ref Tag V Other State : Type}
    (history : List (CPowReceipt E Ref Tag V Other State)) : Prop :=
  (∀ receipt ∈ history,
    match receipt.label with
    | "lessInt32" => ∃ value, receipt.arguments = [.value value, .int32 (JInt.typemax .i32)]
    | "lessInt" => ∃ value number, receipt.arguments = [.value value, .integer number] ∧ number.val ∈ [0, 1]
    | "greaterInt" => ∃ value, receipt.arguments = [.value value, .integer (JInt.lit .i64 0)]
    | "fromFloat" => ∃ tf, CPowValueAt history 2 = some tf ∧
        receipt.arguments = [.value tf, .float64 JuliaLean.Float.F64.nan]
    | "zero" => ∃ tf, CPowValueAt history 2 = some tf ∧ receipt.arguments = [.value tf]
    | "one" => ∃ tf, CPowValueAt history 2 = some tf ∧ receipt.arguments = [.value tf]
    | "floatmax" => ∃ tf, CPowValueAt history 2 = some tf ∧ receipt.arguments = [.value tf]
    | "callPi" => ∃ tf, CPowValueAt history 2 = some tf ∧ receipt.arguments = [.value tf]
    | "indexed_first" => ∃ value, receipt.arguments = [.value value, .integer (JInt.lit .i64 1)]
    | "indexed_next" => ∃ value state, receipt.arguments = [.value value, .integer (JInt.lit .i64 2), .value state]
    | _ => True) ∧
  (∀ index receipt value, history[index]? = some receipt → receipt.label = "convertInt" →
    receipt.outcome = .ok (.value value) → ∃ floatedZ,
      CPowValueAt history 0 = some floatedZ ∧ CPowCallAt history (index + 1) "isreal" [.value floatedZ])

/-- Both ifelse arguments are evaluated eagerly.  The sign-correction site
negates its stored imaginary value; the positive-real-base site queries imag(p),
negates that actual result, then separately queries imag(p) again.  Its final
argument need not equal the first query, because selected getters can mutate. -/
def CPowIfelseArguments {E Ref Tag V Other State : Type}
    (history : List (CPowReceipt E Ref Tag V Other State)) : Prop :=
  ∀ index receipt, history[index]? = some receipt → receipt.label = "ifelse" →
    ∃ condition negative imaginary,
      receipt.arguments = [.predicate condition, .value negative, .value imaginary] ∧
      ((1 ≤ index ∧ CPowValueAt history (index - 1) = some negative ∧
          CPowCallAt history (index - 1) "negate" [.value imaginary]) ∨
       (3 ≤ index ∧ ∃ p firstImag,
          CPowCallAt history (index - 3) "imag" [.value p] ∧
          CPowValueAt history (index - 3) = some firstImag ∧
          CPowCallAt history (index - 2) "negate" [.value firstImag] ∧
          CPowValueAt history (index - 2) = some negative ∧
          CPowCallAt history (index - 1) "imag" [.value p] ∧
          CPowValueAt history (index - 1) = some imaginary))

def CPowStateChain {E Ref Tag V Other State : Type}
    (initialHeap finalHeap : FieldHeap Ref V) (initialState finalState : State) :
    List (CPowReceipt E Ref Tag V Other State) → Prop
  | [] => initialHeap = finalHeap ∧ initialState = finalState
  | receipt :: rest => receipt.beforeHeap = initialHeap ∧ receipt.beforeState = initialState ∧
      CPowStateChain receipt.afterHeap finalHeap receipt.afterState finalState rest

def CPowFailure {E Ref Tag V Other State : Type}
    (receipt : CPowReceipt E Ref Tag V Other State) : Option (Error E) :=
  match receipt.outcome with | .error error => some error | .ok _ => none

def CPowLocalError {E Ref Tag V Other State : Type}
    (error : Error E) (last : CPowReceipt E Ref Tag V Other State) : Prop :=
  (error = .typeError "_cpow Boolean condition" ∧
    last.label ∈ ["isreal", "isinteger", "lessInt32", "iszero", "lessInt", "greaterInt", "isfinite", "less"] ∧
    ∃ value, last.outcome = .ok (.predicate (.other value))) ∨
  (last.label ∈ ["indexed_first", "indexed_next"] ∧ FieldLocalError error) ∨
  (error = .typeError "Complex type parameter" ∧ last.label = "iszero" ∧
    last.outcome = .ok (.predicate (.boolean true)))

/-- Exact mutation accounting, terminal first exceptions, and return origin
for a complete selected-call observation; local caller errors are distinguished. -/
def CPowCoreAudit {E Ref Tag V Other State : Type} (terminal : List String)
    (localError : Error E → CPowReceipt E Ref Tag V Other State → Prop)
    (heap : FieldHeap Ref V) (state : State)
    (observed : Option ((Except (Error E) V × FieldHeap Ref V) ×
      (State × List (CPowReceipt E Ref Tag V Other State)))) : Prop :=
  match observed with
  | none => True
  | some ((outcome, finalHeap), (finalState, history)) =>
      CPowStateChain heap finalHeap state finalState history ∧
      match outcome with
      | .ok value => (∀ receipt ∈ history, CPowFailure receipt = none) ∧
          ∃ last, history.getLast? = some last ∧ last.label ∈ terminal ∧ last.outcome = .ok (.value value)
      | .error error => ∃ earlier last, history = earlier ++ [last] ∧
          (∀ receipt ∈ earlier, CPowFailure receipt = none) ∧
          (CPowFailure last = some error ∨ (CPowFailure last = none ∧ localError error last))

def CPowTotal {E Ref V State A : Type} (action : FieldM E Ref V State A) : Prop :=
  ∀ heap state, ∃ observed, action.run heap state = some observed

def CPowCalleesTotal {E Ref Tag V Other Rejected State : Type}
    (ops : CPowFullOps (FieldM E Ref V State) Tag V Other Rejected) : Prop :=
  (∀ value, CPowTotal (ops.floatValue value)) ∧
  (∀ tag, CPowTotal (ops.floatType tag)) ∧
  (∀ value, CPowTotal (ops.isreal value)) ∧
  (∀ value, CPowTotal (ops.real value)) ∧
  (∀ value, CPowTotal (ops.imag value)) ∧
  (∀ value, CPowTotal (ops.isinteger value)) ∧
  (∀ value, CPowTotal (ops.abs value)) ∧
  (∀ value number, CPowTotal (ops.lessInt32 value number)) ∧
  (∀ value, CPowTotal (ops.iszero value)) ∧
  (∀ value, CPowTotal (ops.zero value)) ∧
  (∀ value, CPowTotal (ops.one value)) ∧
  (∀ a b, CPowTotal (ops.copysign a b)) ∧
  (∀ a b, CPowTotal (ops.flipsign a b)) ∧
  (∀ a b, CPowTotal (ops.construct a b)) ∧
  (∀ value, CPowTotal (ops.convertInt value)) ∧
  (∀ value number, CPowTotal (ops.lessInt value number)) ∧
  (∀ value number, CPowTotal (ops.greaterInt value number)) ∧
  (∀ value number, CPowTotal (ops.fromFloat value number)) ∧
  (∀ value, CPowTotal (ops.inverse value)) ∧
  (∀ value, CPowTotal (ops.negate value)) ∧
  (∀ a b, CPowTotal (ops.powerBySquaring a b)) ∧
  (∀ value, CPowTotal (ops.iseven value)) ∧
  (∀ value, CPowTotal (ops.signbit value)) ∧
  (∀ a b, CPowTotal (ops.andOther a b)) ∧
  (∀ condition a b, CPowTotal (ops.ifelse condition a b)) ∧
  (∀ value, CPowTotal (ops.publicComplexOne value)) ∧
  (∀ a b, CPowTotal (ops.publicComplexTwo a b)) ∧
  (∀ a b, CPowTotal (ops.power a b)) ∧
  (∀ value, CPowTotal (ops.cospi value)) ∧
  (∀ value, CPowTotal (ops.sinpi value)) ∧
  (∀ value, CPowTotal (ops.isfinite value)) ∧
  (∀ target, CPowTotal (ops.zeroComplexType target)) ∧
  (∀ value, CPowTotal (ops.angle value)) ∧
  (∀ value, CPowTotal (ops.reim value)) ∧
  (∀ value, CPowTotal (ops.callPi value)) ∧
  (∀ value, CPowTotal (ops.log value)) ∧
  (∀ value, CPowTotal (ops.floatmax value)) ∧
  (∀ a b, CPowTotal (ops.subtract a b)) ∧
  (∀ a b, CPowTotal (ops.less a b)) ∧
  (∀ a b, CPowTotal (ops.multiply a b)) ∧
  (∀ value, CPowTotal (ops.exp value)) ∧
  (∀ a b, CPowTotal (ops.add a b)) ∧
  (∀ value, CPowTotal (ops.cis value)) ∧
  (∀ value index, CPowTotal (ops.iterations.first value index)) ∧
  (∀ value index state, CPowTotal (ops.iterations.next value index state))

/-- Two separate actual Tf(NaN) results reach the final constructor in order;
the first failing constructor/callee retains its heap and state.  No common
subexpression or assumption that both calls return the same value is admitted.
Invariant: base/complex.jl:810,826,839,847,879. -/
def CPowNaNConstruction : Prop :=
  ∀ (E Ref Tag V Other Rejected State : Type)
      (ops : CPowFullOps (FieldM E Ref V State) Tag V Other Rejected)
      (tf : V) (heap : FieldHeap Ref V) (state : State),
    let observed := (cpowNaN (CPowObservedOps ops) tf).run heap (state, [])
    CPowCoreAudit ["construct"] (fun _ _ => False) heap state observed ∧
    (match observed with
      | none => True
      | some ((outcome, _), (_, history)) =>
          (history.map (fun receipt => receipt.label)) = ["fromFloat", "fromFloat", "construct"].take history.length ∧
          CPowCallAt history 0 "fromFloat" [.value tf, .float64 JuliaLean.Float.F64.nan] ∧
          (∀ receipt, history[1]? = some receipt → receipt.arguments = [.value tf, .float64 JuliaLean.Float.F64.nan]) ∧
          (∀ receipt, history[2]? = some receipt → ∃ real imag,
            CPowValueAt history 0 = some real ∧ CPowValueAt history 1 = some imag ∧
            receipt.arguments = [.value real, .value imag]) ∧
          (match outcome with | .ok _ => history.length = 3 | .error _ => True)) ∧
    (observed = none → ¬ (CPowTotal (ops.fromFloat tf JuliaLean.Float.F64.nan) ∧
      (∀ real imag, CPowTotal (ops.construct real imag))))

/-- Both native Bool operands of & use the closed Boolean result and leave
all state unchanged, regardless of the arbitrary selected non-Bool fallback.
Invariant: base/complex.jl:818. -/
def CPowNativeBooleanAnd : Prop :=
  ∀ (E Ref Tag V Other Rejected State : Type)
      (ops : CPowFullOps (FieldM E Ref V State) Tag V Other Rejected)
      (left right : Bool) (heap : FieldHeap Ref V) (state : State),
    (cpowAnd ops (.boolean left) (.boolean right)).run heap state =
      some ((.ok (.boolean (left && right)), heap), state)

end JuliaLean.Proofs.base.complex.Models2Group9
