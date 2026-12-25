import JuliaLean.Proofs.base.complex.evaluation.arcsine_arccosine
import JuliaLean.Proofs.base.complex.evaluation.exp_log_bases

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.base.complex JuliaLean.base.complex.Models2Group9

structure ArcCoshReceipt (E Ref A V State : Type) where
  call : ArcCoshCall A V
  outcome : Except (Error E) V
  before : FieldHeap Ref V × State
  after : FieldHeap Ref V × State

abbrev ArcCoshWorld (E Ref A V State : Type) :=
  State × List (ArcCoshReceipt E Ref A V State)

def arcCoshObservedOps {E Ref A V State : Type}
    (ops : ArcCoshOps (FieldM E Ref V State) A V) :
    ArcCoshOps (FieldM E Ref V (ArcCoshWorld E Ref A V State)) A V where
  boolValue := ops.boolValue
  asFloat64 := ops.asFloat64
  selected := fun call heap (state, history) =>
    match (ops.selected call).run heap state with
    | none => none
    | some ((outcome, nextHeap), nextState) =>
        let receipt : ArcCoshReceipt E Ref A V State :=
          { call, outcome, before := (heap, state), after := (nextHeap, nextState) }
        some ((outcome, nextHeap), (nextState, history ++ [receipt]))

def ArcCoshBaseLabel {A V : Type} : ArcCoshCall A V → String
  | .reim _ => "reim"
  | .indexedFirst _ _ => "iterate1"
  | .indexedNext _ _ _ => "iterate2"
  | .isnan _ => "nan"
  | .isinf _ => "inf"
  | .equalFloat _ _ => "equal"
  | .oftypeFloat _ literal =>
      if literal = JuliaLean.Float.F64.inf false then "oftype:Inf"
      else if literal = JuliaLean.Float.F64.nan then "oftype:NaN"
      else if literal.toNat = 0xc00921fb54442d18 then "oftype:-Pi"
      else "oftype:other"
  | .oftypePi _ => "pi"
  | .subtractIntOriginal _ _ => "subtractInt"
  | .addIntOriginal _ _ => "addInt"
  | .conjugate _ => "conj"
  | .squareRoot _ => "sqrt"
  | .multiply _ _ => "multiply"
  | .multiplyThree _ _ _ => "multiplyThree"
  | .multiplyNative _ _ => "multiplyNative"
  | .real _ => "real"
  | .imag _ => "imag"
  | .asinh _ => "asinh"
  | .atan _ _ => "atan"
  | .divideInt _ _ => "divideInt"
  | .sign _ => "sign"
  | .subtract _ _ => "subtract"
  | .construct _ _ => "construct"

def ArcCoshIsTest {A V : Type} : ArcCoshCall A V → Bool
  | .isnan _ | .isinf _ | .equalFloat _ _ => true
  | _ => false

def ArcCoshLabel {E Ref A V State : Type} (boolValue : V → Option Bool)
    (receipt : ArcCoshReceipt E Ref A V State) : String :=
  let label := ArcCoshBaseLabel receipt.call
  if ArcCoshIsTest receipt.call then
    match receipt.outcome with
    | .error _ => label ++ ":failed"
    | .ok value => match boolValue value with
      | some true => label ++ ":T"
      | some false => label ++ ":F"
      | none => label ++ ":other"
  else label

/-- Legal successful histories are constrained by actual selected predicates,
native literal identities, repeated source arguments, and the optional final
infinite-coordinate correction.  This is a call-language invariant, not an
alternative numerical implementation of acosh. -/
def ArcCoshCompleteWord (word : List String) : Prop :=
  let opening := ["reim", "iterate1", "iterate2"]
  let numerical := ["subtractInt", "conj", "sqrt", "addInt", "sqrt", "multiply",
    "real", "asinh", "subtractInt", "sqrt", "imag", "addInt", "sqrt", "real",
    "atan", "multiplyNative"]
  (∃ nanCheck infCheck,
    (nanCheck = ["nan:T"] ∨ nanCheck = ["nan:F", "nan:T"]) ∧
    ((infCheck = ["inf:T"] ∨ infCheck = ["inf:F", "inf:T"]) ∧
      word = opening ++ nanCheck ++ infCheck ++ ["oftype:Inf", "oftype:NaN", "construct"] ∨
      infCheck = ["inf:F", "inf:F"] ∧
        word = opening ++ nanCheck ++ infCheck ++ ["oftype:NaN", "oftype:NaN", "construct"])) ∨
  word = opening ++ ["nan:F", "nan:F", "equal:T", "oftype:Inf", "oftype:-Pi", "construct"] ∨
  (∃ equality correction,
    (equality = "equal:T" ∨ equality = "equal:F") ∧
    (correction = ["inf:F", "construct"] ∨
      correction = ["inf:T", "inf:F", "construct"] ∨
      correction = ["inf:T", "inf:T", "pi", "divideInt", "sign", "sign",
        "multiplyThree", "subtract", "construct"]) ∧
    word = opening ++ ["nan:F", "nan:F", equality] ++ numerical ++ correction)

/-- Primitive read provenance is a relation on the actual recorded data and
post-iterator heaps.  No assumed tuple return or recomputed caller result is
used to identify the two extracted source coordinates. -/
def ArcCoshUnpacked {E Ref A V State : Type} (view : V → FieldDescriptor Ref V)
    (z : Complex A) (history : List (ArcCoshReceipt E Ref A V State)) (zr zi : V) : Prop :=
  ∃ reim first second rest iterable firstResult secondResult iterState,
    history = reim :: first :: second :: rest ∧
    reim.call = .reim z ∧ reim.outcome = .ok iterable ∧
    first.call = .indexedFirst iterable (JInt.lit .i64 1) ∧ first.outcome = .ok firstResult ∧
    FieldStoredAt first.after.1 view firstResult .first zr ∧
    FieldStoredAt first.after.1 view firstResult .second iterState ∧
    second.call = .indexedNext iterable (JInt.lit .i64 2) iterState ∧
    second.outcome = .ok secondResult ∧
    FieldStoredAt second.after.1 view secondResult .first zi

def ArcCoshArguments {E Ref A V State : Type} (z : Complex A)
    (history : List (ArcCoshReceipt E Ref A V State)) : Prop :=
  ∀ receipt ∈ history, match receipt.call with
    | .reim original => original = z
    | .subtractIntOriginal original literal | .addIntOriginal original literal =>
        original = z ∧ literal = JInt.lit .i64 1
    | .indexedFirst _ index => index = JInt.lit .i64 1
    | .indexedNext _ index _ => index = JInt.lit .i64 2
    | .equalFloat _ literal => literal = JuliaLean.Float.F64.inf true
    | .divideInt _ literal => literal = JInt.lit .i64 4
    | .multiplyNative literal _ => literal = JInt.lit .i64 2
    | _ => True

/-- Fixed Float64 identity uses the exact runtime type and bits.  A numerically
equal Float32, integer zero or positive Float64 zero cannot take the edge branch.
The literal passed after that edge is the negative binary64 approximation of
pi.  All selected predicate outcomes remain unrestricted. -/
def ArcCoshCoordinateGates {E Ref A V State : Type}
    (boolValue : V → Option Bool) (asFloat64 : V → Option JuliaLean.Float.F64)
    (zr zi : V) (history : List (ArcCoshReceipt E Ref A V State)) : Prop :=
  (∀ receipt ∈ history, match receipt.call with
    | .isnan value | .isinf value => value = zr ∨ value = zi
    | .equalFloat value _ => value = zr
    | .oftypeFloat value literal =>
        (literal = JuliaLean.Float.F64.inf false → value = zr) ∧
        (literal.toNat = 0xc00921fb54442d18 →
          value = zi ∧ asFloat64 zi = some (JuliaLean.Float.F64.zero true))
    | _ => True) ∧
  (∀ test, history[5]? = some test →
    match test.call with
    | .equalFloat _ _ =>
        ∀ result, test.outcome = .ok result →
          (boolValue result = some true ∧ asFloat64 zi = some (JuliaLean.Float.F64.zero true) →
            (history.drop 6).map (fun receipt => ArcCoshBaseLabel receipt.call) =
              ["oftype:Inf", "oftype:-Pi", "construct"])
    | _ => True)

def ArcCoshStateChain {E Ref A V State : Type}
    (initial final : FieldHeap Ref V × State) : List (ArcCoshReceipt E Ref A V State) → Prop
  | [] => final = initial
  | receipt :: rest => receipt.before = initial ∧ ArcCoshStateChain receipt.after final rest

def ArcCoshLocalError {E Ref A V State : Type} (boolValue : V → Option Bool)
    (error : Error E) (last : ArcCoshReceipt E Ref A V State) : Prop :=
  match last.call with
  | .indexedFirst _ _ | .indexedNext _ _ _ => FieldLocalError error
  | .isnan _ | .isinf _ | .equalFloat _ _ =>
      error = .typeError "if" ∧ ∃ value, last.outcome = .ok value ∧ boolValue value = none
  | _ => False

/-- Full generic invariant: predicate-controlled call histories and exact
primitive coordinate provenance, original argument and literal forwarding,
signed-zero identity gate, first errors with actual final heap/state, and actual
constructor return.  Every selected target is arbitrary.  Total selected calls
cannot introduce divergence into this finite source body.
Invariant: base/complex.jl:1029-1046. -/
def ArcCoshCompleteEffects : Prop :=
  ∀ (E Ref A V State : Type) (view : V → FieldDescriptor Ref V)
      (ops : ArcCoshOps (FieldM E Ref V State) A V) (z : Complex A)
      (heap : FieldHeap Ref V) (state : State),
    (match (arcCoshComplex (E := E) view (arcCoshObservedOps ops) z).run heap (state, []) with
      | none => True
      | some ((outcome, finalHeap), (finalState, history)) =>
          ArcCoshStateChain (heap, state) (finalHeap, finalState) history ∧
          ArcCoshArguments z history ∧
          match outcome with
          | .ok value =>
              ArcCoshCompleteWord (history.map (ArcCoshLabel ops.boolValue)) ∧
              (∀ receipt ∈ history, ∃ result, receipt.outcome = .ok result) ∧
              (∃ zr zi, ArcCoshUnpacked view z history zr zi ∧
                ArcCoshCoordinateGates ops.boolValue ops.asFloat64 zr zi history) ∧
              ∃ real imag last, history.getLast? = some last ∧
                last.call = .construct real imag ∧ last.outcome = .ok value
          | .error error =>
              (∃ word suffix, ArcCoshCompleteWord word ∧
                history.map (fun receipt => ArcCoshBaseLabel receipt.call) ++ suffix =
                  word.map ArcSineEraseTest) ∧
              ∃ earlier last, history = earlier ++ [last] ∧
                (∀ receipt ∈ earlier, ∃ result, receipt.outcome = .ok result) ∧
                (last.outcome = .error error ∨
                  (∃ result, last.outcome = .ok result ∧ ArcCoshLocalError ops.boolValue error last))) ∧
    ((∀ call h s, (ops.selected call).run h s ≠ none) →
      (arcCoshComplex (E := E) view ops z).run heap state ≠ none)

/-- A narrow independent bit-value invariant for the concrete negative-pi
dependency.  It records the IEEE64 result, not a definition-level negation
identity, and prevents replacing this source value by an exact irrational.
Invariant: base/irrationals.jl:215; base/mathconstants.jl:13. -/
def ArcCoshNegativePiBits : Prop :=
  arcCoshNegativePi.toNat = 0xc00921fb54442d18

end JuliaLean.Proofs.base.complex.Models2Group9


namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.base.complex JuliaLean.base.complex.Models2Group9

structure ArcTanhReceipt (E Ref A Tag V State : Type) where
  call : ArcTanhCall A Tag V
  outcome : Except (Error E) V
  beforeHeap : FieldHeap Ref V
  afterHeap : FieldHeap Ref V
  beforeState : State
  afterState : State

def ArcTanhObserve {E Ref A Tag V State : Type} (call : ArcTanhCall A Tag V)
    (action : FieldM E Ref V State V) :
    FieldM E Ref V (State × List (ArcTanhReceipt E Ref A Tag V State)) V :=
  fun heap (state, history) =>
    match action.run heap state with
    | none => none
    | some ((outcome, finalHeap), finalState) =>
        let receipt : ArcTanhReceipt E Ref A Tag V State :=
          { call, outcome, beforeHeap := heap, afterHeap := finalHeap,
            beforeState := state, afterState := finalState }
        some ((outcome, finalHeap), (finalState, history ++ [receipt]))

def ArcTanhObservedOps {E Ref A Tag V State : Type}
    (ops : ArcTanhOps (FieldM E Ref V State) A Tag V) :
    ArcTanhOps (FieldM E Ref V (State × List (ArcTanhReceipt E Ref A Tag V State))) A Tag V where
  selected := fun call => ArcTanhObserve call (ops.selected call)
  boolValue := ops.boolValue

def ArcTanhLabel {A Tag V : Type} : ArcTanhCall A Tag V → String
  | .float _ => "float"
  | .floatType _ => "floatType"
  | .reim _ => "reim"
  | .indexedFirst _ _ => "indexedFirst"
  | .indexedNext _ _ _ => "indexedNext"
  | .abs _ => "abs"
  | .floatmax _ => "floatmax"
  | .squareRoot _ => "squareRoot"
  | .divideInt _ _ => "divideInt"
  | .greater _ _ => "greater"
  | .isnan _ => "isnan"
  | .isinf _ => "isinf"
  | .zero _ => "zero"
  | .copysign _ _ => "copysign"
  | .construct _ _ => "construct"
  | .inverse _ => "inverse"
  | .real _ => "real"
  | .oftypePi _ => "oftypePi"
  | .one _ => "one"
  | .multiply _ _ => "multiply"
  | .equalInt _ _ => "equalInt"
  | .oftypeFloat _ _ => "oftypeFloat"
  | .muladdInt _ _ _ => "muladdInt"
  | .divide _ _ => "divide"
  | .log _ => "log"
  | .atan _ => "atan"
  | .add _ _ => "add"
  | .literalPowerTwo _ => "literalPowerTwo"
  | .multiplyIntLeft _ _ => "multiplyIntLeft"
  | .subtractIntLeft _ _ => "subtractIntLeft"
  | .addIntLeft _ _ => "addIntLeft"
  | .muladd _ _ _ => "muladd"
  | .log1p _ => "log1p"
  | .subtract _ _ => "subtract"
  | .angle _ => "angle"

def ArcTanhValueAt {E Ref A Tag V State : Type}
    (history : List (ArcTanhReceipt E Ref A Tag V State)) (index : Nat) : Option V :=
  match history[index]? with
  | some receipt => match receipt.outcome with | .ok value => some value | .error _ => none
  | none => none

def ArcTanhCallAt {E Ref A Tag V State : Type}
    (history : List (ArcTanhReceipt E Ref A Tag V State)) (index : Nat)
    (call : ArcTanhCall A Tag V) : Prop :=
  ∀ receipt, history[index]? = some receipt → receipt.call = call

/-- This finite language records complete source call words.  Error outcomes
may stop at a prefix, including a local Core error immediately after iteration.
No language member recomputes a numerical result or calls an operation. -/
def ArcTanhWords : List (List String) :=
  let opening := ["float", "floatType", "reim", "indexedFirst", "indexedNext", "abs", "abs",
    "floatmax", "squareRoot", "divideInt", "greater"]
  let exceptional := [
    ["isnan", "isinf", "zero", "copysign", "construct"],
    ["isnan", "isinf", "inverse", "real", "construct"],
    ["isnan", "isinf", "zero", "copysign", "oftypePi", "divideInt", "copysign", "construct"],
    ["isnan", "isinf", "inverse", "real", "oftypePi", "divideInt", "copysign", "construct"]]
  let normal := opening ++ ["greater", "one", "copysign", "multiply", "reim",
    "indexedFirst", "indexedNext", "equalInt"]
  let finish := ["construct", "multiply"]
  let eta := ["subtractIntLeft", "addIntLeft", "multiply", "subtract", "multiplyIntLeft",
    "construct", "angle", "divideInt"]
  (exceptional.map (fun suffix => opening ++ suffix)) ++
  (exceptional.map (fun suffix => opening ++ ["greater"] ++ suffix)) ++
  [ normal ++ ["equalInt", "oftypeFloat"] ++ finish,
    normal ++ ["equalInt", "muladdInt", "squareRoot", "squareRoot", "squareRoot", "divide", "log",
      "oftypePi", "divideInt", "divideInt", "atan", "add", "copysign", "divideInt"] ++ finish,
    normal ++ ["literalPowerTwo", "equalInt"] ++ eta ++ finish,
    normal ++ ["literalPowerTwo", "equalInt", "multiplyIntLeft", "subtractIntLeft", "subtractIntLeft",
      "muladd", "divide", "log1p", "divideInt"] ++ eta ++ finish ]

def ArcTanhWordAudit {E Ref A Tag V State : Type}
    (outcome : Except (Error E) V) (history : List (ArcTanhReceipt E Ref A Tag V State)) : Prop :=
  ∃ expected ∈ ArcTanhWords,
    history.length ≤ expected.length ∧
    history.map (fun receipt => ArcTanhLabel receipt.call) = expected.take history.length ∧
    (∀ value, outcome = .ok value → history.length = expected.length)

/-- Actual original inputs, results of both float calls, and the fixed first
operation chain; no source call result is replaced by a projected input field. -/
def ArcTanhOpening {E Ref A Tag V State : Type} (tag : Tag) (original : Complex A)
    (history : List (ArcTanhReceipt E Ref A Tag V State)) : Prop :=
  ArcTanhCallAt history 0 (.float original) ∧ ArcTanhCallAt history 1 (.floatType tag) ∧
  (∀ receipt, history[2]? = some receipt → ∃ z,
    ArcTanhValueAt history 0 = some z ∧ receipt.call = .reim z) ∧
  (∀ receipt, history[7]? = some receipt → ∃ tf,
    ArcTanhValueAt history 1 = some tf ∧ receipt.call = .floatmax tf) ∧
  (∀ receipt, history[8]? = some receipt → ∃ maximum,
    ArcTanhValueAt history 7 = some maximum ∧ receipt.call = .squareRoot maximum) ∧
  (∀ receipt, history[9]? = some receipt → ∃ root,
    ArcTanhValueAt history 8 = some root ∧ receipt.call = .divideInt root (JInt.lit .i64 4)) ∧
  (∀ receipt, history[10]? = some receipt → ∃ ax theta,
    ArcTanhValueAt history 5 = some ax ∧ ArcTanhValueAt history 9 = some theta ∧
    receipt.call = .greater ax theta)

/-- Every numeric iterator index is literal Int1 or Int2.  The iterator state
comes from the first result's current stored field2, and first coordinate has
already been read successfully before the second iterator runs. -/
def ArcTanhIterationAudit {E Ref A Tag V State : Type}
    (view : V → FieldDescriptor Ref V) (history : List (ArcTanhReceipt E Ref A Tag V State)) : Prop :=
  ∀ (index : Nat) (receipt : ArcTanhReceipt E Ref A Tag V State), history[index]? = some receipt →
    match receipt.call with
    | .indexedFirst iterable native => native = JInt.lit .i64 1 ∧ 1 ≤ index ∧
        ∃ previous, history[index - 1]? = some previous ∧
          previous.outcome = .ok iterable ∧ ArcTanhLabel previous.call = "reim"
    | .indexedNext iterable native state => native = JInt.lit .i64 2 ∧ 1 ≤ index ∧
        ∃ previous firstResult firstValue,
          history[index - 1]? = some previous ∧
          previous.call = .indexedFirst iterable (JInt.lit .i64 1) ∧
          previous.outcome = .ok firstResult ∧
          FieldStoredAt previous.afterHeap view firstResult .first firstValue ∧
          FieldStoredAt previous.afterHeap view firstResult .second state
    | _ => True

/-- The two selected abs arguments are extracted from actual result storage.
The same first-coordinate field origin controls the comparison after z *= beta.
This explicitly covers mutable alias changes made by either iterator call. -/
def ArcTanhCoordinates {E Ref A Tag V State : Type}
    (view : V → FieldDescriptor Ref V) (history : List (ArcTanhReceipt E Ref A Tag V State)) : Prop :=
  (∀ receipt, history[5]? = some receipt → ∃ first result x,
    history[3]? = some first ∧ first.outcome = .ok result ∧
    FieldStoredAt first.afterHeap view result .first x ∧ receipt.call = .abs x) ∧
  (∀ receipt, history[6]? = some receipt → ∃ second result y,
    history[4]? = some second ∧ second.outcome = .ok result ∧
    FieldStoredAt second.afterHeap view result .first y ∧ receipt.call = .abs y) ∧
  (∀ receipt, history[18]? = some receipt → ArcTanhLabel receipt.call = "equalInt" →
    ∃ first result x, history[16]? = some first ∧ first.outcome = .ok result ∧
      FieldStoredAt first.afterHeap view result .first x ∧ receipt.call = .equalInt x (JInt.lit .i64 1))

/-- Native constants and the stored original ay remain visible in the full
trace.  The literal-power call, sqrt(ay), and atan(ay/2) use the first ay even
after the second reim call has produced entirely different coordinates. -/
def ArcTanhLiteralAndOldAy {E Ref A Tag V State : Type}
    (history : List (ArcTanhReceipt E Ref A Tag V State)) : Prop :=
  (∀ (index : Nat) (receipt : ArcTanhReceipt E Ref A Tag V State), history[index]? = some receipt →
    match receipt.call with
    | .divideInt _ literal => literal = JInt.lit .i64 2 ∨ literal = JInt.lit .i64 4
    | .equalInt _ literal => literal = JInt.lit .i64 0 ∨ literal = JInt.lit .i64 1
    | .multiplyIntLeft literal _ => literal = JInt.lit .i64 2 ∨ literal = JInt.lit .i64 4
    | .subtractIntLeft literal _ => literal = JInt.lit .i64 1
    | .addIntLeft literal _ => literal = JInt.lit .i64 1
    | .muladdInt _ _ literal => literal = JInt.lit .i64 4
    | .oftypeFloat _ literal => literal = JuliaLean.Float.F64.inf false
    | .literalPowerTwo value => ArcTanhValueAt history 6 = some value
    | .atan value => 1 ≤ index ∧ ∃ previous ay,
        history[index - 1]? = some previous ∧ previous.outcome = .ok value ∧
        ArcTanhValueAt history 6 = some ay ∧
        previous.call = .divideInt ay (JInt.lit .i64 2)
    | _ => True) ∧
  (∀ receipt value, history[23]? = some receipt → receipt.call = .squareRoot value →
    ArcTanhValueAt history 6 = some value)

/-- The normal branch forwards the exact floated value into z *= beta,
then unpacks its actual result and uses beta as the left final multiplier.
The repeated 1-x operands of muladd are separate selected calls with the same
actual x; their possibly different returned values reach muladd unchanged. -/
def ArcTanhNormalDataflow {E Ref A Tag V State : Type}
    (history : List (ArcTanhReceipt E Ref A Tag V State)) : Prop :=
  (∀ receipt, history[14]? = some receipt → ArcTanhLabel receipt.call = "multiply" →
    ∃ floated beta, ArcTanhValueAt history 0 = some floated ∧
      ArcTanhValueAt history 13 = some beta ∧ receipt.call = .multiply floated beta) ∧
  (∀ receipt, history[15]? = some receipt → ArcTanhLabel receipt.call = "reim" →
    ∃ changed, ArcTanhValueAt history 14 = some changed ∧ receipt.call = .reim changed) ∧
  (∀ (index : Nat) (receipt : ArcTanhReceipt E Ref A Tag V State) first second ysq,
    history[index]? = some receipt → receipt.call = .muladd first second ysq →
      2 ≤ index ∧ ∃ left right x,
        history[index - 2]? = some left ∧ history[index - 1]? = some right ∧
        left.call = .subtractIntLeft (JInt.lit .i64 1) x ∧
        right.call = .subtractIntLeft (JInt.lit .i64 1) x ∧
        left.outcome = .ok first ∧ right.outcome = .ok second) ∧
  (∀ last, history.getLast? = some last → (∃ value, last.outcome = .ok value) → ArcTanhLabel last.call = "multiply" →
    1 ≤ history.length ∧ ∃ previous beta constructed,
      history[history.length - 2]? = some previous ∧
      ArcTanhLabel previous.call = "construct" ∧ previous.outcome = .ok constructed ∧
      ArcTanhValueAt history 13 = some beta ∧ last.call = .multiply beta constructed)

def ArcTanhStateChain {E Ref A Tag V State : Type}
    (heap finalHeap : FieldHeap Ref V) (state finalState : State) :
    List (ArcTanhReceipt E Ref A Tag V State) → Prop
  | [] => heap = finalHeap ∧ state = finalState
  | receipt :: rest => receipt.beforeHeap = heap ∧ receipt.beforeState = state ∧
      ArcTanhStateChain receipt.afterHeap finalHeap receipt.afterState finalState rest

def ArcTanhFailure {E Ref A Tag V State : Type}
    (receipt : ArcTanhReceipt E Ref A Tag V State) : Option (Error E) :=
  match receipt.outcome with | .error error => some error | .ok _ => none

def ArcTanhLocalError {E Ref A Tag V State : Type}
    (boolValue : V → Option Bool) (error : Error E)
    (receipt : ArcTanhReceipt E Ref A Tag V State) : Prop :=
  (error = .typeError "if" ∧ ArcTanhLabel receipt.call ∈ ["greater", "isnan", "isinf", "equalInt"] ∧
    ∃ value, receipt.outcome = .ok value ∧ boolValue value = none) ∨
  (ArcTanhLabel receipt.call ∈ ["indexedFirst", "indexedNext"] ∧ FieldLocalError error)

/-- Complete-domain source invariant for generic atanh.  Successful calls
follow a complete source path, return the actual last constructor/product,
and retain all heap/state changes.  Errors preserve the exact first selected
exception or the actual local primitive/Bool throw site.  Iteration values,
original ay, repeated calls and literal arguments have explicit provenance.
This finite source body cannot invent divergence if all selected callees
terminate.  No callee numerical, predicate, promotion or constructor law is
assumed.
Invariant: base/complex.jl:1048-1089. -/
def ArcTanhCompleteEffects : Prop :=
  ∀ (E Ref A Tag V State : Type)
      (ops : ArcTanhOps (FieldM E Ref V State) A Tag V)
      (view : V → FieldDescriptor Ref V) (tag : Tag) (original : Complex A)
      (heap : FieldHeap Ref V) (state : State),
    let observed := (arcTanhComplex (E := E) view (ArcTanhObservedOps ops) tag original).run heap (state, [])
    (match observed with
    | none => True
    | some ((outcome, finalHeap), (finalState, history)) =>
        ArcTanhStateChain heap finalHeap state finalState history ∧
        ArcTanhWordAudit outcome history ∧ ArcTanhOpening tag original history ∧
        ArcTanhIterationAudit view history ∧ ArcTanhCoordinates view history ∧
        ArcTanhLiteralAndOldAy history ∧ ArcTanhNormalDataflow history ∧
        match outcome with
        | .ok value => (∀ receipt ∈ history, ArcTanhFailure receipt = none) ∧
            ∃ last, history.getLast? = some last ∧
              ArcTanhLabel last.call ∈ ["construct", "multiply"] ∧ last.outcome = .ok value
        | .error error => ∃ earlier last, history = earlier ++ [last] ∧
            (∀ receipt ∈ earlier, ArcTanhFailure receipt = none) ∧
            (ArcTanhFailure last = some error ∨
              (ArcTanhFailure last = none ∧ ArcTanhLocalError ops.boolValue error last))) ∧
    (observed = none → ¬ (∀ call currentHeap currentState,
      ∃ result, (ops.selected call).run currentHeap currentState = some result))

/-- A native true first overflow comparison suppresses the second comparison
and the entire normal branch, even if their arbitrary selected targets would
mutate, throw, or diverge.  Only the original reim is evaluated, and successful
returns come directly from the exceptional constructor.
Invariant: base/complex.jl:1055-1068. -/
def ArcTanhOverflowShortCircuit : Prop :=
  ∀ (E Ref A Tag V State : Type)
      (ops : ArcTanhOps (FieldM E Ref V State) A Tag V)
      (view : V → FieldDescriptor Ref V) (tag : Tag) (original : Complex A)
      (heap : FieldHeap Ref V) (state : State),
    match (arcTanhComplex (E := E) view (ArcTanhObservedOps ops) tag original).run heap (state, []) with
    | none => True
    | some ((outcome, _), (_, history)) =>
        (∃ first value, history[10]? = some first ∧ first.outcome = .ok value ∧
          ops.boolValue value = some true) →
        (∀ (index : Nat) (receipt : ArcTanhReceipt E Ref A Tag V State),
          history[index]? = some receipt →
          (ArcTanhLabel receipt.call = "greater" → index = 10) ∧
          (ArcTanhLabel receipt.call = "reim" → index = 2) ∧
          ArcTanhLabel receipt.call ∉ ["one", "literalPowerTwo", "equalInt", "multiply"]) ∧
        (∀ value, outcome = .ok value → ∃ last,
          history.getLast? = some last ∧ ArcTanhLabel last.call = "construct" ∧ last.outcome = .ok value)

def ArcCoshCompleteEffectsReasonable : Prop := ArcCoshCompleteEffects

theorem ArcCoshCompleteEffectsReasonable_weaken :
    ArcCoshCompleteEffects → ArcCoshCompleteEffectsReasonable := by
  intro h
  apply h

def ArcSineCompleteEffectsReasonable : Prop := ArcSineCompleteEffects

theorem ArcSineCompleteEffectsReasonable_weaken :
    ArcSineCompleteEffects → ArcSineCompleteEffectsReasonable := by
  intro h
  apply h

def AcosCompleteAuditReasonable : Prop := AcosCompleteAudit

theorem AcosCompleteAuditReasonable_weaken : AcosCompleteAudit → AcosCompleteAuditReasonable := by
  intro h
  apply h

def ArcTanhCompleteEffectsReasonable : Prop := ArcTanhCompleteEffects

theorem ArcTanhCompleteEffectsReasonable_weaken :
    ArcTanhCompleteEffects → ArcTanhCompleteEffectsReasonable := by
  intro h
  apply h

def ArcTanhOverflowShortCircuitReasonable : Prop := ArcTanhOverflowShortCircuit

theorem ArcTanhOverflowShortCircuitReasonable_weaken :
    ArcTanhOverflowShortCircuit → ArcTanhOverflowShortCircuitReasonable := by
  intro h
  apply h


private theorem nov21FieldBindRun {E Ref V S A B : Type}
    (action : FieldM E Ref V S A) (next : A → FieldM E Ref V S B)
    (heap : FieldHeap Ref V) (state : S) :
    (action >>= next).run heap state =
      match action.run heap state with
      | none => none
      | some ((.error error, afterHeap), afterState) =>
          some ((.error error, afterHeap), afterState)
      | some ((.ok value, afterHeap), afterState) =>
          (next value).run afterHeap afterState := by
  cases h : action heap state with
  | none => simp [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run,
      StateT.bind, Option.bind, h]
  | some result =>
    obtain ⟨⟨outcome, afterHeap⟩, afterState⟩ := result
    cases outcome <;> simp [bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
      ExceptT.run, StateT.bind, StateT.pure, Option.bind, h]

theorem nov21FieldBindAssocRun {E Ref V S A B C : Type}
    (action : FieldM E Ref V S A) (next : A → FieldM E Ref V S B)
    (last : B → FieldM E Ref V S C) (heap : FieldHeap Ref V) (state : S) :
    ((action >>= next) >>= last).run heap state =
      (action >>= fun value => next value >>= last).run heap state := by
  cases h : action.run heap state with
  | none => simp [nov21FieldBindRun, h]
  | some result =>
      obtain ⟨⟨outcome, afterHeap⟩, afterState⟩ := result
      cases outcome <;> simp [nov21FieldBindRun, h]

theorem nov21FieldPureBindRun {E Ref V S A B : Type}
    (value : A) (next : A → FieldM E Ref V S B)
    (heap : FieldHeap Ref V) (state : S) :
    ((pure value : FieldM E Ref V S A) >>= next).run heap state =
      (next value).run heap state := rfl

theorem nov21FieldIteRun {E Ref V S A : Type}
    (condition : Prop) [Decidable condition]
    (yes no : FieldM E Ref V S A) (heap : FieldHeap Ref V) (state : S) :
    (if condition then yes else no).run heap state =
      if condition then yes.run heap state else no.run heap state := by
  by_cases h : condition <;> simp [h]

private theorem nov21FieldNativeReadCases {E Ref V S : Type}
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex)
    (heap : FieldHeap Ref V) (state : S) :
    ((getfieldFixed (m := FieldM E Ref V S) (E := E) view value index).run heap state =
      some ((.error (.typeError "getglobal"), heap), state)) ∨
    ((getfieldFixed (m := FieldM E Ref V S) (E := E) view value index).run heap state =
      some ((.error (.jl .boundsError), heap), state)) ∨
    ((getfieldFixed (m := FieldM E Ref V S) (E := E) view value index).run heap state =
      some ((.error .undefRefError, heap), state)) ∨
    (∃ actual,
      (getfieldFixed (m := FieldM E Ref V S) (E := E) view value index).run heap state =
        some ((.ok actual, heap), state)) := by
  have hp (a : FieldStorage V) :
      (pure a : FieldM E Ref V S (FieldStorage V)).run heap state = some ((.ok a, heap), state) := rfl
  have hg : (getThe (FieldHeap Ref V) : FieldM E Ref V S (FieldHeap Ref V)).run heap state =
      some ((.ok heap, heap), state) := rfl
  cases hv : view value with
  | moduleValue => left; simp only [getfieldFixed, hv]; rfl
  | immutableValue storage =>
      cases index <;> simp only [getfieldFixed, hv, nov21FieldBindRun, hp] <;>
        split <;> first
        | right; left; rfl
        | right; right; left; rfl
        | exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
  | mutableValue ref =>
      cases index <;> simp only [getfieldFixed, hv, nov21FieldBindRun, hg, hp] <;>
        split <;> first
        | right; left; rfl
        | right; right; left; rfl
        | exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))

private def arcFieldIndex : FieldIndex → Nat
  | .first => 0
  | .second => 1

private theorem nov21FieldNativeReadBindRun {E Ref V S A : Type}
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex)
    (next : V → FieldM E Ref V S A) (heap : FieldHeap Ref V) (state : S) :
    (getfieldFixed (E := E) view value index >>= next).run heap state =
      match view value with
      | .moduleValue => some ((.error (.typeError "getglobal"), heap), state)
      | .immutableValue storage =>
          match storage.slots[arcFieldIndex index]? with
          | none => some ((.error (.jl .boundsError), heap), state)
          | some .nullReference => some ((.error .undefRefError, heap), state)
          | some (.value actual) => (next actual).run heap state
      | .mutableValue ref =>
          match (heap.objects ref).slots[arcFieldIndex index]? with
          | none => some ((.error (.jl .boundsError), heap), state)
          | some .nullReference => some ((.error .undefRefError, heap), state)
          | some (.value actual) => (next actual).run heap state := by
  rw [nov21FieldBindRun]
  cases hv : view value with
  | moduleValue => simp only [getfieldFixed, hv]; rfl
  | immutableValue storage =>
      cases index <;> simp only [getfieldFixed, hv, arcFieldIndex, nov21FieldPureBindRun]
      · cases hs : storage.slots[0]? with
        | none => simp only [hs]; rfl
        | some slot => cases slot <;> simp only [hs] <;> rfl
      · cases hs : storage.slots[1]? with
        | none => simp only [hs]; rfl
        | some slot => cases slot <;> simp only [hs] <;> rfl
  | mutableValue ref =>
      have hg : (getThe (FieldHeap Ref V) : FieldM E Ref V S (FieldHeap Ref V)).run heap state =
        some ((.ok heap, heap), state) := rfl
      have hp (a : FieldStorage V) :
          (pure a : FieldM E Ref V S (FieldStorage V)).run heap state = some ((.ok a, heap), state) := rfl
      cases index <;> simp only [getfieldFixed, hv, arcFieldIndex, nov21FieldBindRun, hg,
        nov21FieldPureBindRun, hp]
      · cases hs : (heap.objects ref).slots[0]? with
        | none => simp only [hs]; rfl
        | some slot => cases slot <;> simp only [hs] <;> rfl
      · cases hs : (heap.objects ref).slots[1]? with
        | none => simp only [hs]; rfl
        | some slot => cases slot <;> simp only [hs] <;> rfl

theorem nov21ArcTanhCallRun {E Ref A Tag V S : Type}
    (ops : ArcTanhOps (FieldM E Ref V S) A Tag V) (call : ArcTanhCall A Tag V)
    (heap : FieldHeap Ref V) (state : S) (history : List (ArcTanhReceipt E Ref A Tag V S)) :
    ((ArcTanhObservedOps ops).selected call).run heap (state, history) =
      match (ops.selected call).run heap state with
      | none => none
      | some ((outcome, afterHeap), afterState) =>
          some ((outcome, afterHeap),
            (afterState, history ++ [⟨call, outcome, heap, afterHeap, state, afterState⟩])) := rfl

theorem nov21ArcTanhCallBindRun {E Ref A Tag V S B : Type}
    (ops : ArcTanhOps (FieldM E Ref V S) A Tag V) (call : ArcTanhCall A Tag V)
    (next : V → FieldM E Ref V (S × List (ArcTanhReceipt E Ref A Tag V S)) B)
    (heap : FieldHeap Ref V) (state : S) (history : List (ArcTanhReceipt E Ref A Tag V S)) :
    ((ArcTanhObservedOps ops).selected call >>= next).run heap (state, history) =
      match (ops.selected call).run heap state with
      | none => none
      | some ((.error error, afterHeap), afterState) =>
          some ((.error error, afterHeap),
            (afterState, history ++ [⟨call, .error error, heap, afterHeap, state, afterState⟩]))
      | some ((.ok value, afterHeap), afterState) =>
          (next value).run afterHeap
            (afterState, history ++ [⟨call, .ok value, heap, afterHeap, state, afterState⟩]) := by
  rw [nov21FieldBindRun]
  cases h : (ops.selected call).run heap state with
  | none => simp [nov21ArcTanhCallRun, h]
  | some result =>
      obtain ⟨⟨outcome, afterHeap⟩, afterState⟩ := result
      cases outcome <;> simp [nov21ArcTanhCallRun, h]

theorem nov21ArcTanhConditionBindRun {E Ref A Tag V S B : Type}
    (ops : ArcTanhOps (FieldM E Ref V S) A Tag V) (value : V)
    (next : Bool → FieldM E Ref V (S × List (ArcTanhReceipt E Ref A Tag V S)) B)
    (heap : FieldHeap Ref V) (state : S) (history : List (ArcTanhReceipt E Ref A Tag V S)) :
    (arcTanhCondition (E := E) (ArcTanhObservedOps ops) value >>= next).run heap (state, history) =
      match ops.boolValue value with
      | none => some ((.error (.typeError "if"), heap), (state, history))
      | some boolean => (next boolean).run heap (state, history) := by
  cases h : ops.boolValue value <;>
    simp only [arcTanhCondition, ArcTanhObservedOps, h] <;> rfl

private def nov21ArcTanhPrefixSafe {E Ref A Tag V S B : Type}
    (beforeLog : List (ArcTanhReceipt E Ref A Tag V S))
    (action : FieldM E Ref V (S × List (ArcTanhReceipt E Ref A Tag V S)) B) : Prop :=
  ∀ heap state history outcome afterHeap afterState afterHistory,
    action.run heap (state, history) = some ((outcome, afterHeap), (afterState, afterHistory)) →
    (∃ suffix, history = beforeLog ++ suffix) →
    ∃ suffix, afterHistory = beforeLog ++ suffix

private theorem nov21ArcTanhPrefixPure {E Ref A Tag V S B : Type}
    (beforeLog : List (ArcTanhReceipt E Ref A Tag V S)) (value : B) :
    nov21ArcTanhPrefixSafe beforeLog (pure value) := by
  intro heap state history outcome afterHeap afterState afterHistory hrun hp
  change some ((.ok value, heap), (state, history)) =
    some ((outcome, afterHeap), (afterState, afterHistory)) at hrun
  cases hrun
  exact hp

private theorem nov21ArcTanhPrefixThrow {E Ref A Tag V S B : Type}
    (beforeLog : List (ArcTanhReceipt E Ref A Tag V S)) (error : Error E) :
    nov21ArcTanhPrefixSafe (B := B) beforeLog (throwThe (Error E) error) := by
  intro heap state history outcome afterHeap afterState afterHistory hrun hp
  change some ((.error error, heap), (state, history)) =
    some ((outcome, afterHeap), (afterState, afterHistory)) at hrun
  cases hrun
  exact hp

private theorem nov21ArcTanhPrefixBind {E Ref A Tag V S B C : Type}
    (beforeLog : List (ArcTanhReceipt E Ref A Tag V S))
    (action : FieldM E Ref V (S × List (ArcTanhReceipt E Ref A Tag V S)) B)
    (next : B → FieldM E Ref V (S × List (ArcTanhReceipt E Ref A Tag V S)) C)
    (ha : nov21ArcTanhPrefixSafe beforeLog action)
    (hn : ∀ value, nov21ArcTanhPrefixSafe beforeLog (next value)) :
    nov21ArcTanhPrefixSafe beforeLog (action >>= next) := by
  intro heap state history outcome afterHeap afterState afterHistory hrun hp
  cases hfirst : action.run heap (state, history) with
  | none => simp [nov21FieldBindRun, hfirst] at hrun
  | some result =>
      obtain ⟨⟨firstOutcome, firstHeap⟩, ⟨firstState, firstHistory⟩⟩ := result
      cases firstOutcome with
      | error error =>
          simp only [nov21FieldBindRun, hfirst] at hrun
          have hs := ha heap state history (.error error) firstHeap firstState firstHistory hfirst hp
          cases hrun
          exact hs
      | ok value =>
          simp only [nov21FieldBindRun, hfirst] at hrun
          exact hn value firstHeap firstState firstHistory outcome afterHeap afterState afterHistory
            hrun (ha heap state history (.ok value) firstHeap firstState firstHistory hfirst hp)

private theorem nov21ArcTanhPrefixSelected {E Ref A Tag V S : Type}
    (beforeLog : List (ArcTanhReceipt E Ref A Tag V S))
    (ops : ArcTanhOps (FieldM E Ref V S) A Tag V) (call : ArcTanhCall A Tag V) :
    nov21ArcTanhPrefixSafe beforeLog ((ArcTanhObservedOps ops).selected call) := by
  intro heap state history outcome afterHeap afterState afterHistory hrun hp
  rw [nov21ArcTanhCallRun] at hrun
  cases hcall : (ops.selected call).run heap state with
  | none => simp [hcall] at hrun
  | some result =>
      obtain ⟨⟨selectedOutcome, selectedHeap⟩, selectedState⟩ := result
      simp only [hcall] at hrun
      obtain ⟨suffix, hs⟩ := hp
      have hh : history ++ [⟨call, selectedOutcome, heap, selectedHeap, state, selectedState⟩] =
          beforeLog ++ (suffix ++ [⟨call, selectedOutcome, heap, selectedHeap, state, selectedState⟩]) := by
        rw [hs, List.append_assoc]
      cases hrun
      exact ⟨_, hh⟩

private theorem nov21ArcTanhPrefixRead {E Ref A Tag V S : Type}
    (beforeLog : List (ArcTanhReceipt E Ref A Tag V S))
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex) :
    nov21ArcTanhPrefixSafe beforeLog (getfieldFixed (E := E) view value index) := by
  intro heap state history outcome afterHeap afterState afterHistory hrun hp
  rcases nov21FieldNativeReadCases (E := E) view value index heap (state, history) with
    h | h | h | ⟨actual, h⟩
  all_goals
    rw [h] at hrun
    cases hrun
    exact hp

private theorem nov21ArcTanhPrefixCondition {E Ref A Tag V S : Type}
    (beforeLog : List (ArcTanhReceipt E Ref A Tag V S))
    (ops : ArcTanhOps (FieldM E Ref V S) A Tag V) (value : V) :
    nov21ArcTanhPrefixSafe beforeLog (arcTanhCondition (E := E) (ArcTanhObservedOps ops) value) := by
  unfold arcTanhCondition
  dsimp only [ArcTanhObservedOps]
  cases ops.boolValue value
  · exact nov21ArcTanhPrefixThrow beforeLog (.typeError "if")
  · exact nov21ArcTanhPrefixPure beforeLog _

private theorem nov21ArcTanhPrefixIte {E Ref A Tag V S B : Type}
    (beforeLog : List (ArcTanhReceipt E Ref A Tag V S))
    (condition : Prop) [Decidable condition]
    (yes no : FieldM E Ref V (S × List (ArcTanhReceipt E Ref A Tag V S)) B)
    (hy : nov21ArcTanhPrefixSafe beforeLog yes)
    (hn : nov21ArcTanhPrefixSafe beforeLog no) :
    nov21ArcTanhPrefixSafe beforeLog (if condition then yes else no) := by
  split
  · exact hy
  · exact hn

local macro "nov21_preserve_arc_history" : tactic => `(tactic|
  (repeat' first
    | apply nov21ArcTanhPrefixSelected
    | apply nov21ArcTanhPrefixRead
    | apply nov21ArcTanhPrefixCondition
    | apply nov21ArcTanhPrefixPure
    | apply nov21ArcTanhPrefixThrow
    | apply nov21ArcTanhPrefixBind
    | apply nov21ArcTanhPrefixIte
    | (intro)
    | (split)))

local macro "nov21_arc_opening_steps" : tactic => `(tactic|
  (dsimp only [destructureTwo]
   repeat' (first
     | rw [nov21FieldBindAssocRun]
     | rw [nov21FieldPureBindRun]
     | (rw [nov21ArcTanhCallBindRun]; split)
     | (rw [nov21ArcTanhCallRun]; split)
     | rw [nov21FieldNativeReadBindRun]
     | split)))

private def nov21ArcTanhShortCheck {E Ref A Tag V S : Type}
    (decode : V → Option Bool)
    (observed : Option ((Except (Error E) V × FieldHeap Ref V) ×
      (S × List (ArcTanhReceipt E Ref A Tag V S)))) : Prop :=
  match observed with
  | none => True
  | some ((outcome, _), (_, history)) =>
      (∃ first value, history[10]? = some first ∧ first.outcome = .ok value ∧
        decode value = some true) →
      (∀ (index : Nat) (receipt : ArcTanhReceipt E Ref A Tag V S),
        history[index]? = some receipt →
        (ArcTanhLabel receipt.call = "greater" → index = 10) ∧
        (ArcTanhLabel receipt.call = "reim" → index = 2) ∧
        ArcTanhLabel receipt.call ∉ ["one", "literalPowerTwo", "equalInt", "multiply"]) ∧
      (∀ value, outcome = .ok value → ∃ last,
        history.getLast? = some last ∧ ArcTanhLabel last.call = "construct" ∧ last.outcome = .ok value)

private theorem nov21GetElemAppendSome {A : Type} (xs ys : List A)
    (index : Nat) (value : A) (h : xs[index]? = some value) :
    (xs ++ ys)[index]? = some value := by
  induction xs generalizing index with
  | nil => simp at h
  | cons head tail ih =>
      cases index with
      | zero => simpa using h
      | succ index => simpa using ih index (by simpa using h)

private theorem nov21ArcTanhFalsePrefix {E Ref A Tag V S : Type}
    (decode : V → Option Bool)
    (beforeLog : List (ArcTanhReceipt E Ref A Tag V S))
    (first : ArcTanhReceipt E Ref A Tag V S) (value : V)
    (action : FieldM E Ref V (S × List (ArcTanhReceipt E Ref A Tag V S)) V)
    (heap : FieldHeap Ref V) (state : S)
    (hsafe : nov21ArcTanhPrefixSafe beforeLog action)
    (hfirst : beforeLog[10]? = some first) (hvalue : first.outcome = .ok value)
    (hnot : decode value ≠ some true) :
    nov21ArcTanhShortCheck decode (action.run heap (state, beforeLog)) := by
  cases hrun : action.run heap (state, beforeLog) with
  | none => trivial
  | some result =>
      obtain ⟨⟨outcome, afterHeap⟩, ⟨afterState, afterHistory⟩⟩ := result
      obtain ⟨suffix, hsuffix⟩ := hsafe heap state beforeLog outcome afterHeap afterState afterHistory
        hrun ⟨[], by simp⟩
      have hindex : afterHistory[10]? = some first := by
        rw [hsuffix]
        exact nov21GetElemAppendSome beforeLog suffix 10 first hfirst
      change (∃ other otherValue, afterHistory[10]? = some other ∧
          other.outcome = .ok otherValue ∧ decode otherValue = some true) → _
      intro hantecedent
      rcases hantecedent with ⟨other, otherValue, hother, hotherValue, hdecode⟩
      have heq : first = other := Option.some.inj (hindex.symm.trans hother)
      subst other
      have hv : value = otherValue := Except.ok.inj (hvalue.symm.trans hotherValue)
      subst otherValue
      exact False.elim (hnot hdecode)

local macro "nov21_arc_exceptional_steps" : tactic => `(tactic|
  (repeat' (first
    | rw [nov21FieldBindAssocRun]
    | rw [nov21FieldPureBindRun]
    | (rw [nov21ArcTanhCallBindRun]; split)
    | (rw [nov21ArcTanhCallRun]; split)
    | (rw [nov21ArcTanhConditionBindRun]; split)
    | (rw [nov21FieldIteRun]; split))))

theorem arcIndexCons {A : Type} (head : A) (tail : List A) (P : Nat → A → Prop) :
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

theorem arcIndexNil {A : Type} (P : Nat → A → Prop) :
    (∀ i a, ([] : List A)[i]? = some a → P i a) ↔ True := by
  simp

local macro "nov21_finish_arc_short" : tactic => `(tactic|
  (first
   | (solve | simp [nov21ArcTanhShortCheck])
   | (simp only [nov21ArcTanhShortCheck]
      intro hfirst
      constructor
      · simp [arcIndexCons, arcIndexNil, ArcTanhLabel]
      · intro value hvalue
        simp_all [ArcTanhLabel])))

theorem ArcTanhOverflowShortCircuitReasonable_proven :
    ArcTanhOverflowShortCircuitReasonable := by
  intro E Ref A Tag V State ops view tag original heap state
  change nov21ArcTanhShortCheck ops.boolValue
    ((arcTanhComplex (E := E) view (ArcTanhObservedOps ops) tag original).run heap (state, []))
  unfold arcTanhComplex
  nov21_arc_opening_steps
  all_goals try (solve | simp [nov21ArcTanhShortCheck])
  all_goals
    rw [nov21ArcTanhConditionBindRun]
    split
    · simp_all [nov21ArcTanhShortCheck]
    · rename_i boolean hdecode
      cases boolean
      · simp only [Bool.false_eq_true, ite_false, nov21FieldPureBindRun]
        apply nov21ArcTanhFalsePrefix
        · nov21_preserve_arc_history
        · rfl
        · rfl
        · simp_all
      · simp only [eq_self, ite_true, nov21FieldPureBindRun]
        nov21_arc_exceptional_steps
        all_goals try (rename (Except (Error E) V) => returned; cases returned)
        all_goals nov21_finish_arc_short

theorem ArcTanhOverflowShortCircuit_proven : ArcTanhOverflowShortCircuit :=
  ArcTanhOverflowShortCircuitReasonable_proven

open JuliaLean.Float

private theorem acoshObserveRun {E Ref A V S : Type}
    (ops : ArcCoshOps (FieldM E Ref V S) A V) (call : ArcCoshCall A V)
    (heap : FieldHeap Ref V) (state : S) (history : List (ArcCoshReceipt E Ref A V S)) :
    ((arcCoshObservedOps ops).selected call).run heap (state, history) =
      match (ops.selected call).run heap state with
      | none => none
      | some ((.error error, afterHeap), afterState) =>
          some ((.error error, afterHeap), (afterState,
            history ++ [⟨call, .error error, (heap, state), (afterHeap, afterState)⟩]))
      | some ((.ok value, afterHeap), afterState) =>
          some ((.ok value, afterHeap), (afterState,
            history ++ [⟨call, .ok value, (heap, state), (afterHeap, afterState)⟩])) := by
  change (match (ops.selected call).run heap state with
    | none => none
    | some ((outcome, afterHeap), afterState) =>
        some ((outcome, afterHeap), (afterState,
          history ++ [(⟨call, outcome, (heap, state), (afterHeap, afterState)⟩ :
            ArcCoshReceipt E Ref A V S)]))) = _
  cases h : (ops.selected call).run heap state with
  | none => rfl
  | some result =>
      obtain ⟨⟨outcome, afterHeap⟩, afterState⟩ := result
      cases outcome <;> rfl

private theorem acoshObserveBindRun {E Ref A V S B : Type}
    (ops : ArcCoshOps (FieldM E Ref V S) A V) (call : ArcCoshCall A V)
    (next : V → FieldM E Ref V (ArcCoshWorld E Ref A V S) B)
    (heap : FieldHeap Ref V) (state : S) (history : List (ArcCoshReceipt E Ref A V S)) :
    ((arcCoshObservedOps ops).selected call >>= next).run heap (state, history) =
      match (ops.selected call).run heap state with
      | none => none
      | some ((.error error, afterHeap), afterState) =>
          some ((.error error, afterHeap), (afterState,
            history ++ [⟨call, .error error, (heap, state), (afterHeap, afterState)⟩]))
      | some ((.ok value, afterHeap), afterState) =>
          (next value).run afterHeap (afterState,
            history ++ [⟨call, .ok value, (heap, state), (afterHeap, afterState)⟩]) := by
  rw [nov21FieldBindRun]
  cases h : (ops.selected call).run heap state with
  | none => simp only [acoshObserveRun, h]
  | some result =>
    obtain ⟨⟨outcome, afterHeap⟩, afterState⟩ := result
    cases outcome <;> simp only [acoshObserveRun, h]

private theorem acoshConditionBindRun {E Ref A V S B : Type}
    (ops : ArcCoshOps (FieldM E Ref V S) A V) (value : V)
    (next : Bool → FieldM E Ref V (ArcCoshWorld E Ref A V S) B)
    (heap : FieldHeap Ref V) (state : S) (history : List (ArcCoshReceipt E Ref A V S)) :
    (arcCoshCondition (E := E) (arcCoshObservedOps ops) value >>= next).run heap (state, history) =
      match ops.boolValue value with
      | none => some ((.error (.typeError "if"), heap), (state, history))
      | some false => (next false).run heap (state, history)
      | some true => (next true).run heap (state, history) := by
  cases h : ops.boolValue value with
  | none => simp only [arcCoshCondition, arcCoshObservedOps, h] <;> rfl
  | some truth => cases truth <;> simp only [arcCoshCondition, arcCoshObservedOps, h] <;> rfl

private def acoshSlotResult {E V : Type} : Option (FieldSlot V) → Except (Error E) V
  | none => .error (.jl .boundsError)
  | some .nullReference => .error .undefRefError
  | some (.value value) => .ok value

private def acoshFieldResult {E Ref V : Type} (heap : FieldHeap Ref V)
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex) : Except (Error E) V :=
  match view value with
  | .moduleValue => .error (.typeError "getglobal")
  | .immutableValue storage => acoshSlotResult storage.slots[arcFieldIndex index]?
  | .mutableValue ref => acoshSlotResult (heap.objects ref).slots[arcFieldIndex index]?

theorem acoshFieldResultError {E Ref V : Type} (heap : FieldHeap Ref V)
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex) (error : Error E)
    (h : acoshFieldResult heap view value index = .error error) : FieldLocalError error := by
  unfold acoshFieldResult at h
  split at h
  · cases h; simp [FieldLocalError]
  all_goals
    unfold acoshSlotResult at h
    split at h
    · cases h; simp [FieldLocalError]
    · cases h; simp [FieldLocalError]
    · cases h

theorem acoshFieldResultStored {E Ref V : Type} (heap : FieldHeap Ref V)
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex) (actual : V)
    (h : acoshFieldResult (E := E) heap view value index = .ok actual) :
    FieldStoredAt heap view value index actual := by
  cases hv : view value with
  | moduleValue => simp [acoshFieldResult, hv] at h
  | immutableValue storage =>
      have hs : storage.slots[arcFieldIndex index]? = some (.value actual) := by
        simp only [acoshFieldResult, hv] at h
        cases hd : storage.slots[arcFieldIndex index]? with
        | none => simp [acoshSlotResult, hd] at h
        | some slot => cases slot <;> simp_all [acoshSlotResult]
      exact Or.inl ⟨storage, hv, by cases index <;> exact hs⟩
  | mutableValue ref =>
      have hs : (heap.objects ref).slots[arcFieldIndex index]? = some (.value actual) := by
        simp only [acoshFieldResult, hv] at h
        cases hd : (heap.objects ref).slots[arcFieldIndex index]? with
        | none => simp [acoshSlotResult, hd] at h
        | some slot => cases slot <;> simp_all [acoshSlotResult]
      exact Or.inr ⟨ref, hv, by cases index <;> exact hs⟩

theorem acoshFieldResultBind {E Ref V S A : Type}
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex)
    (next : V → FieldM E Ref V S A) (heap : FieldHeap Ref V) (state : S) :
    (getfieldFixed (E := E) view value index >>= next).run heap state =
      match acoshFieldResult (E := E) heap view value index with
      | .error error => some ((.error error, heap), state)
      | .ok actual => (next actual).run heap state := by
  rw [nov21FieldNativeReadBindRun]
  unfold acoshFieldResult
  split
  · rfl
  all_goals
    unfold acoshSlotResult
    split <;> rfl

private theorem acoshIdentity {V : Type} (decode : V → Option F64)
    (value : V) (literal : F64) :
    identicalFloat64 decode value literal = decide (decode value = some literal) := by
  cases h : decode value with
  | none => simp [identicalFloat64, h]
  | some actual =>
      simp [identicalFloat64, h, F64.toBits, UInt64.toNat_inj, BitVec.toNat_inj]

private theorem acoshInfLabel {A V : Type} (value : V) :
    ArcCoshBaseLabel (A := A) (.oftypeFloat value (F64.inf false)) = "oftype:Inf" := rfl

private theorem acoshNaNLabel {A V : Type} (value : V) :
    ArcCoshBaseLabel (A := A) (.oftypeFloat value F64.nan) = "oftype:NaN" := rfl

private theorem acoshNegativePiLabel {A V : Type} (value : V) :
    ArcCoshBaseLabel (A := A) (.oftypeFloat value arcCoshNegativePi) = "oftype:-Pi" := rfl

private theorem acoshLiteralFacts :
    arcCoshNegativePi.toNat = 0xc00921fb54442d18 ∧
    arcCoshNegativePi ≠ F64.inf false ∧ F64.nan ≠ F64.inf false ∧
    (F64.inf false).toNat ≠ 0xc00921fb54442d18 ∧
    F64.nan.toNat ≠ 0xc00921fb54442d18 ∧ arcCoshNegativePi ≠ F64.nan := by decide

private theorem acoshDecode {E Ref A V S : Type}
    (ops : ArcCoshOps (FieldM E Ref V S) A V) :
    (arcCoshObservedOps ops).asFloat64 = ops.asFloat64 := rfl

theorem arcFieldIteBindRun {E Ref V S A B : Type}
    (condition : Prop) [Decidable condition]
    (yes no : FieldM E Ref V S A) (next : A → FieldM E Ref V S B)
    (heap : FieldHeap Ref V) (state : S) :
    ((if condition then yes else no) >>= next).run heap state =
      if condition then (yes >>= next).run heap state else (no >>= next).run heap state := by
  by_cases h : condition <;> simp only [h, ite_true, ite_false]

local macro "acosh_steps" : tactic => `(tactic|
  (unfold arcCoshComplex
   dsimp only [destructureTwo]
   have hnegInf : F64.neg (F64.inf false) = F64.inf true := by decide
   have hnegZero : F64.neg (F64.zero false) = F64.zero true := by decide
   simp only [acoshDecode, hnegInf, hnegZero, acoshIdentity, decide_eq_true_eq]
   repeat' first
   | contradiction
   | rw [nov21FieldBindAssocRun]
   | rw [nov21FieldPureBindRun]
   | (rw [acoshObserveBindRun]; split)
   | (rw [acoshObserveRun]; split)
   | (rw [acoshConditionBindRun]; split <;>
       try simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false])
   | (rw [acoshFieldResultBind]; split)
   | (rw [arcFieldIteBindRun]; split)
   | (rw [nov21FieldIteRun]; split)
   | split))

private def acoshReceipts {E Ref A V S : Type}
    (z : Complex A) (initial : FieldHeap Ref V × S)
    (observed : Option ((Except (Error E) V × FieldHeap Ref V) × ArcCoshWorld E Ref A V S)) : Prop :=
  match observed with
  | none => True
  | some ((_, finalHeap), (finalState, history)) =>
      ArcCoshStateChain initial (finalHeap, finalState) history ∧ ArcCoshArguments z history

private theorem acoshReceipts_correct {E Ref A V S : Type}
    (view : V → FieldDescriptor Ref V) (ops : ArcCoshOps (FieldM E Ref V S) A V)
    (z : Complex A) (heap : FieldHeap Ref V) (state : S) :
    acoshReceipts z (heap, state)
      ((arcCoshComplex (E := E) view (arcCoshObservedOps ops) z).run heap (state, [])) := by
  acosh_steps
  all_goals try simp only [Bool.false_eq_true, Bool.true_eq_false] at *
  all_goals simp [acoshReceipts, ArcCoshStateChain, ArcCoshArguments, List.mem_cons]

private def acoshWords : List (List String) :=
  let opening := ["reim", "iterate1", "iterate2"]
  let numerical := ["subtractInt", "conj", "sqrt", "addInt", "sqrt", "multiply",
    "real", "asinh", "subtractInt", "sqrt", "imag", "addInt", "sqrt", "real",
    "atan", "multiplyNative"]
  ([["nan:T"], ["nan:F", "nan:T"]].flatMap fun nan =>
    [["inf:T", "oftype:Inf", "oftype:NaN", "construct"],
     ["inf:F", "inf:T", "oftype:Inf", "oftype:NaN", "construct"],
     ["inf:F", "inf:F", "oftype:NaN", "oftype:NaN", "construct"]].map fun tail =>
       opening ++ nan ++ tail) ++
  [opening ++ ["nan:F", "nan:F", "equal:T", "oftype:Inf", "oftype:-Pi", "construct"]] ++
  (["equal:T", "equal:F"].flatMap fun equality =>
    [["inf:F", "construct"], ["inf:T", "inf:F", "construct"],
     ["inf:T", "inf:T", "pi", "divideInt", "sign", "sign", "multiplyThree", "subtract", "construct"]].map
      fun tail => opening ++ ["nan:F", "nan:F", equality] ++ numerical ++ tail)

private theorem acoshWordValid (word : List String) (h : word ∈ acoshWords) :
    ArcCoshCompleteWord word := by
  simp only [acoshWords, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals first
  | (left; refine ⟨["nan:T"], ["inf:T"], Or.inl rfl, Or.inl ⟨Or.inl rfl, h⟩⟩)
  | (left; refine ⟨["nan:T"], ["inf:F", "inf:T"], Or.inl rfl, Or.inl ⟨Or.inr rfl, h⟩⟩)
  | (left; refine ⟨["nan:T"], ["inf:F", "inf:F"], Or.inl rfl, Or.inr ⟨rfl, h⟩⟩)
  | (left; refine ⟨["nan:F", "nan:T"], ["inf:T"], Or.inr rfl, Or.inl ⟨Or.inl rfl, h⟩⟩)
  | (left; refine ⟨["nan:F", "nan:T"], ["inf:F", "inf:T"], Or.inr rfl, Or.inl ⟨Or.inr rfl, h⟩⟩)
  | (left; refine ⟨["nan:F", "nan:T"], ["inf:F", "inf:F"], Or.inr rfl, Or.inr ⟨rfl, h⟩⟩)
  | exact Or.inr (Or.inl h)
  | exact Or.inr (Or.inr ⟨"equal:T", _, Or.inl rfl, Or.inl rfl, h⟩)
  | exact Or.inr (Or.inr ⟨"equal:T", _, Or.inl rfl, Or.inr (Or.inl rfl), h⟩)
  | exact Or.inr (Or.inr ⟨"equal:T", _, Or.inl rfl, Or.inr (Or.inr rfl), h⟩)
  | exact Or.inr (Or.inr ⟨"equal:F", _, Or.inr rfl, Or.inl rfl, h⟩)
  | exact Or.inr (Or.inr ⟨"equal:F", _, Or.inr rfl, Or.inr (Or.inl rfl), h⟩)
  | exact Or.inr (Or.inr ⟨"equal:F", _, Or.inr rfl, Or.inr (Or.inr rfl), h⟩)

private theorem acoshWordPrefix (labels : List String)
    (found : acoshWords.any (fun word => decide (labels = (word.map ArcSineEraseTest).take labels.length)) = true) :
    ∃ complete suffix, ArcCoshCompleteWord complete ∧
      labels ++ suffix = complete.map ArcSineEraseTest := by
  obtain ⟨word, member, hword⟩ := List.any_eq_true.mp found
  let complete := word.map ArcSineEraseTest
  refine ⟨word, complete.drop labels.length, acoshWordValid word member, ?_⟩
  calc
    labels ++ complete.drop labels.length =
        complete.take labels.length ++ complete.drop labels.length :=
      congrArg (· ++ complete.drop labels.length) (of_decide_eq_true hword)
    _ = complete := List.take_append_drop _ _

private theorem acoshErrorFromLast {E Ref A V S : Type}
    (decode : V → Option Bool) (error : Error E)
    (history : List (ArcCoshReceipt E Ref A V S)) (hne : history ≠ [])
    (hprior : ∀ receipt ∈ history.dropLast, ∃ result, receipt.outcome = .ok result)
    (hlast : (history.getLast hne).outcome = .error error ∨
      ∃ result, (history.getLast hne).outcome = .ok result ∧
        ArcCoshLocalError decode error (history.getLast hne)) :
    ∃ earlier last, history = earlier ++ [last] ∧
      (∀ receipt ∈ earlier, ∃ result, receipt.outcome = .ok result) ∧
      (last.outcome = .error error ∨
        ∃ result, last.outcome = .ok result ∧ ArcCoshLocalError decode error last) :=
  ⟨history.dropLast, history.getLast hne, (List.dropLast_concat_getLast hne).symm,
    hprior, hlast⟩

private def acoshOutcome {E Ref A V S : Type}
    (view : V → FieldDescriptor Ref V) (ops : ArcCoshOps (FieldM E Ref V S) A V) (z : Complex A)
    (observed : Option ((Except (Error E) V × FieldHeap Ref V) × ArcCoshWorld E Ref A V S)) : Prop :=
  match observed with
  | none => True
  | some ((outcome, _), (_, history)) =>
    match outcome with
    | .ok value =>
        ArcCoshCompleteWord (history.map (ArcCoshLabel ops.boolValue)) ∧
        (∀ receipt ∈ history, ∃ result, receipt.outcome = .ok result) ∧
        (∃ zr zi, ArcCoshUnpacked view z history zr zi ∧
          ArcCoshCoordinateGates ops.boolValue ops.asFloat64 zr zi history) ∧
        ∃ real imag last, history.getLast? = some last ∧
          last.call = .construct real imag ∧ last.outcome = .ok value
    | .error error =>
        (∃ word suffix, ArcCoshCompleteWord word ∧
          history.map (fun receipt => ArcCoshBaseLabel receipt.call) ++ suffix =
            word.map ArcSineEraseTest) ∧
        ∃ earlier last, history = earlier ++ [last] ∧
          (∀ receipt ∈ earlier, ∃ result, receipt.outcome = .ok result) ∧
          (last.outcome = .error error ∨
            (∃ result, last.outcome = .ok result ∧ ArcCoshLocalError ops.boolValue error last))

local macro "acosh_labels" : tactic => `(tactic|
  (simp only [List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      List.length_cons, List.length_nil, ArcCoshLabel, ArcCoshIsTest, ArcCoshBaseLabel,
      acoshInfLabel, acoshNaNLabel, acoshNegativePiLabel, eq_self, Bool.false_eq_true,
      ite_true, ite_false, *]))

local macro "finish_acosh_success" : tactic => `(tactic|
  (change ArcCoshCompleteWord _ ∧ _
   refine ⟨?_, ?_, ?_, ?_⟩
   · apply acoshWordValid
     acosh_labels <;> exact of_decide_eq_true rfl
   · simp [List.forall_mem_cons]
   · refine ⟨?zr, ?zi, ?_, ?_⟩
     rotate_left 2
     · refine ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, ?_⟩
       all_goals (apply acoshFieldResultStored; assumption)
     · obtain ⟨hpiBits, hpiInf, hnanInf, hinfBits, hnanBits, hpiNan⟩ := acoshLiteralFacts
       constructor
       · simp [*, List.forall_mem_cons]
       · intro test htest
         simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem?_nil,
           Option.some.injEq, reduceCtorEq] at htest
         subst test
         simp [*, List.drop_succ_cons, acoshInfLabel, acoshNegativePiLabel, ArcCoshBaseLabel]
   · exact ⟨_, _, _, rfl, rfl, rfl⟩))

local macro "finish_acosh_error" : tactic => `(tactic|
  (constructor
   · apply acoshWordPrefix
     acosh_labels <;> rfl
   · refine acoshErrorFromLast _ _ _ ?_ ?_ ?_
     · exact List.cons_ne_nil _ _
     · simp [List.dropLast_cons_cons, List.dropLast_singleton, List.forall_mem_cons]
     · first
       | exact Or.inl rfl
       | (apply Or.inr; refine ⟨_, rfl, ?_⟩
          simp only [ArcCoshLocalError]
          first | (apply acoshFieldResultError; assumption) | simp_all)))

private theorem acoshOutcome_correct {E Ref A V S : Type}
    (view : V → FieldDescriptor Ref V) (ops : ArcCoshOps (FieldM E Ref V S) A V)
    (z : Complex A) (heap : FieldHeap Ref V) (state : S) :
    acoshOutcome view ops z
      ((arcCoshComplex (E := E) view (arcCoshObservedOps ops) z).run heap (state, [])) := by
  acosh_steps
  all_goals try simp only [Bool.false_eq_true, Bool.true_eq_false] at *
  all_goals
    dsimp only [acoshOutcome] <;>
      (simp only [List.nil_append, List.cons_append] <;>
       try (solve | finish_acosh_error))
  all_goals finish_acosh_success

theorem acoshBindTotal {E Ref V S A B : Type}
    (act : FieldM E Ref V S A) (next : A → FieldM E Ref V S B)
    (ha : LogTotal act) (hn : ∀ value, LogTotal (next value)) :
    LogTotal (act >>= next) := by
  intro heap state
  obtain ⟨⟨⟨outcome, afterHeap⟩, afterState⟩, hrun⟩ := ha heap state
  cases outcome with
  | error e =>
      exact ⟨((.error e, afterHeap), afterState), by simp only [nov21FieldBindRun, hrun]⟩
  | ok value =>
      obtain ⟨result, hr⟩ := hn value afterHeap afterState
      exact ⟨result, by simp only [nov21FieldBindRun, hrun, hr]⟩

theorem acoshNativeTotal {E Ref V S : Type}
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex) :
    LogTotal (getfieldFixed (m := FieldM E Ref V S) (E := E) view value index) := by
  intro heap state
  rcases nov21FieldNativeReadCases (E := E) view value index heap state with h | h | h | ⟨_, h⟩
  all_goals exact ⟨_, h⟩

private theorem acoshConditionTotal {E Ref A V S : Type}
    (ops : ArcCoshOps (FieldM E Ref V S) A V) (value : V) :
    LogTotal (arcCoshCondition (E := E) ops value) := by
  intro heap state
  unfold arcCoshCondition
  cases ops.boolValue value <;> exact ⟨_, rfl⟩

theorem acoshPureTotal {E Ref V S A : Type} (value : A) :
    LogTotal (pure value : FieldM E Ref V S A) := fun _ _ => ⟨_, rfl⟩

private theorem acoshTotal {E Ref A V S : Type}
    (view : V → FieldDescriptor Ref V) (ops : ArcCoshOps (FieldM E Ref V S) A V)
    (z : Complex A) (h : ∀ call, LogTotal (ops.selected call)) :
    LogTotal (arcCoshComplex (E := E) view ops z) := by
  unfold arcCoshComplex
  dsimp only [destructureTwo]
  repeat' first
  | apply acoshConditionTotal
  | apply acoshNativeTotal
  | apply acoshPureTotal
  | exact h _
  | apply acoshBindTotal
  | split
  | intro

theorem ArcCoshCompleteEffectsReasonable_proven : ArcCoshCompleteEffectsReasonable := by
  intro E Ref A V S view ops z heap state
  constructor
  · have hr := acoshReceipts_correct view ops z heap state
    have ho := acoshOutcome_correct view ops z heap state
    cases he : (arcCoshComplex (E := E) view (arcCoshObservedOps ops) z).run heap (state, []) with
    | none => exact True.intro
    | some result =>
        obtain ⟨⟨outcome, finalHeap⟩, finalState, history⟩ := result
        rw [he] at hr ho
        exact ⟨hr.1, hr.2, ho⟩
  · intro hselected hnone
    have htotal (call : ArcCoshCall A V) : LogTotal (ops.selected call) := by
      intro h s
      cases hc : (ops.selected call).run h s with
      | none => exact False.elim (hselected call h s hc)
      | some result => exact ⟨result, rfl⟩
    obtain ⟨result, hrun⟩ := acoshTotal view ops z htotal heap state
    rw [hnone] at hrun
    cases hrun

theorem ArcCoshCompleteEffects_proven : ArcCoshCompleteEffects :=
  ArcCoshCompleteEffectsReasonable_proven

end JuliaLean.Proofs.base.complex.Models2Group9
