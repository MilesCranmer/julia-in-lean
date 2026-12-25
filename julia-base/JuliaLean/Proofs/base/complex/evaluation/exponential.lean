import JuliaLean.Proofs.base.complex.evaluation.trig_dispatch
import JuliaLean.Proofs.base.complex.evaluation.exp_log_bases

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.Float JuliaLean.base.complex
open JuliaLean.base.complex.Models2Group9

abbrev ExpRuntime (E Ref V State : Type) := MiddleRuntime (Error E)
  (MiddleWorld (Error E) ((FieldHeap Ref V × State) × Option V))

/-- Recursive execution and selected callees share one heap; observation
receipts remain private and native reads never alter them. -/
scoped instance {E Ref V State : Type} : MonadStateOf (FieldHeap Ref V)
    (ExpRuntime E Ref V State) where
  get := fun world => some (.ok world.1.1.1, world)
  set heap := fun world =>
    some (.ok PUnit.unit, (((heap, world.1.1.2), world.1.2), world.2))
  modifyGet f := fun world =>
    let (value, heap) := f world.1.1.1
    some (.ok value, (((heap, world.1.1.2), world.1.2), world.2))

def ExpObserveIteration {E Ref V State : Type}
    (ops : IndexedIterateOps (ReopenedBase E Ref V State) V) :
    IndexedIterateOps (ExpRuntime E Ref V State) V where
  first := fun value index => MiddleToRuntime (ReopenedObserveIndex "indexedFirst" index
    (ops.first value index))
  next := fun value index state => MiddleToRuntime (ReopenedObserveIndex "indexedNext" index
    (ops.next value index state))

def ExpObservePredicate {E Ref V State : Type} (label : String)
    (action : ReopenedBase E Ref V State (PredicateValue V)) :
    ExpRuntime E Ref V State (PredicateValue V) :=
  MiddleToRuntime (LateObservedInfo label MiddlePredicateInfo action)

def ExpFloatLabel (literal : F64) : String :=
  if literal.toBits = Fl64.inf.toBits then "equalInf"
  else if literal.toBits = Fl64.ninf.toBits then "equalNInf"
  else "badFloatLiteral"

def ExpNaNLabel (literal : F64) : String :=
  if literal.toBits = F64.nan.toBits then "oftypeNaN" else "badNaNLiteral"

def ExpObserve {E Ref V State : Type}
    (ops : ExponentialOps (ReopenedBase E Ref V State) V) :
    ExponentialOps (ExpRuntime E Ref V State) V where
  reim := fun z => MiddleToRuntime (LateObserved "reim" (ops.reim z))
  iteration := ExpObserveIteration ops.iteration
  isnan := fun value => ExpObservePredicate "isnan" (ops.isnan value)
  equalZero := fun value literal => ExpObservePredicate
    (if literal.val = 0 then "equalZero" else "badZeroLiteral") (ops.equalZero value literal)
  isfinite := fun value => ExpObservePredicate "isfinite" (ops.isfinite value)
  notOther := fun value => ExpObservePredicate "not" (ops.notOther value)
  equalFloat := fun value literal => ExpObservePredicate (ExpFloatLabel literal)
    (ops.equalFloat value literal)
  negate := fun value => MiddleToRuntime (LateObserved "negate" (ops.negate value))
  oftype := fun value literal => MiddleToRuntime
    (LateObserved (ExpNaNLabel literal) (ops.oftype value literal))
  zero := fun value => MiddleToRuntime (LateObserved "zero" (ops.zero value))
  copysign := fun a b => MiddleToRuntime (LateObserved "copysign" (ops.copysign a b))
  same := ops.same
  scalarExp := fun value => MiddleToRuntime (LateObserved "scalarExp" (ops.scalarExp value))
  iszero := fun value => ExpObservePredicate "iszero" (ops.iszero value)
  sincos := fun value => MiddleToRuntime (LateObserved "sincos" (ops.sincos value))
  multiply := fun a b => MiddleToRuntime (LateObserved "multiply" (ops.multiply a b))
  construct := fun a b => MiddleToRuntime (LateReturned "construct" (ops.construct a b))

abbrev ExpToken := String × String

def ExpOrdinary (labels : List String) : List ExpToken := labels.map (fun label => (label, ""))

def ExpBool (value : Bool) : String := if value then "true" else "false"

def ExpIteration : List ExpToken := [("indexedFirst", "1"), ("indexedNext", "2")]

def ExpEntry : List ExpToken := [("reim", "")] ++ ExpIteration

/-- The original isfinite result determines whether ! uses closed Bool negation
or the selected non-Bool method.  The latter's actual Bool result gates the branch. -/
def ExpFiniteGate (nonfinite custom : Bool) : List ExpToken :=
  if custom then [("isfinite", "other"), ("not", ExpBool nonfinite)]
  else [("isfinite", ExpBool (!nonfinite))]

/-- Finite normal-return call trees are history witnesses, not an implementation
of exponential arithmetic or a second expected-result computation. -/
inductive ExpTrace where
  | nan (zero : Bool)
  | positiveInf (customNot : Bool)
  | negativeInf (customNot : Bool)
  | otherNonfinite (customNot : Bool)
  | realAxis (customNot : Bool) (recursive : Option ExpTrace)
  | trigonometric (customNot : Bool) (recursive : Option ExpTrace)

def ExpTraceTokens : ExpTrace → List ExpToken
  | .nan zero => ExpEntry ++ [("isnan", "true"), ("equalZero", ExpBool zero), ("construct", "")]
  | .positiveInf custom => ExpEntry ++ [("isnan", "false")] ++ ExpFiniteGate true custom ++
      [("equalInf", "true")] ++ ExpOrdinary ["negate", "oftypeNaN", "construct"]
  | .negativeInf custom => ExpEntry ++ [("isnan", "false")] ++ ExpFiniteGate true custom ++
      [("equalInf", "false"), ("equalNInf", "true")] ++
      ExpOrdinary ["zero", "negate", "zero", "copysign", "construct"]
  | .otherNonfinite custom => ExpEntry ++ [("isnan", "false")] ++ ExpFiniteGate true custom ++
      [("equalInf", "false"), ("equalNInf", "false")] ++
      ExpOrdinary ["oftypeNaN", "oftypeNaN", "construct"]
  | .realAxis custom child => ExpEntry ++ [("isnan", "false")] ++ ExpFiniteGate false custom ++
      (match child with | none => ExpOrdinary ["scalarExp"] | some tree => ExpTraceTokens tree) ++
      [("iszero", "true"), ("construct", "")]
  | .trigonometric custom child => ExpEntry ++ [("isnan", "false")] ++ ExpFiniteGate false custom ++
      (match child with | none => ExpOrdinary ["scalarExp"] | some tree => ExpTraceTokens tree) ++
      [("iszero", "false"), ("sincos", "")] ++ ExpIteration ++
      ExpOrdinary ["multiply", "multiply", "construct"]

def ExpReceiptTokens {E State : Type} (history : List (MiddleCall E State)) : List ExpToken :=
  history.map (fun call => (call.label, call.detail))

def ExpTokenPrefix (before : List ExpToken) (whole : List ExpToken) : Prop :=
  ∃ after, whole = before ++ after

/-- Error observations allow only a prefix consistent with all already-returned
predicate values.  A failed selected call stops at its actual call site; a local
Bool error occurs exactly on a non-Bool result at a guard that requires Bool. -/
def ExpTraceAudit {E State Result : Type} (paths : List ExpToken → Prop)
    (observation : Option (Except (Error E × MiddleWorld (Error E) State)
      (Result × MiddleWorld (Error E) State))) : Prop :=
  match observation with
  | none => True
  | some (.ok (_, (_, history))) => paths (ExpReceiptTokens history)
  | some (.error (error, (_, history))) =>
      (∃ earlier last expected detail after,
        history = earlier ++ [last] ∧ last.failure = some error ∧
        paths expected ∧ expected = ExpReceiptTokens earlier ++ [(last.label, detail)] ++ after) ∨
      ((error = .typeError "getglobal" ∨ error = .jl .boundsError ∨ error = .undefRefError) ∧
        (∃ last, history.getLast? = some last ∧
          (last.label = "indexedFirst" ∨ last.label = "indexedNext")) ∧
        ∃ expected, paths expected ∧ ExpTokenPrefix (ExpReceiptTokens history) expected) ∨
      (error = .typeError "if" ∧
        ∃ earlier last expected detail after,
          history = earlier ++ [last] ∧ last.failure = none ∧ last.detail = "other" ∧
          last.label ∈ ["isnan", "equalZero", "not", "equalInf", "equalNInf", "iszero", "finiteEr"] ∧
          paths expected ∧ expected = ExpReceiptTokens earlier ++ [(last.label, detail)] ++ after ∧
          (detail = "true" ∨ detail = "false"))

def ExpLocalError {E : Type} (error : Error E) (labels : List String) : Prop :=
  (error = .typeError "if") ∨
  ((error = .typeError "getglobal" ∨ error = .jl .boundsError ∨ error = .undefRefError) ∧
    (labels.getLast? = some "indexedFirst" ∨ labels.getLast? = some "indexedNext"))

def ExpOperationsTotal {E Ref V State : Type}
    (ops : ExponentialOps (ReopenedBase E Ref V State) V) : Prop :=
  (∀ value, ops.same value = none) ∧
  (∀ z, MiddleTotal (ops.reim z)) ∧ ReopenedIterationTotal ops.iteration ∧
  (∀ value, MiddleTotal (ops.isnan value)) ∧
  (∀ value literal, MiddleTotal (ops.equalZero value literal)) ∧
  (∀ value, MiddleTotal (ops.isfinite value)) ∧
  (∀ value, MiddleTotal (ops.notOther value)) ∧
  (∀ value literal, MiddleTotal (ops.equalFloat value literal)) ∧
  (∀ value, MiddleTotal (ops.negate value)) ∧
  (∀ value literal, MiddleTotal (ops.oftype value literal)) ∧
  (∀ value, MiddleTotal (ops.zero value)) ∧
  (∀ a b, MiddleTotal (ops.copysign a b)) ∧
  (∀ value, MiddleTotal (ops.scalarExp value)) ∧
  (∀ value, MiddleTotal (ops.iszero value)) ∧
  (∀ value, MiddleTotal (ops.sincos value)) ∧
  (∀ a b, MiddleTotal (ops.multiply a b)) ∧
  (∀ a b, MiddleTotal (ops.construct a b))

/-- Across the full runtime domain, exp's nested call language is gated by the
actual predicate values, including custom ! and own recursive calls.  It retains
native literal identities, exact selected failures and post-call heap state,
fixed Core/Bool failures, and the actual final constructor result.  The caller
cannot diverge when no own reentry is selected and every selected call terminates.
Invariant: base/complex.jl:704-725. -/
def ExpCompleteAudit : Prop :=
  ∀ (E Ref V State : Type) (view : V → FieldDescriptor Ref V)
      (ops : ExponentialOps (ReopenedBase E Ref V State) V)
      (z : Complex V) (heap : FieldHeap Ref V) (state : State),
    let observation := MiddleRunRuntime
      (exponentialComplex (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld (Error E) ((FieldHeap Ref V × State) × Option V)) Option)
          (ε := Error E))
        view (ExpObserve ops) z) (((heap, state), none), [])
    let paths := fun tokens => ∃ tree, tokens = ExpTraceTokens tree
    MiddleAudit (fun labels => ∃ tree, labels = (ExpTraceTokens tree).map Prod.fst)
      ExpLocalError ((heap, state), none) observation ∧
    ExpTraceAudit paths observation ∧ LateFinalResult observation ∧
    ReopenedIndexArguments observation ∧
    MiddleNoNewDivergence (ExpOperationsTotal ops) observation

/-- Runtime representation for a reachable custom reim cycle: storedReal is
an admissible Real component, while nestedComplex is the exact original Complex
returned as the first destructured value by selected custom iteration. -/
inductive ExpLoopValue where
  | storedReal
  | nestedComplex
  | iterable
  | firstResult
  | secondResult
  | state

def ExpLoopInput : Complex ExpLoopValue := ⟨.storedReal, .storedReal⟩

def ExpLoopEmpty : FieldStorage ExpLoopValue :=
  ⟨JInt.lit .u32 0, #[], by decide⟩

def ExpLoopView : ExpLoopValue → FieldDescriptor Unit ExpLoopValue
  | .firstResult => .immutableValue
      ⟨JInt.lit .u32 2, #[.value .nestedComplex, .value .state], by decide⟩
  | .secondResult => .immutableValue
      ⟨JInt.lit .u32 1, #[.value .storedReal], by decide⟩
  | _ => .immutableValue ExpLoopEmpty

def ExpLoopOps : ExponentialOps (ReopenedBase Unit Unit ExpLoopValue Unit) ExpLoopValue where
  reim := fun _ => pure .iterable
  iteration := {
    first := fun _ _ => pure .firstResult
    next := fun _ _ _ => pure .secondResult }
  isnan := fun _ => pure (.boolean false)
  equalZero := fun _ _ => pure (.boolean false)
  isfinite := fun _ => pure (.boolean true)
  notOther := fun _ => pure (.boolean false)
  equalFloat := fun _ _ => pure (.boolean false)
  negate := fun value => pure value
  oftype := fun value _ => pure value
  zero := fun _ => pure .storedReal
  copysign := fun value _ => pure value
  same := fun value => match value with
    | .nestedComplex => some ExpLoopInput
    | _ => none
  scalarExp := fun value => pure value
  iszero := fun _ => pure (.boolean true)
  sincos := fun _ => pure .iterable
  multiply := fun value _ => pure value
  construct := fun _ _ => pure .nestedComplex

/-- A custom reim/iteration result can return the original Complex as zr.
This reachable same-method cycle diverges instead of exhausting fuel, returning
a fabricated default, or calling the selected-other scalar operation.
Invariant: base/complex.jl:718. -/
def ExpOwnRecursionDivergence : Prop :=
  ∀ (heap : FieldHeap Unit ExpLoopValue),
    MiddleRunRuntime
      (exponentialComplex (E := Unit)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld (Error Unit)
            ((FieldHeap Unit ExpLoopValue × Unit) × Option ExpLoopValue)) Option)
          (ε := Error Unit))
        ExpLoopView (ExpObserve ExpLoopOps) ExpLoopInput)
      (((heap, ()), none), []) = none

def ExponentialComplete : Prop := ExpCompleteAudit ∧ ExpOwnRecursionDivergence

def Expm1Observe {E Ref V State Tag : Type}
    (ops : ExponentialMinusOneOps (ReopenedBase E Ref V State) V Tag) :
    ExponentialMinusOneOps (ExpRuntime E Ref V State) V Tag where
  floatType := fun tag => MiddleToRuntime (LateObserved "floatType" (ops.floatType tag))
  reim := fun z => MiddleToRuntime (LateObserved "reim" (ops.reim z))
  iteration := ExpObserveIteration ops.iteration
  isnan := fun value => ExpObservePredicate "isnan" (ops.isnan value)
  equalZero := fun value literal => ExpObservePredicate
    (if literal.val = 0 then "equalZero" else "badZeroLiteral") (ops.equalZero value literal)
  isfiniteImag := fun value => ExpObservePredicate "isfinite" (ops.isfiniteImag value)
  notOther := fun value => ExpObservePredicate "not" (ops.notOther value)
  equalFloat := fun value literal => ExpObservePredicate (ExpFloatLabel literal)
    (ops.equalFloat value literal)
  negate := fun value => MiddleToRuntime (LateObserved "negate" (ops.negate value))
  oftype := fun value literal => MiddleToRuntime
    (LateObserved (ExpNaNLabel literal) (ops.oftype value literal))
  one := fun value => MiddleToRuntime (LateObserved "one" (ops.one value))
  zero := fun value => MiddleToRuntime (LateObserved "zero" (ops.zero value))
  copysign := fun a b => MiddleToRuntime (LateObserved "copysign" (ops.copysign a b))
  same := ops.same
  scalarExpm1 := fun value => MiddleToRuntime (LateObserved "scalarExpm1" (ops.scalarExpm1 value))
  add := fun a b => MiddleToRuntime (LateObserved "add" (ops.add a b))
  isfiniteExp := fun value => ExpObservePredicate "finiteEr" (ops.isfiniteExp value)
  convert := fun target literal => MiddleToRuntime (LateObserved
    (if literal.toBits = Fl64.half.toBits then "convertHalf" else "badHalfLiteral")
    (ops.convert target literal))
  multiply := fun a b => MiddleToRuntime (LateObserved "multiply" (ops.multiply a b))
  sine := fun value => MiddleToRuntime (LateObserved "sin" (ops.sine value))
  literalPower := fun value literal => MiddleToRuntime
    (LateObserved "literalPower2" (ops.literalPower value literal))
  multiplyThree := fun literal a b => MiddleToRuntime (LateObserved
    (if literal.val = 2 then "multiplyThree" else "badTwoLiteral")
    (ops.multiplyThree literal a b))
  subtract := fun a b => MiddleToRuntime (LateObserved "subtract" (ops.subtract a b))
  sincos := fun value => MiddleToRuntime (LateObserved "sincos" (ops.sincos value))
  construct := fun a b => MiddleToRuntime (LateReturned "construct" (ops.construct a b))

/-- Every recursive frame has an initial type conversion and its own observed
branch decisions; the finite-er correction and sincos fallback are disjoint. -/
inductive Expm1Trace where
  | nan (zero : Bool)
  | positiveInf (customNot : Bool)
  | negativeInf (customNot : Bool)
  | otherNonfinite (customNot : Bool)
  | realAxis (customNot : Bool) (recursive : Option Expm1Trace)
  | finiteEr (customNot : Bool) (recursive : Option Expm1Trace)
  | nonfiniteEr (customNot : Bool) (recursive : Option Expm1Trace)

def Expm1Entry : List ExpToken := [("floatType", "")] ++ ExpEntry

def Expm1TraceTokens : Expm1Trace → List ExpToken
  | .nan zero => Expm1Entry ++ [("isnan", "true"), ("equalZero", ExpBool zero), ("construct", "")]
  | .positiveInf custom => Expm1Entry ++ [("isnan", "false")] ++ ExpFiniteGate true custom ++
      [("equalInf", "true")] ++ ExpOrdinary ["negate", "oftypeNaN", "construct"]
  | .negativeInf custom => Expm1Entry ++ [("isnan", "false")] ++ ExpFiniteGate true custom ++
      [("equalInf", "false"), ("equalNInf", "true")] ++
      ExpOrdinary ["one", "negate", "zero", "copysign", "construct"]
  | .otherNonfinite custom => Expm1Entry ++ [("isnan", "false")] ++ ExpFiniteGate true custom ++
      [("equalInf", "false"), ("equalNInf", "false")] ++
      ExpOrdinary ["oftypeNaN", "oftypeNaN", "construct"]
  | .realAxis custom child => Expm1Entry ++ [("isnan", "false")] ++ ExpFiniteGate false custom ++
      (match child with | none => ExpOrdinary ["scalarExpm1"] | some tree => Expm1TraceTokens tree) ++
      [("equalZero", "true"), ("construct", "")]
  | .finiteEr custom child => Expm1Entry ++ [("isnan", "false")] ++ ExpFiniteGate false custom ++
      (match child with | none => ExpOrdinary ["scalarExpm1"] | some tree => Expm1TraceTokens tree) ++
      [("equalZero", "false")] ++ ExpOrdinary ["one", "add"] ++ [("finiteEr", "true")] ++
      ExpOrdinary ["convertHalf", "multiply", "sin", "literalPower2", "multiplyThree",
        "subtract", "sin", "multiply", "construct"]
  | .nonfiniteEr custom child => Expm1Entry ++ [("isnan", "false")] ++ ExpFiniteGate false custom ++
      (match child with | none => ExpOrdinary ["scalarExpm1"] | some tree => Expm1TraceTokens tree) ++
      [("equalZero", "false")] ++ ExpOrdinary ["one", "add"] ++ [("finiteEr", "false"),
        ("sincos", "")] ++ ExpIteration ++ ExpOrdinary ["multiply", "multiply", "construct"]

def Expm1OperationsTotal {E Ref V State Tag : Type}
    (ops : ExponentialMinusOneOps (ReopenedBase E Ref V State) V Tag) : Prop :=
  (∀ value, ops.same value = none) ∧
  (∀ tag, MiddleTotal (ops.floatType tag)) ∧
  (∀ z, MiddleTotal (ops.reim z)) ∧ ReopenedIterationTotal ops.iteration ∧
  (∀ value, MiddleTotal (ops.isnan value)) ∧
  (∀ value literal, MiddleTotal (ops.equalZero value literal)) ∧
  (∀ value, MiddleTotal (ops.isfiniteImag value)) ∧
  (∀ value, MiddleTotal (ops.notOther value)) ∧
  (∀ value literal, MiddleTotal (ops.equalFloat value literal)) ∧
  (∀ value, MiddleTotal (ops.negate value)) ∧
  (∀ value literal, MiddleTotal (ops.oftype value literal)) ∧
  (∀ value, MiddleTotal (ops.one value)) ∧
  (∀ value, MiddleTotal (ops.zero value)) ∧
  (∀ a b, MiddleTotal (ops.copysign a b)) ∧
  (∀ value, MiddleTotal (ops.scalarExpm1 value)) ∧
  (∀ a b, MiddleTotal (ops.add a b)) ∧
  (∀ value, MiddleTotal (ops.isfiniteExp value)) ∧
  (∀ target literal, MiddleTotal (ops.convert target literal)) ∧
  (∀ a b, MiddleTotal (ops.multiply a b)) ∧
  (∀ value, MiddleTotal (ops.sine value)) ∧
  (∀ value literal, MiddleTotal (ops.literalPower value literal)) ∧
  (∀ literal a b, MiddleTotal (ops.multiplyThree literal a b)) ∧
  (∀ a b, MiddleTotal (ops.subtract a b)) ∧
  (∀ value, MiddleTotal (ops.sincos value)) ∧
  (∀ a b, MiddleTotal (ops.construct a b))

/-- Expm1's full-domain observation checks float(T) before each reim, actual
recursive branch gates, custom !, both Boolean assertions and native Core errors.
The finite-er branch finishes half conversion, sine and literal_pow before the
single three-argument multiplication.  Exact native constants, all selected
failure/heap states, actual constructor returns and finite-call termination are
retained without any callee correctness assumptions.
Invariant: base/complex.jl:727-755. -/
def Expm1CompleteAudit : Prop :=
  ∀ (E Ref V State Tag : Type) (view : V → FieldDescriptor Ref V)
      (ops : ExponentialMinusOneOps (ReopenedBase E Ref V State) V Tag)
      (tag : Tag) (z : Complex V) (heap : FieldHeap Ref V) (state : State),
    let observation := MiddleRunRuntime
      (exponentialMinusOneComplex (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld (Error E) ((FieldHeap Ref V × State) × Option V)) Option)
          (ε := Error E))
        view (Expm1Observe ops) tag z) (((heap, state), none), [])
    let paths := fun tokens => ∃ tree, tokens = Expm1TraceTokens tree
    MiddleAudit (fun labels => ∃ tree, labels = (Expm1TraceTokens tree).map Prod.fst)
      ExpLocalError ((heap, state), none) observation ∧
    ExpTraceAudit paths observation ∧ LateFinalResult observation ∧
    ReopenedIndexArguments observation ∧
    MiddleNoNewDivergence (Expm1OperationsTotal ops) observation

def Expm1LoopOps : ExponentialMinusOneOps
    (ReopenedBase Unit Unit ExpLoopValue Unit) ExpLoopValue Unit where
  floatType := fun _ => pure .storedReal
  reim := fun _ => pure .iterable
  iteration := {
    first := fun _ _ => pure .firstResult
    next := fun _ _ _ => pure .secondResult }
  isnan := fun _ => pure (.boolean false)
  equalZero := fun _ _ => pure (.boolean false)
  isfiniteImag := fun _ => pure (.boolean true)
  notOther := fun _ => pure (.boolean false)
  equalFloat := fun _ _ => pure (.boolean false)
  negate := fun value => pure value
  oftype := fun value _ => pure value
  one := fun _ => pure .storedReal
  zero := fun _ => pure .storedReal
  copysign := fun value _ => pure value
  same := fun value => match value with
    | .nestedComplex => some ((), ExpLoopInput)
    | _ => none
  scalarExpm1 := fun value => pure value
  add := fun value _ => pure value
  isfiniteExp := fun _ => pure (.boolean true)
  convert := fun value _ => pure value
  multiply := fun value _ => pure value
  sine := fun value => pure value
  literalPower := fun value _ => pure value
  multiplyThree := fun _ value _ => pure value
  subtract := fun value _ => pure value
  sincos := fun _ => pure .iterable
  construct := fun _ _ => pure .nestedComplex

/-- Own reentry through a custom reim result repeatedly executes the same typed
expm1 body, retaining its type tag and initial float(T) call.  The unending cycle
has the partial-computation divergence result, with no finite fuel convention.
Invariant: base/complex.jl:728,742. -/
def Expm1OwnRecursionDivergence : Prop :=
  ∀ (heap : FieldHeap Unit ExpLoopValue),
    MiddleRunRuntime
      (exponentialMinusOneComplex (E := Unit)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld (Error Unit)
            ((FieldHeap Unit ExpLoopValue × Unit) × Option ExpLoopValue)) Option)
          (ε := Error Unit))
        ExpLoopView (Expm1Observe Expm1LoopOps) () ExpLoopInput)
      (((heap, ()), none), []) = none

def ExponentialMinusOneComplete : Prop := Expm1CompleteAudit ∧ Expm1OwnRecursionDivergence

def Exponential2ComplexEffectsReasonable : Prop := Exponential2ComplexEffects

theorem Exponential2ComplexEffectsReasonable_weaken :
    Exponential2ComplexEffects → Exponential2ComplexEffectsReasonable := by
  intro h
  apply h

def Exponential10ComplexEffectsReasonable : Prop := Exponential10ComplexEffects

theorem Exponential10ComplexEffectsReasonable_weaken :
    Exponential10ComplexEffects → Exponential10ComplexEffectsReasonable := by
  intro h
  apply h

def LogComplexRecursiveEffectsReasonable : Prop := LogComplexRecursiveEffects

theorem LogComplexRecursiveEffectsReasonable_weaken :
    LogComplexRecursiveEffects → LogComplexRecursiveEffectsReasonable := by
  intro h
  apply h

def ExponentialCompleteReasonable : Prop := ExponentialComplete

theorem ExponentialCompleteReasonable_weaken :
    ExponentialComplete → ExponentialCompleteReasonable := by
  intro h
  apply h

def ExponentialMinusOneCompleteReasonable : Prop := ExponentialMinusOneComplete

theorem ExponentialMinusOneCompleteReasonable_weaken :
    ExponentialMinusOneComplete → ExponentialMinusOneCompleteReasonable := by
  intro h
  apply h


private def traceConcat (left right : List String → Prop) (word : List String) : Prop :=
  ∃ a b, word = a ++ b ∧ left a ∧ right b

private theorem traceConcat_inhabited {left right : List String → Prop}
    (hl : ∃ word, left word) (hr : ∃ word, right word) :
    ∃ word, traceConcat left right word := by
  obtain ⟨a, ha⟩ := hl
  obtain ⟨b, hb⟩ := hr
  exact ⟨a ++ b, a, b, rfl, ha, hb⟩

private def rootLabels {E State : Type} (history : List (RootReceipt E State)) : List String :=
  history.map (fun receipt => receipt.label)

private theorem rootChain_append {E State : Type} {initial middle final : State}
    {xs ys : List (RootReceipt E State)}
    (hx : RootStateChain initial middle xs) (hy : RootStateChain middle final ys) :
    RootStateChain initial final (xs ++ ys) := by
  induction xs generalizing initial with
  | nil =>
      have h : middle = initial := hx
      subst middle
      exact hy
  | cons receipt rest ih =>
      exact ⟨hx.1, ih (initial := receipt.after) hx.2⟩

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

private theorem nov21FieldBindAssocRun {E Ref V S A B C : Type}
    (action : FieldM E Ref V S A) (next : A → FieldM E Ref V S B)
    (last : B → FieldM E Ref V S C) (heap : FieldHeap Ref V) (state : S) :
    ((action >>= next) >>= last).run heap state =
      (action >>= fun value => next value >>= last).run heap state := by
  cases h : action.run heap state with
  | none => simp [nov21FieldBindRun, h]
  | some result =>
      obtain ⟨⟨outcome, afterHeap⟩, afterState⟩ := result
      cases outcome <;> simp [nov21FieldBindRun, h]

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

private def expBaseLocal {E State : Type} (error : Error E)
    (last : RootReceipt E State) : Prop :=
  FieldLocalError error ∧ (last.label = "iterate:1" ∨ last.label = "iterate:2")

private def expBaseSegment {E State A : Type} (allowed : List String → Prop)
    (initial : State) (outcome : Except (Error E) A) (final : State)
    (history : List (RootReceipt E State)) : Prop :=
  RootStateChain initial final history ∧
  match outcome with
  | .ok _ => allowed (rootLabels history) ∧ (∀ call ∈ history, call.failure = none)
  | .error error => MiddlePrefix allowed (rootLabels history) ∧
      ∃ earlier last, history = earlier ++ [last] ∧
        (∀ call ∈ earlier, call.failure = none) ∧
        (last.failure = some error ∨ (last.failure = none ∧ expBaseLocal error last))

private def expBaseSuffixResult {E Ref V State A : Type} (allowed : List String → Prop)
    (heap : FieldHeap Ref V) (world : ExpBaseTrace E Ref V State)
    (result : (Except (Error E) A × FieldHeap Ref V) × ExpBaseTrace E Ref V State) : Prop :=
  ∃ suffix, result.2.2 = world.2 ++ suffix ∧
    expBaseSegment allowed (heap, world.1) result.1.1 (result.1.2, result.2.1) suffix

private def expBaseSuffix {E Ref V State A : Type} (allowed : List String → Prop)
    (action : FieldM E Ref V (ExpBaseTrace E Ref V State) A) : Prop :=
  ∀ heap world result, action.run heap world = some result →
    expBaseSuffixResult allowed heap world result

private theorem expBaseSuffix_admissible {E Ref V State A : Type}
    (allowed : List String → Prop) :
    Lean.Order.admissible (expBaseSuffix (E := E) (Ref := Ref) (V := V)
      (State := State) (A := A) allowed) := by
  unfold expBaseSuffix
  exact Lean.Order.admissible_pi_apply
    (P := fun heap (run : StateT (ExpBaseTrace E Ref V State) Option
        (Except (Error E) A × FieldHeap Ref V)) =>
      ∀ world result, run world = some result → expBaseSuffixResult allowed heap world result)
    (fun heap => Lean.Order.admissible_pi_apply
      (P := fun world (out : Option ((Except (Error E) A × FieldHeap Ref V) ×
          ExpBaseTrace E Ref V State)) =>
        ∀ result, out = some result → expBaseSuffixResult allowed heap world result)
      (fun world => Lean.Order.admissible_pi
        (fun out result => out = some result → expBaseSuffixResult allowed heap world result)
        (fun result => Lean.Order.Option.admissible_eq_some _ result)))

private theorem expBaseSegment_mono {E State A : Type}
    {left right : List String → Prop} (h : ∀ labels, left labels → right labels)
    {initial final : State} {outcome : Except (Error E) A}
    {history : List (RootReceipt E State)}
    (ha : expBaseSegment left initial outcome final history) :
    expBaseSegment right initial outcome final history := by
  refine ⟨ha.1, ?_⟩
  cases outcome with
  | ok value => exact ⟨h _ ha.2.1, ha.2.2⟩
  | error error =>
      obtain ⟨completion, hcompletion⟩ := ha.2.1
      exact ⟨⟨completion, h _ hcompletion⟩, ha.2.2⟩

private theorem expBaseSuffix_mono {E Ref V State A : Type}
    {left right : List String → Prop} (h : ∀ labels, left labels → right labels)
    {action : FieldM E Ref V (ExpBaseTrace E Ref V State) A}
    (ha : expBaseSuffix left action) : expBaseSuffix right action := by
  intro heap world result hrun
  obtain ⟨suffix, hhistory, hsegment⟩ := ha heap world result hrun
  exact ⟨suffix, hhistory, expBaseSegment_mono h hsegment⟩

private theorem expBaseSegment_after_success {E State A B : Type}
    {left right : List String → Prop} {initial middle final : State}
    {a : A} {outcome : Except (Error E) B} {xs ys : List (RootReceipt E State)}
    (hx : expBaseSegment left initial (.ok a) middle xs)
    (hy : expBaseSegment right middle outcome final ys) :
    expBaseSegment (traceConcat left right) initial outcome final (xs ++ ys) := by
  refine ⟨rootChain_append hx.1 hy.1, ?_⟩
  cases outcome with
  | ok value =>
      refine ⟨⟨rootLabels xs, rootLabels ys, ?_, hx.2.1, hy.2.1⟩, ?_⟩
      · simp [rootLabels]
      · intro receipt hreceipt
        rcases List.mem_append.mp hreceipt with hreceipt | hreceipt
        · exact hx.2.2 receipt hreceipt
        · exact hy.2.2 receipt hreceipt
  | error error =>
      rcases hy.2 with ⟨⟨completion, hcompletion⟩, earlier, last, hhistory, hgood, herror⟩
      refine ⟨⟨completion, rootLabels xs, rootLabels ys ++ completion, ?_, hx.2.1, hcompletion⟩,
        xs ++ earlier, last, ?_, ?_, herror⟩
      · simp [rootLabels, List.append_assoc]
      · simp only [hhistory, List.append_assoc]
      · intro receipt hreceipt
        rcases List.mem_append.mp hreceipt with hreceipt | hreceipt
        · exact hx.2.2 receipt hreceipt
        · exact hgood receipt hreceipt

private theorem expBaseSegment_error_left {E State A B : Type}
    {left right : List String → Prop} {initial final : State} {error : Error E}
    {history : List (RootReceipt E State)} (inhabitedRight : ∃ word, right word)
    (h : expBaseSegment (A := A) left initial (.error error) final history) :
    expBaseSegment (A := B) (traceConcat left right) initial (.error error) final history := by
  rcases h with ⟨hchain, ⟨completion, hcompletion⟩, herror⟩
  obtain ⟨word, hword⟩ := inhabitedRight
  refine ⟨hchain, ⟨completion ++ word, rootLabels history ++ completion, word,
    ?_, hcompletion, hword⟩, herror⟩
  simp only [List.append_assoc]

private theorem expBaseSuffix_bind {E Ref V State A B : Type}
    (left right : List String → Prop)
    (action : FieldM E Ref V (ExpBaseTrace E Ref V State) A)
    (next : A → FieldM E Ref V (ExpBaseTrace E Ref V State) B)
    (hleft : expBaseSuffix left action)
    (hright : ∀ value, expBaseSuffix right (next value))
    (inhabitedRight : ∃ word, right word) :
    expBaseSuffix (traceConcat left right) (action >>= next) := by
  intro heap world result hrun
  rw [nov21FieldBindRun] at hrun
  cases hfirst : action.run heap world with
  | none => simp [hfirst] at hrun
  | some firstResult =>
      obtain ⟨xs, hxs, hleftSegment⟩ := hleft heap world firstResult hfirst
      rcases firstResult with ⟨⟨firstOutcome, middleHeap⟩, middleState, middleHistory⟩
      dsimp only at hxs hleftSegment
      cases firstOutcome with
      | error error =>
          simp only [hfirst, Option.some.injEq] at hrun
          subst result
          exact ⟨xs, hxs, expBaseSegment_error_left inhabitedRight hleftSegment⟩
      | ok value =>
          simp only [hfirst] at hrun
          obtain ⟨ys, hys, hrightSegment⟩ := hright value _ _ _ hrun
          refine ⟨xs ++ ys, ?_, expBaseSegment_after_success hleftSegment hrightSegment⟩
          simpa only [hxs, List.append_assoc] using hys

private theorem expBaseSuffix_bind_words {E Ref V State A B : Type}
    (left right : List String)
    (action : FieldM E Ref V (ExpBaseTrace E Ref V State) A)
    (next : A → FieldM E Ref V (ExpBaseTrace E Ref V State) B)
    (hleft : expBaseSuffix (fun labels => labels = left) action)
    (hright : ∀ value, expBaseSuffix (fun labels => labels = right) (next value)) :
    expBaseSuffix (fun labels => labels = left ++ right) (action >>= next) := by
  apply expBaseSuffix_mono _
    (expBaseSuffix_bind _ _ action next hleft hright ⟨right, rfl⟩)
  intro labels h
  rcases h with ⟨xs, ys, hlabels, rfl, rfl⟩
  exact hlabels

private theorem expBaseObserve_run {E Ref V State A : Type} (label : String)
    (action : FieldM E Ref V State A) (heap : FieldHeap Ref V) (state : State)
    (beforeLog : List (RootReceipt E (FieldHeap Ref V × State))) :
    (expBaseObserve label action).run heap (state, beforeLog) =
      match action.run heap state with
      | none => none
      | some ((outcome, nextHeap), nextState) =>
          some ((outcome, nextHeap), (nextState, beforeLog ++ [
            ⟨label, "", (match outcome with | .ok _ => none | .error error => some error),
              (heap, state), (nextHeap, nextState)⟩])) := rfl
private theorem expBaseSuffix_observe {E Ref V State A : Type}
    (label : String) (action : FieldM E Ref V State A) :
    expBaseSuffix (fun labels => labels = [label]) (expBaseObserve label action) := by
  intro heap world result hrun
  rcases world with ⟨state, beforeLog⟩
  cases ha : action.run heap state with
  | none => simp [expBaseObserve_run, ha] at hrun
  | some oldResult =>
      rcases oldResult with ⟨⟨outcome, afterHeap⟩, afterState⟩
      cases outcome with
      | error error =>
          simp only [expBaseObserve_run, ha, Option.some.injEq] at hrun
          subst result
          refine ⟨[⟨label, "", some error, (heap, state), (afterHeap, afterState)⟩],
            rfl, ⟨rfl, rfl⟩, ⟨[], rfl⟩, [], _, rfl, ?_, Or.inl rfl⟩
          simp
      | ok value =>
          simp only [expBaseObserve_run, ha, Option.some.injEq] at hrun
          subst result
          refine ⟨[⟨label, "", none, (heap, state), (afterHeap, afterState)⟩],
            rfl, ⟨rfl, rfl⟩, rfl, ?_⟩
          simp

private def expBaseNative {E Ref V S A : Type} (action : FieldM E Ref V S A) : Prop :=
  ∀ heap state, ∃ outcome,
    action.run heap state = some ((outcome, heap), state) ∧
    ∀ error, outcome = .error error → FieldLocalError error

private theorem expBaseNative_pure {E Ref V S A : Type} (value : A) :
    expBaseNative (E := E) (Ref := Ref) (V := V) (S := S) (pure value) := by
  intro heap state
  exact ⟨.ok value, rfl, by intro error h; cases h⟩

private theorem expBaseNative_bind {E Ref V S A B : Type}
    (action : FieldM E Ref V S A) (next : A → FieldM E Ref V S B)
    (hfirst : expBaseNative action) (hnext : ∀ value, expBaseNative (next value)) :
    expBaseNative (action >>= next) := by
  intro heap state
  obtain ⟨outcome, hrun, herror⟩ := hfirst heap state
  cases outcome with
  | error error =>
      refine ⟨.error error, ?_, fun other he => herror other (congrArg Except.error (Except.error.inj he))⟩
      simp only [nov21FieldBindRun, hrun]
  | ok value =>
      obtain ⟨nextOutcome, hnextRun, hnextError⟩ := hnext value heap state
      exact ⟨nextOutcome, by simp only [nov21FieldBindRun, hrun, hnextRun], hnextError⟩

private theorem expBaseNative_read {E Ref V S : Type}
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex) :
    expBaseNative (getfieldFixed (m := FieldM E Ref V S) (E := E) view value index) := by
  intro heap state
  rcases nov21FieldNativeReadCases (E := E) view value index heap state with
    h | h | h | ⟨actual, h⟩
  · refine ⟨.error (.typeError "getglobal"), h, ?_⟩
    intro error he
    cases he
    simp [FieldLocalError]
  · refine ⟨.error (.jl .boundsError), h, ?_⟩
    intro error he
    cases he
    simp [FieldLocalError]
  · refine ⟨.error .undefRefError, h, ?_⟩
    intro error he
    cases he
    simp [FieldLocalError]
  · exact ⟨.ok actual, h, by intro error he; cases he⟩

private theorem expBaseSuffix_observe_native {E Ref V State A B : Type}
    (label : String) (action : FieldM E Ref V State A)
    (next : A → FieldM E Ref V (ExpBaseTrace E Ref V State) B)
    (hlabel : label = "iterate:1" ∨ label = "iterate:2")
    (hnative : ∀ value, expBaseNative (next value)) :
    expBaseSuffix (fun labels => labels = [label])
      (expBaseObserve label action >>= next) := by
  intro heap world result hrun
  rcases world with ⟨state, beforeLog⟩
  rw [nov21FieldBindRun] at hrun
  cases ha : action.run heap state with
  | none => simp [expBaseObserve_run, ha] at hrun
  | some oldResult =>
      rcases oldResult with ⟨⟨outcome, afterHeap⟩, afterState⟩
      cases outcome with
      | error error =>
          simp only [expBaseObserve_run, ha, Option.some.injEq] at hrun
          subst result
          refine ⟨[⟨label, "", some error, (heap, state), (afterHeap, afterState)⟩],
            rfl, ⟨rfl, rfl⟩, ⟨[], rfl⟩, [], _, rfl, ?_, Or.inl rfl⟩
          simp
      | ok value =>
          let receipt : RootReceipt E (FieldHeap Ref V × State) :=
            ⟨label, "", none, (heap, state), (afterHeap, afterState)⟩
          obtain ⟨nextOutcome, hnextRun, hnextError⟩ :=
            hnative value afterHeap (afterState, beforeLog ++ [receipt])
          have hresult : some ((nextOutcome, afterHeap),
              (afterState, beforeLog ++ [receipt])) = some result := by
            simpa only [expBaseObserve_run, ha, hnextRun, receipt] using hrun
          cases hresult
          cases nextOutcome with
          | error error =>
              refine ⟨[receipt], rfl, ⟨rfl, rfl⟩, ⟨[], rfl⟩,
                [], receipt, rfl, ?_, Or.inr ⟨rfl, hnextError error rfl, hlabel⟩⟩
              simp
          | ok actual =>
              refine ⟨[receipt], rfl, ⟨rfl, rfl⟩, rfl, ?_⟩
              simp [receipt]

private theorem expBaseBind_assoc {E Ref V S A B C : Type}
    (action : FieldM E Ref V S A) (next : A → FieldM E Ref V S B)
    (last : B → FieldM E Ref V S C) :
    ((action >>= next) >>= last) = (action >>= fun value => next value >>= last) := by
  funext heap state
  exact nov21FieldBindAssocRun action next last heap state

private theorem expBaseBind_pure {E Ref V S A B : Type}
    (value : A) (next : A → FieldM E Ref V S B) :
    ((pure value : FieldM E Ref V S A) >>= next) = next value := rfl

private theorem expBaseSuffix_destructure {E Ref V State Tag Target : Type}
    (view : V → FieldDescriptor Ref V)
    (ops : ExponentialBaseOps (FieldM E Ref V State) V Tag Target)
    (value : V) :
    expBaseSuffix (fun labels => labels = ["iterate:1", "iterate:2"])
      (destructureTwo (E := E) view (expBaseObservedOps ops).iterate value) := by
  let first : FieldM E Ref V (ExpBaseTrace E Ref V State) (V × V) := do
    let result ← expBaseObserve "iterate:1" (ops.iterate.first value (JInt.lit .i64 1))
    let actual ← getfieldFixed (E := E) view result .first
    let state ← getfieldFixed (E := E) view result .second
    pure (actual, state)
  let second : V × V → FieldM E Ref V (ExpBaseTrace E Ref V State) (V × V) :=
    fun values => do
      let result ← expBaseObserve "iterate:2"
        (ops.iterate.next value (JInt.lit .i64 2) values.2)
      let actual ← getfieldFixed (E := E) view result .first
      pure (values.1, actual)
  have hfirst : expBaseSuffix (fun labels => labels = ["iterate:1"]) first := by
    apply expBaseSuffix_observe_native _ _ _ (Or.inl rfl)
    intro result
    apply expBaseNative_bind _ _ (expBaseNative_read view result .first)
    intro actual
    apply expBaseNative_bind _ _ (expBaseNative_read view result .second)
    intro state
    exact expBaseNative_pure (actual, state)
  have hsecond : ∀ values,
      expBaseSuffix (fun labels => labels = ["iterate:2"]) (second values) := by
    intro values
    apply expBaseSuffix_observe_native _ _ _ (Or.inr rfl)
    intro result
    apply expBaseNative_bind _ _ (expBaseNative_read view result .first)
    intro actual
    exact expBaseNative_pure (values.1, actual)
  have hboth := expBaseSuffix_bind_words ["iterate:1"] ["iterate:2"]
    first second hfirst hsecond
  intro heap world result hrun
  apply hboth heap world result
  have labelOne : "iterate:" ++ toString (JInt.lit .i64 1).val = "iterate:1" := rfl
  have labelTwo : "iterate:" ++ toString (JInt.lit .i64 2).val = "iterate:2" := rfl
  simpa only [first, second, destructureTwo, expBaseObservedOps, labelOne, labelTwo,
    expBaseBind_assoc, expBaseBind_pure] using hrun

private def expBaseEnding (base : Int) : List String :=
  ["imag", "floatType", "convert:" ++ toString base, "log", "multiply", "sincos",
    "iterate:1", "iterate:2", "multiply", "multiply", "construct"]

private def expBaseWord (base : Int) : Nat → List String
  | 0 => ["float", "real", "exponential"] ++ expBaseEnding base
  | depth + 1 => ["float", "real"] ++ expBaseWord base depth ++ expBaseEnding base

private def expBaseWords (base : Int) (labels : List String) : Prop :=
  ∃ depth, labels = expBaseWord base depth

private theorem expBaseRepeat_snoc {A : Type} (word : List A) (n : Nat) :
    (List.replicate (n + 1) word).flatten = (List.replicate n word).flatten ++ word := by
  induction n with
  | zero => simp
  | succ n ih =>
      simpa only [List.replicate_succ, List.flatten_cons, List.append_assoc] using
        congrArg (fun rest => word ++ rest) ih

private theorem expBaseWord_closed (base : Int) (depth : Nat) :
    expBaseWord base depth =
      (List.replicate (depth + 1) ["float", "real"]).flatten ++ ["exponential"] ++
      (List.replicate (depth + 1) (expBaseEnding base)).flatten := by
  induction depth with
  | zero => simp [expBaseWord]
  | succ depth ih =>
      change (["float", "real"] ++ expBaseWord base depth) ++ expBaseEnding base =
        (["float", "real"] ++ (List.replicate (depth + 1) ["float", "real"]).flatten) ++
          ["exponential"] ++ (List.replicate (depth + 1 + 1) (expBaseEnding base)).flatten
      rw [ih, expBaseRepeat_snoc (expBaseEnding base) (depth + 1)]
      simp only [List.append_assoc]

private theorem expBaseWords_callTree (base : Int) (labels : List String)
    (h : expBaseWords base labels) : ExpBaseCallTree base labels := by
  obtain ⟨depth, rfl⟩ := h
  exact ⟨depth, expBaseWord_closed base depth⟩

private theorem expBaseWord_head (base : Int) (depth : Nat) :
    (expBaseWord base depth).head? = some "float" := by
  cases depth <;> rfl

private theorem expBaseWord_last (base : Int) (depth : Nat) :
    (expBaseWord base depth).getLast? = some "construct" := by
  cases depth with
  | zero => rfl
  | succ n =>
    change ((["float", "real"] ++ expBaseWord base n) ++ expBaseEnding base).getLast? = _
    rw [List.getLast?_append]
    rfl

private theorem expBaseSuffix_tail {E Ref V State Tag Target : Type}
    (view : V → FieldDescriptor Ref V)
    (ops : ExponentialBaseOps (FieldM E Ref V State) V Tag Target)
    (literal : JInt .i64) (t : Tag) (floating er : V) :
    expBaseSuffix (fun labels => labels = expBaseEnding literal.val)
      (do
        let imaginary ← (expBaseObservedOps ops).imag floating
        let target ← (expBaseObservedOps ops).floatType t
        let converted ← (expBaseObservedOps ops).convert target literal
        let logarithm ← (expBaseObservedOps ops).logarithm converted
        let theta ← (expBaseObservedOps ops).multiply imaginary logarithm
        let pair ← (expBaseObservedOps ops).sincos theta
        let values ← destructureTwo (E := E) view (expBaseObservedOps ops).iterate pair
        let re ← (expBaseObservedOps ops).multiply er values.2
        let im ← (expBaseObservedOps ops).multiply er values.1
        (expBaseObservedOps ops).construct re im) := by
  apply expBaseSuffix_bind_words ["imag"] _ _ _ (expBaseSuffix_observe _ _)
  intro imaginary
  apply expBaseSuffix_bind_words ["floatType"] _ _ _ (expBaseSuffix_observe _ _)
  intro target
  apply expBaseSuffix_bind_words ["convert:" ++ toString literal.val] _ _ _
    (expBaseSuffix_observe _ _)
  intro converted
  apply expBaseSuffix_bind_words ["log"] _ _ _ (expBaseSuffix_observe _ _)
  intro logarithm
  apply expBaseSuffix_bind_words ["multiply"] _ _ _ (expBaseSuffix_observe _ _)
  intro theta
  apply expBaseSuffix_bind_words ["sincos"] _ _ _ (expBaseSuffix_observe _ _)
  intro pair
  apply expBaseSuffix_bind_words ["iterate:1", "iterate:2"] _ _ _
    (expBaseSuffix_destructure view ops pair)
  intro values
  apply expBaseSuffix_bind_words ["multiply"] _ _ _ (expBaseSuffix_observe _ _)
  intro re
  apply expBaseSuffix_bind_words ["multiply"] _ _ _ (expBaseSuffix_observe _ _)
  intro im
  exact expBaseSuffix_observe _ _

private theorem expBaseSuffix_body {E Ref V State Tag Target : Type}
    (view : V → FieldDescriptor Ref V)
    (ops : ExponentialBaseOps (FieldM E Ref V State) V Tag Target)
    (literal : JInt .i64)
    (recursive : Tag → Complex V → FieldM E Ref V (ExpBaseTrace E Ref V State) V)
    (ih : ∀ t z, expBaseSuffix (expBaseWords literal.val) (recursive t z))
    (t : Tag) (z : Complex V) :
    expBaseSuffix (expBaseWords literal.val)
      (do
        let floating ← (expBaseObservedOps ops).floatValue z
        let real ← (expBaseObservedOps ops).real floating
        let er ← match (expBaseObservedOps ops).same real with
          | some (nextType, next) => recursive nextType next
          | none => (expBaseObservedOps ops).scalarExponential real
        let imaginary ← (expBaseObservedOps ops).imag floating
        let target ← (expBaseObservedOps ops).floatType t
        let converted ← (expBaseObservedOps ops).convert target literal
        let logarithm ← (expBaseObservedOps ops).logarithm converted
        let theta ← (expBaseObservedOps ops).multiply imaginary logarithm
        let pair ← (expBaseObservedOps ops).sincos theta
        let values ← destructureTwo (E := E) view (expBaseObservedOps ops).iterate pair
        let re ← (expBaseObservedOps ops).multiply er values.2
        let im ← (expBaseObservedOps ops).multiply er values.1
        (expBaseObservedOps ops).construct re im) := by
  let leafPath := fun labels => labels = ["exponential"] ∨ expBaseWords literal.val labels
  let tailPath := fun labels => labels = expBaseEnding literal.val
  let scalarAndTail := traceConcat leafPath tailPath
  let realAndRest := traceConcat (fun labels => labels = ["real"]) scalarAndTail
  let allCalls := traceConcat (fun labels => labels = ["float"]) realAndRest
  have hiTail : ∃ labels, tailPath labels := ⟨expBaseEnding literal.val, rfl⟩
  have hiLeaf : ∃ labels, leafPath labels := ⟨["exponential"], Or.inl rfl⟩
  have hiScalarAndTail := traceConcat_inhabited hiLeaf hiTail
  have hiRealAndRest := traceConcat_inhabited
    (left := fun labels => labels = ["real"]) ⟨["real"], rfl⟩ hiScalarAndTail
  apply expBaseSuffix_mono (left := allCalls)
  · intro labels h
    rcases h with ⟨first, afterFloat, hlabels, hfloat, real, afterReal, hafterFloat,
      hreal, middle, ending, hafterReal, hmiddle, hending⟩
    dsimp only [leafPath] at hmiddle
    dsimp only [tailPath] at hending
    rcases hmiddle with hleaf | ⟨depth, hrecursive⟩
    · refine ⟨0, ?_⟩
      simp only [hlabels, hfloat, hafterFloat, hreal, hafterReal, hleaf, hending,
        expBaseWord, List.append_assoc, List.cons_append, List.nil_append]
    · refine ⟨depth + 1, ?_⟩
      simp only [hlabels, hfloat, hafterFloat, hreal, hafterReal, hrecursive, hending,
        expBaseWord, List.append_assoc, List.cons_append, List.nil_append]
  · apply expBaseSuffix_bind _ _ _ _ (expBaseSuffix_observe _ _) _ hiRealAndRest
    intro floating
    apply expBaseSuffix_bind _ _ _ _ (expBaseSuffix_observe _ _) _ hiScalarAndTail
    intro real
    dsimp only [expBaseObservedOps]
    split
    · rename_i nextType nextValue _
      refine expBaseSuffix_bind _ _ _ _ ?_ (fun er => expBaseSuffix_tail view ops literal t floating er) hiTail
      exact expBaseSuffix_mono (fun labels h => Or.inr h) (ih nextType nextValue)
    · refine expBaseSuffix_bind _ _ _ _ ?_ (fun er => expBaseSuffix_tail view ops literal t floating er) hiTail
      exact expBaseSuffix_mono (fun labels h => Or.inl h) (expBaseSuffix_observe _ _)

private theorem expBaseSuffix_recursive {E Ref V State Tag Target : Type}
    (view : V → FieldDescriptor Ref V)
    (ops : ExponentialBaseOps (FieldM E Ref V State) V Tag Target)
    (literal : JInt .i64) :
    ∀ t z, expBaseSuffix (expBaseWords literal.val)
      (exponentialBaseComplex (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (FieldHeap Ref V) (StateT (ExpBaseTrace E Ref V State) Option))
          (ε := Error E)) view (expBaseObservedOps ops) literal t z) := by
  apply JuliaLean.base.complex.Models2Group9.exponentialBaseComplex.fixpoint_induct
    (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT (FieldHeap Ref V) (StateT (ExpBaseTrace E Ref V State) Option))
      (ε := Error E))
    (motive := fun (recursive : Tag → Complex V → FieldM E Ref V (ExpBaseTrace E Ref V State) V) => ∀ t z,
      expBaseSuffix (expBaseWords literal.val) (recursive t z))
  · exact Lean.Order.admissible_pi_apply
      (P := fun (_ : Tag) (run : Complex V → FieldM E Ref V (ExpBaseTrace E Ref V State) V) =>
        ∀ z, expBaseSuffix (expBaseWords literal.val) (run z))
      (fun _ => Lean.Order.admissible_pi_apply
        (P := fun (_ : Complex V) (run : FieldM E Ref V (ExpBaseTrace E Ref V State) V) =>
          expBaseSuffix (expBaseWords literal.val) run)
        (fun _ => expBaseSuffix_admissible _))
  · intro recursive ih t z
    exact expBaseSuffix_body view ops literal recursive ih t z

private theorem expBaseSuffix_audit {E Ref V State : Type} (base : Int)
    (action : FieldM E Ref V (ExpBaseTrace E Ref V State) V)
    (heap : FieldHeap Ref V) (state : State)
    (h : expBaseSuffix (expBaseWords base) action) :
    ExpBaseObservationAudit base heap state (action.run heap (state, [])) := by
  cases hr : action.run heap (state, []) with
  | none => simp [ExpBaseObservationAudit, expBaseObservation, hr, RootRecursiveAudit]
  | some result =>
      obtain ⟨suffix, hhistory, hsegment⟩ := h heap (state, []) result hr
      simp only [List.nil_append] at hhistory
      rcases result with ⟨⟨outcome, finalHeap⟩, finalState, history⟩
      dsimp only at hhistory hsegment
      subst history
      simp only [ExpBaseObservationAudit, expBaseObservation, hr, Option.map_some]
      cases outcome with
      | ok value =>
          obtain ⟨depth, hword⟩ := hsegment.2.1
          have hhead : (rootLabels suffix).head? = some "float" := by
            rw [hword]
            exact expBaseWord_head base depth
          have hlastLabel : (rootLabels suffix).getLast? = some "construct" := by
            rw [hword]
            exact expBaseWord_last base depth
          refine ⟨⟨hsegment.1, ?_, hsegment.2.2, ?_⟩,
            expBaseWords_callTree base _ ⟨depth, hword⟩⟩
          · cases suffix with
            | nil => simp [rootLabels] at hhead
            | cons first rest => exact ⟨first, rest, rfl, Option.some.inj hhead⟩
          · cases hlast : suffix.getLast? with
            | none => simp [rootLabels, List.getLast?_map, hlast] at hlastLabel
            | some last =>
                have hlabel : last.label = "construct" := by
                  simpa [rootLabels, List.getLast?_map, hlast] using hlastLabel
                exact ⟨last, rfl, by simp [hlabel]⟩
      | error error =>
          obtain ⟨completion, hcompletion⟩ := hsegment.2.1
          obtain ⟨depth, hword⟩ := hcompletion
          rcases hsegment.2.2 with ⟨earlier, last, hshape, hgood, herror⟩
          have hhead : (rootLabels suffix ++ completion).head? = some "float" := by
            rw [hword]
            exact expBaseWord_head base depth
          refine ⟨⟨hsegment.1, ?_, earlier, last, hshape, hgood, herror⟩,
            completion, expBaseWords_callTree base _ ⟨depth, hword⟩⟩
          cases suffix with
          | nil => simp at hshape
          | cons first rest => exact ⟨first, rest, rfl, Option.some.inj hhead⟩

theorem Exponential2ComplexEffectsReasonable_proven :
    Exponential2ComplexEffectsReasonable := by
  intro E Ref V State Tag Target view ops t z heap state
  exact expBaseSuffix_audit 2 _ heap state
    (expBaseSuffix_recursive view ops (JInt.lit .i64 2) t z)

theorem Exponential2ComplexEffects_proven : Exponential2ComplexEffects := by
  apply Exponential2ComplexEffectsReasonable_proven

theorem Exponential10ComplexEffectsReasonable_proven :
    Exponential10ComplexEffectsReasonable := by
  intro E Ref V State Tag Target view ops t z heap state
  exact expBaseSuffix_audit 10 _ heap state
    (expBaseSuffix_recursive view ops (JInt.lit .i64 10) t z)

theorem Exponential10ComplexEffects_proven : Exponential10ComplexEffects := by
  apply Exponential10ComplexEffectsReasonable_proven


private def logLiteralCall {Tag V : Type} (label : String)
    (arguments : List (LogArgument Tag V)) : Prop :=
  match label with
  | "convert" => ∃ tag number, arguments = [.typeTag tag, .integer number] ∧
      number.val ∈ [2, 3, 4, 5]
  | "equalZero" => ∃ value, arguments = [.value value, .integer (JInt.lit .i64 0)]
  | "halfLess" => ∃ value, arguments = [.float64 Fl64.half, .value value]
  | "subtractInt" => ∃ value, arguments = [.value value, .integer (JInt.lit .i64 1)]
  | "addInt" => ∃ value, arguments = [.value value, .integer (JInt.lit .i64 1)]
  | "divideInt" => ∃ value, arguments = [.value value, .integer (JInt.lit .i64 2)]
  | "indexed_first" => ∃ value, arguments = [.value value, .integer (JInt.lit .i64 1)]
  | "indexed_next" => ∃ value state,
      arguments = [.value value, .integer (JInt.lit .i64 2), .value state]
  | _ => True

private def logSegment {E Ref Tag V Other State A : Type}
    (initialHeap finalHeap : FieldHeap Ref V) (initialState finalState : State)
    (outcome : Except (Error E) A) (history : List (LogReceipt E Ref Tag V Other State)) : Prop :=
  LogLiteralArguments history ∧
  LogStateChain initialHeap finalHeap initialState finalState history ∧
  match outcome with
  | .ok _ => ∀ receipt ∈ history, LogFailure receipt = none
  | .error error => ∃ earlier last, history = earlier ++ [last] ∧
      (∀ receipt ∈ earlier, LogFailure receipt = none) ∧
      (LogFailure last = some error ∨ (LogFailure last = none ∧ LogLocalError error last))

private def logSuffix {E Ref Tag V Other State A : Type}
    (action : FieldM E Ref V (State × List (LogReceipt E Ref Tag V Other State)) A) : Prop :=
  ∀ heap world result,
    action.run heap world = some result →
    ∃ suffix, result.2.2 = world.2 ++ suffix ∧
      logSegment heap result.1.2 world.1 result.2.1 result.1.1 suffix

private theorem logSuffixAdmissible {E Ref Tag V Other State A : Type} :
    Lean.Order.admissible (logSuffix (E := E) (Ref := Ref) (Tag := Tag)
      (V := V) (Other := Other) (State := State) (A := A)) := by
  let P := fun heap (world : State × List (LogReceipt E Ref Tag V Other State))
      (result : (Except (Error E) A × FieldHeap Ref V) ×
        (State × List (LogReceipt E Ref Tag V Other State))) =>
    ∃ suffix, result.2.2 = world.2 ++ suffix ∧
      logSegment heap result.1.2 world.1 result.2.1 result.1.1 suffix
  unfold logSuffix
  exact Lean.Order.admissible_pi_apply
    (P := fun heap (run : StateT (State × List (LogReceipt E Ref Tag V Other State)) Option
        (Except (Error E) A × FieldHeap Ref V)) =>
      ∀ world result, run world = some result → P heap world result)
    (fun heap => Lean.Order.admissible_pi_apply
      (P := fun world (out : Option ((Except (Error E) A × FieldHeap Ref V) ×
          (State × List (LogReceipt E Ref Tag V Other State)))) =>
        ∀ result, out = some result → P heap world result)
      (fun world => Lean.Order.admissible_pi
        (fun out result => out = some result → P heap world result)
        (fun result => Lean.Order.Option.admissible_eq_some _ result)))

private theorem logChainAppend {E Ref Tag V Other State : Type}
    {initialHeap middleHeap finalHeap : FieldHeap Ref V}
    {initialState middleState finalState : State}
    {xs ys : List (LogReceipt E Ref Tag V Other State)}
    (hx : LogStateChain initialHeap middleHeap initialState middleState xs)
    (hy : LogStateChain middleHeap finalHeap middleState finalState ys) :
    LogStateChain initialHeap finalHeap initialState finalState (xs ++ ys) := by
  induction xs generalizing initialHeap initialState with
  | nil =>
      obtain ⟨rfl, rfl⟩ := hx
      exact hy
  | cons receipt rest ih =>
      exact ⟨hx.1, hx.2.1, ih hx.2.2⟩

private theorem logLiteralsAppend {E Ref Tag V Other State : Type}
    {xs ys : List (LogReceipt E Ref Tag V Other State)}
    (hx : LogLiteralArguments xs) (hy : LogLiteralArguments ys) :
    LogLiteralArguments (xs ++ ys) := by
  intro receipt hm
  rcases List.mem_append.mp hm with hm | hm
  · exact hx receipt hm
  · exact hy receipt hm

private theorem logSegmentAfterSuccess {E Ref Tag V Other State A B : Type}
    {initialHeap middleHeap finalHeap : FieldHeap Ref V}
    {initialState middleState finalState : State}
    {xs ys : List (LogReceipt E Ref Tag V Other State)}
    {value : A} {outcome : Except (Error E) B}
    (hx : logSegment initialHeap middleHeap initialState middleState (.ok value) xs)
    (hy : logSegment middleHeap finalHeap middleState finalState outcome ys) :
    logSegment initialHeap finalHeap initialState finalState outcome (xs ++ ys) := by
  refine ⟨logLiteralsAppend hx.1 hy.1, logChainAppend hx.2.1 hy.2.1, ?_⟩
  cases outcome with
  | ok value =>
      intro receipt hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hx.2.2 receipt hm
      · exact hy.2.2 receipt hm
  | error error =>
      obtain ⟨earlier, last, hhistory, hgood, hlast⟩ := hy.2.2
      refine ⟨xs ++ earlier, last, ?_, ?_, hlast⟩
      · simp only [hhistory, List.append_assoc]
      · intro receipt hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hx.2.2 receipt hm
        · exact hgood receipt hm

private theorem logSuffixBind {E Ref Tag V Other State A B : Type}
    (action : FieldM E Ref V (State × List (LogReceipt E Ref Tag V Other State)) A)
    (next : A → FieldM E Ref V (State × List (LogReceipt E Ref Tag V Other State)) B)
    (ha : logSuffix action) (hn : ∀ value, logSuffix (next value)) :
    logSuffix (action >>= next) := by
  intro heap world result hrun
  obtain ⟨state, beforeLog⟩ := world
  rw [nov21FieldBindRun] at hrun
  cases hfirst : action.run heap (state, beforeLog) with
  | none => simp [hfirst] at hrun
  | some old =>
      obtain ⟨xs, hxs, hx⟩ := ha heap (state, beforeLog) old hfirst
      obtain ⟨⟨outcome, middleHeap⟩, middleState, middleHistory⟩ := old
      dsimp only at hxs hx
      cases outcome with
      | error error =>
          simp only [hfirst, Option.some.injEq] at hrun
          subst result
          exact ⟨xs, hxs, hx.1, hx.2.1, hx.2.2⟩
      | ok value =>
          simp only [hfirst] at hrun
          obtain ⟨ys, hys, hy⟩ := hn value middleHeap (middleState, middleHistory) result hrun
          exact ⟨xs ++ ys, by simpa only [hxs, List.append_assoc] using hys,
            logSegmentAfterSuccess hx hy⟩

private theorem logSuffixPure {E Ref Tag V Other State A : Type} (value : A) :
    logSuffix (E := E) (Ref := Ref) (Tag := Tag) (V := V) (Other := Other) (State := State)
      (pure value) := by
  intro heap world result hrun
  obtain ⟨state, beforeLog⟩ := world
  change some ((.ok value, heap), (state, beforeLog)) = some result at hrun
  cases hrun
  refine ⟨[], by simp, ?_, ⟨rfl, rfl⟩, ?_⟩
  all_goals simp [LogLiteralArguments]

private theorem logLiteralSingleton {E Ref Tag V Other State A : Type}
    (label : String) (arguments : List (LogArgument Tag V))
    (pack : A → LogObservedResult V Other) (outcome : Except (Error E) A)
    (beforeHeap afterHeap : FieldHeap Ref V) (beforeState afterState : State)
    (h : logLiteralCall label arguments) :
    LogLiteralArguments
      [⟨label, arguments, outcome.map pack, beforeHeap, afterHeap, beforeState, afterState⟩] := by
  change ∀ (receipt : LogReceipt E Ref Tag V Other State), receipt ∈
    [⟨label, arguments, outcome.map pack, beforeHeap, afterHeap, beforeState, afterState⟩] →
    logLiteralCall receipt.label receipt.arguments
  intro receipt hm
  have heq : receipt =
      ⟨label, arguments, outcome.map pack, beforeHeap, afterHeap, beforeState, afterState⟩ := by
    simpa only [List.mem_singleton] using hm
  subst receipt
  exact h

private theorem logObserveRun {E Ref Tag V Other State A : Type}
    (label : String) (arguments : List (LogArgument Tag V))
    (pack : A → LogObservedResult V Other) (action : FieldM E Ref V State A)
    (heap : FieldHeap Ref V) (state : State) (history : List (LogReceipt E Ref Tag V Other State)) :
    (LogObserve label arguments pack action).run heap (state, history) =
      match action.run heap state with
      | none => none
      | some ((outcome, finalHeap), finalState) =>
        some ((outcome, finalHeap), (finalState, history ++ [
          ⟨label, arguments, outcome.map pack, heap, finalHeap, state, finalState⟩])) := rfl

private theorem logObserveBindRun {E Ref Tag V Other State A B : Type}
    (label : String) (arguments : List (LogArgument Tag V))
    (pack : A → LogObservedResult V Other) (action : FieldM E Ref V State A)
    (next : A → FieldM E Ref V (State × List (LogReceipt E Ref Tag V Other State)) B)
    (heap : FieldHeap Ref V) (state : State) (beforeLog : List (LogReceipt E Ref Tag V Other State)) :
    (LogObserve label arguments pack action >>= next).run heap (state, beforeLog) =
      match action.run heap state with
      | none => none
      | some ((.error error, afterHeap), afterState) =>
          some ((.error error, afterHeap), (afterState,
            beforeLog ++ [⟨label, arguments, .error error, heap, afterHeap, state, afterState⟩]))
      | some ((.ok value, afterHeap), afterState) =>
          (next value).run afterHeap (afterState,
            beforeLog ++ [⟨label, arguments, .ok (pack value), heap, afterHeap, state, afterState⟩]) := by
  rw [nov21FieldBindRun]
  cases h : action.run heap state with
  | none => simp [logObserveRun, h, Except.map]
  | some result =>
      obtain ⟨⟨outcome, afterHeap⟩, afterState⟩ := result
      cases outcome <;> simp [logObserveRun, h, Except.map]

private theorem logSuffixObserve {E Ref Tag V Other State A : Type}
    (label : String) (arguments : List (LogArgument Tag V))
    (pack : A → LogObservedResult V Other) (action : FieldM E Ref V State A)
    (hliteral : logLiteralCall label arguments) :
    logSuffix (LogObserve label arguments pack action) := by
  intro heap world result hrun
  obtain ⟨state, beforeLog⟩ := world
  cases hfirst : action.run heap state with
  | none => simp [logObserveRun, hfirst, Except.map] at hrun
  | some old =>
      obtain ⟨⟨outcome, afterHeap⟩, afterState⟩ := old
      simp only [logObserveRun, hfirst, Except.map, Option.some.injEq] at hrun
      subst result
      refine ⟨[⟨label, arguments, outcome.map pack, heap, afterHeap, state, afterState⟩], rfl,
        logLiteralSingleton label arguments pack outcome heap afterHeap state afterState hliteral,
        ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
      cases outcome with
      | ok value => simp [LogFailure, Except.map]
      | error error =>
          refine ⟨[], _, rfl, by simp, Or.inl rfl⟩

private theorem logSuffixObserveNative {E Ref Tag V Other State A B : Type}
    (label : String) (arguments : List (LogArgument Tag V))
    (pack : A → LogObservedResult V Other) (action : FieldM E Ref V State A)
    (next : A → FieldM E Ref V (State × List (LogReceipt E Ref Tag V Other State)) B)
    (hliteral : logLiteralCall label arguments)
    (hlabel : label ∈ ["indexed_first", "indexed_next"])
    (hnative : ∀ value, expBaseNative (next value)) :
    logSuffix (LogObserve label arguments pack action >>= next) := by
  intro heap world result hrun
  obtain ⟨state, beforeLog⟩ := world
  rw [logObserveBindRun] at hrun
  cases hfirst : action.run heap state with
  | none => simp [hfirst] at hrun
  | some old =>
      obtain ⟨⟨outcome, afterHeap⟩, afterState⟩ := old
      cases outcome with
      | error error =>
          simp only [hfirst, Option.some.injEq] at hrun
          subst result
          refine ⟨[⟨label, arguments, .error error, heap, afterHeap, state, afterState⟩], rfl,
            logLiteralSingleton label arguments pack (.error error) heap afterHeap state afterState hliteral,
            ⟨rfl, rfl, rfl, rfl⟩, [], _, rfl, by simp, Or.inl rfl⟩
      | ok value =>
          let receipt : LogReceipt E Ref Tag V Other State :=
            ⟨label, arguments, .ok (pack value), heap, afterHeap, state, afterState⟩
          obtain ⟨nativeOutcome, hn, he⟩ := hnative value afterHeap (afterState, beforeLog ++ [receipt])
          simp only [hfirst] at hrun
          change (next value).run afterHeap (afterState, beforeLog ++ [receipt]) = some result at hrun
          rw [hn] at hrun
          cases hrun
          refine ⟨[receipt], rfl,
            logLiteralSingleton label arguments pack (.ok value) heap afterHeap state afterState hliteral,
            ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
          cases nativeOutcome with
          | ok answer => simp [receipt, LogFailure]
          | error error =>
              refine ⟨[], receipt, rfl, by simp, Or.inr ⟨rfl, ?_⟩⟩
              exact Or.inr ⟨hlabel, he error rfl⟩

private theorem logSuffixCheck {E Ref Tag V Other State : Type}
    (label : String) (arguments : List (LogArgument Tag V))
    (action : FieldM E Ref V State (PredicateValue Other))
    (hliteral : logLiteralCall label arguments)
    (hlabel : label ∈ ["less", "equalZero", "halfLess", "lessEqual"]) :
    logSuffix (LogObserve label arguments .predicate action >>= logCondition (E := E)) := by
  intro heap world result hrun
  obtain ⟨state, beforeLog⟩ := world
  rw [logObserveBindRun] at hrun
  cases hfirst : action.run heap state with
  | none => simp [hfirst] at hrun
  | some old =>
      obtain ⟨⟨outcome, afterHeap⟩, afterState⟩ := old
      cases outcome with
      | error error =>
          simp only [hfirst, Option.some.injEq] at hrun
          subst result
          refine ⟨[⟨label, arguments, .error error, heap, afterHeap, state, afterState⟩], rfl,
            logLiteralSingleton label arguments .predicate (.error error)
              heap afterHeap state afterState hliteral,
            ⟨rfl, rfl, rfl, rfl⟩, [], _, rfl, by simp, Or.inl rfl⟩
      | ok value =>
          cases value with
          | boolean truth =>
              simp only [hfirst] at hrun
              change some ((.ok truth, afterHeap), (afterState,
                beforeLog ++ [⟨label, arguments, .ok (.predicate (.boolean truth)),
                  heap, afterHeap, state, afterState⟩])) = some result at hrun
              cases hrun
              refine ⟨[⟨label, arguments, .ok (.predicate (.boolean truth)),
                  heap, afterHeap, state, afterState⟩], rfl,
                logLiteralSingleton label arguments .predicate (.ok (.boolean truth))
                  heap afterHeap state afterState hliteral,
                ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
              simp [LogFailure]
          | other other =>
              simp only [hfirst] at hrun
              change some ((.error (.typeError "log Boolean condition"), afterHeap), (afterState,
                beforeLog ++ [⟨label, arguments, .ok (.predicate (.other other)),
                  heap, afterHeap, state, afterState⟩])) = some result at hrun
              cases hrun
              refine ⟨[⟨label, arguments, .ok (.predicate (.other other)),
                  heap, afterHeap, state, afterState⟩], rfl,
                logLiteralSingleton label arguments .predicate (.ok (.other other))
                  heap afterHeap state afterState hliteral,
                ⟨rfl, rfl, rfl, rfl⟩, [], _, rfl, by simp,
                Or.inr ⟨rfl, Or.inl ⟨rfl, hlabel, other, rfl⟩⟩⟩

private theorem logSuffixCheckBind {E Ref Tag V Other State B : Type}
    (label : String) (arguments : List (LogArgument Tag V))
    (action : FieldM E Ref V State (PredicateValue Other))
    (next : Bool → FieldM E Ref V (State × List (LogReceipt E Ref Tag V Other State)) B)
    (hliteral : logLiteralCall label arguments)
    (hlabel : label ∈ ["less", "equalZero", "halfLess", "lessEqual"])
    (hn : ∀ truth, logSuffix (next truth)) :
    logSuffix (LogObserve label arguments .predicate action >>= fun predicate =>
      logCondition (E := E) predicate >>= next) := by
  rw [← expBaseBind_assoc]
  exact logSuffixBind _ next (logSuffixCheck label arguments action hliteral hlabel) hn

private theorem logSuffixDestructure {E Ref Tag V Other State : Type}
    (view : V → FieldDescriptor Ref V)
    (ops : LogComplexOps (FieldM E Ref V State) Tag V Other) (value : V) :
    logSuffix (destructureTwo (E := E) view (LogObservedOps ops).iteration value) := by
  let first : FieldM E Ref V (State × List (LogReceipt E Ref Tag V Other State)) (V × V) := do
    let result ← LogObserve "indexed_first" [.value value, .integer (JInt.lit .i64 1)]
      .value (ops.iteration.first value (JInt.lit .i64 1))
    let actual ← getfieldFixed (E := E) view result .first
    let state ← getfieldFixed (E := E) view result .second
    pure (actual, state)
  let second : V × V → FieldM E Ref V (State × List (LogReceipt E Ref Tag V Other State)) (V × V) :=
    fun values => do
      let result ← LogObserve "indexed_next"
        [.value value, .integer (JInt.lit .i64 2), .value values.2]
        .value (ops.iteration.next value (JInt.lit .i64 2) values.2)
      let actual ← getfieldFixed (E := E) view result .first
      pure (values.1, actual)
  have hfirst : logSuffix first := by
    apply logSuffixObserveNative _ _ _ _ _ (by simp [logLiteralCall]) (by simp)
    intro result
    apply expBaseNative_bind _ _ (expBaseNative_read view result .first)
    intro actual
    apply expBaseNative_bind _ _ (expBaseNative_read view result .second)
    intro state
    exact expBaseNative_pure (actual, state)
  have hsecond : ∀ values, logSuffix (second values) := by
    intro values
    apply logSuffixObserveNative _ _ _ _ _ (by simp [logLiteralCall]) (by simp)
    intro result
    apply expBaseNative_bind _ _ (expBaseNative_read view result .first)
    intro actual
    exact expBaseNative_pure (values.1, actual)
  have hboth := logSuffixBind first second hfirst hsecond
  intro heap world result hrun
  apply hboth heap world result
  simpa only [first, second, destructureTwo, LogObservedOps,
    expBaseBind_assoc, expBaseBind_pure] using hrun

private theorem logSuffixNearUnit {E Ref Tag V Other State : Type}
    (ops : LogComplexOps (FieldM E Ref V State) Tag V Other)
    (k beta rho t1 t2 : V) :
    logSuffix (logNearUnit (E := E) (LogObservedOps ops) k beta rho t1 t2) := by
  apply logSuffixCheckBind _ _ _ _ (by simp [logLiteralCall]) (by simp)
  intro zero
  cases zero with
  | false => exact logSuffixPure false
  | true =>
      apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
      intro square
      apply logSuffixCheckBind _ _ _ _ (by simp [logLiteralCall]) (by simp)
      intro half
      cases half with
      | false => exact logSuffixPure false
      | true =>
          apply logSuffixCheckBind _ _ _ _ (by simp [logLiteralCall]) (by simp)
          intro le
          cases le with
          | true => exact logSuffixPure true
          | false => exact logSuffixCheck _ _ _ (by simp [logLiteralCall]) (by simp)

private theorem logRecursiveSuffix {E Ref Tag V Other State : Type}
    (ops : LogComplexOps (FieldM E Ref V State) Tag V Other)
    (view : V → FieldDescriptor Ref V) :
    ∀ original, logSuffix
      (logComplexFull (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (FieldHeap Ref V)
            (StateT (State × List (LogReceipt E Ref Tag V Other State)) Option)) (ε := Error E))
        view (LogObservedOps ops) original) := by
  apply JuliaLean.base.complex.Models2Group9.logComplexFull.fixpoint_induct
    (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT (FieldHeap Ref V)
        (StateT (State × List (LogReceipt E Ref Tag V Other State)) Option)) (ε := Error E))
    (motive := fun (recursive : Complex V →
      FieldM E Ref V (State × List (LogReceipt E Ref Tag V Other State)) V) => ∀ original, logSuffix (recursive original))
  · exact Lean.Order.admissible_pi_apply
      (P := fun (_ : Complex V) (run :
        FieldM E Ref V (State × List (LogReceipt E Ref Tag V Other State)) V) => logSuffix run)
      (fun _ => logSuffixAdmissible)
  · intro recursive ih original
    let logarithm := fun value => match ops.sameLog value with
      | some next => recursive next
      | none => (LogObservedOps ops).logOther value
    have hlog : ∀ value, logSuffix (logarithm value) := by
      intro value
      dsimp only [logarithm]
      cases h : ops.sameLog value with
      | some next => exact ih next
      | none => exact logSuffixObserve _ _ _ _ (by simp [logLiteralCall])
    apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
    intro z
    apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
    intro real
    apply logSuffixBind _ _ (logSuffixObserve "convert"
      [.typeTag (ops.typeOf real), .integer (JInt.lit .i64 5)] .value _
      (by exact ⟨ops.typeOf real, JInt.lit .i64 5, rfl, by decide⟩))
    intro five
    apply logSuffixBind _ _ (logSuffixObserve "convert"
      [.typeTag (ops.typeOf real), .integer (JInt.lit .i64 4)] .value _
      (by exact ⟨ops.typeOf real, JInt.lit .i64 4, rfl, by decide⟩))
    intro four
    apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
    intro t1
    apply logSuffixBind _ _ (logSuffixObserve "convert"
      [.typeTag (ops.typeOf real), .integer (JInt.lit .i64 3)] .value _
      (by exact ⟨ops.typeOf real, JInt.lit .i64 3, rfl, by decide⟩))
    intro t2
    apply logSuffixBind _ _ (logSuffixObserve "convert"
      [.typeTag (ops.typeOf real), .integer (JInt.lit .i64 2)] .value _
      (by exact ⟨ops.typeOf real, JInt.lit .i64 2, rfl, by decide⟩))
    intro two
    apply logSuffixBind _ _ (hlog two)
    intro ln2
    apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
    intro parts
    apply logSuffixBind _ _ (logSuffixDestructure view ops parts)
    rintro ⟨x, y⟩
    apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
    intro scaled
    apply logSuffixBind _ _ (logSuffixDestructure view ops scaled)
    rintro ⟨rho, k⟩
    apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
    intro ax
    apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
    intro ay
    apply logSuffixCheckBind _ _ _ _ (by simp [logLiteralCall]) (by simp)
    intro ordered
    cases ordered <;> apply logSuffixBind _ _ (logSuffixNearUnit ops _ _ _ _ _)
    all_goals
      intro near
      cases near with
      | true =>
          simp only [Bool.false_eq_true, if_false, if_true, eq_self]
          apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
          intro minus
          apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
          intro plus
          apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
          intro product
          apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
          intro square
          apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
          intro sum
          apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
          intro logarithm
          apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
          intro magnitude
          apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
          intro angle
          exact logSuffixObserve _ _ _ _ (by simp [logLiteralCall])
      | false =>
          simp only [Bool.false_eq_true, if_false, if_true, eq_self]
          apply logSuffixBind _ _ (hlog rho)
          intro logarithm
          apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
          intro half
          apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
          intro scaledLog
          apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
          intro magnitude
          apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
          intro angle
          exact logSuffixObserve _ _ _ _ (by simp [logLiteralCall])

private theorem logTotal_pure {E Ref V State A : Type} (value : A) :
    LogTotal (pure value : FieldM E Ref V State A) := by
  intro heap state
  exact ⟨((.ok value, heap), state), rfl⟩

private theorem logTotal_throw {E Ref V State A : Type} (error : Error E) :
    LogTotal (throwThe (Error E) error : FieldM E Ref V State A) := by
  intro heap state
  exact ⟨((.error error, heap), state), rfl⟩

private theorem logTotal_bind {E Ref V State A B : Type}
    (action : FieldM E Ref V State A) (next : A → FieldM E Ref V State B)
    (hfirst : LogTotal action) (hnext : ∀ value, LogTotal (next value)) :
    LogTotal (action >>= next) := by
  intro heap state
  obtain ⟨⟨⟨outcome, afterHeap⟩, afterState⟩, hrun⟩ := hfirst heap state
  cases outcome with
  | error error =>
      exact ⟨((.error error, afterHeap), afterState), by
        simp only [nov21FieldBindRun, hrun]⟩
  | ok value =>
      obtain ⟨result, hresult⟩ := hnext value afterHeap afterState
      exact ⟨result, by simp only [nov21FieldBindRun, hrun, hresult]⟩

private theorem logTotal_read {E Ref V State : Type}
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex) :
    LogTotal (getfieldFixed (m := FieldM E Ref V State) (E := E) view value index) := by
  intro heap state
  rcases nov21FieldNativeReadCases (E := E) view value index heap state with
    h | h | h | ⟨actual, h⟩
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩

private theorem logTotal_destructure {E Ref V State : Type}
    (view : V → FieldDescriptor Ref V) (iteration : IndexedIterateOps (FieldM E Ref V State) V)
    (value : V)
    (hfirst : ∀ value index, LogTotal (iteration.first value index))
    (hnext : ∀ value index state, LogTotal (iteration.next value index state)) :
    LogTotal (destructureTwo (E := E) view iteration value) := by
  apply logTotal_bind _ _ (hfirst value (JInt.lit .i64 1))
  intro first
  apply logTotal_bind _ _ (logTotal_read view first .first)
  intro actual
  apply logTotal_bind _ _ (logTotal_read view first .second)
  intro state
  apply logTotal_bind _ _ (hnext value (JInt.lit .i64 2) state)
  intro second
  apply logTotal_bind _ _ (logTotal_read view second .first)
  intro other
  exact logTotal_pure (actual, other)

private theorem logTotal_condition {E Ref V Other State : Type} (value : PredicateValue Other) :
    LogTotal (logCondition (m := FieldM E Ref V State) (E := E) value) := by
  cases value with
  | boolean truth => exact logTotal_pure truth
  | other value => exact logTotal_throw (.typeError "log Boolean condition")

private theorem logTotal_nearUnit {E Ref Tag V Other State : Type}
    (ops : LogComplexOps (FieldM E Ref V State) Tag V Other)
    (k beta rho t1 t2 : V)
    (hzero : ∀ value zero, LogTotal (ops.equalZero value zero))
    (hmultiply : ∀ a b, LogTotal (ops.multiply a b))
    (hhalf : ∀ half value, LogTotal (ops.halfLess half value))
    (hle : ∀ a b, LogTotal (ops.lessEqual a b))
    (hless : ∀ a b, LogTotal (ops.less a b)) :
    LogTotal (logNearUnit (E := E) ops k beta rho t1 t2) := by
  apply logTotal_bind _ _ (hzero k (JInt.lit .i64 0))
  intro zeroResult
  apply logTotal_bind _ _ (logTotal_condition zeroResult)
  intro zero
  cases zero with
  | false => exact logTotal_pure false
  | true =>
      apply logTotal_bind _ _ (hmultiply beta beta)
      intro square
      apply logTotal_bind _ _ (hhalf Fl64.half square)
      intro halfResult
      apply logTotal_bind _ _ (logTotal_condition halfResult)
      intro half
      cases half with
      | false => exact logTotal_pure false
      | true =>
          apply logTotal_bind _ _ (hle beta t1)
          intro leResult
          apply logTotal_bind _ _ (logTotal_condition leResult)
          intro le
          cases le with
          | true => exact logTotal_pure true
          | false =>
              apply logTotal_bind _ _ (hless rho t2)
              intro lessResult
              exact logTotal_condition lessResult

private theorem logTotal_observe {E Ref Tag V Other State A : Type}
    (label : String) (arguments : List (LogArgument Tag V))
    (pack : A → LogObservedResult V Other) (action : FieldM E Ref V State A)
    (h : LogTotal action) : LogTotal (LogObserve label arguments pack action) := by
  intro heap world
  rcases world with ⟨state, history⟩
  obtain ⟨⟨⟨outcome, finalHeap⟩, finalState⟩, hrun⟩ := h heap state
  refine ⟨((outcome, finalHeap), (finalState, history ++
    [{ label, arguments, outcome := outcome.map pack, beforeHeap := heap,
       afterHeap := finalHeap, beforeState := state, afterState := finalState }])), ?_⟩
  simp only [logObserveRun, hrun, Except.map]

private theorem logTotal_observedOps {E Ref Tag V Other State : Type}
    (ops : LogComplexOps (FieldM E Ref V State) Tag V Other)
    (h : LogCalleesTotal ops) : LogCalleesTotal (LogObservedOps ops) := by
  rcases h with ⟨hfloat, hreal, hconvert, hdivide, hlog, hreim, hssqs, hfirst, hnext,
    habs, hless, hzero, hhalf, hle, hmul, hsub, haddInt, hadd, hlog1p, hdivInt, hangle,
    hconstruct⟩
  exact ⟨
    fun z => logTotal_observe _ _ _ _ (hfloat z),
    fun value => logTotal_observe _ _ _ _ (hreal value),
    fun tag number => logTotal_observe _ _ _ _ (hconvert tag number),
    fun a b => logTotal_observe _ _ _ _ (hdivide a b),
    fun value => logTotal_observe _ _ _ _ (hlog value),
    fun value => logTotal_observe _ _ _ _ (hreim value),
    fun x y => logTotal_observe _ _ _ _ (hssqs x y),
    fun value index => logTotal_observe _ _ _ _ (hfirst value index),
    fun value index state => logTotal_observe _ _ _ _ (hnext value index state),
    fun value => logTotal_observe _ _ _ _ (habs value),
    fun a b => logTotal_observe _ _ _ _ (hless a b),
    fun value zero => logTotal_observe _ _ _ _ (hzero value zero),
    fun half value => logTotal_observe _ _ _ _ (hhalf half value),
    fun a b => logTotal_observe _ _ _ _ (hle a b),
    fun a b => logTotal_observe _ _ _ _ (hmul a b),
    fun value one => logTotal_observe _ _ _ _ (hsub value one),
    fun value one => logTotal_observe _ _ _ _ (haddInt value one),
    fun a b => logTotal_observe _ _ _ _ (hadd a b),
    fun value => logTotal_observe _ _ _ _ (hlog1p value),
    fun value two => logTotal_observe _ _ _ _ (hdivInt value two),
    fun value => logTotal_observe _ _ _ _ (hangle value),
    fun real imag => logTotal_observe _ _ _ _ (hconstruct real imag)⟩

private theorem logTotal_body {E Ref Tag V Other State : Type}
    (ops : LogComplexOps (FieldM E Ref V State) Tag V Other)
    (view : V → FieldDescriptor Ref V) (original : Complex V)
    (hsame : ∀ value, ops.sameLog value = none) (htotal : LogCalleesTotal ops) :
    LogTotal (logComplexFull (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT (FieldHeap Ref V) (StateT State Option)) (ε := Error E))
      view ops original) := by
  rcases htotal with ⟨hfloat, hreal, hconvert, hdivide, hlog, hreim, hssqs, hfirst, hnext,
    habs, hless, hzero, hhalf, hle, hmul, hsub, haddInt, hadd, hlog1p, hdivInt, hangle,
    hconstruct⟩
  unfold logComplexFull
  simp only [hsame]
  apply logTotal_bind _ _ (hfloat original)
  intro z
  apply logTotal_bind _ _ (hreal z)
  intro real
  apply logTotal_bind _ _ (hconvert (ops.typeOf real) (JInt.lit .i64 5))
  intro five
  apply logTotal_bind _ _ (hconvert (ops.typeOf real) (JInt.lit .i64 4))
  intro four
  apply logTotal_bind _ _ (hdivide five four)
  intro t1
  apply logTotal_bind _ _ (hconvert (ops.typeOf real) (JInt.lit .i64 3))
  intro t2
  apply logTotal_bind _ _ (hconvert (ops.typeOf real) (JInt.lit .i64 2))
  intro two
  apply logTotal_bind _ _ (hlog two)
  intro ln2
  apply logTotal_bind _ _ (hreim z)
  intro parts
  apply logTotal_bind _ _ (logTotal_destructure view ops.iteration parts hfirst hnext)
  rintro ⟨x, y⟩
  apply logTotal_bind _ _ (hssqs x y)
  intro scaled
  apply logTotal_bind _ _ (logTotal_destructure view ops.iteration scaled hfirst hnext)
  rintro ⟨rho, k⟩
  apply logTotal_bind _ _ (habs x)
  intro ax
  apply logTotal_bind _ _ (habs y)
  intro ay
  apply logTotal_bind _ _ (hless ax ay)
  intro orderedResult
  apply logTotal_bind _ _ (logTotal_condition orderedResult)
  intro ordered
  cases ordered <;>
    apply logTotal_bind _ _ (logTotal_nearUnit ops _ _ _ _ _ hzero hmul hhalf hle hless)
  all_goals
    intro near
    cases near with
    | true =>
        simp only [Bool.false_eq_true, if_false, if_true, eq_self]
        apply logTotal_bind _ _ (hsub _ (JInt.lit .i64 1))
        intro minus
        apply logTotal_bind _ _ (haddInt _ (JInt.lit .i64 1))
        intro plus
        apply logTotal_bind _ _ (hmul minus plus)
        intro product
        apply logTotal_bind _ _ (hmul _ _)
        intro square
        apply logTotal_bind _ _ (hadd product square)
        intro sum
        apply logTotal_bind _ _ (hlog1p sum)
        intro logarithm
        apply logTotal_bind _ _ (hdivInt logarithm (JInt.lit .i64 2))
        intro magnitude
        apply logTotal_bind _ _ (hangle z)
        intro angle
        exact hconstruct magnitude angle
    | false =>
        simp only [Bool.false_eq_true, if_false, if_true, eq_self]
        apply logTotal_bind _ _ (hlog rho)
        intro logarithm
        apply logTotal_bind _ _ (hdivInt logarithm (JInt.lit .i64 2))
        intro half
        apply logTotal_bind _ _ (hmul k ln2)
        intro scaledLog
        apply logTotal_bind _ _ (hadd half scaledLog)
        intro magnitude
        apply logTotal_bind _ _ (hangle z)
        intro angle
        exact hconstruct magnitude angle

private theorem logNoNewDivergence
    (E Ref Tag V Other State : Type)
    (ops : LogComplexOps (FieldM E Ref V State) Tag V Other)
    (view : V → FieldDescriptor Ref V) (original : Complex V)
    (heap : FieldHeap Ref V) (state : State) :
    (logComplexFull (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT (FieldHeap Ref V)
          (StateT (State × List (LogReceipt E Ref Tag V Other State)) Option))
        (ε := Error E)) view (LogObservedOps ops) original).run heap (state, []) = none →
      ¬ ((∀ value, ops.sameLog value = none) ∧ LogCalleesTotal ops) := by
  intro hnone hfinite
  obtain ⟨observed, hsome⟩ := logTotal_body (LogObservedOps ops) view original
    hfinite.1 (logTotal_observedOps ops hfinite.2) heap (state, [])
  rw [hnone] at hsome
  cases hsome

private def logRecursiveLeaf {E Ref Tag V Other State : Type}
    (ops : LogComplexOps (FieldM E Ref V State) Tag V Other)
    (view : V → FieldDescriptor Ref V) (value : V) :
    FieldM E Ref V (State × List (LogReceipt E Ref Tag V Other State)) V :=
  match ops.sameLog value with
  | some next => logComplexFull (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT (FieldHeap Ref V)
          (StateT (State × List (LogReceipt E Ref Tag V Other State)) Option))
        (ε := Error E)) view (LogObservedOps ops) next
  | none => (LogObservedOps ops).logOther value

private theorem logRecursiveLeafSuffix {E Ref Tag V Other State : Type}
    (ops : LogComplexOps (FieldM E Ref V State) Tag V Other)
    (view : V → FieldDescriptor Ref V) (value : V) :
    logSuffix (logRecursiveLeaf ops view value) := by
  unfold logRecursiveLeaf
  cases h : ops.sameLog value with
  | some next => exact logRecursiveSuffix ops view next
  | none => exact logSuffixObserve _ _ _ _ (by simp [logLiteralCall])

private def logAfterOpening {E Ref Tag V Other State : Type}
    (ops : LogComplexOps (FieldM E Ref V State) Tag V Other)
    (view : V → FieldDescriptor Ref V) (z t1 t2 two : V) :
    FieldM E Ref V (State × List (LogReceipt E Ref Tag V Other State)) V := do
  let ln2 ← logRecursiveLeaf ops view two
  let parts ← (LogObservedOps ops).reim z
  let (x, y) ← destructureTwo (E := E) view (LogObservedOps ops).iteration parts
  let scaled ← (LogObservedOps ops).ssqs x y
  let (rho, k) ← destructureTwo (E := E) view (LogObservedOps ops).iteration scaled
  let ax ← (LogObservedOps ops).abs x
  let ay ← (LogObservedOps ops).abs y
  let ordered ← logCondition (E := E) (← (LogObservedOps ops).less ax ay)
  let (theta, beta) := if ordered then (ax, ay) else (ay, ax)
  let near ← logNearUnit (E := E) (LogObservedOps ops) k beta rho t1 t2
  let magnitude ← if near then do
      let minus ← (LogObservedOps ops).subtractInt beta (JInt.lit .i64 1)
      let plus ← (LogObservedOps ops).addInt beta (JInt.lit .i64 1)
      let product ← (LogObservedOps ops).multiply minus plus
      let square ← (LogObservedOps ops).multiply theta theta
      let sum ← (LogObservedOps ops).add product square
      let logarithm ← (LogObservedOps ops).log1p sum
      (LogObservedOps ops).divideInt logarithm (JInt.lit .i64 2)
    else do
      let logarithm ← logRecursiveLeaf ops view rho
      let half ← (LogObservedOps ops).divideInt logarithm (JInt.lit .i64 2)
      let scaledLog ← (LogObservedOps ops).multiply k ln2
      (LogObservedOps ops).add half scaledLog
  let angle ← (LogObservedOps ops).angle z
  (LogObservedOps ops).construct magnitude angle

private theorem logAfterOpeningSuffix {E Ref Tag V Other State : Type}
    (ops : LogComplexOps (FieldM E Ref V State) Tag V Other)
    (view : V → FieldDescriptor Ref V) (z t1 t2 two : V) :
    logSuffix (logAfterOpening ops view z t1 t2 two) := by
  apply logSuffixBind _ _ (logRecursiveLeafSuffix ops view two)
  intro ln2
  apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
  intro parts
  apply logSuffixBind _ _ (logSuffixDestructure view ops parts)
  rintro ⟨x, y⟩
  apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
  intro scaled
  apply logSuffixBind _ _ (logSuffixDestructure view ops scaled)
  rintro ⟨rho, k⟩
  apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
  intro ax
  apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
  intro ay
  apply logSuffixCheckBind _ _ _ _ (by simp [logLiteralCall]) (by simp)
  intro ordered
  cases ordered <;> apply logSuffixBind _ _ (logSuffixNearUnit ops _ _ _ _ _)
  all_goals
    intro near
    cases near with
    | true =>
        simp only [Bool.false_eq_true, if_false, if_true, eq_self]
        apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
        intro minus
        apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
        intro plus
        apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
        intro product
        apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
        intro square
        apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
        intro sum
        apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
        intro logarithm
        apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
        intro magnitude
        apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
        intro angle
        exact logSuffixObserve _ _ _ _ (by simp [logLiteralCall])
    | false =>
        simp only [Bool.false_eq_true, if_false, if_true, eq_self]
        apply logSuffixBind _ _ (logRecursiveLeafSuffix ops view rho)
        intro logarithm
        apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
        intro half
        apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
        intro scaledLog
        apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
        intro magnitude
        apply logSuffixBind _ _ (logSuffixObserve _ _ _ _ (by simp [logLiteralCall]))
        intro angle
        exact logSuffixObserve _ _ _ _ (by simp [logLiteralCall])

private def logFinalConstructor {E Ref Tag V Other State : Type}
    (action : FieldM E Ref V (State × List (LogReceipt E Ref Tag V Other State)) V) : Prop :=
  ∀ heap world value finalHeap finalState history,
    action.run heap world = some ((.ok value, finalHeap), (finalState, history)) →
    ∃ last, history.getLast? = some last ∧ last.label = "construct" ∧
      last.outcome = .ok (.value value)

private theorem logFinalBind {E Ref Tag V Other State A : Type}
    (action : FieldM E Ref V (State × List (LogReceipt E Ref Tag V Other State)) A)
    (next : A → FieldM E Ref V (State × List (LogReceipt E Ref Tag V Other State)) V)
    (hn : ∀ value, logFinalConstructor (next value)) :
    logFinalConstructor (action >>= next) := by
  intro heap world value finalHeap finalState history hrun
  rw [nov21FieldBindRun] at hrun
  cases hfirst : action.run heap world with
  | none => simp [hfirst] at hrun
  | some result =>
      rcases result with ⟨⟨outcome, afterHeap⟩, afterWorld⟩
      cases outcome with
      | error error => simp [hfirst] at hrun
      | ok actual =>
          exact hn actual afterHeap afterWorld value finalHeap finalState history
            (by simpa only [hfirst] using hrun)

private theorem logFinalObserve {E Ref Tag V Other State : Type}
    (arguments : List (LogArgument Tag V)) (action : FieldM E Ref V State V) :
    logFinalConstructor (LogObserve "construct" arguments (.value : V → LogObservedResult V Other)
      action) := by
  intro heap world value finalHeap finalState history hrun
  rcases world with ⟨state, beforeLog⟩
  cases hfirst : action.run heap state with
  | none => simp [logObserveRun, hfirst, Except.map] at hrun
  | some result =>
      rcases result with ⟨⟨outcome, afterHeap⟩, afterState⟩
      cases outcome with
      | error error => simp [logObserveRun, hfirst, Except.map] at hrun
      | ok actual =>
          let receipt : LogReceipt E Ref Tag V Other State :=
            ⟨"construct", arguments, .ok (.value actual), heap, afterHeap, state, afterState⟩
          have heq : (((.ok actual : Except (Error E) V), afterHeap),
              (afterState, beforeLog ++ [receipt])) =
              ((.ok value, finalHeap), (finalState, history)) := by
            apply Option.some.inj
            simpa only [logObserveRun, hfirst, Except.map] using hrun
          have hv : actual = value := Except.ok.inj
            (congrArg (fun answer => answer.1.1) heq)
          have hh : history = beforeLog ++ [receipt] :=
            (congrArg (fun answer => answer.2.2) heq).symm
          refine ⟨receipt, ?_, rfl, ?_⟩
          · simp [hh]
          · simp only [receipt, hv]

private theorem logAfterOpeningFinal {E Ref Tag V Other State : Type}
    (ops : LogComplexOps (FieldM E Ref V State) Tag V Other)
    (view : V → FieldDescriptor Ref V) (z t1 t2 two : V) :
    logFinalConstructor (logAfterOpening ops view z t1 t2 two) := by
  apply logFinalBind
  intro ln2
  apply logFinalBind
  intro parts
  apply logFinalBind
  rintro ⟨x, y⟩
  apply logFinalBind
  intro scaled
  apply logFinalBind
  rintro ⟨rho, k⟩
  apply logFinalBind
  intro ax
  apply logFinalBind
  intro ay
  apply logFinalBind
  intro orderedResult
  apply logFinalBind
  intro ordered
  cases ordered <;> apply logFinalBind
  all_goals
    intro near
    cases near <;> simp only [Bool.false_eq_true, if_false, if_true, eq_self]
    all_goals repeat' (first | exact logFinalObserve _ _ | (apply logFinalBind; intro))

private theorem logComplexFinal {E Ref Tag V Other State : Type}
    (ops : LogComplexOps (FieldM E Ref V State) Tag V Other)
    (view : V → FieldDescriptor Ref V) (original : Complex V) :
    logFinalConstructor
      (logComplexFull (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (FieldHeap Ref V)
            (StateT (State × List (LogReceipt E Ref Tag V Other State)) Option))
          (ε := Error E)) view (LogObservedOps ops) original) := by
  unfold logComplexFull
  apply logFinalBind
  intro z
  apply logFinalBind
  intro real
  apply logFinalBind
  intro five
  apply logFinalBind
  intro four
  apply logFinalBind
  intro t1
  apply logFinalBind
  intro t2
  apply logFinalBind
  intro two
  exact logAfterOpeningFinal ops view z t1 t2 two

private theorem logComplexOpeningRun {E Ref Tag V Other State : Type}
    (ops : LogComplexOps (FieldM E Ref V State) Tag V Other)
    (view : V → FieldDescriptor Ref V) (original : Complex V)
    (heap : FieldHeap Ref V) (world : State × List (LogReceipt E Ref Tag V Other State)) :
    (logComplexFull (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT (FieldHeap Ref V)
          (StateT (State × List (LogReceipt E Ref Tag V Other State)) Option))
        (ε := Error E)) view (LogObservedOps ops) original).run heap world =
    (do
      let z ← LogObserve "float" [.complex original] .value (ops.float original)
      let real ← LogObserve "real" [.value z] .value (ops.real z)
      let five ← LogObserve "convert" [.typeTag (ops.typeOf real), .integer (JInt.lit .i64 5)]
        .value (ops.convert (ops.typeOf real) (JInt.lit .i64 5))
      let four ← LogObserve "convert" [.typeTag (ops.typeOf real), .integer (JInt.lit .i64 4)]
        .value (ops.convert (ops.typeOf real) (JInt.lit .i64 4))
      let t1 ← LogObserve "divide" [.value five, .value four] .value (ops.divide five four)
      let t2 ← LogObserve "convert" [.typeTag (ops.typeOf real), .integer (JInt.lit .i64 3)]
        .value (ops.convert (ops.typeOf real) (JInt.lit .i64 3))
      let two ← LogObserve "convert" [.typeTag (ops.typeOf real), .integer (JInt.lit .i64 2)]
        .value (ops.convert (ops.typeOf real) (JInt.lit .i64 2))
      logAfterOpening ops view z t1 t2 two).run heap world := by
  unfold logComplexFull
  rfl

private theorem logComplexOpening {E Ref Tag V Other State : Type}
    (ops : LogComplexOps (FieldM E Ref V State) Tag V Other)
    (view : V → FieldDescriptor Ref V) (original : Complex V)
    (heap : FieldHeap Ref V) (state : State)
    (outcome : Except (Error E) V) (finalHeap : FieldHeap Ref V) (finalState : State)
    (history : List (LogReceipt E Ref Tag V Other State))
    (hrun : (logComplexFull (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT (FieldHeap Ref V)
          (StateT (State × List (LogReceipt E Ref Tag V Other State)) Option))
        (ε := Error E)) view (LogObservedOps ops) original).run heap (state, []) =
      some ((outcome, finalHeap), (finalState, history))) :
    LogOpening ops.typeOf original history := by
  rw [logComplexOpeningRun] at hrun
  rw [logObserveBindRun] at hrun
  cases hc0 : (ops.float original).run heap state with
  | none => simp [hc0] at hrun
  | some result0 =>
      rcases result0 with ⟨⟨selected0, heap1⟩, state1⟩
      cases selected0 with
      | error error =>
          simp only [hc0] at hrun
          have hh := congrArg (fun answer => answer.2.2) (Option.some.inj hrun)
          dsimp only at hh
          rw [← hh]
          simp [LogOpening, LogCallAt, LogValueAt, List.append_assoc]
      | ok z =>
          simp only [hc0] at hrun
          rw [logObserveBindRun] at hrun
          cases hc1 : (ops.real z).run heap1 state1 with
          | none => simp [hc1] at hrun
          | some result1 =>
              rcases result1 with ⟨⟨selected1, heap2⟩, state2⟩
              cases selected1 with
              | error error =>
                  simp only [hc1] at hrun
                  have hh := congrArg (fun answer => answer.2.2) (Option.some.inj hrun)
                  dsimp only at hh
                  rw [← hh]
                  simp [LogOpening, LogCallAt, LogValueAt, List.append_assoc]
              | ok real =>
                  simp only [hc1] at hrun
                  rw [logObserveBindRun] at hrun
                  cases hc2 : (ops.convert (ops.typeOf real) (JInt.lit .i64 5)).run heap2 state2 with
                  | none => simp [hc2] at hrun
                  | some result2 =>
                      rcases result2 with ⟨⟨selected2, heap3⟩, state3⟩
                      cases selected2 with
                      | error error =>
                          simp only [hc2] at hrun
                          have hh := congrArg (fun answer => answer.2.2) (Option.some.inj hrun)
                          dsimp only at hh
                          rw [← hh]
                          simp [LogOpening, LogCallAt, LogValueAt, List.append_assoc]
                      | ok five =>
                          simp only [hc2] at hrun
                          rw [logObserveBindRun] at hrun
                          cases hc3 : (ops.convert (ops.typeOf real) (JInt.lit .i64 4)).run heap3 state3 with
                          | none => simp [hc3] at hrun
                          | some result3 =>
                              rcases result3 with ⟨⟨selected3, heap4⟩, state4⟩
                              cases selected3 with
                              | error error =>
                                  simp only [hc3] at hrun
                                  have hh := congrArg (fun answer => answer.2.2) (Option.some.inj hrun)
                                  dsimp only at hh
                                  rw [← hh]
                                  simp [LogOpening, LogCallAt, LogValueAt, List.append_assoc]
                              | ok four =>
                                  simp only [hc3] at hrun
                                  rw [logObserveBindRun] at hrun
                                  cases hc4 : (ops.divide five four).run heap4 state4 with
                                  | none => simp [hc4] at hrun
                                  | some result4 =>
                                      rcases result4 with ⟨⟨selected4, heap5⟩, state5⟩
                                      cases selected4 with
                                      | error error =>
                                          simp only [hc4] at hrun
                                          have hh := congrArg (fun answer => answer.2.2) (Option.some.inj hrun)
                                          dsimp only at hh
                                          rw [← hh]
                                          simp [LogOpening, LogCallAt, LogValueAt, List.append_assoc]
                                      | ok t1 =>
                                          simp only [hc4] at hrun
                                          rw [logObserveBindRun] at hrun
                                          cases hc5 : (ops.convert (ops.typeOf real) (JInt.lit .i64 3)).run heap5 state5 with
                                          | none => simp [hc5] at hrun
                                          | some result5 =>
                                              rcases result5 with ⟨⟨selected5, heap6⟩, state6⟩
                                              cases selected5 with
                                              | error error =>
                                                  simp only [hc5] at hrun
                                                  have hh := congrArg (fun answer => answer.2.2) (Option.some.inj hrun)
                                                  dsimp only at hh
                                                  rw [← hh]
                                                  simp [LogOpening, LogCallAt, LogValueAt, List.append_assoc]
                                              | ok t2 =>
                                                  simp only [hc5] at hrun
                                                  rw [logObserveBindRun] at hrun
                                                  cases hc6 : (ops.convert (ops.typeOf real) (JInt.lit .i64 2)).run heap6 state6 with
                                                  | none => simp [hc6] at hrun
                                                  | some result6 =>
                                                      rcases result6 with ⟨⟨selected6, heap7⟩, state7⟩
                                                      cases selected6 with
                                                      | error error =>
                                                          simp only [hc6] at hrun
                                                          have hh := congrArg (fun answer => answer.2.2) (Option.some.inj hrun)
                                                          dsimp only at hh
                                                          rw [← hh]
                                                          simp [LogOpening, LogCallAt, LogValueAt, List.append_assoc]
                                                      | ok two =>
                                                          simp only [hc6] at hrun
                                                          obtain ⟨suffix, hhistory, hsegment⟩ :=
                                                            logAfterOpeningSuffix ops view z t1 t2 two _ _ _ hrun
                                                          dsimp only at hhistory
                                                          have hlength : 7 ≤ history.length := by
                                                            rw [hhistory]
                                                            simp only [List.length_append, List.length_cons, List.length_nil]
                                                            omega
                                                          unfold LogOpening
                                                          rw [Nat.min_eq_left hlength, hhistory]
                                                          simp [LogCallAt, LogValueAt, List.append_assoc]

private theorem logExecutionAudit {E Ref Tag V Other State : Type}
    (ops : LogComplexOps (FieldM E Ref V State) Tag V Other)
    (view : V → FieldDescriptor Ref V) (original : Complex V)
    (heap : FieldHeap Ref V) (state : State) :
    LogExecutionAudit ops.typeOf original heap state
      ((logComplexFull (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (FieldHeap Ref V)
            (StateT (State × List (LogReceipt E Ref Tag V Other State)) Option))
          (ε := Error E)) view (LogObservedOps ops) original).run heap (state, [])) := by
  cases hr : (logComplexFull (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT (FieldHeap Ref V)
          (StateT (State × List (LogReceipt E Ref Tag V Other State)) Option))
        (ε := Error E)) view (LogObservedOps ops) original).run heap (state, []) with
  | none => trivial
  | some result =>
      rcases result with ⟨⟨outcome, finalHeap⟩, finalState, history⟩
      have hopening := logComplexOpening ops view original heap state outcome finalHeap
        finalState history hr
      obtain ⟨suffix, hhistory, hsegment⟩ :=
        logRecursiveSuffix ops view original heap (state, []) _ hr
      dsimp only at hhistory hsegment
      simp only [List.nil_append] at hhistory
      subst history
      refine ⟨hopening, hsegment.1, hsegment.2.1, ?_⟩
      cases outcome with
      | error error => exact hsegment.2.2
      | ok value =>
          exact ⟨hsegment.2.2,
            logComplexFinal ops view original heap (state, []) value finalHeap finalState suffix hr⟩

theorem LogComplexRecursiveEffectsReasonable_proven :
    LogComplexRecursiveEffectsReasonable := by
  intro E Ref Tag V Other State ops view original heap state
  exact ⟨logExecutionAudit ops view original heap state,
    logNoNewDivergence E Ref Tag V Other State ops view original heap state⟩

theorem LogComplexRecursiveEffects_proven : LogComplexRecursiveEffects := by
  apply LogComplexRecursiveEffectsReasonable_proven

private theorem expLoopNoResultAdmissible :
    Lean.Order.admissible (fun (action : ExpRuntime Unit Unit ExpLoopValue Unit ExpLoopValue) =>
      ∀ world result, action world = some result → False) := by
  exact Lean.Order.admissible_pi_apply
    (P := fun (_ : MiddleWorld (Error Unit) ((FieldHeap Unit ExpLoopValue × Unit) × Option ExpLoopValue))
        (out : Option (Except (Error Unit) ExpLoopValue ×
          MiddleWorld (Error Unit) ((FieldHeap Unit ExpLoopValue × Unit) × Option ExpLoopValue))) =>
      ∀ result, out = some result → False)
    (fun _ => Lean.Order.admissible_pi _
      (fun result => Lean.Order.Option.admissible_eq_some False result))

private theorem expLoopNoResult :
    ∀ z world result,
      exponentialComplex (E := Unit)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld (Error Unit)
            ((FieldHeap Unit ExpLoopValue × Unit) × Option ExpLoopValue)) Option)
          (ε := Error Unit))
        ExpLoopView (ExpObserve ExpLoopOps) z world = some result → False := by
  apply exponentialComplex.fixpoint_induct
    (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT (MiddleWorld (Error Unit)
        ((FieldHeap Unit ExpLoopValue × Unit) × Option ExpLoopValue)) Option)
      (ε := Error Unit))
    (motive := fun (recursive : Complex ExpLoopValue → ExpRuntime Unit Unit ExpLoopValue Unit ExpLoopValue) =>
      ∀ z world result, recursive z world = some result → False)
  · exact Lean.Order.admissible_pi_apply
      (P := fun (_ : Complex ExpLoopValue) (action : ExpRuntime Unit Unit ExpLoopValue Unit ExpLoopValue) =>
        ∀ world result, action world = some result → False)
      (fun _ => expLoopNoResultAdmissible)
  · intro recursive ih z world result hrun
    have hn (nextWorld : MiddleWorld (Error Unit)
        ((FieldHeap Unit ExpLoopValue × Unit) × Option ExpLoopValue)) :
        recursive ExpLoopInput nextWorld = none := by
      cases hr : recursive ExpLoopInput nextWorld with
      | none => rfl
      | some result => exact False.elim (ih ExpLoopInput nextWorld result hr)
    obtain ⟨⟨⟨heap, state⟩, capture⟩, history⟩ := world
    simp [ExpObserve, ExpLoopOps, ExpLoopView, ExpObserveIteration, ExpObservePredicate,
      MiddleToRuntime, LateObserved, LateObservedInfo, MiddleObserve, MiddleObserveInfo,
      LateCarry, ReopenedObserveIndex, destructureTwo, getfieldFixed, exponentialCondition, assertChecked,
      bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run, ExceptT.pure,
      StateT.bind, StateT.pure, Option.bind, hn] at hrun

private theorem expLoopDiverges : ExpOwnRecursionDivergence := by
  intro heap
  cases hrun : exponentialComplex (E := Unit)
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT (MiddleWorld (Error Unit)
          ((FieldHeap Unit ExpLoopValue × Unit) × Option ExpLoopValue)) Option)
        (ε := Error Unit))
      ExpLoopView (ExpObserve ExpLoopOps) ExpLoopInput (((heap, ()), none), []) with
  | none => simp [MiddleRunRuntime, ExceptT.run, hrun]
  | some result => exact False.elim (expLoopNoResult ExpLoopInput _ result hrun)

private theorem expm1LoopNoResult :
    ∀ tag z world result,
      exponentialMinusOneComplex (E := Unit)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld (Error Unit)
            ((FieldHeap Unit ExpLoopValue × Unit) × Option ExpLoopValue)) Option)
          (ε := Error Unit))
        ExpLoopView (Expm1Observe Expm1LoopOps) tag z world = some result → False := by
  apply exponentialMinusOneComplex.fixpoint_induct
    (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT (MiddleWorld (Error Unit)
        ((FieldHeap Unit ExpLoopValue × Unit) × Option ExpLoopValue)) Option)
      (ε := Error Unit))
    (motive := fun (recursive : Unit → Complex ExpLoopValue →
        ExpRuntime Unit Unit ExpLoopValue Unit ExpLoopValue) =>
      ∀ tag z world result, recursive tag z world = some result → False)
  · exact Lean.Order.admissible_pi_apply
      (P := fun (_ : Unit) (run : Complex ExpLoopValue → ExpRuntime Unit Unit ExpLoopValue Unit ExpLoopValue) =>
        ∀ z world result, run z world = some result → False)
      (fun _ => Lean.Order.admissible_pi_apply
        (P := fun (_ : Complex ExpLoopValue) (action : ExpRuntime Unit Unit ExpLoopValue Unit ExpLoopValue) =>
          ∀ world result, action world = some result → False)
        (fun _ => expLoopNoResultAdmissible))
  · intro recursive ih tag z world result hrun
    have hn (nextWorld : MiddleWorld (Error Unit)
        ((FieldHeap Unit ExpLoopValue × Unit) × Option ExpLoopValue)) :
        recursive () ExpLoopInput nextWorld = none := by
      cases hr : recursive () ExpLoopInput nextWorld with
      | none => rfl
      | some result => exact False.elim (ih () ExpLoopInput nextWorld result hr)
    obtain ⟨⟨⟨heap, state⟩, capture⟩, history⟩ := world
    simp [Expm1Observe, Expm1LoopOps, ExpLoopView, ExpObserveIteration, ExpObservePredicate,
      MiddleToRuntime, LateObserved, LateObservedInfo, MiddleObserve, MiddleObserveInfo,
      LateCarry, ReopenedObserveIndex, destructureTwo, getfieldFixed, exponentialCondition, assertChecked,
      bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run, ExceptT.pure,
      StateT.bind, StateT.pure, Option.bind, hn] at hrun

private theorem expm1LoopDiverges : Expm1OwnRecursionDivergence := by
  intro heap
  cases hrun : exponentialMinusOneComplex (E := Unit)
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT (MiddleWorld (Error Unit)
          ((FieldHeap Unit ExpLoopValue × Unit) × Option ExpLoopValue)) Option)
        (ε := Error Unit))
      ExpLoopView (Expm1Observe Expm1LoopOps) () ExpLoopInput (((heap, ()), none), []) with
  | none => simp [MiddleRunRuntime, ExceptT.run, hrun]
  | some result => exact False.elim (expm1LoopNoResult () ExpLoopInput _ result hrun)

private def ExpRunTotal {E S A : Type} (action : MiddleRuntime E S A) : Prop :=
  ∀ state, ∃ outcome, action state = some outcome

private theorem expRuntimeBind {E S A B : Type} (action : MiddleRuntime E S A)
    (next : A → MiddleRuntime E S B) (state : S) :
    (action >>= next) state =
      match action state with
      | none => none
      | some (.error error, final) => some (.error error, final)
      | some (.ok value, final) => next value final := by
  cases h : action state with
  | none =>
      simp [bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run,
        ExceptT.pure, StateT.bind, StateT.pure, Option.bind, h]
  | some result =>
      obtain ⟨outcome, final⟩ := result
      cases outcome <;>
        simp [bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run,
          ExceptT.pure, StateT.bind, StateT.pure, Option.bind, h]

private theorem expRuntimePure {E S A : Type} (value : A) (state : S) :
    (pure value : MiddleRuntime E S A) state = some (.ok value, state) := rfl

private theorem expRuntimeThrow {E S A : Type} (error : E) (state : S) :
    (throwThe E error : MiddleRuntime E S A) state = some (.error error, state) := rfl

private theorem expRunTotalBind {E S A B : Type} (action : MiddleRuntime E S A)
    (next : A → MiddleRuntime E S B) (ha : ExpRunTotal action) (hn : ∀ value, ExpRunTotal (next value)) :
    ExpRunTotal (action >>= next) := by
  intro state
  obtain ⟨⟨outcome, nextState⟩, ha⟩ := ha state
  cases outcome with
  | error error => exact ⟨(.error error, nextState), by simp only [expRuntimeBind, ha]⟩
  | ok value =>
      obtain ⟨result, hr⟩ := hn value nextState
      exact ⟨result, by simp only [expRuntimeBind, ha, hr]⟩

private def ExpNativeStep {E S A : Type} (action : MiddleRuntime (Error E) S A) : Prop :=
  ∀ state, ∃ outcome, action state = some (outcome, state) ∧
    ∀ error, outcome = .error error → FieldLocalError error

private theorem expNativeSlot {E S V : Type} (slot : Option (FieldSlot V)) (state : S) :
    ∃ (outcome : Except (Error E) V),
      ((match slot with
        | none => throwThe (Error E) (.jl .boundsError)
        | some .nullReference => throwThe (Error E) .undefRefError
        | some (.value value) => pure value) : MiddleRuntime (Error E) S V) state = some (outcome, state) ∧
      ∀ error, outcome = .error error → FieldLocalError error := by
  cases slot with
  | none =>
      exact ⟨.error (.jl .boundsError), rfl, by intro error h; cases h; simp [FieldLocalError]⟩
  | some slot =>
      cases slot with
      | nullReference =>
          exact ⟨.error .undefRefError, rfl, by intro error h; cases h; simp [FieldLocalError]⟩
      | value value =>
          exact ⟨.ok value, rfl, by intro error h; cases h⟩

private theorem expNativeRead {E Ref V S : Type} (view : V → FieldDescriptor Ref V)
    (value : V) (index : FieldIndex) :
    ExpNativeStep (getfieldFixed (m := ExpRuntime E Ref V S) (E := E) view value index) := by
  intro world
  have hget : (getThe (FieldHeap Ref V) : ExpRuntime E Ref V S (FieldHeap Ref V)) world =
      some (.ok world.1.1.1, world) := rfl
  cases hv : view value with
  | moduleValue =>
      exact ⟨.error (.typeError "getglobal"),
        by simp only [getfieldFixed, hv, expRuntimeBind, expRuntimeThrow],
        by intro error h; cases h; simp [FieldLocalError]⟩
  | immutableValue storage =>
      cases index <;> simp only [getfieldFixed, hv, expRuntimeBind, expRuntimePure] <;>
        exact expNativeSlot _ world
  | mutableValue ref =>
      cases index <;> simp only [getfieldFixed, hv, expRuntimeBind, expRuntimePure, hget] <;>
        exact expNativeSlot _ world

private theorem expRunTotalRead {E Ref V S : Type} (view : V → FieldDescriptor Ref V)
    (value : V) (index : FieldIndex) :
    ExpRunTotal (getfieldFixed (m := ExpRuntime E Ref V S) (E := E) view value index) := by
  intro world
  obtain ⟨outcome, hrun, _⟩ := expNativeRead (S := S) view value index world
  exact ⟨(outcome, world), hrun⟩

private theorem expRunTotalPure {E S A : Type} (value : A) :
    ExpRunTotal (pure value : MiddleRuntime E S A) := fun _ => ⟨_, rfl⟩

private theorem expRunTotalCondition {E Ref V S : Type} (value : PredicateValue V) :
    ExpRunTotal (exponentialCondition (E := E) value : ExpRuntime E Ref V S Bool) := by
  intro world
  cases value <;> exact ⟨_, rfl⟩

private theorem expRunTotalObserved {E S A R : Type} (label : String) (info : A → String)
    (action : MiddleM E S A) (ha : MiddleTotal action) :
    ExpRunTotal (MiddleToRuntime (LateObservedInfo (Result := R) label info action)) := by
  rintro ⟨⟨state, capture⟩, history⟩
  obtain ⟨outcome, h⟩ := ha state
  cases outcome <;> rename_i pair <;> cases pair <;>
    exact ⟨_, by simp [MiddleToRuntime, LateObservedInfo, MiddleObserveInfo, LateCarry, h] <;> rfl⟩

private theorem expRunTotalOrdinary {E S A R : Type} (label : String)
    (action : MiddleM E S A) (ha : MiddleTotal action) :
    ExpRunTotal (MiddleToRuntime (LateObserved (Result := R) label action)) :=
  expRunTotalObserved label (fun _ => "") action ha

private theorem expRunTotalIndex {E Ref V S : Type} (label : String)
    (index : JInt .i64) (action : ReopenedBase E Ref V S V) (ha : MiddleTotal action) :
    ExpRunTotal (MiddleToRuntime (ReopenedObserveIndex label index action)) := by
  rintro ⟨⟨state, capture⟩, history⟩
  obtain ⟨outcome, h⟩ := ha state
  cases outcome <;> rename_i pair <;> cases pair <;>
    exact ⟨_, by simp [MiddleToRuntime, ReopenedObserveIndex, LateCarry, h] <;> rfl⟩

private theorem expRunTotalReturned {E S V : Type} (label : String)
    (action : MiddleM E S V) (ha : MiddleTotal action) :
    ExpRunTotal (MiddleToRuntime (LateReturned label action)) := by
  rintro ⟨⟨state, capture⟩, history⟩
  obtain ⟨outcome, h⟩ := ha state
  cases outcome <;> rename_i pair <;> cases pair <;>
    exact ⟨_, by simp [MiddleToRuntime, LateReturned, MiddleObserve, MiddleObserveInfo, LateCapture, h] <;> rfl⟩

local macro "exp_total_body" : tactic => `(tactic|
  (repeat' first
   | apply expRunTotalObserved
   | apply expRunTotalOrdinary
   | apply expRunTotalIndex
   | apply expRunTotalReturned
   | apply expRunTotalRead
   | apply expRunTotalCondition
   | apply expRunTotalPure
   | apply expRunTotalBind
   | split
   | solve_by_elim (maxDepth := 2)
   | intro))

private theorem expNoReentryTotal {E Ref V S : Type} (view : V → FieldDescriptor Ref V)
    (ops : ExponentialOps (ReopenedBase E Ref V S) V) (z : Complex V)
    (ht : ExpOperationsTotal ops) :
    ExpRunTotal (exponentialComplex (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT (MiddleWorld (Error E) ((FieldHeap Ref V × S) × Option V)) Option)
        (ε := Error E))
      view (ExpObserve ops) z) := by
  rcases ht with ⟨hsame, hreim, ⟨hfirst, hnext⟩, hnan, hzeroEq, hfinite, hnot, hfloatEq,
    hneg, hoftype, hzero, hcopy, hscalar, hiszero, hsincos, hmul, hconstruct⟩
  letI : Lean.Order.MonoBind (ExpRuntime E Ref V S) :=
    Lean.Order.instMonoBindExceptT (m := StateT _ Option) (ε := Error E)
  rw [exponentialComplex]
  dsimp only [ExpObserve, ExpObserveIteration, ExpObservePredicate, destructureTwo]
  simp only [hsame]
  exp_total_body

private theorem expm1NoReentryTotal {E Ref V S Tag : Type} (view : V → FieldDescriptor Ref V)
    (ops : ExponentialMinusOneOps (ReopenedBase E Ref V S) V Tag) (tag : Tag) (z : Complex V)
    (ht : Expm1OperationsTotal ops) :
    ExpRunTotal (exponentialMinusOneComplex (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT (MiddleWorld (Error E) ((FieldHeap Ref V × S) × Option V)) Option)
        (ε := Error E))
      view (Expm1Observe ops) tag z) := by
  rcases ht with ⟨hsame, hfloatType, hreim, ⟨hfirst, hnext⟩, hnan, hzeroEq, hfinite, hnot,
    hfloatEq, hneg, hoftype, hone, hzero, hcopy, hscalar, hadd, hfiniteExp, hconvert, hmul,
    hsin, hpow, hmulThree, hsub, hsincos, hconstruct⟩
  letI : Lean.Order.MonoBind (ExpRuntime E Ref V S) :=
    Lean.Order.instMonoBindExceptT (m := StateT _ Option) (ε := Error E)
  rw [exponentialMinusOneComplex]
  dsimp only [Expm1Observe, ExpObserveIteration, ExpObservePredicate, destructureTwo]
  simp only [hsame]
  exp_total_body

private def expTokenConcat (left right : List ExpToken → Prop) (word : List ExpToken) : Prop :=
  ∃ xs ys, word = xs ++ ys ∧ left xs ∧ right ys

private def expTokenClause {E S A : Type} (paths : List ExpToken → Prop)
    (outcome : Except (Error E) A) (state : S) (history : List (MiddleCall (Error E) S)) : Prop :=
  ExpTraceAudit paths <| some <| match outcome with
  | .ok value => .ok (value, (state, history))
  | .error error => .error (error, (state, history))

private def ExpTokenSuffix {E S A : Type} (paths : List ExpToken → Prop)
    (action : MiddleRuntime (Error E) (MiddleWorld (Error E) S) A) : Prop :=
  ∀ world result, action world = some result →
    ∃ suffix, result.2.2 = world.2 ++ suffix ∧ expTokenClause paths result.1 result.2.1 suffix

private theorem expTokenSuffixAdmissible {E S A : Type} (paths : List ExpToken → Prop) :
    Lean.Order.admissible (ExpTokenSuffix (E := E) (S := S) (A := A) paths) := by
  unfold ExpTokenSuffix
  exact Lean.Order.admissible_pi_apply
    (P := fun (world : MiddleWorld (Error E) S)
        (out : Option (Except (Error E) A × MiddleWorld (Error E) S)) =>
      ∀ result, out = some result →
        ∃ suffix, result.2.2 = world.2 ++ suffix ∧ expTokenClause paths result.1 result.2.1 suffix)
    (fun _ => Lean.Order.admissible_pi _
      (fun result => Lean.Order.Option.admissible_eq_some _ result))

private theorem expTokenClauseAfter {E S A B : Type} {left right : List ExpToken → Prop}
    {xs ys : List (MiddleCall (Error E) S)} {value : A} {outcome : Except (Error E) B}
    {middle final : S}
    (hx : expTokenClause left (.ok value) middle xs) (hy : expTokenClause right outcome final ys) :
    expTokenClause (expTokenConcat left right) outcome final (xs ++ ys) := by
  have hx' : left (ExpReceiptTokens xs) := hx
  cases outcome with
  | ok answer =>
      exact ⟨ExpReceiptTokens xs, ExpReceiptTokens ys,
        by simp [ExpReceiptTokens], hx', hy⟩
  | error error =>
      rcases hy with hy | hy | hy
      · obtain ⟨earlier, last, word, detail, after, hh, he, hw, hp⟩ := hy
        exact Or.inl ⟨xs ++ earlier, last, ExpReceiptTokens xs ++ word, detail, after,
          by simp only [hh, List.append_assoc], he,
          ⟨ExpReceiptTokens xs, word, rfl, hx', hw⟩,
          by simp only [hp, ExpReceiptTokens, List.map_append, List.append_assoc]⟩
      · obtain ⟨he, ⟨last, hl, hlabel⟩, word, hw, after, hp⟩ := hy
        exact Or.inr (Or.inl ⟨he, ⟨last, by simp [List.getLast?_append, hl], hlabel⟩,
          ExpReceiptTokens xs ++ word, ⟨ExpReceiptTokens xs, word, rfl, hx', hw⟩, after,
          by simp only [hp, ExpReceiptTokens, List.map_append, List.append_assoc]⟩)
      · obtain ⟨he, earlier, last, word, detail, after, hh, hf, hd, hl, hw, hp, hb⟩ := hy
        exact Or.inr (Or.inr ⟨he, xs ++ earlier, last, ExpReceiptTokens xs ++ word, detail, after,
          by simp only [hh, List.append_assoc], hf, hd, hl,
          ⟨ExpReceiptTokens xs, word, rfl, hx', hw⟩,
          by simp only [hp, ExpReceiptTokens, List.map_append, List.append_assoc], hb⟩)

private theorem expTokenClauseErrorLeft {E S A B : Type} {left right : List ExpToken → Prop}
    {history : List (MiddleCall (Error E) S)} {error : Error E} {final : S}
    (hx : expTokenClause (A := A) left (.error error) final history)
    (hr : ∃ word, right word) :
    expTokenClause (A := B) (expTokenConcat left right) (.error error) final history := by
  obtain ⟨ending, hend⟩ := hr
  rcases hx with hx | hx | hx
  · obtain ⟨earlier, last, word, detail, after, hh, he, hw, hp⟩ := hx
    exact Or.inl ⟨earlier, last, word ++ ending, detail, after ++ ending, hh, he,
      ⟨word, ending, rfl, hw, hend⟩, by simp only [hp, List.append_assoc]⟩
  · obtain ⟨he, hl, word, hw, after, hp⟩ := hx
    exact Or.inr (Or.inl ⟨he, hl, word ++ ending, ⟨word, ending, rfl, hw, hend⟩,
      after ++ ending, by simp only [hp, List.append_assoc]⟩)
  · obtain ⟨he, earlier, last, word, detail, after, hh, hf, hd, hl, hw, hp, hb⟩ := hx
    exact Or.inr (Or.inr ⟨he, earlier, last, word ++ ending, detail, after ++ ending,
      hh, hf, hd, hl, ⟨word, ending, rfl, hw, hend⟩,
      by simp only [hp, List.append_assoc], hb⟩)

private theorem expTokenSuffixBind {E S A B : Type} (left right : List ExpToken → Prop)
    (action : MiddleRuntime (Error E) (MiddleWorld (Error E) S) A)
    (next : A → MiddleRuntime (Error E) (MiddleWorld (Error E) S) B)
    (ha : ExpTokenSuffix left action) (hn : ∀ value, ExpTokenSuffix right (next value))
    (hr : ∃ word, right word) : ExpTokenSuffix (expTokenConcat left right) (action >>= next) := by
  intro world result hrun
  rw [expRuntimeBind] at hrun
  cases hf : action world with
  | none => simp [hf] at hrun
  | some first =>
      obtain ⟨xs, hx, hleft⟩ := ha world first hf
      obtain ⟨outcome, after⟩ := first
      cases outcome with
      | error error =>
          simp only [hf, Option.some.injEq] at hrun
          subst result
          exact ⟨xs, hx, expTokenClauseErrorLeft hleft hr⟩
      | ok value =>
          simp only [hf] at hrun
          obtain ⟨ys, hy, hright⟩ := hn value after result hrun
          change after.2 = world.2 ++ xs at hx
          exact ⟨xs ++ ys, by rw [hy, hx, List.append_assoc], expTokenClauseAfter hleft hright⟩

private theorem expTokenSuffixObserve {E S A : Type} (label detail : String)
    (action : MiddleM (Error E) S A) :
    ExpTokenSuffix (fun word => word = [(label, detail)])
      (MiddleToRuntime (MiddleObserveInfo label (fun _ => detail) action)) := by
  intro world result hrun
  obtain ⟨initial, history⟩ := world
  cases hr : action.run initial with
  | none => simp [MiddleToRuntime, MiddleObserveInfo, hr] at hrun
  | some received =>
      cases received with
      | error pair =>
          obtain ⟨error, final⟩ := pair
          simp only [MiddleToRuntime, MiddleObserveInfo, hr, Option.some.injEq] at hrun
          subst result
          exact ⟨[_], rfl, Or.inl ⟨[], _, [(label, detail)], detail, [], rfl, rfl, rfl, rfl⟩⟩
      | ok pair =>
          obtain ⟨value, final⟩ := pair
          simp only [MiddleToRuntime, MiddleObserveInfo, hr, Option.some.injEq] at hrun
          subst result
          exact ⟨[_], rfl, rfl⟩

private theorem expTokenClauseMono {E S A : Type} {left right : List ExpToken → Prop}
    (imp : ∀ word, left word → right word) {outcome : Except (Error E) A}
    {state : S} {history : List (MiddleCall (Error E) S)}
    (h : expTokenClause left outcome state history) : expTokenClause right outcome state history := by
  cases outcome with
  | ok value => exact imp _ h
  | error error =>
      rcases h with h | h | h
      · obtain ⟨earlier, last, word, detail, after, hh, he, hw, hp⟩ := h
        exact Or.inl ⟨earlier, last, word, detail, after, hh, he, imp word hw, hp⟩
      · obtain ⟨he, hl, word, hw, hp⟩ := h
        exact Or.inr (Or.inl ⟨he, hl, word, imp word hw, hp⟩)
      · obtain ⟨he, earlier, last, word, detail, after, hh, hf, hd, hl, hw, hp, hb⟩ := h
        exact Or.inr (Or.inr ⟨he, earlier, last, word, detail, after,
          hh, hf, hd, hl, imp word hw, hp, hb⟩)

private theorem expTokenSuffixMono {E S A : Type} {left right : List ExpToken → Prop}
    (imp : ∀ word, left word → right word)
    {action : MiddleRuntime (Error E) (MiddleWorld (Error E) S) A}
    (h : ExpTokenSuffix left action) : ExpTokenSuffix right action := by
  intro world result hr
  obtain ⟨suffix, hhistory, htrace⟩ := h world result hr
  exact ⟨suffix, hhistory, expTokenClauseMono imp htrace⟩

private theorem expTokenSuffixPure {E S A : Type} (value : A) :
    ExpTokenSuffix (fun word => word = [])
      (pure value : MiddleRuntime (Error E) (MiddleWorld (Error E) S) A) := by
  intro world result hr
  rw [expRuntimePure, Option.some.injEq] at hr
  subst result
  exact ⟨[], by simp, rfl⟩

private theorem expRuntimeObserveBind {E S A B : Type} (label : String) (info : A → String)
    (act : MiddleM E S A) (next : A → MiddleRuntime E (MiddleWorld E S) B)
    (state : S) (history : List (MiddleCall E S)) :
    (MiddleToRuntime (MiddleObserveInfo label info act) >>= next) (state, history) =
      match act.run state with
      | none => none
      | some (.error (error, final)) =>
        some (.error error, (final, history ++ [⟨label, some error, final, ""⟩]))
      | some (.ok (value, final)) =>
        next value (final, history ++ [⟨label, none, final, info value⟩]) := by
  rw [expRuntimeBind]
  cases h : act.run state with
  | none => simp only [MiddleToRuntime, MiddleObserveInfo, h]
  | some received =>
      cases received <;> rename_i pair <;> cases pair <;>
        simp only [MiddleToRuntime, MiddleObserveInfo, h]

private theorem expRuntimeConditionBind {E S V A : Type} (pred : PredicateValue V)
    (next : Bool → MiddleRuntime (Error E) S A) (state : S) :
    (exponentialCondition (E := E) pred >>= next) state =
      match pred with
      | .boolean truth => next truth state
      | .other _ => some (.error (.typeError "if"), state) := by
  cases pred <;> rfl

private def expTokenGuardPath (label : String) (yes no : List ExpToken → Prop)
    (word : List ExpToken) : Prop :=
  ∃ truth : Bool, ∃ tail, word = [(label, ExpBool truth)] ++ tail ∧ (if truth then yes else no) tail

private theorem expTokenGuardPrefix (label : String) (yes no : List ExpToken → Prop) (truth : Bool) :
    ∀ word, expTokenConcat (fun opening => opening = [(label, ExpBool truth)])
      (if truth then yes else no) word → expTokenGuardPath label yes no word := by
  rintro word ⟨opening, tail, he, rfl, ht⟩
  exact ⟨truth, tail, he, ht⟩

private theorem expTokenSuffixGuard {E S V A : Type} (label : String)
    (act : MiddleM (Error E) S (PredicateValue V))
    (yes no : MiddleRuntime (Error E) (MiddleWorld (Error E) S) A)
    (yesPath noPath : List ExpToken → Prop)
    (hyes : ExpTokenSuffix yesPath yes) (hno : ExpTokenSuffix noPath no)
    (hne : ∃ word, noPath word)
    (hlabel : label ∈ ["isnan", "equalZero", "not", "equalInf", "equalNInf", "iszero", "finiteEr"]) :
    ExpTokenSuffix (expTokenGuardPath label yesPath noPath)
      (MiddleToRuntime (MiddleObserveInfo label MiddlePredicateInfo act) >>= fun predicate =>
        exponentialCondition (E := E) predicate >>= fun truth => if truth then yes else no) := by
  rintro ⟨state, history⟩ result hrun
  obtain ⟨ending, hend⟩ := hne
  rw [expRuntimeObserveBind] at hrun
  cases h : act.run state with
  | none => simp [h] at hrun
  | some received =>
      cases received with
      | error pair =>
          obtain ⟨error, final⟩ := pair
          simp only [h, Option.some.injEq] at hrun
          subst result
          exact ⟨[_], rfl, Or.inl ⟨[], _, [(label, "false")] ++ ending,
            "false", ending, rfl, rfl, ⟨false, ending, rfl, hend⟩, rfl⟩⟩
      | ok pair =>
          obtain ⟨predicate, final⟩ := pair
          simp only [h, expRuntimeConditionBind] at hrun
          cases predicate with
          | other value =>
              change some (.error (.typeError "if"),
                (final, history ++ [⟨label, none, final, "other"⟩])) = some result at hrun
              cases hrun
              exact ⟨[_], rfl, Or.inr (Or.inr ⟨rfl, [], _, [(label, "false")] ++ ending, "false",
                ending, rfl, rfl, rfl, hlabel, ⟨false, ending, rfl, hend⟩, rfl, Or.inr rfl⟩)⟩
          | boolean truth =>
              have hb : ExpTokenSuffix (if truth then yesPath else noPath)
                  (if truth then yes else no) := by
                cases truth
                · exact hno
                · exact hyes
              obtain ⟨suffix, hh, ht⟩ := hb
                (final, history ++ [⟨label, none, final, ExpBool truth⟩]) result
                (by cases truth <;> simpa [MiddlePredicateInfo, ExpBool] using hrun)
              refine ⟨⟨label, none, final, ExpBool truth⟩ :: suffix,
                by simpa only [List.append_assoc, List.singleton_append] using hh, ?_⟩
              apply expTokenClauseMono (expTokenGuardPrefix label yesPath noPath truth)
              exact expTokenClauseAfter (value := ()) (middle := final)
                (xs := [⟨label, none, final, ExpBool truth⟩]) rfl ht

private def expTokenFinitePath (yes no : List ExpToken → Prop) (word : List ExpToken) : Prop :=
  ∃ nonfinite custom tail, word = ExpFiniteGate nonfinite custom ++ tail ∧
    (if nonfinite then yes else no) tail

private theorem expTokenFiniteNative (yes no : List ExpToken → Prop) (truth : Bool) :
    ∀ word, expTokenConcat (fun opening => opening = [("isfinite", ExpBool truth)])
      (if !truth then yes else no) word → expTokenFinitePath yes no word := by
  rintro word ⟨opening, tail, he, rfl, ht⟩
  exact ⟨!truth, false, tail, by cases truth <;> simpa [ExpFiniteGate] using he, ht⟩

private theorem expTokenFiniteCustom (yes no : List ExpToken → Prop) :
    ∀ word, expTokenConcat (fun opening => opening = [("isfinite", "other")])
      (expTokenGuardPath "not" yes no) word → expTokenFinitePath yes no word := by
  rintro word ⟨opening, _, he, rfl, nonfinite, tail, ht, hp⟩
  exact ⟨nonfinite, true, tail,
    by simp [he, ht, ExpFiniteGate], hp⟩

private theorem expTokenSuffixFinite {E S V A : Type}
    (act : MiddleM (Error E) S (PredicateValue V)) (notOther : V → MiddleM (Error E) S (PredicateValue V))
    (yes no : MiddleRuntime (Error E) (MiddleWorld (Error E) S) A) (yesPath noPath : List ExpToken → Prop)
    (hyes : ExpTokenSuffix yesPath yes) (hno : ExpTokenSuffix noPath no) (hne : ∃ word, noPath word) :
    ExpTokenSuffix (expTokenFinitePath yesPath noPath)
      (MiddleToRuntime (MiddleObserveInfo "isfinite" MiddlePredicateInfo act) >>= fun finite => do
        let nonfinite ← match finite with
          | .boolean value => pure (.boolean (!value))
          | .other value => MiddleToRuntime (MiddleObserveInfo "not" MiddlePredicateInfo (notOther value))
        if ← exponentialCondition (E := E) nonfinite then yes else no) := by
  rintro ⟨state, history⟩ result hrun
  rw [expRuntimeObserveBind] at hrun
  cases h : act.run state with
  | none => simp [h] at hrun
  | some received =>
      cases received with
      | error pair =>
          obtain ⟨error, final⟩ := pair
          obtain ⟨ending, hend⟩ := hne
          simp only [h, Option.some.injEq] at hrun
          subst result
          exact ⟨[_], rfl, Or.inl ⟨[], _, [("isfinite", "true")] ++ ending, "true",
            ending, rfl, rfl, ⟨false, false, ending, rfl, hend⟩, rfl⟩⟩
      | ok pair =>
          obtain ⟨finite, final⟩ := pair
          simp only [h] at hrun
          cases finite with
          | boolean truth =>
              have hb : ExpTokenSuffix (if !truth then yesPath else noPath)
                  (if !truth then yes else no) := by
                cases truth
                · exact hyes
                · exact hno
              obtain ⟨suffix, hh, ht⟩ := hb
                (final, history ++ [⟨"isfinite", none, final, ExpBool truth⟩]) result (by
                  cases truth <;> simpa [MiddlePredicateInfo, ExpBool, expRuntimeBind,
                    exponentialCondition, assertChecked, expRuntimePure] using hrun)
              refine ⟨⟨"isfinite", none, final, ExpBool truth⟩ :: suffix,
                by simpa only [List.append_assoc, List.singleton_append] using hh, ?_⟩
              apply expTokenClauseMono (expTokenFiniteNative yesPath noPath truth)
              exact expTokenClauseAfter (value := ()) (middle := final)
                (xs := [⟨"isfinite", none, final, ExpBool truth⟩]) rfl ht
          | other value =>
              have hb := expTokenSuffixGuard "not" (notOther value) yes no yesPath noPath
                hyes hno hne (by simp)
              obtain ⟨suffix, hh, ht⟩ :=
                hb (final, history ++ [⟨"isfinite", none, final, "other"⟩]) result hrun
              refine ⟨⟨"isfinite", none, final, "other"⟩ :: suffix,
                by simpa only [List.append_assoc, List.singleton_append] using hh, ?_⟩
              apply expTokenClauseMono (expTokenFiniteCustom yesPath noPath)
              exact expTokenClauseAfter (value := ()) (middle := final)
                (xs := [⟨"isfinite", none, final, "other"⟩]) rfl ht

private theorem expNativePure {E S A : Type} (value : A) :
    ExpNativeStep (pure value : MiddleRuntime (Error E) S A) := by
  intro state
  exact ⟨.ok value, rfl, by intro error h; cases h⟩

private theorem expNativeBind {E S A B : Type} (action : MiddleRuntime (Error E) S A)
    (next : A → MiddleRuntime (Error E) S B)
    (ha : ExpNativeStep action) (hn : ∀ value, ExpNativeStep (next value)) :
    ExpNativeStep (action >>= next) := by
  intro state
  obtain ⟨outcome, hr, he⟩ := ha state
  cases outcome with
  | error error =>
      exact ⟨.error error, by simp only [expRuntimeBind, hr],
        fun other h => he other (congrArg Except.error (Except.error.inj h))⟩
  | ok value =>
      obtain ⟨result, hresult, hlocal⟩ := hn value state
      exact ⟨result, by simp only [expRuntimeBind, hr, hresult], hlocal⟩

private theorem expRuntimeIndexBind {E Ref V S A : Type} (label : String) (index : JInt .i64)
    (action : ReopenedBase E Ref V S V) (next : V → ExpRuntime E Ref V S A)
    (world : MiddleWorld (Error E) ((FieldHeap Ref V × S) × Option V)) :
    (MiddleToRuntime (ReopenedObserveIndex label index action) >>= next) world =
      match action.run world.1.1 with
      | none => none
      | some (.error (error, final)) =>
          let state := (final, world.1.2)
          some (.error error, (state, world.2 ++ [⟨label, some error, state, toString index.val⟩]))
      | some (.ok (value, final)) =>
          let state := (final, world.1.2)
          next value (state, world.2 ++ [⟨label, none, state, toString index.val⟩]) := by
  obtain ⟨⟨initial, capture⟩, history⟩ := world
  rw [expRuntimeBind]
  cases h : action.run initial with
  | none => simp [MiddleToRuntime, ReopenedObserveIndex, LateCarry, h]
  | some outcome =>
      cases outcome <;> rename_i pair <;> cases pair <;>
        simp [MiddleToRuntime, ReopenedObserveIndex, LateCarry, h]

private theorem expTokenIndexedRead {E Ref V S A : Type} (label : String) (index : JInt .i64)
    (action : ReopenedBase E Ref V S V) (next : V → ExpRuntime E Ref V S A)
    (hlabel : label = "indexedFirst" ∨ label = "indexedNext")
    (hn : ∀ value, ExpNativeStep (next value)) :
    ExpTokenSuffix (fun word => word = [(label, toString index.val)])
      (MiddleToRuntime (ReopenedObserveIndex label index action) >>= next) := by
  rintro ⟨⟨initial, capture⟩, history⟩ result hrun
  rw [expRuntimeIndexBind] at hrun
  cases h : action.run initial with
  | none => simp [h] at hrun
  | some outcome =>
      cases outcome with
      | error pair =>
          obtain ⟨error, final⟩ := pair
          simp only [h, Option.some.injEq] at hrun
          subst result
          exact ⟨[_], rfl, Or.inl ⟨[], _, [(label, toString index.val)], toString index.val,
            [], rfl, rfl, rfl, rfl⟩⟩
      | ok pair =>
          obtain ⟨value, final⟩ := pair
          let receipt : MiddleCall (Error E) ((FieldHeap Ref V × S) × Option V) :=
            ⟨label, none, (final, capture), toString index.val⟩
          obtain ⟨outcome, hr, he⟩ := hn value ((final, capture), history ++ [receipt])
          simp only [h] at hrun
          change next value ((final, capture), history ++ [receipt]) = some result at hrun
          rw [hr] at hrun
          cases hrun
          refine ⟨[receipt], rfl, ?_⟩
          cases outcome with
          | ok answer => rfl
          | error error =>
              exact Or.inr (Or.inl ⟨he error rfl, ⟨receipt, rfl, hlabel⟩,
                [(label, toString index.val)], rfl, [], rfl⟩)

private theorem expTokenBindWords {E S A B : Type} (left right : List ExpToken)
    (action : MiddleRuntime (Error E) (MiddleWorld (Error E) S) A)
    (next : A → MiddleRuntime (Error E) (MiddleWorld (Error E) S) B)
    (ha : ExpTokenSuffix (fun word => word = left) action)
    (hn : ∀ value, ExpTokenSuffix (fun word => word = right) (next value)) :
    ExpTokenSuffix (fun word => word = left ++ right) (action >>= next) := by
  apply expTokenSuffixMono _ (expTokenSuffixBind _ _ action next ha hn ⟨right, rfl⟩)
  rintro word ⟨xs, ys, hw, rfl, rfl⟩
  exact hw

private theorem expRuntimeBindAssoc {E S A B C : Type} (action : MiddleRuntime E S A)
    (next : A → MiddleRuntime E S B) (last : B → MiddleRuntime E S C) :
    ((action >>= next) >>= last) = (action >>= fun value => next value >>= last) := by
  funext world
  cases h : action world with
  | none => simp only [expRuntimeBind, h]
  | some result =>
      obtain ⟨outcome, state⟩ := result
      cases outcome <;> simp only [expRuntimeBind, h]

private theorem expRuntimePureBind {E S A B : Type} (value : A) (next : A → MiddleRuntime E S B) :
    ((pure value : MiddleRuntime E S A) >>= next) = next value := rfl

private theorem expTokenDestructure {E Ref V S : Type} (view : V → FieldDescriptor Ref V)
    (iteration : IndexedIterateOps (ReopenedBase E Ref V S) V) (value : V) :
    ExpTokenSuffix (fun word => word = ExpIteration)
      (destructureTwo (E := E) view (ExpObserveIteration iteration) value) := by
  let first : ExpRuntime E Ref V S (V × V) := do
    let result ← MiddleToRuntime (ReopenedObserveIndex "indexedFirst" (JInt.lit .i64 1)
      (iteration.first value (JInt.lit .i64 1)))
    let actual ← getfieldFixed (E := E) view result .first
    let state ← getfieldFixed (E := E) view result .second
    pure (actual, state)
  let second : V × V → ExpRuntime E Ref V S (V × V) := fun values => do
    let result ← MiddleToRuntime (ReopenedObserveIndex "indexedNext" (JInt.lit .i64 2)
      (iteration.next value (JInt.lit .i64 2) values.2))
    let actual ← getfieldFixed (E := E) view result .first
    pure (values.1, actual)
  have hfirst : ExpTokenSuffix (fun word => word = [("indexedFirst", "1")]) first := by
    apply expTokenIndexedRead _ _ _ _ (Or.inl rfl)
    intro result
    apply expNativeBind _ _ (expNativeRead view result .first)
    intro actual
    apply expNativeBind _ _ (expNativeRead view result .second)
    intro state
    exact expNativePure (actual, state)
  have hsecond : ∀ values,
      ExpTokenSuffix (fun word => word = [("indexedNext", "2")]) (second values) := by
    intro values
    apply expTokenIndexedRead _ _ _ _ (Or.inr rfl)
    intro result
    apply expNativeBind _ _ (expNativeRead view result .first)
    intro actual
    exact expNativePure (values.1, actual)
  have hboth := expTokenBindWords [("indexedFirst", "1")] [("indexedNext", "2")]
    first second hfirst hsecond
  intro world result hrun
  apply hboth world result
  simpa only [first, second, destructureTwo, ExpObserveIteration,
    expRuntimeBindAssoc, expRuntimePureBind] using hrun

private theorem expRuntimeBindIte {E S A B : Type} (p : Prop) [Decidable p]
    (yes no : MiddleRuntime E S A) (next : A → MiddleRuntime E S B) :
    ((if p then yes else no) >>= next) = if p then yes >>= next else no >>= next := by
  by_cases h : p <;> simp only [h, ite_true, ite_false]

private theorem expTokenCons {E S A B : Type} (label detail : String) (action : MiddleM (Error E) S A)
    (next : A → MiddleRuntime (Error E) (MiddleWorld (Error E) S) B) (tail : List ExpToken)
    (hn : ∀ value, ExpTokenSuffix (fun word => word = tail) (next value)) :
    ExpTokenSuffix (fun word => word = (label, detail) :: tail)
      (MiddleToRuntime (MiddleObserveInfo label (fun _ => detail) action) >>= next) :=
  expTokenBindWords [(label, detail)] tail _ next (expTokenSuffixObserve label detail action) hn

private def expWord (target : List ExpToken) : List ExpToken → Prop := (· = target)

private def expInfPath (negative : List String) : List ExpToken → Prop :=
  expTokenGuardPath "equalInf" (expWord (ExpOrdinary ["negate", "oftypeNaN", "construct"]))
    (expTokenGuardPath "equalNInf" (expWord (ExpOrdinary negative))
      (expWord (ExpOrdinary ["oftypeNaN", "oftypeNaN", "construct"])))

private theorem expInfPathInhabited (negative : List String) : ∃ word, expInfPath negative word :=
  ⟨[("equalInf", "true")] ++ ExpOrdinary ["negate", "oftypeNaN", "construct"], true,
    ExpOrdinary ["negate", "oftypeNaN", "construct"], rfl, rfl⟩

private def expNanPath : List ExpToken → Prop :=
  expTokenGuardPath "equalZero" (expWord (ExpOrdinary ["construct"]))
    (expWord (ExpOrdinary ["construct"]))

private def expChildPath (word : List ExpToken) : Prop :=
  ∃ child : Option ExpTrace, word =
    match child with
    | none => ExpOrdinary ["scalarExp"]
    | some trace => ExpTraceTokens trace

private def expNormalTailPath : List ExpToken → Prop :=
  expTokenGuardPath "iszero" (expWord (ExpOrdinary ["construct"]))
    (expWord (ExpOrdinary ["sincos"] ++ ExpIteration ++ ExpOrdinary ["multiply", "multiply", "construct"]))

private def expNormalPath : List ExpToken → Prop := expTokenConcat expChildPath expNormalTailPath

private def expAfterEntryPath : List ExpToken → Prop :=
  expTokenGuardPath "isnan" expNanPath
    (expTokenFinitePath (expInfPath ["zero", "negate", "zero", "copysign", "construct"]) expNormalPath)

private theorem expNormalTailWord : expNormalTailPath [("iszero", "true"), ("construct", "")] :=
  ⟨true, [("construct", "")], rfl, rfl⟩

private theorem expNormalWord : expNormalPath [("scalarExp", ""), ("iszero", "true"), ("construct", "")] :=
  ⟨[("scalarExp", "")], _, rfl, ⟨none, rfl⟩, expNormalTailWord⟩

private theorem expFiniteWord :
    expTokenFinitePath (expInfPath ["zero", "negate", "zero", "copysign", "construct"]) expNormalPath
      [("isfinite", "true"), ("scalarExp", ""), ("iszero", "true"), ("construct", "")] :=
  ⟨false, false, _, rfl, expNormalWord⟩

private theorem expAfterEntryWord :
    expAfterEntryPath [("isnan", "false"), ("isfinite", "true"), ("scalarExp", ""),
      ("iszero", "true"), ("construct", "")] :=
  ⟨false, _, rfl, expFiniteWord⟩

private theorem expWholePath (word : List ExpToken)
    (h : expTokenConcat (expWord (ExpOrdinary ["reim"]))
      (expTokenConcat (expWord ExpIteration) expAfterEntryPath) word) :
    ∃ trace, word = ExpTraceTokens trace := by
  obtain ⟨opening, rest, hw, ho, iteration, ending, hr, hi, isnan, tail, hn, ht⟩ := h
  change opening = ExpOrdinary ["reim"] at ho
  change iteration = ExpIteration at hi
  cases isnan with
  | true =>
      obtain ⟨zero, body, hz, hb⟩ := ht
      have hbody : body = ExpOrdinary ["construct"] := by cases zero <;> exact hb
      exact ⟨.nan zero, by simp [hw, ho, hr, hi, hn, hz, hbody, ExpEntry, ExpTraceTokens,
        ExpBool, ExpOrdinary, List.append_assoc]⟩
  | false =>
      obtain ⟨nonfinite, custom, body, hfinite, hb⟩ := ht
      cases nonfinite with
      | true =>
          obtain ⟨positive, more, hp, hm⟩ := hb
          cases positive with
          | true =>
              change more = ExpOrdinary ["negate", "oftypeNaN", "construct"] at hm
              exact ⟨.positiveInf custom, by
                simp [hw, ho, hr, hi, hn, hfinite, hp, hm, expWord, ExpEntry, ExpTraceTokens,
                  ExpBool, ExpOrdinary, List.append_assoc]⟩
          | false =>
              obtain ⟨negative, last, hneg, hl⟩ := hm
              cases negative
              · change last = ExpOrdinary ["oftypeNaN", "oftypeNaN", "construct"] at hl
                exact ⟨.otherNonfinite custom, by
                  simp [hw, ho, hr, hi, hn, hfinite, hp, hneg, hl, expWord, ExpEntry, ExpTraceTokens,
                    ExpBool, ExpOrdinary, List.append_assoc]⟩
              · change last = ExpOrdinary ["zero", "negate", "zero", "copysign", "construct"] at hl
                exact ⟨.negativeInf custom, by
                  simp [hw, ho, hr, hi, hn, hfinite, hp, hneg, hl, expWord, ExpEntry, ExpTraceTokens,
                    ExpBool, ExpOrdinary, List.append_assoc]⟩
      | false =>
          change expNormalPath body at hb
          obtain ⟨childWord, last, hb, ⟨child, hc⟩, ⟨zero, extra, hz, he⟩⟩ := hb
          cases zero
          · change extra = ExpOrdinary ["sincos"] ++ ExpIteration ++
                ExpOrdinary ["multiply", "multiply", "construct"] at he
            exact ⟨.trigonometric custom child, by
              cases child <;>
                simp [hw, ho, hr, hi, hn, hfinite, hb, hc, hz, he, expWord, ExpEntry, ExpTraceTokens,
                ExpBool, ExpOrdinary, List.append_assoc]⟩
          · change extra = ExpOrdinary ["construct"] at he
            exact ⟨.realAxis custom child, by
              cases child <;>
                simp [hw, ho, hr, hi, hn, hfinite, hb, hc, hz, he, expWord, ExpEntry, ExpTraceTokens,
                ExpBool, ExpOrdinary, List.append_assoc]⟩

private theorem expLiteralFacts :
    ExpFloatLabel Fl64.inf = "equalInf" ∧
    ExpFloatLabel (F64.neg Fl64.inf) = "equalNInf" ∧
    ExpNaNLabel F64.nan = "oftypeNaN" ∧ (JInt.lit .i64 0).val = 0 := by decide

local macro "exp_fixed_trace" : tactic => `(tactic|
  (repeat' first
   | apply expTokenSuffixObserve
   | apply expTokenCons
   | intro))

private theorem expRecursiveTokens {E Ref V S : Type} (view : V → FieldDescriptor Ref V)
    (ops : ExponentialOps (ReopenedBase E Ref V S) V) :
    ∀ z, ExpTokenSuffix (fun word => ∃ trace, word = ExpTraceTokens trace)
      (exponentialComplex (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld (Error E) ((FieldHeap Ref V × S) × Option V)) Option)
          (ε := Error E))
        view (ExpObserve ops) z) := by
  apply exponentialComplex.fixpoint_induct
    (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT (MiddleWorld (Error E) ((FieldHeap Ref V × S) × Option V)) Option)
      (ε := Error E))
    (motive := fun (recursive : Complex V → ExpRuntime E Ref V S V) => ∀ z,
      ExpTokenSuffix (fun word => ∃ trace, word = ExpTraceTokens trace) (recursive z))
  · exact Lean.Order.admissible_pi_apply
      (P := fun (_ : Complex V) (action : ExpRuntime E Ref V S V) =>
        ExpTokenSuffix (fun word => ∃ trace, word = ExpTraceTokens trace) action)
      (fun _ => expTokenSuffixAdmissible _)
  · intro recursive ih z
    obtain ⟨hpos, hneg, hnan, hzero⟩ := expLiteralFacts
    dsimp only [ExpObserve, ExpObservePredicate]
    simp only [hpos, hneg, hnan, hzero, ite_true, expRuntimeBindAssoc, expRuntimeBindIte,
      expRuntimePureBind]
    apply expTokenSuffixMono expWholePath
    apply expTokenSuffixBind _ _ _ _ (expTokenSuffixObserve "reim" "" (LateCarry (ops.reim z)))
    · intro pair
      apply expTokenSuffixBind _ _ _ _ (expTokenDestructure view ops.iteration pair)
      · rintro ⟨zr, zi⟩
        apply expTokenSuffixGuard
        · apply expTokenSuffixGuard
          · exp_fixed_trace
          · exp_fixed_trace
          · exact ⟨_, rfl⟩
          · simp
        · apply expTokenSuffixFinite
          · apply expTokenSuffixGuard
            · exp_fixed_trace
            · apply expTokenSuffixGuard
              · exp_fixed_trace
              · exp_fixed_trace
              · exact ⟨_, rfl⟩
              · simp
            · exact ⟨_, false, _, rfl, rfl⟩
            · simp
          · dsimp only [Prod.fst, Prod.snd]
            cases h : ops.same zr <;>
              (apply expTokenSuffixBind expChildPath expNormalTailPath
               · first
                 | exact expTokenSuffixMono (fun _ hw => ⟨none, hw⟩)
                     (expTokenSuffixObserve "scalarExp" "" (LateCarry (ops.scalarExp zr)))
                 | (apply expTokenSuffixMono _ (ih _)
                    rintro word ⟨trace, ht⟩
                    exact ⟨some trace, ht⟩)
               · intro er
                 apply expTokenSuffixGuard
                 · exp_fixed_trace
                 · apply expTokenCons
                   intro pair
                   apply expTokenBindWords _ _ _ _ (expTokenDestructure view ops.iteration pair)
                   rintro ⟨s, c⟩
                   exp_fixed_trace
                 · exact ⟨_, rfl⟩
                 · simp
               · exact ⟨_, expNormalTailWord⟩)
          · exact ⟨_, expNormalWord⟩
        · exact ⟨_, expFiniteWord⟩
        · simp
      · exact ⟨_, expAfterEntryWord⟩
    · exact ⟨_, _, _, rfl, rfl, expAfterEntryWord⟩

private theorem expTokenSuffixAudit {E S A : Type} (paths : List ExpToken → Prop)
    (action : MiddleRuntime (Error E) (MiddleWorld (Error E) S) A)
    (initial : S) (h : ExpTokenSuffix paths action) :
    ExpTraceAudit paths (MiddleRunRuntime action (initial, [])) := by
  cases hr : action (initial, []) with
  | none => simp only [MiddleRunRuntime, ExceptT.run, hr, ExpTraceAudit]
  | some result =>
      obtain ⟨outcome, final, history⟩ := result
      obtain ⟨suffix, he, hcheck⟩ := h (initial, []) (outcome, final, history) hr
      simp only [List.nil_append] at he
      subst history
      cases outcome <;>
        simpa only [MiddleRunRuntime, ExceptT.run, hr, expTokenClause] using hcheck

private def expm1FiniteWork : List ExpToken :=
  ExpOrdinary ["convertHalf", "multiply", "sin", "literalPower2", "multiplyThree",
    "subtract", "sin", "multiply", "construct"]

private def expTrigWork : List ExpToken :=
  ExpOrdinary ["sincos"] ++ ExpIteration ++ ExpOrdinary ["multiply", "multiply", "construct"]

private def expm1ChildPath (word : List ExpToken) : Prop :=
  ∃ child : Option Expm1Trace, word =
    match child with
    | none => ExpOrdinary ["scalarExpm1"]
    | some trace => Expm1TraceTokens trace

private def expm1CorrectionPath : List ExpToken → Prop :=
  expTokenGuardPath "finiteEr" (expWord expm1FiniteWork) (expWord expTrigWork)

private def expm1TailPath : List ExpToken → Prop :=
  expTokenGuardPath "equalZero" (expWord (ExpOrdinary ["construct"]))
    (expTokenConcat (expWord (ExpOrdinary ["one"]))
      (expTokenConcat (expWord (ExpOrdinary ["add"])) expm1CorrectionPath))

private def expm1NormalPath : List ExpToken → Prop := expTokenConcat expm1ChildPath expm1TailPath

private def expm1AfterEntryPath : List ExpToken → Prop :=
  expTokenGuardPath "isnan" expNanPath
    (expTokenFinitePath (expInfPath ["one", "negate", "zero", "copysign", "construct"]) expm1NormalPath)

private theorem expm1CorrectionWord : expm1CorrectionPath (("finiteEr", "false") :: expTrigWork) :=
  ⟨false, expTrigWork, rfl, rfl⟩

private theorem expm1TailWord : expm1TailPath [("equalZero", "true"), ("construct", "")] :=
  ⟨true, [("construct", "")], rfl, rfl⟩

private theorem expm1NormalWord :
    expm1NormalPath [("scalarExpm1", ""), ("equalZero", "true"), ("construct", "")] :=
  ⟨[("scalarExpm1", "")], _, rfl, ⟨none, rfl⟩, expm1TailWord⟩

private theorem expm1FiniteWord :
    expTokenFinitePath (expInfPath ["one", "negate", "zero", "copysign", "construct"]) expm1NormalPath
      [("isfinite", "true"), ("scalarExpm1", ""), ("equalZero", "true"), ("construct", "")] :=
  ⟨false, false, _, rfl, expm1NormalWord⟩

private theorem expm1AfterEntryWord :
    expm1AfterEntryPath [("isnan", "false"), ("isfinite", "true"), ("scalarExpm1", ""),
      ("equalZero", "true"), ("construct", "")] :=
  ⟨false, _, rfl, expm1FiniteWord⟩

private theorem expm1WholePath (word : List ExpToken)
    (h : expTokenConcat (expWord (ExpOrdinary ["floatType"]))
      (expTokenConcat (expWord (ExpOrdinary ["reim"]))
        (expTokenConcat (expWord ExpIteration) expm1AfterEntryPath)) word) :
    ∃ trace, word = Expm1TraceTokens trace := by
  obtain ⟨float, remainder, hw, hf, opening, rest, hrem, ho, iteration, ending,
    hr, hi, isnan, tail, hn, ht⟩ := h
  change float = ExpOrdinary ["floatType"] at hf
  change opening = ExpOrdinary ["reim"] at ho
  change iteration = ExpIteration at hi
  cases isnan with
  | true =>
      obtain ⟨zero, body, hz, hb⟩ := ht
      have hbody : body = ExpOrdinary ["construct"] := by cases zero <;> exact hb
      exact ⟨.nan zero, by simp [hw, hf, hrem, ho, hr, hi, hn, hz, hbody, Expm1Entry,
        ExpEntry, Expm1TraceTokens, ExpBool, ExpOrdinary, List.append_assoc]⟩
  | false =>
      obtain ⟨nonfinite, custom, body, hfinite, hb⟩ := ht
      cases nonfinite with
      | true =>
          obtain ⟨positive, more, hp, hm⟩ := hb
          cases positive with
          | true =>
              change more = ExpOrdinary ["negate", "oftypeNaN", "construct"] at hm
              exact ⟨.positiveInf custom, by
                simp [hw, hf, hrem, ho, hr, hi, hn, hfinite, hp, hm, expWord,
                  Expm1Entry, ExpEntry, Expm1TraceTokens, ExpBool, ExpOrdinary, List.append_assoc]⟩
          | false =>
              obtain ⟨negative, last, hneg, hl⟩ := hm
              cases negative
              · change last = ExpOrdinary ["oftypeNaN", "oftypeNaN", "construct"] at hl
                exact ⟨.otherNonfinite custom, by
                  simp [hw, hf, hrem, ho, hr, hi, hn, hfinite, hp, hneg, hl, expWord,
                    Expm1Entry, ExpEntry, Expm1TraceTokens, ExpBool, ExpOrdinary, List.append_assoc]⟩
              · change last = ExpOrdinary ["one", "negate", "zero", "copysign", "construct"] at hl
                exact ⟨.negativeInf custom, by
                  simp [hw, hf, hrem, ho, hr, hi, hn, hfinite, hp, hneg, hl, expWord,
                    Expm1Entry, ExpEntry, Expm1TraceTokens, ExpBool, ExpOrdinary, List.append_assoc]⟩
      | false =>
          change expm1NormalPath body at hb
          obtain ⟨childWord, last, hb, ⟨child, hc⟩, ⟨zero, extra, hz, he⟩⟩ := hb
          cases zero with
          | true =>
              change extra = ExpOrdinary ["construct"] at he
              exact ⟨.realAxis custom child, by
                cases child <;>
                  simp [hw, hf, hrem, ho, hr, hi, hn, hfinite, hb, hc, hz, he, expWord,
                  Expm1Entry, ExpEntry, Expm1TraceTokens, ExpBool, ExpOrdinary, List.append_assoc]⟩
          | false =>
              change expTokenConcat (expWord (ExpOrdinary ["one"]))
                (expTokenConcat (expWord (ExpOrdinary ["add"])) expm1CorrectionPath) extra at he
              obtain ⟨one, more, he, hone, add, correction, hmore, hadd, finiteEr, finish, hc', hwk⟩ := he
              change one = ExpOrdinary ["one"] at hone
              change add = ExpOrdinary ["add"] at hadd
              cases finiteEr
              · change finish = expTrigWork at hwk
                exact ⟨.nonfiniteEr custom child, by
                  cases child <;>
                    simp [hw, hf, hrem, ho, hr, hi, hn, hfinite, hb, hc, hz, he, hone, hmore, hadd,
                    hc', hwk, expWord, expTrigWork, Expm1Entry, ExpEntry, Expm1TraceTokens,
                    ExpBool, ExpOrdinary, List.append_assoc]⟩
              · change finish = expm1FiniteWork at hwk
                exact ⟨.finiteEr custom child, by
                  cases child <;>
                    simp [hw, hf, hrem, ho, hr, hi, hn, hfinite, hb, hc, hz, he, hone, hmore, hadd,
                    hc', hwk, expWord, expm1FiniteWork, Expm1Entry, ExpEntry, Expm1TraceTokens,
                    ExpBool, ExpOrdinary, List.append_assoc]⟩

private theorem expm1RecursiveTokens {E Ref V S Tag : Type} (view : V → FieldDescriptor Ref V)
    (ops : ExponentialMinusOneOps (ReopenedBase E Ref V S) V Tag) :
    ∀ tag z, ExpTokenSuffix (fun word => ∃ trace, word = Expm1TraceTokens trace)
      (exponentialMinusOneComplex (E := E)
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MiddleWorld (Error E) ((FieldHeap Ref V × S) × Option V)) Option)
          (ε := Error E))
        view (Expm1Observe ops) tag z) := by
  apply exponentialMinusOneComplex.fixpoint_induct
    (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT (MiddleWorld (Error E) ((FieldHeap Ref V × S) × Option V)) Option)
      (ε := Error E))
    (motive := fun (recursive : Tag → Complex V → ExpRuntime E Ref V S V) => ∀ tag z,
      ExpTokenSuffix (fun word => ∃ trace, word = Expm1TraceTokens trace) (recursive tag z))
  · exact Lean.Order.admissible_pi_apply
      (P := fun (_ : Tag) (run : Complex V → ExpRuntime E Ref V S V) =>
        ∀ z, ExpTokenSuffix (fun word => ∃ trace, word = Expm1TraceTokens trace) (run z))
      (fun _ => Lean.Order.admissible_pi_apply
        (P := fun (_ : Complex V) (act : ExpRuntime E Ref V S V) =>
          ExpTokenSuffix (fun word => ∃ trace, word = Expm1TraceTokens trace) act)
        (fun _ => expTokenSuffixAdmissible _))
  · intro recursive ih tag z
    obtain ⟨hpos, hneg, hnan, hzero⟩ := expLiteralFacts
    have htwo : (JInt.lit .i64 2).val = 2 := by decide
    dsimp only [Expm1Observe, ExpObservePredicate]
    simp only [hpos, hneg, hnan, hzero, htwo, eq_self, ite_true, expRuntimeBindAssoc,
      expRuntimeBindIte, expRuntimePureBind]
    apply expTokenSuffixMono expm1WholePath
    apply expTokenSuffixBind _ _ _ _ (expTokenSuffixObserve "floatType" "" (LateCarry (ops.floatType tag)))
    · intro tf
      apply expTokenSuffixBind _ _ _ _ (expTokenSuffixObserve "reim" "" (LateCarry (ops.reim z)))
      · intro pair
        apply expTokenSuffixBind _ _ _ _ (expTokenDestructure view ops.iteration pair)
        · rintro ⟨zr, zi⟩
          apply expTokenSuffixGuard
          · apply expTokenSuffixGuard
            · exp_fixed_trace
            · exp_fixed_trace
            · exact ⟨_, rfl⟩
            · simp
          · apply expTokenSuffixFinite
            · apply expTokenSuffixGuard
              · exp_fixed_trace
              · apply expTokenSuffixGuard
                · exp_fixed_trace
                · exp_fixed_trace
                · exact ⟨_, rfl⟩
                · simp
              · exact ⟨_, false, _, rfl, rfl⟩
              · simp
            · dsimp only [Prod.fst, Prod.snd]
              cases h : ops.same zr <;> try (rename (Tag × Complex V) => pair; cases pair)
              all_goals
                apply expTokenSuffixBind expm1ChildPath expm1TailPath
                · first
                  | exact expTokenSuffixMono (fun _ hw => ⟨none, hw⟩)
                      (expTokenSuffixObserve "scalarExpm1" "" (LateCarry (ops.scalarExpm1 zr)))
                  | (apply expTokenSuffixMono _ (ih _ _)
                     rintro word ⟨trace, ht⟩
                     exact ⟨some trace, ht⟩)
                · intro erm1
                  apply expTokenSuffixGuard
                  · exp_fixed_trace
                  · apply expTokenSuffixBind _ _ _ _ (expTokenSuffixObserve "one" "" (LateCarry (ops.one erm1)))
                    · intro one
                      apply expTokenSuffixBind _ _ _ _ (expTokenSuffixObserve "add" "" (LateCarry (ops.add erm1 one)))
                      · intro er
                        apply expTokenSuffixGuard
                        · exp_fixed_trace
                        · apply expTokenCons
                          intro pair
                          apply expTokenBindWords _ _ _ _ (expTokenDestructure view ops.iteration pair)
                          rintro ⟨s, c⟩
                          exp_fixed_trace
                        · exact ⟨_, rfl⟩
                        · simp
                      · exact ⟨_, expm1CorrectionWord⟩
                    · exact ⟨_, _, _, rfl, rfl, expm1CorrectionWord⟩
                  · exact ⟨_, _, _, rfl, rfl, _, _, rfl, rfl, expm1CorrectionWord⟩
                  · simp
                · exact ⟨_, expm1TailWord⟩
            · exact ⟨_, expm1NormalWord⟩
          · exact ⟨_, expm1FiniteWord⟩
          · simp
        · exact ⟨_, expm1AfterEntryWord⟩
      · exact ⟨_, _, _, rfl, rfl, expm1AfterEntryWord⟩
    · exact ⟨_, _, _, rfl, rfl, _, _, rfl, rfl, expm1AfterEntryWord⟩

private def expReceiptIndex {E S : Type} (call : MiddleCall (Error E) S) : Prop :=
  (call.label = "indexedFirst" → call.detail = "1") ∧
    (call.label = "indexedNext" → call.detail = "2")

private def expAllSucceeded {E S : Type} (history : List (MiddleCall (Error E) S)) : Prop :=
  ∀ call ∈ history, call.failure = none

private def expReceiptOutcome {E S A : Type} (outcome : Except (Error E) A)
    (history : List (MiddleCall (Error E) S)) : Prop :=
  match outcome with
  | .ok _ => expAllSucceeded history
  | .error error => expAllSucceeded history ∨
      ∃ earlier last, history = earlier ++ [last] ∧ expAllSucceeded earlier ∧ last.failure = some error

private def ExpReceiptSuffix {E S A : Type}
    (action : MiddleRuntime (Error E) (MiddleWorld (Error E) S) A) : Prop :=
  ∀ world result, action world = some result →
    ∃ suffix, result.2.2 = world.2 ++ suffix ∧
      MiddleLastState world.1 result.2.1 suffix ∧
      (∀ call ∈ suffix, expReceiptIndex call) ∧ expReceiptOutcome result.1 suffix

private theorem expReceiptSuffixAdmissible {E S A : Type} :
    Lean.Order.admissible (ExpReceiptSuffix (E := E) (S := S) (A := A)) := by
  unfold ExpReceiptSuffix
  exact Lean.Order.admissible_pi_apply
    (P := fun (world : MiddleWorld (Error E) S)
        (out : Option (Except (Error E) A × MiddleWorld (Error E) S)) =>
      ∀ result, out = some result →
        ∃ suffix, result.2.2 = world.2 ++ suffix ∧ MiddleLastState world.1 result.2.1 suffix ∧
          (∀ call ∈ suffix, expReceiptIndex call) ∧ expReceiptOutcome result.1 suffix)
    (fun _ => Lean.Order.admissible_pi _
      (fun result => Lean.Order.Option.admissible_eq_some _ result))

private theorem expLastStateAppend {E S : Type} (start middle final : S)
    (xs ys : List (MiddleCall (Error E) S))
    (hx : MiddleLastState start middle xs) (hy : MiddleLastState middle final ys) :
    MiddleLastState start final (xs ++ ys) := by
  cases hyLast : ys.getLast? with
  | none =>
      have hempty : ys = [] := List.getLast?_eq_none_iff.mp hyLast
      subst ys
      have hstate : final = middle := hy
      simpa only [List.append_nil, hstate] using hx
  | some last =>
      simpa [MiddleLastState, List.getLast?_append, hyLast] using hy

private theorem expReceiptOutcomeAppend {E S A : Type} (outcome : Except (Error E) A)
    (xs ys : List (MiddleCall (Error E) S)) (hx : expAllSucceeded xs)
    (hy : expReceiptOutcome outcome ys) : expReceiptOutcome outcome (xs ++ ys) := by
  have hall : ∀ zs, expAllSucceeded zs → expAllSucceeded (xs ++ zs) := by
    intro zs hz call hc
    rcases List.mem_append.mp hc with h | h
    · exact hx call h
    · exact hz call h
  cases outcome with
  | ok value => exact hall ys hy
  | error error =>
      rcases hy with hy | ⟨earlier, last, hh, he, hl⟩
      · exact Or.inl (hall ys hy)
      · exact Or.inr ⟨xs ++ earlier, last, by simp only [hh, List.append_assoc], hall earlier he, hl⟩

private theorem expReceiptSuffixBind {E S A B : Type}
    (action : MiddleRuntime (Error E) (MiddleWorld (Error E) S) A)
    (next : A → MiddleRuntime (Error E) (MiddleWorld (Error E) S) B)
    (ha : ExpReceiptSuffix action) (hn : ∀ value, ExpReceiptSuffix (next value)) :
    ExpReceiptSuffix (action >>= next) := by
  intro world result hrun
  rw [expRuntimeBind] at hrun
  cases hf : action world with
  | none => simp [hf] at hrun
  | some first =>
      obtain ⟨xs, hx, hxState, hxIndex, hxOutcome⟩ := ha world first hf
      obtain ⟨outcome, intermediate⟩ := first
      cases outcome with
      | error error =>
          simp only [hf, Option.some.injEq] at hrun
          subst result
          exact ⟨xs, hx, hxState, hxIndex, hxOutcome⟩
      | ok value =>
          simp only [hf] at hrun
          obtain ⟨ys, hy, hyState, hyIndex, hyOutcome⟩ := hn value intermediate result hrun
          change intermediate.2 = world.2 ++ xs at hx
          refine ⟨xs ++ ys, by rw [hy, hx, List.append_assoc],
            expLastStateAppend _ _ _ _ _ hxState hyState, ?_, expReceiptOutcomeAppend _ _ _ hxOutcome hyOutcome⟩
          intro call hm
          rcases List.mem_append.mp hm with hm | hm
          · exact hxIndex call hm
          · exact hyIndex call hm

private theorem expNativeSuffix {E S A : Type}
    (action : MiddleRuntime (Error E) (MiddleWorld (Error E) S) A)
    (ha : ExpNativeStep action) : ExpReceiptSuffix action := by
  intro world result hrun
  obtain ⟨outcome, h, _⟩ := ha world
  rw [h] at hrun
  cases hrun
  refine ⟨[], by simp, rfl, by simp, ?_⟩
  cases outcome <;> simp [expReceiptOutcome, expAllSucceeded]

private theorem expPureSuffix {E S A : Type} (value : A) :
    ExpReceiptSuffix (pure value : MiddleRuntime (Error E) (MiddleWorld (Error E) S) A) :=
  expNativeSuffix _ (expNativePure value)

private theorem expConditionSuffix {E S V : Type} (pred : PredicateValue V) :
    ExpReceiptSuffix (exponentialCondition (E := E) pred :
      MiddleRuntime (Error E) (MiddleWorld (Error E) S) Bool) := by
  intro world result hr
  cases pred
  · change some (.ok _, world) = some result at hr
    cases hr
    exact ⟨[], by simp, rfl, by simp, by simp [expReceiptOutcome, expAllSucceeded]⟩
  · change some (.error (.typeError "if"), world) = some result at hr
    cases hr
    exact ⟨[], by simp, rfl, by simp, Or.inl (by simp [expAllSucceeded])⟩

private theorem expReadSuffix {E Ref V S : Type} (view : V → FieldDescriptor Ref V)
    (value : V) (index : FieldIndex) :
    ExpReceiptSuffix (getfieldFixed (m := ExpRuntime E Ref V S) (E := E) view value index) :=
  expNativeSuffix _ (expNativeRead view value index)

private theorem expObservedSuffix {E S A : Type} (label : String) (info : A → String)
    (act : MiddleM (Error E) S A) (hfirst : label ≠ "indexedFirst") (hnext : label ≠ "indexedNext") :
    ExpReceiptSuffix (MiddleToRuntime (MiddleObserveInfo label info act)) := by
  rintro ⟨state, history⟩ result hr
  cases he : act.run state with
  | none => simp [MiddleToRuntime, MiddleObserveInfo, he] at hr
  | some outcome =>
      cases outcome with
      | error pair =>
          obtain ⟨error, final⟩ := pair
          simp only [MiddleToRuntime, MiddleObserveInfo, he, Option.some.injEq] at hr
          subst result
          exact ⟨[_], rfl, rfl, by simp [expReceiptIndex, hfirst, hnext],
            Or.inr ⟨[], _, rfl, by simp [expAllSucceeded], rfl⟩⟩
      | ok pair =>
          obtain ⟨value, final⟩ := pair
          simp only [MiddleToRuntime, MiddleObserveInfo, he, Option.some.injEq] at hr
          subst result
          exact ⟨[_], rfl, rfl, by simp [expReceiptIndex, hfirst, hnext],
            by simp [expReceiptOutcome, expAllSucceeded]⟩

private theorem expIndexSuffix {E Ref V S : Type} (label : String) (index : JInt .i64)
    (act : ReopenedBase E Ref V S V)
    (h : (label = "indexedFirst" → toString index.val = "1") ∧
      (label = "indexedNext" → toString index.val = "2")) :
    ExpReceiptSuffix (MiddleToRuntime (ReopenedObserveIndex label index act)) := by
  rintro ⟨⟨state, capture⟩, history⟩ result hr
  cases he : act.run state with
  | none => simp [MiddleToRuntime, ReopenedObserveIndex, LateCarry, he] at hr
  | some outcome =>
      cases outcome with
      | error pair =>
          obtain ⟨error, final⟩ := pair
          simp only [MiddleToRuntime, ReopenedObserveIndex, LateCarry, he, Option.some.injEq] at hr
          subst result
          exact ⟨[_], rfl, rfl, by simpa [expReceiptIndex] using h,
            Or.inr ⟨[], _, rfl, by simp [expAllSucceeded], rfl⟩⟩
      | ok pair =>
          obtain ⟨value, final⟩ := pair
          simp only [MiddleToRuntime, ReopenedObserveIndex, LateCarry, he, Option.some.injEq] at hr
          subst result
          exact ⟨[_], rfl, rfl, by simpa [expReceiptIndex] using h,
            by simp [expReceiptOutcome, expAllSucceeded]⟩

private theorem expReceiptIte {E S A : Type} (p : Prop) [Decidable p]
    (yes no : MiddleRuntime (Error E) (MiddleWorld (Error E) S) A)
    (hy : ExpReceiptSuffix yes) (hn : ExpReceiptSuffix no) :
    ExpReceiptSuffix (if p then yes else no) := by
  by_cases h : p
  · simpa only [if_pos h] using hy
  · simpa only [if_neg h] using hn

private theorem expDestructureSuffix {E Ref V S : Type}
    (view : V → FieldDescriptor Ref V) (ops : IndexedIterateOps (ReopenedBase E Ref V S) V)
    (value : V) :
    ExpReceiptSuffix (destructureTwo (E := E) view (ExpObserveIteration ops) value) := by
  unfold destructureTwo
  apply expReceiptSuffixBind
  · exact expIndexSuffix "indexedFirst" _ _ (by decide)
  · intro result
    apply expReceiptSuffixBind _ _ (expReadSuffix view result .first)
    intro first
    apply expReceiptSuffixBind _ _ (expReadSuffix view result .second)
    intro state
    apply expReceiptSuffixBind
    · exact expIndexSuffix "indexedNext" _ _ (by decide)
    · intro result
      apply expReceiptSuffixBind _ _ (expReadSuffix view result .first)
      intro second
      exact expPureSuffix (first, second)

private theorem expLateInfoSuffix {E S A R : Type} (label : String) (info : A → String)
    (act : MiddleM (Error E) S A) (hfirst : label ≠ "indexedFirst") (hnext : label ≠ "indexedNext") :
    ExpReceiptSuffix (MiddleToRuntime (LateObservedInfo (Result := R) label info act)) :=
  expObservedSuffix label info (LateCarry act) hfirst hnext

private theorem expLateSuffix {E S A R : Type} (label : String)
    (act : MiddleM (Error E) S A) (hfirst : label ≠ "indexedFirst") (hnext : label ≠ "indexedNext") :
    ExpReceiptSuffix (MiddleToRuntime (LateObserved (Result := R) label act)) :=
  expLateInfoSuffix label (fun _ => "") act hfirst hnext

private theorem expReturnedSuffix {E S V : Type} (label : String)
    (act : MiddleM (Error E) S V) (hfirst : label ≠ "indexedFirst") (hnext : label ≠ "indexedNext") :
    ExpReceiptSuffix (MiddleToRuntime (LateReturned label act)) :=
  expObservedSuffix label (fun _ => "") (LateCapture act) hfirst hnext

local macro "exp_receipt_body" ih:ident : tactic => `(tactic|
  (repeat' first
   | (with_reducible apply expLateInfoSuffix <;> decide)
   | (with_reducible apply expLateSuffix <;> decide)
   | (with_reducible apply expReturnedSuffix <;> decide)
   | with_reducible apply expDestructureSuffix
   | with_reducible apply expConditionSuffix
   | with_reducible apply expPureSuffix
   | with_reducible apply $ih
   | with_reducible apply expReceiptSuffixBind
   | with_reducible apply expReceiptIte
   | (with_reducible intro)
   | split))

private theorem expRecursiveReceipts {E Ref V S : Type} (view : V → FieldDescriptor Ref V)
    (ops : ExponentialOps (ReopenedBase E Ref V S) V) :
    ∀ z, ExpReceiptSuffix (exponentialComplex (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT (MiddleWorld (Error E) ((FieldHeap Ref V × S) × Option V)) Option)
        (ε := Error E))
      view (ExpObserve ops) z) := by
  apply exponentialComplex.fixpoint_induct
    (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT (MiddleWorld (Error E) ((FieldHeap Ref V × S) × Option V)) Option)
      (ε := Error E))
    (motive := fun (recursive : Complex V → ExpRuntime E Ref V S V) => ∀ z, ExpReceiptSuffix (recursive z))
  · exact Lean.Order.admissible_pi_apply
      (P := fun (_ : Complex V) (run : ExpRuntime E Ref V S V) => ExpReceiptSuffix run)
      (fun _ => expReceiptSuffixAdmissible)
  · intro recursive ih z
    dsimp only [ExpObserve, ExpObservePredicate]
    exp_receipt_body ih

private theorem expm1RecursiveReceipts {E Ref V S Tag : Type} (view : V → FieldDescriptor Ref V)
    (ops : ExponentialMinusOneOps (ReopenedBase E Ref V S) V Tag) :
    ∀ tag z, ExpReceiptSuffix (exponentialMinusOneComplex (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT (MiddleWorld (Error E) ((FieldHeap Ref V × S) × Option V)) Option)
        (ε := Error E))
      view (Expm1Observe ops) tag z) := by
  apply exponentialMinusOneComplex.fixpoint_induct
    (monotoneBind := Lean.Order.instMonoBindExceptT
      (m := StateT (MiddleWorld (Error E) ((FieldHeap Ref V × S) × Option V)) Option)
      (ε := Error E))
    (motive := fun (recursive : Tag → Complex V → ExpRuntime E Ref V S V) => ∀ tag z,
      ExpReceiptSuffix (recursive tag z))
  · exact Lean.Order.admissible_pi_apply
      (P := fun (_ : Tag) (run : Complex V → ExpRuntime E Ref V S V) => ∀ z, ExpReceiptSuffix (run z))
      (fun _ => Lean.Order.admissible_pi_apply
        (P := fun (_ : Complex V) (run : ExpRuntime E Ref V S V) => ExpReceiptSuffix run)
        (fun _ => expReceiptSuffixAdmissible))
  · intro recursive ih tag z
    dsimp only [Expm1Observe, ExpObservePredicate]
    exp_receipt_body ih

private def ExpCapturesResult {E S V : Type}
    (action : MiddleRuntime (Error E) (MiddleWorld (Error E) (S × Option V)) V) : Prop :=
  ∀ world value final, action world = some (.ok value, final) → final.1.2 = some value

private theorem expCaptureBind {E S V A : Type}
    (action : MiddleRuntime (Error E) (MiddleWorld (Error E) (S × Option V)) A)
    (next : A → MiddleRuntime (Error E) (MiddleWorld (Error E) (S × Option V)) V)
    (hnext : ∀ value, ExpCapturesResult (next value)) : ExpCapturesResult (action >>= next) := by
  intro world value final hrun
  rw [expRuntimeBind] at hrun
  cases hr : action world with
  | none => simp [hr] at hrun
  | some result =>
      obtain ⟨outcome, after⟩ := result
      cases outcome with
      | error error => simp [hr] at hrun
      | ok answer => exact hnext answer after value final (by simpa only [hr] using hrun)

private theorem expCaptureReturned {E S V : Type} (label : String) (act : MiddleM (Error E) S V) :
    ExpCapturesResult (MiddleToRuntime (LateReturned label act)) := by
  rintro ⟨⟨state, capture⟩, history⟩ value final hr
  cases h : act.run state with
  | none => simp [MiddleToRuntime, LateReturned, MiddleObserve, MiddleObserveInfo, LateCapture, h] at hr
  | some received =>
      cases received with
      | error error =>
          obtain ⟨error, next⟩ := error
          simp [MiddleToRuntime, LateReturned, MiddleObserve, MiddleObserveInfo, LateCapture, h] at hr
      | ok pair =>
          obtain ⟨result, next⟩ := pair
          simp only [MiddleToRuntime, LateReturned, MiddleObserve, MiddleObserveInfo,
            LateCapture, h, Option.some.injEq] at hr
          cases hr
          rfl

private theorem expCaptureIte {E S V : Type} (p : Prop) [Decidable p]
    (yes no : MiddleRuntime (Error E) (MiddleWorld (Error E) (S × Option V)) V)
    (hy : ExpCapturesResult yes) (hn : ExpCapturesResult no) :
    ExpCapturesResult (if p then yes else no) := by
  by_cases h : p
  · simpa only [if_pos h] using hy
  · simpa only [if_neg h] using hn

local macro "exp_capture_body" : tactic => `(tactic|
  (repeat' first
   | with_reducible apply expCaptureReturned
   | with_reducible apply expCaptureBind
   | with_reducible apply expCaptureIte
   | (with_reducible intro)
   | split))

private theorem expFinalCapture {E Ref V S : Type} (view : V → FieldDescriptor Ref V)
    (ops : ExponentialOps (ReopenedBase E Ref V S) V) (z : Complex V) :
    ExpCapturesResult (exponentialComplex (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT (MiddleWorld (Error E) ((FieldHeap Ref V × S) × Option V)) Option)
        (ε := Error E))
      view (ExpObserve ops) z) := by
  letI : Lean.Order.MonoBind (ExpRuntime E Ref V S) :=
    Lean.Order.instMonoBindExceptT (m := StateT _ Option) (ε := Error E)
  rw [exponentialComplex]
  dsimp only [ExpObserve]
  exp_capture_body

private theorem expm1FinalCapture {E Ref V S Tag : Type} (view : V → FieldDescriptor Ref V)
    (ops : ExponentialMinusOneOps (ReopenedBase E Ref V S) V Tag) (tag : Tag) (z : Complex V) :
    ExpCapturesResult (exponentialMinusOneComplex (E := E)
      (monotoneBind := Lean.Order.instMonoBindExceptT
        (m := StateT (MiddleWorld (Error E) ((FieldHeap Ref V × S) × Option V)) Option)
        (ε := Error E))
      view (Expm1Observe ops) tag z) := by
  letI : Lean.Order.MonoBind (ExpRuntime E Ref V S) :=
    Lean.Order.instMonoBindExceptT (m := StateT _ Option) (ε := Error E)
  rw [exponentialMinusOneComplex]
  dsimp only [Expm1Observe]
  exp_capture_body

private theorem expLabelTokens {E S : Type} (history : List (MiddleCall (Error E) S)) :
    (ExpReceiptTokens history).map Prod.fst = MiddleLabels history := by
  simp [ExpReceiptTokens, MiddleLabels, List.map_map, Function.comp_def]

private theorem expErrorAuditPrefix {E S A : Type} (tokens : List ExpToken → Prop)
    (allowed : List String → Prop) (hap : ∀ word, tokens word → allowed (word.map Prod.fst))
    (error : Error E) (final : S) (history : List (MiddleCall (Error E) S))
    (htrace : expTokenClause (A := A) tokens (.error error) final history) :
    MiddlePrefix allowed (MiddleLabels history) := by
  rcases htrace with htrace | htrace | htrace
  · obtain ⟨earlier, last, word, detail, suffix, hh, _, hword, hw⟩ := htrace
    refine ⟨suffix.map Prod.fst, ?_⟩
    have h := hap word hword
    simpa [hw, hh, expLabelTokens, MiddleLabels, ExpReceiptTokens, List.map_map,
      List.append_assoc, Function.comp_def] using h
  · obtain ⟨_, _, word, hword, suffix, hw⟩ := htrace
    refine ⟨suffix.map Prod.fst, ?_⟩
    simpa [hw, expLabelTokens] using hap word hword
  · obtain ⟨_, earlier, last, word, detail, suffix, hh, _, _, _, hword, hw, _⟩ := htrace
    refine ⟨suffix.map Prod.fst, ?_⟩
    have h := hap word hword
    simpa [hw, hh, expLabelTokens, MiddleLabels, ExpReceiptTokens, List.map_map,
      List.append_assoc, Function.comp_def] using h

private theorem expErrorAuditLocal {E S A : Type} (tokens : List ExpToken → Prop)
    (error : Error E) (final : S) (history : List (MiddleCall (Error E) S))
    (htrace : expTokenClause (A := A) tokens (.error error) final history)
    (hsuccess : expAllSucceeded history) : ExpLocalError error (MiddleLabels history) := by
  rcases htrace with htrace | htrace | htrace
  · obtain ⟨earlier, last, _, _, _, hh, hf, _, _⟩ := htrace
    have hl := hsuccess last (by simp [hh])
    rw [hl] at hf
    cases hf
  · obtain ⟨he, ⟨last, hl, hlabel⟩, _, _, _⟩ := htrace
    refine Or.inr ⟨he, ?_⟩
    rcases hlabel with hlab | hlab
    · exact Or.inl (by simp [MiddleLabels, List.getLast?_map, hl, hlab])
    · exact Or.inr (by simp [MiddleLabels, List.getLast?_map, hl, hlab])
  · exact Or.inl htrace.1

private theorem expCombinedAudit {E S V : Type} (tokens : List ExpToken → Prop)
    (allowed : List String → Prop) (hap : ∀ word, tokens word → allowed (word.map Prod.fst))
    (action : MiddleRuntime (Error E) (MiddleWorld (Error E) (S × Option V)) V)
    (initial : S × Option V) (ht : ExpTokenSuffix tokens action) (hr : ExpReceiptSuffix action)
    (hc : ExpCapturesResult action) :
    let observed := MiddleRunRuntime action (initial, [])
    MiddleAudit allowed ExpLocalError initial observed ∧
      ExpTraceAudit tokens observed ∧ LateFinalResult observed ∧ ReopenedIndexArguments observed := by
  have htrace := expTokenSuffixAudit tokens action initial ht
  refine ⟨?_, htrace, ?_, ?_⟩
  · cases he : action (initial, []) with
    | none => simp only [MiddleRunRuntime, ExceptT.run, he, MiddleAudit]
    | some result =>
        obtain ⟨outcome, final, history⟩ := result
        obtain ⟨suffix, hs, hstate, hindex, hout⟩ := hr (initial, []) (outcome, final, history) he
        simp only [List.nil_append] at hs
        subst history
        cases outcome with
        | ok value =>
            simp only [MiddleRunRuntime, ExceptT.run, he, MiddleAudit]
            simp only [MiddleRunRuntime, ExceptT.run, he, ExpTraceAudit] at htrace
            exact ⟨by simpa only [expLabelTokens] using hap _ htrace, hout, hstate⟩
        | error error =>
            simp only [MiddleRunRuntime, ExceptT.run, he, MiddleAudit]
            have hl : expTokenClause (A := V) tokens (.error error) final suffix := by
              simpa only [MiddleRunRuntime, ExceptT.run, he, expTokenClause] using htrace
            refine ⟨expErrorAuditPrefix tokens allowed hap error final suffix hl, ?_⟩
            rcases hout with hout | ⟨earlier, last, hh, he, hf⟩
            · exact Or.inr ⟨hout, expErrorAuditLocal tokens error final suffix hl hout, hstate⟩
            · exact Or.inl ⟨earlier, last, hh, he, hf, by simpa [MiddleLastState, hh] using hstate⟩
  · cases he : action (initial, []) with
    | none => simp only [MiddleRunRuntime, ExceptT.run, he, LateFinalResult]
    | some result =>
        obtain ⟨outcome, final⟩ := result
        cases outcome with
        | error error => simp only [MiddleRunRuntime, ExceptT.run, he, LateFinalResult]
        | ok value =>
            simp only [MiddleRunRuntime, ExceptT.run, he, LateFinalResult]
            exact hc _ value final he
  · cases he : action (initial, []) with
    | none => simp only [MiddleRunRuntime, ExceptT.run, he, ReopenedIndexArguments, MiddleOutcomeCheck]
    | some result =>
        obtain ⟨outcome, final, history⟩ := result
        obtain ⟨suffix, hs, _, hindex, _⟩ := hr (initial, []) (outcome, final, history) he
        simp only [List.nil_append] at hs
        subst history
        cases outcome <;>
          simpa only [MiddleRunRuntime, ExceptT.run, he, ReopenedIndexArguments, MiddleOutcomeCheck,
            expReceiptIndex] using hindex

private theorem expRuntimeNoDivergence {E S A : Type} (action : MiddleRuntime E S A)
    (initial : S) (ht : ExpRunTotal action) : MiddleRunRuntime action initial ≠ none := by
  obtain ⟨⟨outcome, final⟩, hrun⟩ := ht initial
  cases outcome <;> simp [MiddleRunRuntime, ExceptT.run, hrun]

theorem ExponentialCompleteReasonable_proven : ExponentialCompleteReasonable := by
  constructor
  · intro E Ref V S view ops z heap state
    have h := expCombinedAudit (fun word => ∃ trace, word = ExpTraceTokens trace)
      (fun labels => ∃ trace, labels = (ExpTraceTokens trace).map Prod.fst)
      (by rintro word ⟨trace, rfl⟩; exact ⟨trace, rfl⟩) _ (((heap, state), none))
      (expRecursiveTokens view ops z) (expRecursiveReceipts view ops z) (expFinalCapture view ops z)
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ?_⟩
    intro hnone htotal
    exact expRuntimeNoDivergence _ _ (expNoReentryTotal view ops z htotal) hnone
  · exact expLoopDiverges

theorem ExponentialComplete_proven : ExponentialComplete :=
  ExponentialCompleteReasonable_proven

theorem ExponentialMinusOneCompleteReasonable_proven : ExponentialMinusOneCompleteReasonable := by
  constructor
  · intro E Ref V S Tag view ops tag z heap state
    have h := expCombinedAudit (fun word => ∃ trace, word = Expm1TraceTokens trace)
      (fun labels => ∃ trace, labels = (Expm1TraceTokens trace).map Prod.fst)
      (by rintro word ⟨trace, rfl⟩; exact ⟨trace, rfl⟩) _ (((heap, state), none))
      (expm1RecursiveTokens view ops tag z) (expm1RecursiveReceipts view ops tag z)
      (expm1FinalCapture view ops tag z)
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ?_⟩
    intro hnone htotal
    exact expRuntimeNoDivergence _ _ (expm1NoReentryTotal view ops tag z htotal) hnone
  · exact expm1LoopDiverges

theorem ExponentialMinusOneComplete_proven : ExponentialMinusOneComplete :=
  ExponentialMinusOneCompleteReasonable_proven

end JuliaLean.Proofs.base.complex.Models2Group9
