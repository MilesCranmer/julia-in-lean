import JuliaLean.Proofs.base.complex.foundations
import Lean.Elab.Tactic

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.base.complex JuliaLean.Float
open JuliaLean.base.complex.Models2Group9

/-- Arbitrary state and exceptions, with divergence represented by none. -/
abbrev SsqsM (E State A : Type) := ExceptT (Error E) (StateT State Option) A

/-- Actual argument identities at observed calls, including fixed native
literals and the static Val{2} tag. -/
inductive SsqsArgument (Tag V Other ExponentOther : Type) where
  | value (value : V)
  | typeTag (tag : Tag)
  | int64 (value : JInt .i64)
  | float64 (value : F64)
  | predicateOther (value : Other)
  | exponentOther (value : ExponentOther)
  | literal (tag : SsqsLiteralExponent)

/-- The actual outcome of each selected callee, before any caller assertion. -/
inductive SsqsObservedResult (V Other NotT ExponentOther NotInt : Type) where
  | value (value : V)
  | predicate (value : PredicateValue Other)
  | maximum (value : SsqsMaximum V)
  | checkedType (value : Checked V NotT)
  | exponent (value : SsqsExponentValue ExponentOther)
  | checkedInt (value : Checked (JInt .i64) NotInt)

structure SsqsReceipt (E State Tag V Other NotT ExponentOther NotInt : Type) where
  label : String
  arguments : List (SsqsArgument Tag V Other ExponentOther)
  outcome : Except (Error E) (SsqsObservedResult V Other NotT ExponentOther NotInt)
  before : State
  after : State

abbrev SsqsHistory (E State Tag V Other NotT ExponentOther NotInt : Type) :=
  List (SsqsReceipt E State Tag V Other NotT ExponentOther NotInt)

abbrev SsqsWorld (E State Tag V Other NotT ExponentOther NotInt : Type) :=
  State × SsqsHistory E State Tag V Other NotT ExponentOther NotInt

/-- Add a receipt after an actual call completes, preserving its original
outcome and post-call state.  The callee cannot rewrite the observation log. -/
def SsqsObserve {E State Tag V Other NotT ExponentOther NotInt A : Type}
    (label : String) (arguments : List (SsqsArgument Tag V Other ExponentOther))
    (encode : A → SsqsObservedResult V Other NotT ExponentOther NotInt)
    (action : SsqsM E State A) :
    SsqsM E (SsqsWorld E State Tag V Other NotT ExponentOther NotInt) A :=
  fun (state, history) =>
    match action state with
    | none => none
    | some (outcome, final) =>
        let receipt : SsqsReceipt E State Tag V Other NotT ExponentOther NotInt :=
          { label, arguments, outcome := outcome.map encode, before := state, after := final }
        some (outcome, (final, history ++ [receipt]))

/-- All callbacks remain arbitrary.  Instrumentation records arguments and
returned values but assumes no numerical, conversion, or predicate laws. -/
def SsqsObservedOps {E State Tag V Other NotT ExponentOther NotInt : Type}
    (ops : SsqsOps (SsqsM E State) Tag V Other NotT ExponentOther NotInt) :
    SsqsOps (SsqsM E (SsqsWorld E State Tag V Other NotT ExponentOther NotInt))
      Tag V Other NotT ExponentOther NotInt where
  multiply := fun x y => SsqsObserve "multiply" [.value x, .value y]
    SsqsObservedResult.value (ops.multiply x y)
  add := fun x y => SsqsObserve "add" [.value x, .value y]
    SsqsObservedResult.value (ops.add x y)
  isfinite := fun value => SsqsObserve "isfinite" [.value value]
    SsqsObservedResult.predicate (ops.isfinite value)
  notOther := fun value => SsqsObserve "notOther" [.predicateOther value]
    SsqsObservedResult.predicate (ops.notOther value)
  isinf := fun value => SsqsObserve "isinf" [.value value]
    SsqsObservedResult.predicate (ops.isinf value)
  convertInf := fun tag value => SsqsObserve "convertInf" [.typeTag tag, .float64 value]
    SsqsObservedResult.value (ops.convertInf tag value)
  equalZero := fun value zero => SsqsObserve "equalZero" [.value value, .int64 zero]
    SsqsObservedResult.predicate (ops.equalZero value zero)
  notEqualZero := fun value zero => SsqsObserve "notEqualZero" [.value value, .int64 zero]
    SsqsObservedResult.predicate (ops.notEqualZero value zero)
  zero := fun tag => SsqsObserve "zero" [.typeTag tag]
    SsqsObservedResult.value (ops.zero tag)
  nextfloat := fun value => SsqsObserve "nextfloat" [.value value]
    SsqsObservedResult.value (ops.nextfloat value)
  epsilon := fun tag => SsqsObserve "epsilon" [.typeTag tag]
    SsqsObservedResult.value (ops.epsilon tag)
  literalPower := fun value power => SsqsObserve "literalPower" [.value value, .literal power]
    SsqsObservedResult.value (ops.literalPower value power)
  multiplyInt := fun factor value => SsqsObserve "multiplyInt" [.int64 factor, .value value]
    SsqsObservedResult.value (ops.multiplyInt factor value)
  divide := fun x y => SsqsObserve "divide" [.value x, .value y]
    SsqsObservedResult.value (ops.divide x y)
  less := fun x y => SsqsObserve "less" [.value x, .value y]
    SsqsObservedResult.predicate (ops.less x y)
  abs := fun value => SsqsObserve "abs" [.value value]
    SsqsObservedResult.value (ops.abs value)
  max := fun x y => SsqsObserve "max" [.value x, .value y]
    SsqsObservedResult.maximum (ops.max x y)
  convertMax := fun tag value => SsqsObserve "convertMax" [.typeTag tag, .value value]
    SsqsObservedResult.checkedType (ops.convertMax tag value)
  exponent := fun value => SsqsObserve "exponent" [.value value]
    SsqsObservedResult.exponent (ops.exponent value)
  convertInt := fun value => SsqsObserve "convertInt" [.exponentOther value]
    SsqsObservedResult.checkedInt (ops.convertInt value)
  ldexp := fun value exponent => SsqsObserve "ldexp" [.value value, .int64 exponent]
    SsqsObservedResult.value (ops.ldexp value exponent)

def SsqsFailure {E State Tag V Other NotT ExponentOther NotInt : Type}
    (receipt : SsqsReceipt E State Tag V Other NotT ExponentOther NotInt) : Option (Error E) :=
  match receipt.outcome with | .error error => some error | .ok _ => none

def SsqsStateChain {E State Tag V Other NotT ExponentOther NotInt : Type}
    (initial final : State) : SsqsHistory E State Tag V Other NotT ExponentOther NotInt → Prop
  | [] => final = initial
  | receipt :: rest => receipt.before = initial ∧ SsqsStateChain receipt.after final rest

def SsqsValueAt {E State Tag V Other NotT ExponentOther NotInt : Type}
    (history : SsqsHistory E State Tag V Other NotT ExponentOther NotInt) (index : Nat) : Option V :=
  match history[index]? with
  | some receipt => match receipt.outcome with | .ok (.value value) => some value | _ => none
  | none => none

def SsqsCallAt {E State Tag V Other NotT ExponentOther NotInt : Type}
    (history : SsqsHistory E State Tag V Other NotT ExponentOther NotInt)
    (index : Nat) (label : String)
    (arguments : List (SsqsArgument Tag V Other ExponentOther)) : Prop :=
  ∃ receipt, history[index]? = some receipt ∧ receipt.label = label ∧ receipt.arguments = arguments

/-- Observe two distinct squaring calls on the original inputs before the
addition.  The add receives their actual returned values, not assumed squares.
An incomplete opening sequence must end in the first thrown callee exception. -/
def SsqsOpening {E State Tag V Other NotT ExponentOther NotInt : Type}
    (x y : V) (history : SsqsHistory E State Tag V Other NotT ExponentOther NotInt) : Prop :=
  ∃ xx yy : V,
    (∀ value, SsqsValueAt history 0 = some value → xx = value) ∧
    (∀ value, SsqsValueAt history 1 = some value → yy = value) ∧
    let expected : List (String × List (SsqsArgument Tag V Other ExponentOther)) :=
      [("multiply", [.value x, .value x]), ("multiply", [.value y, .value y]),
       ("add", [.value xx, .value yy])]
    (history.map (fun receipt => (receipt.label, receipt.arguments))).take 3 =
      expected.take history.length ∧
    (history.length < 3 → ∃ last, history.getLast? = some last ∧ SsqsFailure last ≠ none)

/-- Mathematical native-Int64 negation, expressed independently of the model's
Neg instance.  The one exceptional endpoint wraps back to itself. -/
def SsqsNegatedIntValue (value : JInt .i64) : Int :=
  if value.val = -(2 : Int)^63 then value.val else -value.val

/-- A successful k assignment is followed by the original x and y ldexp calls
with the same wrapping-negated native exponent.  The second call is required
only after the first returns, and receives the original y unchanged. -/
def SsqsLdexpPairAt {E State Tag V Other NotT ExponentOther NotInt : Type}
    (history : SsqsHistory E State Tag V Other NotT ExponentOther NotInt)
    (index : Nat) (x y : V) (k : JInt .i64) : Prop :=
  ∃ first negative,
    history[index]? = some first ∧ first.label = "ldexp" ∧
    first.arguments = [.value x, .int64 negative] ∧ negative.val = SsqsNegatedIntValue k ∧
    (∀ value, first.outcome = .ok (.value value) →
      SsqsCallAt history (index + 1) "ldexp" [.value y, .int64 negative])

/-- The actual value accepted for m is compared with native zero.  The
following selected call depends on that actual comparison result. -/
def SsqsMaximumContinuation {E State Tag V Other NotT ExponentOther NotInt : Type}
    (history : SsqsHistory E State Tag V Other NotT ExponentOther NotInt)
    (index : Nat) (x y value : V) : Prop :=
  SsqsCallAt history index "equalZero" [.value value, .int64 (JInt.lit .i64 0)] ∧
    (∀ next, history[index]? = some next →
      match next.outcome with
      | .ok (.predicate (.boolean true)) =>
          SsqsLdexpPairAt history (index + 1) x y (JInt.lit .i64 0)
      | .ok (.predicate (.boolean false)) =>
          SsqsCallAt history (index + 1) "exponent" [.value value]
      | _ => True)

/-- Typed local assignment is an observable conditional-conversion protocol.
The runtime isa-T partition skips conversion only when already inside T;
otherwise selected convert(T,max(...)) runs and its accepted actual result
continues.  Native exponent results likewise skip convert(Int,...) while
nonnative results execute it before any ldexp call.  Threshold calls retain
their literal power tag and native Int factor without arithmetic assumptions. -/
def SsqsAssignmentFlow {E State Tag V Other NotT ExponentOther NotInt : Type}
    (tag : Tag) (x y : V)
    (history : SsqsHistory E State Tag V Other NotT ExponentOther NotInt) : Prop :=
  ∀ (index : Nat) (receipt : SsqsReceipt E State Tag V Other NotT ExponentOther NotInt),
    history[index]? = some receipt →
    match receipt.label, receipt.outcome with
    | "isfinite", .ok (.predicate (.other value)) =>
        SsqsCallAt history (index + 1) "notOther" [.predicateOther value]
    | "max", .ok (.maximum (.inType value)) =>
        SsqsMaximumContinuation history (index + 1) x y value
    | "max", .ok (.maximum (.other value)) =>
        SsqsCallAt history (index + 1) "convertMax" [.typeTag tag, .value value]
    | "convertMax", .ok (.checkedType (.accepted value)) =>
        SsqsMaximumContinuation history (index + 1) x y value
    | "exponent", .ok (.exponent (.int64 value)) =>
        SsqsLdexpPairAt history (index + 1) x y value
    | "exponent", .ok (.exponent (.other value)) =>
        SsqsCallAt history (index + 1) "convertInt" [.exponentOther value]
    | "convertInt", .ok (.checkedInt (.accepted value)) =>
        SsqsLdexpPairAt history (index + 1) x y value
    | "zero", .ok (.value value) =>
        SsqsCallAt history (index + 1) "nextfloat" [.value value]
    | "nextfloat", .ok (.value _) =>
        SsqsCallAt history (index + 1) "epsilon" [.typeTag tag]
    | "epsilon", .ok (.value value) =>
        SsqsCallAt history (index + 1) "literalPower" [.value value, .literal .two]
    | "literalPower", .ok (.value value) =>
        SsqsCallAt history (index + 1) "multiplyInt" [.int64 (JInt.lit .i64 2), .value value]
    | "multiplyInt", .ok (.value denominator) =>
        ∃ numerator, SsqsValueAt history (index - 3) = some numerator ∧
          SsqsCallAt history (index + 1) "divide" [.value numerator, .value denominator]
    | "divide", .ok (.value threshold) =>
        ∃ rho, SsqsValueAt history 2 = some rho ∧
          SsqsCallAt history (index + 1) "less" [.value rho, .value threshold]
    | _, _ => True

/-- Precisely the results that the caller must reject immediately.  A
non-Bool isfinite result itself is not rejected: selected ! must run first.
The infinity-conversion result is intentionally absent from this list. -/
def SsqsRequiredError {E State Tag V Other NotT ExponentOther NotInt : Type}
    (receipt : SsqsReceipt E State Tag V Other NotT ExponentOther NotInt) : Option (Error E) :=
  match receipt.label, receipt.outcome with
  | "convertMax", .ok (.checkedType (.rejected _)) => some (.typeError "ssqs m::T")
  | "convertInt", .ok (.checkedInt (.rejected _)) => some (.typeError "ssqs k::Int")
  | "notOther", .ok (.predicate (.other _)) => some (.typeError "ssqs Boolean condition")
  | "isinf", .ok (.predicate (.other _)) => some (.typeError "ssqs Boolean condition")
  | "equalZero", .ok (.predicate (.other _)) => some (.typeError "ssqs Boolean condition")
  | "notEqualZero", .ok (.predicate (.other _)) => some (.typeError "ssqs Boolean condition")
  | "less", .ok (.predicate (.other _)) => some (.typeError "ssqs Boolean condition")
  | _, _ => none

/-- The value returned for rho is the last actual add/convertInf result.  k is
the actual native exponent or accepted conversion result, or native zero when
no nonzero-maximum exponent was requested.  This promises data provenance, not
a fabricated public numerical specification for the internal helper. -/
def SsqsReturnOrigin {E State Tag V Other NotT ExponentOther NotInt : Type}
    (history : SsqsHistory E State Tag V Other NotT ExponentOther NotInt)
    (result : V × JInt .i64) : Prop :=
  let rhoValues := history.filterMap (fun receipt =>
    match receipt.label, receipt.outcome with
    | "add", .ok (.value value) => some value
    | "convertInf", .ok (.value value) => some value
    | _, _ => none)
  let exponentValues := history.filterMap (fun receipt =>
    match receipt.label, receipt.outcome with
    | "exponent", .ok (.exponent (.int64 value)) => some value
    | "convertInt", .ok (.checkedInt (.accepted value)) => some value
    | _, _ => none)
  rhoValues.getLast? = some result.1 ∧
    result.2 = exponentValues.getLast?.getD (JInt.lit .i64 0)

/-- Completed observations retain call order, exact first failures, state,
conversion/assertion boundaries, and the provenance of the returned pair.
No correctness premise for any selected callee appears in this specification. -/
def SsqsAudit {E State Tag V Other NotT ExponentOther NotInt : Type}
    (tag : Tag) (x y : V) (initial : State)
    (observed : Option (Except (Error E) (V × JInt .i64) ×
      SsqsWorld E State Tag V Other NotT ExponentOther NotInt)) : Prop :=
  match observed with
  | none => True
  | some (outcome, (final, history)) =>
      SsqsOpening x y history ∧ SsqsStateChain initial final history ∧
      SsqsAssignmentFlow tag x y history ∧
      (∀ index receipt error, history[index]? = some receipt →
        SsqsRequiredError receipt = some error →
        history.length = index + 1 ∧ outcome = .error error) ∧
      match outcome with
      | .ok result => (∀ receipt ∈ history, SsqsFailure receipt = none) ∧
          SsqsReturnOrigin history result
      | .error error =>
          ∃ earlier last, history = earlier ++ [last] ∧
            (∀ receipt ∈ earlier, SsqsFailure receipt = none) ∧ final = last.after ∧
            (SsqsFailure last = some error ∨
              (SsqsFailure last = none ∧ SsqsRequiredError last = some error))

/-- Independent internal invariant over every source input and arbitrary
selected stateful/errorful scalar operations: initial products are distinct,
actual results are forwarded, typed assignments preserve runtime type guards, conversion and error
boundaries, native exponent negation wraps correctly, and the result pair
retains its actual value origins.  This does not invent a public contract or
claim numerical accuracy for ssqs.
Julia source: base/complex.jl:519-531; base/intfuncs.jl:453-460;
manual/types.md:85-89 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027. -/
def SsqsEvaluationAndTypedAssignmentAudit : Prop :=
  ∀ (E State Tag V Other NotT ExponentOther NotInt : Type)
      (ops : SsqsOps (SsqsM E State) Tag V Other NotT ExponentOther NotInt)
      (tag : Tag) (x y : V) (initial : State),
    SsqsAudit tag x y initial ((scaledSquares (E := E) (SsqsObservedOps ops) tag x y) (initial, []))

def SsqsEvaluationAndTypedAssignmentAuditReasonable : Prop :=
  SsqsEvaluationAndTypedAssignmentAudit

theorem SsqsEvaluationAndTypedAssignmentAuditReasonable_weaken :
    SsqsEvaluationAndTypedAssignmentAudit →
      SsqsEvaluationAndTypedAssignmentAuditReasonable := by
  intro h
  apply h

private theorem ssqsChainAppend {E S Tag V Other NotT Exp NotInt : Type}
    (history suffix : SsqsHistory E S Tag V Other NotT Exp NotInt) (initial current final : S)
    (h : SsqsStateChain initial current history) (hr : SsqsStateChain current final suffix) :
    SsqsStateChain initial final (history ++ suffix) := by
  induction history generalizing initial with
  | nil =>
      change current = initial at h
      cases h
      exact hr
  | cons head rest ih => exact ⟨h.1, ih head.after h.2⟩

private def SsqsKeepsChain {E S Tag V Other NotT Exp NotInt A : Type}
    (action : SsqsM E (SsqsWorld E S Tag V Other NotT Exp NotInt) A) : Prop :=
  ∀ state history outcome final receipts,
    action (state, history) = some (outcome, (final, receipts)) →
    ∃ suffix, receipts = history ++ suffix ∧ SsqsStateChain state final suffix

private theorem ssqsChainObserve {E S Tag V Other NotT Exp NotInt A : Type}
    (label : String) (arguments : List (SsqsArgument Tag V Other Exp))
    (encode : A → SsqsObservedResult V Other NotT Exp NotInt) (action : SsqsM E S A) :
    SsqsKeepsChain (SsqsObserve label arguments encode action) := by
  intro state history outcome final receipts hrun
  cases h : action state with
  | none => simp [SsqsObserve, h] at hrun
  | some result =>
      obtain ⟨returned, after⟩ := result
      simp only [SsqsObserve, h] at hrun
      cases hrun
      exact ⟨[_], rfl, rfl, rfl⟩

private theorem ssqsChainBindRun {E S A B : Type} (action : SsqsM E S A)
    (next : A → SsqsM E S B) (state : S) :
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

private theorem ssqsChainBind {E S Tag V Other NotT Exp NotInt A B : Type}
    (action : SsqsM E (SsqsWorld E S Tag V Other NotT Exp NotInt) A)
    (next : A → SsqsM E (SsqsWorld E S Tag V Other NotT Exp NotInt) B)
    (ha : SsqsKeepsChain action) (hn : ∀ value, SsqsKeepsChain (next value)) :
    SsqsKeepsChain (action >>= next) := by
  intro state history outcome final receipts hrun
  rw [ssqsChainBindRun] at hrun
  cases h : action (state, history) with
  | none => simp [h] at hrun
  | some result =>
      obtain ⟨returned, after, intermediate⟩ := result
      obtain ⟨opening, hopening, hchain⟩ := ha state history returned after intermediate h
      cases returned with
      | error e =>
          simp only [h] at hrun
          cases hrun
          exact ⟨opening, hopening, hchain⟩
      | ok value =>
          simp only [h] at hrun
          obtain ⟨suffix, hsuffix, hnext⟩ := hn value after intermediate outcome final receipts hrun
          refine ⟨opening ++ suffix, ?_, ssqsChainAppend _ _ _ _ _ hchain hnext⟩
          rw [hsuffix, hopening, List.append_assoc]

private theorem ssqsChainPure {E S Tag V Other NotT Exp NotInt A : Type} (value : A) :
    SsqsKeepsChain (pure value : SsqsM E (SsqsWorld E S Tag V Other NotT Exp NotInt) A) := by
  intro state history outcome final receipts hrun
  change some ((Except.ok value : Except (Error E) A), (state, history)) = _ at hrun
  cases hrun
  exact ⟨[], by simp, rfl⟩

private theorem ssqsChainThrow {E S Tag V Other NotT Exp NotInt A : Type} (error : Error E) :
    SsqsKeepsChain
      (throwThe (Error E) error : SsqsM E (SsqsWorld E S Tag V Other NotT Exp NotInt) A) := by
  intro state history outcome final receipts hrun
  change some ((Except.error error : Except (Error E) A), (state, history)) = _ at hrun
  cases hrun
  exact ⟨[], by simp, rfl⟩

private theorem ssqsChainIte {E S Tag V Other NotT Exp NotInt A : Type}
    (p : Prop) [Decidable p] (yes no : SsqsM E (SsqsWorld E S Tag V Other NotT Exp NotInt) A)
    (hy : SsqsKeepsChain yes) (hn : SsqsKeepsChain no) :
    SsqsKeepsChain (if p then yes else no) := by
  by_cases h : p
  · simpa only [h, ite_true] using hy
  · simpa only [h, ite_false] using hn

private theorem ssqsChainCondition {E S Tag V Other NotT Exp NotInt : Type}
    (pred : PredicateValue Other) :
    SsqsKeepsChain
      (ssqsCondition (E := E) pred : SsqsM E (SsqsWorld E S Tag V Other NotT Exp NotInt) Bool) := by
  cases pred
  · apply ssqsChainPure
  · apply ssqsChainThrow

private theorem ssqsChainChecked {E S Tag V Other NotT Exp NotInt A B : Type}
    (label : String) (checked : Checked A B) :
    SsqsKeepsChain
      (assertChecked (E := E) label checked : SsqsM E (SsqsWorld E S Tag V Other NotT Exp NotInt) A) := by
  cases checked
  · apply ssqsChainPure
  · apply ssqsChainThrow

private theorem ssqsChainExponent {E S Tag V Other NotT Exp NotInt : Type}
    (ops : SsqsOps (SsqsM E S) Tag V Other NotT Exp NotInt) (value : SsqsExponentValue Exp) :
    SsqsKeepsChain (ssqsAssignExponent (E := E) (SsqsObservedOps ops) value) := by
  cases value with
  | int64 value => exact ssqsChainPure value
  | other value =>
      unfold ssqsAssignExponent
      apply ssqsChainBind
      · apply ssqsChainObserve
      · exact ssqsChainChecked _

private theorem ssqsChainScaling {E S Tag V Other NotT Exp NotInt : Type}
    (ops : SsqsOps (SsqsM E S) Tag V Other NotT Exp NotInt) (tag : Tag) (x y rho : V) :
    SsqsKeepsChain (ssqsNeedsScaling (E := E) (SsqsObservedOps ops) tag x y rho) := by
  unfold ssqsNeedsScaling
  dsimp only [SsqsObservedOps]
  repeat' first
  | with_reducible apply ssqsChainObserve
  | with_reducible apply ssqsChainCondition
  | with_reducible apply ssqsChainPure
  | with_reducible apply ssqsChainIte
  | with_reducible apply ssqsChainBind
  | with_reducible intro

local macro "ssqs_chain" ops:ident : tactic => `(tactic|
  (have hexponent := ssqsChainExponent $ops
   have hscaling := ssqsChainScaling $ops
   dsimp only [SsqsObservedOps] at hexponent hscaling
   repeat' first
   | with_reducible apply ssqsChainObserve
   | with_reducible apply ssqsChainCondition
   | with_reducible apply ssqsChainChecked
   | with_reducible apply hexponent
   | with_reducible apply hscaling
   | with_reducible apply ssqsChainPure
   | with_reducible apply ssqsChainIte
   | with_reducible apply ssqsChainBind
   | (with_reducible intro)
   | split))

private theorem ssqsChainExecution {E S Tag V Other NotT Exp NotInt : Type}
    (ops : SsqsOps (SsqsM E S) Tag V Other NotT Exp NotInt) (tag : Tag) (x y : V) :
    SsqsKeepsChain (scaledSquares (E := E) (SsqsObservedOps ops) tag x y) := by
  unfold scaledSquares
  dsimp only [SsqsObservedOps]
  ssqs_chain ops

private theorem ssqsObserveBind {E S Tag V Other NotT Exp NotInt A B : Type}
    (label : String) (arguments : List (SsqsArgument Tag V Other Exp))
    (encode : A → SsqsObservedResult V Other NotT Exp NotInt) (action : SsqsM E S A)
    (next : A → SsqsM E (SsqsWorld E S Tag V Other NotT Exp NotInt) B)
    (state : S) (history : SsqsHistory E S Tag V Other NotT Exp NotInt) :
    (SsqsObserve label arguments encode action >>= next) (state, history) =
      match action state with
      | none => none
      | some (.error error, after) => some (.error error,
          (after, history ++ [⟨label, arguments, .error error, state, after⟩]))
      | some (.ok value, after) => next value
          (after, history ++ [⟨label, arguments, .ok (encode value), state, after⟩]) := by
  rw [ssqsChainBindRun]
  cases h : action state with
  | none => simp only [SsqsObserve, h]
  | some result =>
      obtain ⟨outcome, after⟩ := result
      cases outcome <;> simp only [SsqsObserve, h, Except.map]

private def ssqsOpeningReceipts {E S Tag V Other NotT Exp NotInt : Type}
    (x y xx yy : V) (initial first second third : S) (sum : Except (Error E) V) :
    SsqsHistory E S Tag V Other NotT Exp NotInt :=
  [⟨"multiply", [.value x, .value x], .ok (.value xx), initial, first⟩,
   ⟨"multiply", [.value y, .value y], .ok (.value yy), first, second⟩,
   ⟨"add", [.value xx, .value yy], sum.map SsqsObservedResult.value, second, third⟩]

private theorem ssqsOpeningPrefix {E S Tag V Other NotT Exp NotInt : Type}
    (x y xx yy : V) (initial first second third : S) (sum : Except (Error E) V)
    (tail : SsqsHistory E S Tag V Other NotT Exp NotInt) :
    SsqsOpening x y (ssqsOpeningReceipts x y xx yy initial first second third sum ++ tail) := by
  have hlen : 3 ≤ (ssqsOpeningReceipts x y xx yy initial first second third sum ++ tail).length := by
    simp [ssqsOpeningReceipts]
  refine ⟨xx, yy, ?_, ?_, ?_, ?_⟩
  · simp [SsqsValueAt, ssqsOpeningReceipts]
  · simp [SsqsValueAt, ssqsOpeningReceipts]
  · symm
    apply List.take_of_length_le
    exact hlen
  · intro hsmall
    exact False.elim (Nat.not_lt_of_ge hlen hsmall)

private def SsqsOpeningAudit {E S Tag V Other NotT Exp NotInt : Type} (x y : V)
    (observed : Option (Except (Error E) (V × JInt .i64) × SsqsWorld E S Tag V Other NotT Exp NotInt)) : Prop :=
  match observed with
  | none => True
  | some (_, (_, history)) => SsqsOpening x y history

private theorem ssqsOpeningAfter {E S Tag V Other NotT Exp NotInt : Type}
    (x y xx yy : V) (initial first second third : S) (sum : Except (Error E) V)
    (action : SsqsM E (SsqsWorld E S Tag V Other NotT Exp NotInt) (V × JInt .i64))
    (ha : SsqsKeepsChain action) :
    SsqsOpeningAudit x y (action (third, ssqsOpeningReceipts x y xx yy initial first second third sum)) := by
  cases hr : action (third, ssqsOpeningReceipts x y xx yy initial first second third sum) with
  | none => exact True.intro
  | some result =>
      obtain ⟨outcome, final, history⟩ := result
      obtain ⟨tail, he, _⟩ := ha _ _ outcome final history hr
      rw [he]
      exact ssqsOpeningPrefix _ _ _ _ _ _ _ _ _ _

private theorem ssqsOpening_correct {E S Tag V Other NotT Exp NotInt : Type}
    (ops : SsqsOps (SsqsM E S) Tag V Other NotT Exp NotInt) (tag : Tag) (x y : V) (initial : S) :
    SsqsOpeningAudit x y ((scaledSquares (E := E) (SsqsObservedOps ops) tag x y) (initial, [])) := by
  unfold scaledSquares
  dsimp only [SsqsObservedOps]
  rw [ssqsObserveBind]
  split
  · exact True.intro
  · exact ⟨x, y, by simp [SsqsValueAt], by simp [SsqsValueAt], rfl, by simp [SsqsFailure]⟩
  · rename_i xx first hfirst
    rw [ssqsObserveBind]
    split
    · exact True.intro
    · exact ⟨xx, y, by simp [SsqsValueAt], by simp [SsqsValueAt], rfl, by simp [SsqsFailure]⟩
    · rename_i yy second hsecond
      rw [ssqsObserveBind]
      split
      · exact True.intro
      · rename_i error final hsum
        exact ssqsOpeningPrefix x y xx yy initial first second final (.error error) []
      · rename_i rho final hsum
        simp only [List.nil_append, List.cons_append]
        apply ssqsOpeningAfter x y xx yy initial first second final (.ok rho)
        ssqs_chain ops


private theorem ssqsNegValue (value : JInt .i64) :
    (-value).val = SsqsNegatedIntValue value := by
  rw [jint_neg_val]
  have bounds := value.property
  change -(2 : Int)^63 ≤ value.val ∧ value.val ≤ (2 : Int)^63 - 1 at bounds
  unfold SsqsNegatedIntValue
  by_cases endpoint : value.val = -(2 : Int)^63
  · simp [endpoint, wrapInt, IntTy.signed, IntTy.bits]
  · rw [if_neg endpoint]
    apply wrapInt_of_inRange
    change -(2 : Int)^63 ≤ -value.val ∧ -value.val ≤ (2 : Int)^63 - 1
    constructor <;> omega

private theorem ssqsLdexpOfReads {E S Tag V Other NotT Exp NotInt : Type}
    (history : SsqsHistory E S Tag V Other NotT Exp NotInt)
    (index : Nat) (x y : V) (k : JInt .i64) (first : SsqsReceipt E S Tag V Other NotT Exp NotInt)
    (hfirst : history[index]? = some first)
    (hlabel : first.label = "ldexp") (hargs : first.arguments = [.value x, .int64 (-k)])
    (hsecond : ∀ value, first.outcome = .ok (.value value) →
      SsqsCallAt history (index + 1) "ldexp" [.value y, .int64 (-k)]) :
    SsqsLdexpPairAt history index x y k :=
  ⟨first, -k, hfirst, hlabel, hargs, ssqsNegValue k, hsecond⟩

private theorem ssqsCallAtRead {E S Tag V Other NotT Exp NotInt : Type}
    (history : SsqsHistory E S Tag V Other NotT Exp NotInt) (index : Nat)
    (label : String) (arguments : List (SsqsArgument Tag V Other Exp))
    (h : match history[index]? with
      | some receipt => receipt.label = label ∧ receipt.arguments = arguments
      | none => False) :
    SsqsCallAt history index label arguments := by
  cases he : history[index]? with
  | none => simp only [he] at h
  | some receipt =>
      simp only [he] at h
      exact ⟨receipt, he, h.1, h.2⟩

private theorem ssqsValueAndCall {E S Tag V Other NotT Exp NotInt : Type}
    (history : SsqsHistory E S Tag V Other NotT Exp NotInt) (index next : Nat)
    (label : String) (arguments : V → List (SsqsArgument Tag V Other Exp))
    (h : match SsqsValueAt history index with
      | some value => SsqsCallAt history next label (arguments value)
      | none => False) :
    ∃ value, SsqsValueAt history index = some value ∧
      SsqsCallAt history next label (arguments value) := by
  cases he : SsqsValueAt history index with
  | none => simp only [he] at h
  | some value =>
      simp only [he] at h
      exact ⟨value, rfl, h⟩

private theorem ssqsLdexpAtRead {E S Tag V Other NotT Exp NotInt : Type}
    (history : SsqsHistory E S Tag V Other NotT Exp NotInt)
    (index : Nat) (x y : V) (k : JInt .i64)
    (h : match history[index]? with
      | some first => first.label = "ldexp" ∧ first.arguments = [.value x, .int64 (-k)] ∧
          (∀ value, first.outcome = .ok (.value value) →
            SsqsCallAt history (index + 1) "ldexp" [.value y, .int64 (-k)])
      | none => False) :
    SsqsLdexpPairAt history index x y k := by
  cases he : history[index]? with
  | none => simp only [he] at h
  | some receipt =>
      simp only [he] at h
      exact ssqsLdexpOfReads _ _ _ _ _ receipt he h.1 h.2.1 h.2.2

private def ssqsEach {A : Type} (P : Nat → A → Prop) (offset : Nat) : List A → Prop
  | [] => True
  | head :: tail => P offset head ∧ ssqsEach P (offset + 1) tail

private theorem ssqsEachFrom {A : Type} (P : Nat → A → Prop) (history : List A)
    (offset : Nat) (h : ssqsEach P offset history)
    (index : Nat) (value : A) (read : history[index]? = some value) :
    P (offset + index) value := by
  induction history generalizing offset index value with
  | nil => simp at read
  | cons head tail ih =>
      cases index with
      | zero =>
          have eq : head = value := Option.some.inj read
          subst value
          exact h.1
      | succ index =>
          have next := ih (offset + 1) h.2 index value read
          rwa [Nat.add_right_comm] at next

private theorem ssqsEachSound {A : Type} {P : Nat → A → Prop} {history : List A}
    (h : ssqsEach P 0 history) (index : Nat) (value : A)
    (read : history[index]? = some value) : P index value := by
  simpa only [Nat.zero_add] using ssqsEachFrom P history 0 h index value read

private theorem ssqsPacketErrorFromLast {E S Tag V Other NotT Exp NotInt : Type}
    (history : SsqsHistory E S Tag V Other NotT Exp NotInt)
    (error : Error E) (final : S) (hne : history ≠ [])
    (hprior : ∀ receipt ∈ history.dropLast, SsqsFailure receipt = none)
    (hfinal : final = (history.getLast hne).after)
    (hlast : SsqsFailure (history.getLast hne) = some error ∨
      (SsqsFailure (history.getLast hne) = none ∧
        SsqsRequiredError (history.getLast hne) = some error)) :
    ∃ earlier last, history = earlier ++ [last] ∧
      (∀ receipt ∈ earlier, SsqsFailure receipt = none) ∧ final = last.after ∧
      (SsqsFailure last = some error ∨
        (SsqsFailure last = none ∧ SsqsRequiredError last = some error)) :=
  ⟨history.dropLast, history.getLast hne, (List.dropLast_concat_getLast hne).symm, hprior, hfinal, hlast⟩

private theorem ssqsPureRun {E S A : Type} (value : A) (state : S) :
    (pure value : SsqsM E S A) state = some (.ok value, state) := rfl

private theorem ssqsThrowRun {E S A : Type} (error : Error E) (state : S) :
    (throwThe (Error E) error : SsqsM E S A) state = some (.error error, state) := rfl

private theorem ssqsPureBind {E S A B : Type} (value : A)
    (next : A → SsqsM E S B) (state : S) :
    ((pure value : SsqsM E S A) >>= next) state = next value state := rfl

private theorem ssqsThrowBind {E S A B : Type} (error : Error E)
    (next : A → SsqsM E S B) (state : S) :
    ((throwThe (Error E) error : SsqsM E S A) >>= next) state = some (.error error, state) := rfl

private theorem ssqsIteBind {E S A B : Type} (p : Prop) [Decidable p]
    (yes no : SsqsM E S A) (next : A → SsqsM E S B) (state : S) :
    ((if p then yes else no) >>= next) state =
      if p then (yes >>= next) state else (no >>= next) state := by
  by_cases h : p <;> simp only [h, ite_true, ite_false]

private theorem ssqsIteRun {E S A : Type} (p : Prop) [Decidable p]
    (yes no : SsqsM E S A) (state : S) :
    (if p then yes else no) state = if p then yes state else no state := by
  by_cases h : p <;> simp only [h, ite_true, ite_false]

private theorem ssqsAssocRun {E S A B C : Type} (action : SsqsM E S A)
    (next : A → SsqsM E S B) (last : B → SsqsM E S C) (state : S) :
    ((action >>= next) >>= last) state = (action >>= fun value => next value >>= last) state := by
  cases h : action state with
  | none => simp only [ssqsChainBindRun, h]
  | some result =>
      obtain ⟨outcome, after⟩ := result
      cases outcome <;> simp only [ssqsChainBindRun, h]

private theorem ssqsConditionBooleanBind {E S Other A : Type} (truth : Bool)
    (next : Bool → SsqsM E S A) (state : S) :
    ((ssqsCondition (E := E) (.boolean truth : PredicateValue Other) : SsqsM E S Bool) >>= next)
      state = next truth state := rfl

private theorem ssqsConditionNegatedBind {E S Other A : Type} (truth : Bool)
    (next : Bool → SsqsM E S A) (state : S) :
    ((ssqsCondition (E := E) (.boolean (!truth) : PredicateValue Other) : SsqsM E S Bool) >>= next)
      state =
      match truth with
      | false => next true state
      | true => next false state := by
  cases truth <;> rfl

private theorem ssqsConditionBind {E S Other A : Type} (pred : PredicateValue Other)
    (next : Bool → SsqsM E S A) (state : S) :
    ((ssqsCondition (E := E) pred : SsqsM E S Bool) >>= next) state =
      match pred with
      | .boolean false => next false state
      | .boolean true => next true state
      | .other _ => some (.error (.typeError "ssqs Boolean condition"), state) := by
  cases pred with
  | boolean truth => cases truth <;> rfl
  | other value => rfl

private theorem ssqsAssertBind {E S A B Other : Type} (label : String)
    (checked : Checked A Other) (next : A → SsqsM E S B) (state : S) :
    ((assertChecked (E := E) label checked : SsqsM E S A) >>= next) state =
      match checked with
      | .accepted value => next value state
      | .rejected _ => some (.error (.typeError label), state) := by
  cases checked <;> rfl

open Lean Elab Tactic in
elab "ssqs_finished" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta
  if target.isApp then
    let head := target.appArg!.getAppFn'
    if head.isConstOf ``Option.some || head.isConstOf ``Option.none then
      return
  throwError "Unreduced scaled-squares goal:{indentExpr target}"

open Lean Elab Tactic in
elab "ssqs_step" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta
  let .app _ run := target | throwError "Expected a scaled-squares audit"
  if run.getAppFn'.isConstOf ``Option.some || run.getAppFn'.isConstOf ``Option.none then
    throwError "The scaled-squares execution is complete"
  let .app action _ := run.consumeMData.headBeta | evalTactic (← `(tactic| split))
  let step ← match action.getAppFn' with
    | .const ``Bind.bind _ =>
        let .app partialBind _ := action.consumeMData | throwError "Expected a scaled-squares bind"
        let .app _ first := partialBind.consumeMData | throwError "Expected a scaled-squares action"
        match first.consumeMData.headBeta.getAppFn' with
        | .const ``SsqsObserve _ => `(tactic|
            (rewrite [ssqsObserveBind]; split <;> (rename_i hcall; clear hcall)))
        | .const ``Bind.bind _ => `(tactic| rewrite [ssqsAssocRun])
        | .const ``ssqsCondition _ =>
            let pred := first.appArg!.consumeMData.headBeta
            if pred.getAppFn'.isConstOf ``PredicateValue.boolean then
              if pred.appArg!.getAppFn'.isConstOf ``Bool.not then
                `(tactic|
                  (rewrite [ssqsConditionNegatedBind]; split <;>
                    try simp only [eq_self, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false]))
              else
                `(tactic| rewrite [ssqsConditionBooleanBind])
            else
              `(tactic|
                (rewrite [ssqsConditionBind]; split <;>
                  try simp only [eq_self, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false]))
        | .const ``assertChecked _ => `(tactic| (rewrite [ssqsAssertBind]; split))
        | .const ``ite _ => `(tactic| (rewrite [ssqsIteBind]; split <;> try contradiction))
        | .const ``Pure.pure _ => `(tactic| rewrite [ssqsPureBind])
        | .const ``throwThe _ => `(tactic| rewrite [ssqsThrowBind])
        | .const ``Functor.map _ => `(tactic| rewrite [map_eq_pure_bind])
        | _ => `(tactic| split)
    | .const ``ite _ => `(tactic| (rewrite [ssqsIteRun]; split <;> try contradiction))
    | .const ``Pure.pure _ => `(tactic| rewrite [ssqsPureRun])
    | .const ``throwThe _ => `(tactic| rewrite [ssqsThrowRun])
    | .const ``Functor.map _ => `(tactic| rewrite [map_eq_pure_bind])
    | _ => `(tactic| split)
  evalTactic step

local macro "ssqs_replay" : tactic => `(tactic|
  (unfold scaledSquares
   dsimp only [SsqsObservedOps, ssqsNeedsScaling, ssqsAssignExponent]))

private abbrev SsqsRunResult (E S Tag V Other NotT Exp NotInt : Type) :=
  Option (Except (Error E) (V × JInt .i64) × SsqsWorld E S Tag V Other NotT Exp NotInt)

private def ssqsFinalAudit {E S Tag V Other NotT Exp NotInt : Type}
    (tag : Tag) (x y : V) (observed : SsqsRunResult E S Tag V Other NotT Exp NotInt) : Prop :=
  match observed with
  | none => True
  | some (outcome, (final, history)) =>
      SsqsAssignmentFlow tag x y history ∧
      (∀ index receipt, history[index]? = some receipt → ∀ error,
        SsqsRequiredError receipt = some error →
        history.length = index + 1 ∧ outcome = .error error) ∧
      match outcome with
      | .ok result => (∀ receipt ∈ history, SsqsFailure receipt = none) ∧ SsqsReturnOrigin history result
      | .error error =>
          ∃ earlier last, history = earlier ++ [last] ∧
            (∀ receipt ∈ earlier, SsqsFailure receipt = none) ∧ final = last.after ∧
            (SsqsFailure last = some error ∨
              (SsqsFailure last = none ∧ SsqsRequiredError last = some error))

open Lean Meta Elab Tactic in
elab "ssqs_assignment_step" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← whnfCore (← goal.getType)
  let step ← match target.getAppFn' with
    | .const ``True _ => `(tactic| exact True.intro)
    | .const ``And _ => `(tactic| refine And.intro ?_ ?_)
    | .const ``SsqsLdexpPairAt _ => `(tactic|
        (refine ssqsLdexpAtRead _ _ _ _ _ ?_
         refine ⟨rfl, rfl, ?_⟩
         intro value h
         first
         | exact ssqsCallAtRead _ _ _ _ ⟨rfl, rfl⟩
         | cases h))
    | .const ``SsqsCallAt _ => `(tactic| exact ssqsCallAtRead _ _ _ _ ⟨rfl, rfl⟩)
    | .const ``Exists _ => `(tactic|
        (refine ssqsValueAndCall _ _ _ _ _ ?_
         exact ssqsCallAtRead _ _ _ _ ⟨rfl, rfl⟩))
    | .const ``SsqsMaximumContinuation _ => `(tactic|
        (unfold SsqsMaximumContinuation; refine And.intro ?_ ?_))
    | .forallE .. => `(tactic| (intro next h; have eq := Option.some.inj h; subst next))
    | _ => throwError "Unexpected scaled-squares assignment goal:{indentExpr target}"
  replaceMainGoal [← goal.replaceTargetDefEq target]
  evalTactic step

local macro "ssqs_finish" : tactic => `(tactic|
   (ssqs_finished
    all_goals dsimp only [ssqsFinalAudit, List.nil_append, List.cons_append]
    all_goals as_aux_lemma =>
      constructor
      · unfold SsqsAssignmentFlow
        refine ssqsEachSound ?_
        dsimp only [ssqsEach, Nat.reduceAdd]
        repeat' ssqs_assignment_step
        all_goals ssqs_assignment_step
      · (constructor
         · refine ssqsEachSound ?_
           dsimp only [ssqsEach, Nat.reduceAdd]
           all_goals repeat' first
           | exact True.intro
           | apply And.intro
           | (intro error h; cases h <;> exact ⟨rfl, rfl⟩)
         · first
             | (refine And.intro ?_ ?_
                · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
                    SsqsFailure, eq_self, true_and]
                · exact ⟨rfl, rfl⟩)
             | (refine ssqsPacketErrorFromLast _ _ _ ?_ ?_ ?_ ?_
                · exact List.cons_ne_nil _ _
                · simp only [List.dropLast_cons_cons, List.dropLast_singleton, List.forall_mem_cons,
                    List.not_mem_nil, false_implies, implies_true, SsqsFailure, eq_self, true_and]
                · rfl
                · first | exact Or.inl rfl | exact Or.inr ⟨rfl, rfl⟩))))

set_option linter.unusedSimpArgs false in
set_option profiler true in
set_option profiler.threshold 250 in
set_option maxHeartbeats 12000000 in
private theorem ssqsFinalAudit_correct {E S Tag V Other NotT Exp NotInt : Type}
    (ops : SsqsOps (SsqsM E S) Tag V Other NotT Exp NotInt) (tag : Tag) (x y : V) (initial : S) :
    ssqsFinalAudit tag x y ((scaledSquares (E := E) (SsqsObservedOps ops) tag x y) (initial, [])) := by
  ssqs_replay
  repeat' ssqs_step
  all_goals ssqs_finish

theorem SsqsEvaluationAndTypedAssignmentAuditReasonable_proven :
    SsqsEvaluationAndTypedAssignmentAuditReasonable := by
  intro E S Tag V Other NotT Exp NotInt ops tag x y initial
  have ho := ssqsOpening_correct ops tag x y initial
  have hr := ssqsFinalAudit_correct ops tag x y initial
  cases hrun : (scaledSquares (E := E) (SsqsObservedOps ops) tag x y) (initial, []) with
  | none => exact True.intro
  | some observed =>
      obtain ⟨outcome, final, history⟩ := observed
      rw [hrun] at ho hr
      obtain ⟨suffix, he, hchain⟩ :=
        ssqsChainExecution ops tag x y initial [] outcome final history hrun
      simp only [List.nil_append] at he
      subst history
      refine ⟨ho, hchain, hr.1, ?_, hr.2.2⟩
      intro index receipt error hi
      exact hr.2.1 index receipt hi error

theorem SsqsEvaluationAndTypedAssignmentAudit_proven :
    SsqsEvaluationAndTypedAssignmentAudit :=
  SsqsEvaluationAndTypedAssignmentAuditReasonable_proven

end JuliaLean.Proofs.base.complex.Models2Group9
