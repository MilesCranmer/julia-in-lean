import JuliaLean.Proofs.base.complex.foundations

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.base.complex
open JuliaLean.base.complex.Models2Group9

/-- Arbitrary mutable Julia field heap and unrelated user state. -/
abbrev InverseReopenedState (Ref V State : Type) := FieldHeap Ref V × State

/-- Callee errors retain state; none represents divergence. -/
abbrev InverseReopenedM (E Ref V State A : Type) :=
  ExceptT (Error E) (StateT (InverseReopenedState Ref V State) Option) A

/-- Concrete lens exposing the very same heap to the unpack primitive and to
all arbitrary selected callees.  Auxiliary observation state is kept separate. -/
scoped instance InverseReopenedHeapState {E Ref V State : Type} :
    MonadStateOf (FieldHeap Ref V) (InverseReopenedM E Ref V State) where
  get := fun state => some (.ok state.1, state)
  set heap := fun state => some (.ok (), (heap, state.2))
  modifyGet f := fun state =>
    let (value, heap) := f state.1
    some (.ok value, (heap, state.2))

inductive InverseReopenedArgument (A V Other : Type) where
  | input (z : Complex A)
  | value (value : V)
  | nativeInt (index : JInt .i64)
  | predicate (value : PredicateValue Other)

inductive InverseReopenedObservedResult (V Other : Type) where
  | value (value : V)
  | predicate (value : PredicateValue Other)

structure InverseReopenedReceipt (E Ref A V Other State : Type) where
  label : String
  arguments : List (InverseReopenedArgument A V Other)
  outcome : Except (Error E) (InverseReopenedObservedResult V Other)
  before : InverseReopenedState Ref V State
  after : InverseReopenedState Ref V State

abbrev InverseReopenedHistory (E Ref A V Other State : Type) :=
  List (InverseReopenedReceipt E Ref A V Other State)

/-- Observe actual selected calls without allowing them to alter the history.
The heap remains shared, and exceptions retain all preceding heap mutations. -/
def InverseReopenedObserve {E Ref A V Other State X : Type}
    (label : String) (arguments : List (InverseReopenedArgument A V Other))
    (encode : X → InverseReopenedObservedResult V Other)
    (action : InverseReopenedM E Ref V State X) :
    InverseReopenedM E Ref V (State × InverseReopenedHistory E Ref A V Other State) X :=
  fun (heap, (state, history)) =>
    match action (heap, state) with
    | none => none
    | some (outcome, (heapAfter, stateAfter)) =>
        let receipt : InverseReopenedReceipt E Ref A V Other State :=
          { label, arguments, outcome := outcome.map encode,
            before := (heap, state), after := (heapAfter, stateAfter) }
        some (outcome, (heapAfter, (stateAfter, history ++ [receipt])))

/-- Every selected operation is unrestricted; no purity, algebraic, predicate,
conversion or iterator correctness law is supplied to the model. -/
def InverseReopenedObservedOps {E Ref A V Other State : Type}
    (ops : InverseReopenedOps (InverseReopenedM E Ref V State) A V Other) :
    InverseReopenedOps
      (InverseReopenedM E Ref V (State × InverseReopenedHistory E Ref A V Other State))
      A V Other where
  reim := fun z => InverseReopenedObserve "reim" [.input z]
    InverseReopenedObservedResult.value (ops.reim z)
  iterations := {
    first := fun value index => InverseReopenedObserve "indexedFirst" [.value value, .nativeInt index]
      InverseReopenedObservedResult.value (ops.iterations.first value index)
    next := fun value index state => InverseReopenedObserve "indexedNext"
      [.value value, .nativeInt index, .value state]
      InverseReopenedObservedResult.value (ops.iterations.next value index state) }
  isinf := fun value => InverseReopenedObserve "isinf" [.value value]
    InverseReopenedObservedResult.predicate (ops.isinf value)
  orOther := fun left right => InverseReopenedObserve "orOther" [.predicate left, .predicate right]
    InverseReopenedObservedResult.predicate (ops.orOther left right)
  zero := fun value => InverseReopenedObserve "zero" [.value value]
    InverseReopenedObservedResult.value (ops.zero value)
  negate := fun value => InverseReopenedObserve "negate" [.value value]
    InverseReopenedObservedResult.value (ops.negate value)
  copysign := fun x y => InverseReopenedObserve "copysign" [.value x, .value y]
    InverseReopenedObservedResult.value (ops.copysign x y)
  flipsign := fun x y => InverseReopenedObserve "flipsign" [.value x, .value y]
    InverseReopenedObservedResult.value (ops.flipsign x y)
  publicComplex := fun x y => InverseReopenedObserve "publicComplex" [.value x, .value y]
    InverseReopenedObservedResult.value (ops.publicComplex x y)
  multiply := fun x y => InverseReopenedObserve "multiply" [.value x, .value y]
    InverseReopenedObservedResult.value (ops.multiply x y)
  add := fun x y => InverseReopenedObserve "add" [.value x, .value y]
    InverseReopenedObservedResult.value (ops.add x y)
  divide := fun x y => InverseReopenedObserve "divide" [.value x, .value y]
    InverseReopenedObservedResult.value (ops.divide x y)

def InverseReopenedFailure {E Ref A V Other State : Type}
    (receipt : InverseReopenedReceipt E Ref A V Other State) : Option (Error E) :=
  match receipt.outcome with | .error error => some error | .ok _ => none

def InverseReopenedStateChain {E Ref A V Other State : Type}
    (initial final : InverseReopenedState Ref V State) :
    InverseReopenedHistory E Ref A V Other State → Prop
  | [] => final = initial
  | receipt :: rest => receipt.before = initial ∧
      InverseReopenedStateChain receipt.after final rest

def InverseReopenedValueAt {E Ref A V Other State : Type}
    (history : InverseReopenedHistory E Ref A V Other State) (index : Nat) : Option V :=
  match history[index]? with
  | some receipt => match receipt.outcome with | .ok (.value value) => some value | _ => none
  | none => none

/-- The only selected-call prefix before the inverse's predicates consists of
reim and the two indexed-iteration targets on its actual result.  Primitive
field failures may end that prefix; the helper's separately registered
invariant covers their field indices, lookup results and precise errors. -/
def InverseReopenedOpening {E Ref A V Other State : Type}
    (z : Complex A) (history : InverseReopenedHistory E Ref A V Other State) : Prop :=
  match InverseReopenedValueAt history 0 with
  | none => history.map (fun receipt => (receipt.label, receipt.arguments)) = [("reim", [.input z])]
  | some components =>
      ∃ state : V,
        let expected : List (String × List (InverseReopenedArgument A V Other)) :=
          [("reim", [.input z]), ("indexedFirst", [.value components, .nativeInt (JInt.lit .i64 1)]),
           ("indexedNext", [.value components, .nativeInt (JInt.lit .i64 2), .value state])]
        (history.map (fun receipt => (receipt.label, receipt.arguments))).take 3 =
          expected.take history.length ∧ history ≠ []

/-- An independent branch receipt language.  The infinity branch never
multiplies or divides; the ordinary branch constructs its numerator before
any denominator arithmetic.  Each later argument uses the actual earlier
result, and an incomplete word must end at a thrown selected-call exception. -/
def InverseReopenedBranch {E Ref A V Other State : Type}
    (infinite : Bool) (c d : V)
    (history : InverseReopenedHistory E Ref A V Other State) : Prop :=
  ∃ v0 v1 v2 v3 v4 : V,
    (∀ value, InverseReopenedValueAt history 0 = some value → v0 = value) ∧
    (∀ value, InverseReopenedValueAt history 1 = some value → v1 = value) ∧
    (∀ value, InverseReopenedValueAt history 2 = some value → v2 = value) ∧
    (∀ value, InverseReopenedValueAt history 3 = some value → v3 = value) ∧
    (∀ value, InverseReopenedValueAt history 4 = some value → v4 = value) ∧
    let expected : List (String × List (InverseReopenedArgument A V Other)) :=
      if infinite then
        [("zero", [.value c]), ("copysign", [.value v0, .value c]),
         ("zero", [.value d]), ("negate", [.value v2]),
         ("flipsign", [.value v3, .value d]), ("publicComplex", [.value v1, .value v4])]
      else
        [("negate", [.value d]), ("publicComplex", [.value c, .value v0]),
         ("multiply", [.value c, .value c]), ("multiply", [.value d, .value d]),
         ("add", [.value v2, .value v3]), ("divide", [.value v1, .value v4])]
    history.length ≤ 6 ∧
      history.map (fun receipt => (receipt.label, receipt.arguments)) = expected.take history.length ∧
      (history.length < 6 → ∃ last, history.getLast? = some last ∧ InverseReopenedFailure last ≠ none)

/-- Both predicate calls precede | selection.  Native Bool operands use the
fixed disjunction; otherwise exactly one selected | target must run with both
actual operands.  A non-Bool final condition fails before either branch. -/
def InverseReopenedEagerGate {E Ref A V Other State : Type}
    (history : InverseReopenedHistory E Ref A V Other State)
    (outcome : Except (Error E) V) : Prop :=
  ∀ (first : InverseReopenedReceipt E Ref A V Other State), history[3]? = some first →
    ∃ c d : V,
      first.label = "isinf" ∧ first.arguments = [.value c] ∧
      match first.outcome with
      | .error _ => True
      | .ok (.value _) => False
      | .ok (.predicate left) =>
          ∃ second, history[4]? = some second ∧ second.label = "isinf" ∧
            second.arguments = [.value d] ∧
            match second.outcome with
            | .error _ => True
            | .ok (.value _) => False
            | .ok (.predicate right) =>
                match left, right with
                | .boolean a, .boolean b =>
                    InverseReopenedBranch (a || b) c d (history.drop 5)
                | _, _ =>
                    ∃ disjunction, history[5]? = some disjunction ∧
                      disjunction.label = "orOther" ∧
                      disjunction.arguments = [.predicate left, .predicate right] ∧
                      match disjunction.outcome with
                      | .error _ => True
                      | .ok (.value _) => False
                      | .ok (.predicate (.boolean infinite)) =>
                          InverseReopenedBranch infinite c d (history.drop 6)
                      | .ok (.predicate (.other _)) =>
                          history.length = 6 ∧ outcome = .error (.typeError "inv Boolean condition")

/-- Locally generated failures are restricted to the fixed unpack primitive
or the inverse's Boolean condition.  Arbitrary selected exceptions keep their
exact original payload instead of being converted into one of these errors. -/
def InverseReopenedLocalFailure {E Ref A V Other State : Type}
    (last : InverseReopenedReceipt E Ref A V Other State) (error : Error E) : Prop :=
  ((last.label = "indexedFirst" ∨ last.label = "indexedNext") ∧
    (∃ value, last.outcome = .ok (.value value)) ∧
    (error = .typeError "getglobal" ∨ error = .jl .boundsError ∨ error = .undefRefError)) ∨
  (last.label = "orOther" ∧
    (∃ value, last.outcome = .ok (.predicate (.other value))) ∧
    error = .typeError "inv Boolean condition")

/-- Call receipts form an uninterrupted chain of actual heap and user states.
The first selected exception is propagated exactly; concrete local errors
occur only at their unpack/condition boundary.  Successful results come from
the final actual lowercase-complex or division target. -/
def InverseReopenedAudit {E Ref A V Other State : Type}
    (z : Complex A) (initial : InverseReopenedState Ref V State)
    (observed : Option (Except (Error E) V ×
      InverseReopenedState Ref V (State × InverseReopenedHistory E Ref A V Other State))) : Prop :=
  match observed with
  | none => True
  | some (outcome, (heap, (state, history))) =>
      InverseReopenedOpening z history ∧
      InverseReopenedStateChain initial (heap, state) history ∧
      InverseReopenedEagerGate history outcome ∧
      match outcome with
      | .ok value =>
          (∀ receipt ∈ history, InverseReopenedFailure receipt = none) ∧
          ∃ last, history.getLast? = some last ∧ last.outcome = .ok (.value value) ∧
            (last.label = "publicComplex" ∨ last.label = "divide")
      | .error error =>
          ∃ earlier last, history = earlier ++ [last] ∧
            (∀ receipt ∈ earlier, InverseReopenedFailure receipt = none) ∧
            (heap, state) = last.after ∧
            (InverseReopenedFailure last = some error ∨
              (InverseReopenedFailure last = none ∧ InverseReopenedLocalFailure last error))

/-- Totality here permits any returned value or exception and any heap/state
mutation.  It asserts only that a selected call does not diverge. -/
def InverseReopenedCallTotal {E Ref V State X : Type}
    (action : InverseReopenedM E Ref V State X) : Prop :=
  ∀ state, action state ≠ none

/-- A finite caller cannot introduce divergence when all selected targets
complete.  This supplies no algebraic or result-correctness law. -/
def InverseReopenedCallsTotal {E Ref A V Other State : Type}
    (ops : InverseReopenedOps (InverseReopenedM E Ref V State) A V Other) : Prop :=
  (∀ z, InverseReopenedCallTotal (ops.reim z)) ∧
  (∀ value index, InverseReopenedCallTotal (ops.iterations.first value index)) ∧
  (∀ value index state, InverseReopenedCallTotal (ops.iterations.next value index state)) ∧
  (∀ value, InverseReopenedCallTotal (ops.isinf value)) ∧
  (∀ left right, InverseReopenedCallTotal (ops.orOther left right)) ∧
  (∀ value, InverseReopenedCallTotal (ops.zero value)) ∧
  (∀ value, InverseReopenedCallTotal (ops.negate value)) ∧
  (∀ x y, InverseReopenedCallTotal (ops.copysign x y)) ∧
  (∀ x y, InverseReopenedCallTotal (ops.flipsign x y)) ∧
  (∀ x y, InverseReopenedCallTotal (ops.publicComplex x y)) ∧
  (∀ x y, InverseReopenedCallTotal (ops.multiply x y)) ∧
  (∀ x y, InverseReopenedCallTotal (ops.add x y)) ∧
  (∀ x y, InverseReopenedCallTotal (ops.divide x y))

/-- Independent effect/order invariant for the full generic inverse domain,
including arbitrary reim and iterator results, mutable field heaps, non-Bool
predicates, type-changing arithmetic, constructor results and user exceptions.
No callee correctness law or purity premise is assumed.  Native eager |,
branch gates, numerator-before-denominator evaluation, source arguments,
first errors and returned-value origins remain observable.
Julia source: base/complex.jl:283-287; indexed unpacking base/tuple.jl:161-172. -/
def InverseReopenedEvaluationAudit : Prop :=
  ∀ (E Ref A V Other State : Type)
      (view : V → FieldDescriptor Ref V)
      (ops : InverseReopenedOps (InverseReopenedM E Ref V State) A V Other)
      (z : Complex A) (heap : FieldHeap Ref V) (state : State),
    let observed := (inverseComplexReopened (E := E) view (InverseReopenedObservedOps ops) z)
      (heap, (state, []))
    InverseReopenedAudit z (heap, state) observed ∧
      (InverseReopenedCallsTotal ops → observed ≠ none)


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

private theorem nov21InverseObserveBindRun {E Ref A V Other S X B : Type}
    (label : String) (arguments : List (InverseReopenedArgument A V Other))
    (encode : X → InverseReopenedObservedResult V Other)
    (action : InverseReopenedM E Ref V S X)
    (next : X → InverseReopenedM E Ref V
      (S × InverseReopenedHistory E Ref A V Other S) B)
    (heap : FieldHeap Ref V) (state : S) (history : InverseReopenedHistory E Ref A V Other S) :
    (InverseReopenedObserve label arguments encode action >>= next) (heap, (state, history)) =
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
  | none => simp [InverseReopenedObserve, h]
  | some result =>
      obtain ⟨outcome, afterHeap, afterState⟩ := result
      cases outcome <;> simp [InverseReopenedObserve, Except.map, h]

private theorem nov21InverseObserveRun {E Ref A V Other S X : Type}
    (label : String) (arguments : List (InverseReopenedArgument A V Other))
    (encode : X → InverseReopenedObservedResult V Other)
    (action : InverseReopenedM E Ref V S X)
    (heap : FieldHeap Ref V) (state : S) (history : InverseReopenedHistory E Ref A V Other S) :
    InverseReopenedObserve label arguments encode action (heap, (state, history)) =
      match action (heap, state) with
      | none => none
      | some (outcome, (afterHeap, afterState)) =>
          some (outcome, (afterHeap, (afterState,
            history ++ [⟨label, arguments, outcome.map encode, (heap, state), (afterHeap, afterState)⟩]))) := rfl

private def inverseFieldIndex : FieldIndex → Nat
  | .first => 0
  | .second => 1

private theorem nov21InverseFieldBindRun {E Ref V S A : Type}
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex)
    (next : V → InverseReopenedM E Ref V S A) (heap : FieldHeap Ref V) (state : S) :
    ((getfieldFixed (E := E) view value index >>= next) (heap, state)) =
      match view value with
      | .moduleValue => some (.error (.typeError "getglobal"), (heap, state))
      | .immutableValue storage =>
          match storage.slots[inverseFieldIndex index]? with
          | none => some (.error (.jl .boundsError), (heap, state))
          | some .nullReference => some (.error .undefRefError, (heap, state))
          | some (.value actual) => next actual (heap, state)
      | .mutableValue ref =>
          match (heap.objects ref).slots[inverseFieldIndex index]? with
          | none => some (.error (.jl .boundsError), (heap, state))
          | some .nullReference => some (.error .undefRefError, (heap, state))
          | some (.value actual) => next actual (heap, state) := by
  have hget : (getThe (FieldHeap Ref V) : InverseReopenedM E Ref V S (FieldHeap Ref V))
      (heap, state) = some (.ok heap, (heap, state)) := rfl
  cases hv : view value with
  | moduleValue => simp only [getfieldFixed, hv]; rfl
  | immutableValue storage =>
      cases index <;> simp only [getfieldFixed, hv, inverseFieldIndex, nov21StateBindAssocRun, nov21StateBindRun,
        nov21StatePureRun, nov21StatePureBindRun]
      · cases hs : storage.slots[0]? with
        | none => simp only [hs]; rfl
        | some slot => cases slot <;> simp only [hs] <;> rfl
      · cases hs : storage.slots[1]? with
        | none => simp only [hs]; rfl
        | some slot => cases slot <;> simp only [hs] <;> rfl
  | mutableValue ref =>
      cases index <;> simp only [getfieldFixed, hv, inverseFieldIndex, nov21StateBindAssocRun, nov21StateBindRun,
        nov21StatePureRun, nov21StatePureBindRun, hget]
      · cases hs : (heap.objects ref).slots[0]? with
        | none => simp only [hs]; rfl
        | some slot => cases slot <;> simp only [hs] <;> rfl
      · cases hs : (heap.objects ref).slots[1]? with
        | none => simp only [hs]; rfl
        | some slot => cases slot <;> simp only [hs] <;> rfl

local macro "nov21_inverse_steps" : tactic => `(tactic|
  (repeat' (first
    | rw [nov21StateBindAssocRun]
    | rw [nov21StatePureBindRun]
    | rw [nov21StatePureRun]
    | rw [nov21StateThrowBindRun]
    | rw [nov21StateThrowRun]
    | (rw [nov21InverseObserveBindRun]; split)
    | (rw [nov21InverseObserveRun]; split)
    | (rw [nov21InverseFieldBindRun]; split)
    | rw [nov21StateIteRun]
    | split
    | (rename Bool => flag; cases flag <;> simp only [Bool.false_eq_true, Bool.true_eq_false,
        false_or, or_false, true_or, or_true, if_true, if_false, eq_self]))))

local macro "nov21_finish_inverse_audit" : tactic => `(tactic|
  (simp_all [InverseReopenedAudit, InverseReopenedOpening, InverseReopenedValueAt,
      InverseReopenedStateChain, InverseReopenedEagerGate, InverseReopenedBranch,
      Except.map, InverseReopenedFailure, InverseReopenedLocalFailure, List.mem_cons]
   all_goals solve
   | refine ⟨[], _, rfl, ?_⟩ <;> simp_all
   | refine ⟨[_], _, rfl, ?_⟩ <;> simp_all
   | refine ⟨[_, _], _, rfl, ?_⟩ <;> simp_all
   | refine ⟨[_, _, _], _, rfl, ?_⟩ <;> simp_all
   | refine ⟨[_, _, _, _], _, rfl, ?_⟩ <;> simp_all
   | refine ⟨[_, _, _, _, _], _, rfl, ?_⟩ <;> simp_all
   | refine ⟨[_, _, _, _, _, _], _, rfl, ?_⟩ <;> simp_all
   | refine ⟨[_, _, _, _, _, _, _], _, rfl, ?_⟩ <;> simp_all
   | refine ⟨[_, _, _, _, _, _, _, _], _, rfl, ?_⟩ <;> simp_all
   | refine ⟨[_, _, _, _, _, _, _, _, _], _, rfl, ?_⟩ <;> simp_all
   | refine ⟨[_, _, _, _, _, _, _, _, _, _], _, rfl, ?_⟩ <;> simp_all
   | refine ⟨[_, _, _, _, _, _, _, _, _, _, _], _, rfl, ?_⟩ <;> simp_all))

theorem InverseReopenedEvaluationAuditReasonable_proven :
    InverseReopenedEvaluationAudit := by
  intro E Ref A V Other State view ops z heap state
  constructor
  · unfold inverseComplexReopened
    dsimp only [InverseReopenedObservedOps, destructureTwo]
    rw [nov21InverseObserveBindRun]
    split
    · nov21_finish_inverse_audit
    · nov21_finish_inverse_audit
    · rename_i components afterHeap afterState hfirst
      letI : Inhabited V := ⟨components⟩
      nov21_inverse_steps
      all_goals try (rename (Except (Error E) V) => returned; cases returned)
      all_goals nov21_finish_inverse_audit
  · unfold inverseComplexReopened
    dsimp only [InverseReopenedObservedOps, destructureTwo]
    nov21_inverse_steps
    all_goals
      intro htotal hnone
      simp only [InverseReopenedCallsTotal, InverseReopenedCallTotal] at htotal
      grind

theorem InverseReopenedEvaluationAudit_proven : InverseReopenedEvaluationAudit :=
  InverseReopenedEvaluationAuditReasonable_proven

end JuliaLean.Proofs.base.complex.Models2Group9
