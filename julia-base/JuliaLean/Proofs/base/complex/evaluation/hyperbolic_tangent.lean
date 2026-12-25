import JuliaLean.Proofs.base.complex.foundations

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.base.complex
open JuliaLean.base.complex.Models2Group9

abbrev TanhReopenedState (Ref V State : Type) := FieldHeap Ref V × State
abbrev TanhReopenedM (E Ref V State A : Type) :=
  ExceptT (Error E) (StateT (TanhReopenedState Ref V State) Option) A

scoped instance TanhReopenedHeapState {E Ref V State : Type} :
    MonadStateOf (FieldHeap Ref V) (TanhReopenedM E Ref V State) where
  get := fun state => some (.ok state.1, state)
  set heap := fun state => some (.ok (), (heap, state.2))
  modifyGet f := fun state =>
    let (value, heap) := f state.1
    some (.ok value, (heap, state.2))

structure TanhReopenedReceipt (E Ref A Tag V State : Type) where
  call : TanhReopenedCall A Tag V
  outcome : Except (Error E) V
  before : TanhReopenedState Ref V State
  after : TanhReopenedState Ref V State

abbrev TanhReopenedHistory (E Ref A Tag V State : Type) :=
  List (TanhReopenedReceipt E Ref A Tag V State)

/-- Observe the actual selected call, result/error and complete heap/user
states; arbitrary callee mutations cannot alter this isolated receipt log. -/
def TanhReopenedObservedOps {E Ref A Tag V State : Type}
    (ops : TanhReopenedOps (TanhReopenedM E Ref V State) A Tag V) :
    TanhReopenedOps (TanhReopenedM E Ref V (State × TanhReopenedHistory E Ref A Tag V State)) A Tag V where
  boolValue := ops.boolValue
  selected := fun call => fun (heap, (state, history)) =>
    match ops.selected call (heap, state) with
    | none => none
    | some (outcome, (heapAfter, stateAfter)) =>
        let receipt : TanhReopenedReceipt E Ref A Tag V State :=
          { call, outcome, before := (heap, state), after := (heapAfter, stateAfter) }
        some (outcome, (heapAfter, (stateAfter, history ++ [receipt])))

def TanhReopenedFailure {E Ref A Tag V State : Type}
    (receipt : TanhReopenedReceipt E Ref A Tag V State) : Option (Error E) :=
  match receipt.outcome with | .error error => some error | .ok _ => none

def TanhReopenedStateChain {E Ref A Tag V State : Type}
    (initial final : TanhReopenedState Ref V State) : TanhReopenedHistory E Ref A Tag V State → Prop
  | [] => final = initial
  | receipt :: rest => receipt.before = initial ∧ TanhReopenedStateChain receipt.after final rest

def TanhReopenedValueAt {E Ref A Tag V State : Type}
    (history : TanhReopenedHistory E Ref A Tag V State) (index : Nat) : Option V :=
  match history[index]? with
  | some receipt => match receipt.outcome with | .ok value => some value | .error _ => none
  | none => none

def TanhReopenedBoolAt {E Ref A Tag V State : Type}
    (decode : V → Option Bool) (history : TanhReopenedHistory E Ref A Tag V State)
    (index : Nat) : Option Bool := (TanhReopenedValueAt history index).bind decode

/-- Mathematical field membership in the actual recorded store, independent
of the executable getfield helper. -/
def TanhReopenedStoredValue {Ref V : Type}
    (view : V → FieldDescriptor Ref V) (heap : FieldHeap Ref V)
    (object : V) (index : Nat) (value : V) : Prop :=
  match view object with
  | .moduleValue => False
  | .immutableValue storage => storage.slots[index]? = some (.value value)
  | .mutableValue reference => (heap.objects reference).slots[index]? = some (.value value)

def TanhReopenedUnpackedAt {E Ref A Tag V State : Type}
    (view : V → FieldDescriptor Ref V) (history : TanhReopenedHistory E Ref A Tag V State)
    (index : Nat) (iterable firstValue secondValue : V) : Prop :=
  ∃ first firstObject second secondObject iteratorState,
    history[index]? = some first ∧ first.outcome = .ok firstObject ∧
    first.call = .indexedFirst iterable (JInt.lit .i64 1) ∧
    TanhReopenedStoredValue view first.after.1 firstObject 0 firstValue ∧
    TanhReopenedStoredValue view first.after.1 firstObject 1 iteratorState ∧
    history[index + 1]? = some second ∧ second.outcome = .ok secondObject ∧
    second.call = .indexedNext iterable (JInt.lit .i64 2) iteratorState ∧
    TanhReopenedStoredValue view second.after.1 secondObject 0 secondValue

/-- A completed source branch has its entire permitted call word; failure
may truncate that word.  Expected values come from actual prior receipts. -/
def TanhReopenedWord {E Ref A Tag V State : Type}
    (outcome : Except (Error E) V) (history : TanhReopenedHistory E Ref A Tag V State)
    (expected : List (TanhReopenedCall A Tag V)) : Prop :=
  history.length ≤ expected.length ∧ history.map (·.call) = expected.take history.length ∧
    (∀ value, outcome = .ok value → history.length = expected.length)

/-- Preserve float(z), float(T), typemax, prevfloat, reim, and then the exact
indexed-iteration prefix on reim's actual result. -/
def TanhReopenedOpening {E Ref A Tag V State : Type}
    (tag : Tag) (original : Complex A) (history : TanhReopenedHistory E Ref A Tag V State) : Prop :=
  match TanhReopenedValueAt history 0 with
  | none => history.map (·.call) = [.float original]
  | some floated =>
      ∃ iterationState : V,
        let received := fun index => (TanhReopenedValueAt history index).getD floated
        let expected : List (TanhReopenedCall A Tag V) :=
          [.float original, .floatType tag, .typemax (received 1), .prevfloat (received 2),
           .reim floated, .indexedFirst (received 4) (JInt.lit .i64 1),
           .indexedNext (received 4) (JInt.lit .i64 2) iterationState]
        (history.map (·.call)).take 7 = expected.take history.length

/-- The overflow branch computes the real argument first, then zero(Tf),
then the finite-imaginary ternary, and only then the imaginary sign/product. -/
def TanhReopenedOverflowWord {E Ref A Tag V State : Type}
    (decode : V → Option Bool) (tf xi eta : V) (outcome : Except (Error E) V)
    (history : TanhReopenedHistory E Ref A Tag V State) : Prop :=
  let received := fun index => (TanhReopenedValueAt history index).getD xi
  let initialWord : List (TanhReopenedCall A Tag V) :=
    [.one tf, .copysign (received 0) xi, .zero tf, .isfinite eta]
  let tail : List (TanhReopenedCall A Tag V) :=
    match TanhReopenedBoolAt decode history 3 with
    | some true => [.abs eta, .multiplyIntLeft (JInt.lit .i64 2) (received 4),
        .sin (received 5), .multiply eta (received 6), .copysign (received 2) (received 7),
        .construct (received 1) (received 8)]
    | _ => [.one eta, .multiply eta (received 4), .copysign (received 2) (received 5),
        .construct (received 1) (received 6)]
  TanhReopenedWord outcome history (initialWord ++ tail)

/-- The ordinary branch distinguishes binary squares from both actual
three-operand products.  It constructs the numerator before the denominator
product, addition and selected division; reassociation violates this word. -/
def TanhReopenedNormalWord {E Ref A Tag V State : Type}
    (decode : V → Option Bool) (xi eta : V) (outcome : Except (Error E) V)
    (history : TanhReopenedHistory E Ref A Tag V State) : Prop :=
  let received := fun index => (TanhReopenedValueAt history index).getD xi
  let initialWord : List (TanhReopenedCall A Tag V) :=
    [.tan eta, .multiply (received 0) (received 0), .addIntLeft (JInt.lit .i64 1) (received 1),
     .sinh xi, .multiply (received 3) (received 3), .addIntLeft (JInt.lit .i64 1) (received 4),
     .squareRoot (received 5), .isinf (received 0)]
  let tail : List (TanhReopenedCall A Tag V) :=
    match TanhReopenedBoolAt decode history 7 with
    | some true => [.divide (received 6) (received 3), .divideIntLeft (JInt.lit .i64 1) (received 0),
        .construct (received 8) (received 9)]
    | _ => [.multiply3 (received 2) (received 6) (received 3), .construct (received 8) (received 0),
        .multiply3 (received 2) (received 3) (received 3), .addIntLeft (JInt.lit .i64 1) (received 10),
        .divide (received 9) (received 11)]
  TanhReopenedWord outcome history (initialWord ++ tail)

/-- Overflow comparison evaluates 4*abs(xi) before asinh(omega). -/
def TanhReopenedAfterNaN {E Ref A Tag V State : Type}
    (decode : V → Option Bool) (tf omega xi eta : V) (outcome : Except (Error E) V)
    (history : TanhReopenedHistory E Ref A Tag V State) : Prop :=
  let received := fun index => (TanhReopenedValueAt history index).getD xi
  let expected : List (TanhReopenedCall A Tag V) :=
    [.abs xi, .multiplyIntLeft (JInt.lit .i64 4) (received 0), .asinh omega,
     .greater (received 1) (received 2)]
  (history.map (·.call)).take 4 = expected.take history.length ∧
    match TanhReopenedBoolAt decode history 3 with
    | none => True
    | some true => TanhReopenedOverflowWord decode tf xi eta outcome (history.drop 4)
    | some false => TanhReopenedNormalWord decode xi eta outcome (history.drop 4)

/-- The first predicate sees exactly the unpacked real component.  The zero
imaginary check is skipped unless that predicate is true. -/
def TanhReopenedGates {E Ref A Tag V State : Type}
    (view : V → FieldDescriptor Ref V) (decode : V → Option Bool)
    (tf omega : V) (outcome : Except (Error E) V)
    (history : TanhReopenedHistory E Ref A Tag V State) : Prop :=
  ∀ (first : TanhReopenedReceipt E Ref A Tag V State), history[7]? = some first →
    ∃ xi eta iterable : V,
      first.call = .isnan xi ∧ TanhReopenedValueAt history 4 = some iterable ∧
      TanhReopenedUnpackedAt view history 5 iterable xi eta ∧
      match first.outcome with
      | .error _ => True
      | .ok value =>
          match decode value with
          | none => True
          | some false => TanhReopenedAfterNaN decode tf omega xi eta outcome (history.drop 8)
          | some true =>
              ∃ second, history[8]? = some second ∧ second.call = .equalInt eta (JInt.lit .i64 0) ∧
                match second.outcome with
                | .error _ => True
                | .ok value =>
                    match decode value with
                    | none => True
                    | some true => TanhReopenedWord outcome (history.drop 9) [.construct xi eta]
                    | some false => TanhReopenedAfterNaN decode tf omega xi eta outcome (history.drop 9)

def TanhReopenedConditionCall {A Tag V : Type} : TanhReopenedCall A Tag V → Bool
  | .isnan _ | .equalInt _ _ | .greater _ _ | .isfinite _ | .isinf _ => true
  | _ => false

def TanhReopenedPredicateFailure {E Ref A Tag V State : Type}
    (decode : V → Option Bool) (receipt : TanhReopenedReceipt E Ref A Tag V State) : Prop :=
  TanhReopenedConditionCall receipt.call = true ∧
    ∃ value, receipt.outcome = .ok value ∧ decode value = none

def TanhReopenedLocalFailure {E Ref A Tag V State : Type}
    (decode : V → Option Bool) (last : TanhReopenedReceipt E Ref A Tag V State) (error : Error E) : Prop :=
  ((match last.call with | .indexedFirst _ _ | .indexedNext _ _ _ => True | _ => False) ∧
    (∃ value, last.outcome = .ok value) ∧
    (error = .typeError "getglobal" ∨ error = .jl .boundsError ∨ error = .undefRefError)) ∨
  (TanhReopenedPredicateFailure decode last ∧ error = .typeError "tanh Boolean condition")

/-- Full branch, argument, heap/state, exception and returned-value invariant.
No expected-result computation reruns any selected target or assumes its laws. -/
def TanhReopenedAudit {E Ref A Tag V State : Type}
    (view : V → FieldDescriptor Ref V) (decode : V → Option Bool)
    (tag : Tag) (original : Complex A) (initial : TanhReopenedState Ref V State)
    (observed : Option (Except (Error E) V ×
      TanhReopenedState Ref V (State × TanhReopenedHistory E Ref A Tag V State))) : Prop :=
  match observed with
  | none => True
  | some (outcome, (heap, (state, history))) =>
      TanhReopenedOpening tag original history ∧ TanhReopenedStateChain initial (heap, state) history ∧
      (∀ tf omega, TanhReopenedValueAt history 1 = some tf → TanhReopenedValueAt history 3 = some omega →
        TanhReopenedGates view decode tf omega outcome history) ∧
      (∀ index receipt, history[index]? = some receipt → TanhReopenedPredicateFailure decode receipt →
        history.length = index + 1 ∧ outcome = .error (.typeError "tanh Boolean condition")) ∧
      match outcome with
      | .ok value =>
          (∀ receipt ∈ history, TanhReopenedFailure receipt = none) ∧
          ∃ last, history.getLast? = some last ∧ last.outcome = .ok value ∧
            (match last.call with | .construct _ _ | .divide _ _ => True | _ => False)
      | .error error =>
          ∃ earlier last, history = earlier ++ [last] ∧
            (∀ receipt ∈ earlier, TanhReopenedFailure receipt = none) ∧ (heap, state) = last.after ∧
            (TanhReopenedFailure last = some error ∨
              (TanhReopenedFailure last = none ∧ TanhReopenedLocalFailure decode last error))

/-- Every selected call may return any value or exception and mutate state;
this condition excludes only divergence, not numerical or type failures. -/
def TanhReopenedCallsTotal {E Ref A Tag V State : Type}
    (ops : TanhReopenedOps (TanhReopenedM E Ref V State) A Tag V) : Prop :=
  ∀ call state, ops.selected call state ≠ none

/-- Independent full-domain invariant for generic tanh.  Actual runtime type
changes, non-Bool predicates, custom variadic multiplication, mutable field
stores and arbitrary exceptions remain permitted.  Success respects complete
source call words; total selected calls imply no new caller divergence.
Julia source: base/complex.jl:1002-1022; base/tuple.jl:161-172. -/
def TanhReopenedEvaluationAudit : Prop :=
  ∀ (E Ref A Tag V State : Type) (view : V → FieldDescriptor Ref V)
      (ops : TanhReopenedOps (TanhReopenedM E Ref V State) A Tag V)
      (tag : Tag) (original : Complex A) (heap : FieldHeap Ref V) (state : State),
    let observed := (tanhComplexReopened (E := E) view (TanhReopenedObservedOps ops) tag original)
      (heap, (state, []))
    TanhReopenedAudit view ops.boolValue tag original (heap, state) observed ∧
      (TanhReopenedCallsTotal ops → observed ≠ none)

private theorem tanhBindRun {E S A B : Type}
    (action : ExceptT E (StateT S Option) A)
    (next : A → ExceptT E (StateT S Option) B) (state : S) :
    (action >>= next) state =
      match action state with
      | none => none
      | some (.error error, after) => some (.error error, after)
      | some (.ok value, after) => next value after := by
  cases h : action state with
  | none =>
      simp [bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run,
        ExceptT.pure, StateT.bind, StateT.pure, Option.bind, h]
  | some result =>
      obtain ⟨outcome, final⟩ := result
      cases outcome <;>
        simp [bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run,
          ExceptT.pure, StateT.bind, StateT.pure, Option.bind, h]

private theorem tanhPureRun {E S A : Type} (value : A) (state : S) :
    (pure value : ExceptT E (StateT S Option) A) state = some (.ok value, state) := rfl

private theorem tanhPureBind {E S A B : Type} (value : A)
    (next : A → ExceptT E (StateT S Option) B) (state : S) :
    ((pure value : ExceptT E (StateT S Option) A) >>= next) state = next value state := rfl

private theorem tanhThrowRun {E S A : Type} (error : E) (state : S) :
    (throwThe E error : ExceptT E (StateT S Option) A) state = some (.error error, state) := rfl

private def tanhReadIndex : FieldIndex → Nat
  | .first => 0
  | .second => 1

private def tanhReadSlot {E V : Type} : Option (FieldSlot V) → Except (Error E) V
  | none => .error (.jl .boundsError)
  | some .nullReference => .error .undefRefError
  | some (.value actual) => .ok actual

private def tanhReadResult {E Ref V : Type} (view : V → FieldDescriptor Ref V)
    (value : V) (heap : FieldHeap Ref V) (index : FieldIndex) : Except (Error E) V :=
  match view value with
  | .moduleValue => .error (.typeError "getglobal")
  | .immutableValue storage => tanhReadSlot storage.slots[tanhReadIndex index]?
  | .mutableValue ref => tanhReadSlot (heap.objects ref).slots[tanhReadIndex index]?

private theorem tanhReadFixed {E Ref V S : Type} (view : V → FieldDescriptor Ref V)
    (value : V) (heap : FieldHeap Ref V) (index : FieldIndex) (state : S) :
    (getfieldFixed (m := TanhReopenedM E Ref V S) (E := E) view value index) (heap, state) =
      some (tanhReadResult view value heap index, (heap, state)) := by
  cases hv : view value with
  | moduleValue => simp only [getfieldFixed, tanhReadResult, hv, tanhBindRun, tanhThrowRun]
  | immutableValue storage =>
      cases index <;> simp only [getfieldFixed, tanhReadResult, hv, tanhReadIndex,
        tanhBindRun, tanhPureRun]
      · cases hs : storage.slots[0]? with
        | none => simp only [tanhReadSlot, hs] <;> rfl
        | some slot => cases slot <;> simp only [tanhReadSlot, hs] <;> rfl
      · cases hs : storage.slots[1]? with
        | none => simp only [tanhReadSlot, hs] <;> rfl
        | some slot => cases slot <;> simp only [tanhReadSlot, hs] <;> rfl
  | mutableValue ref =>
      have hg : (getThe (FieldHeap Ref V) : TanhReopenedM E Ref V S (FieldHeap Ref V))
          (heap, state) = some (.ok heap, (heap, state)) := rfl
      cases index <;> simp only [getfieldFixed, tanhReadResult, hv, tanhReadIndex,
        tanhBindRun, tanhPureRun, hg]
      · cases hs : (heap.objects ref).slots[0]? with
        | none => simp only [tanhReadSlot, hs] <;> rfl
        | some slot => cases slot <;> simp only [tanhReadSlot, hs] <;> rfl
      · cases hs : (heap.objects ref).slots[1]? with
        | none => simp only [tanhReadSlot, hs] <;> rfl
        | some slot => cases slot <;> simp only [tanhReadSlot, hs] <;> rfl

private theorem tanhReadStored {E Ref V : Type} (view : V → FieldDescriptor Ref V)
    (value : V) (heap : FieldHeap Ref V) (index : FieldIndex) (actual : V)
    (h : tanhReadResult (E := E) view value heap index = .ok actual) :
    TanhReopenedStoredValue view heap value (tanhReadIndex index) actual := by
  cases hv : view value with
  | moduleValue => simp [tanhReadResult, hv] at h
  | immutableValue storage =>
      simp only [tanhReadResult, hv] at h
      simp only [TanhReopenedStoredValue, hv]
      cases hs : storage.slots[tanhReadIndex index]? with
      | none => simp [tanhReadSlot, hs] at h
      | some slot => cases slot <;> simp_all [tanhReadSlot]
  | mutableValue ref =>
      simp only [tanhReadResult, hv] at h
      simp only [TanhReopenedStoredValue, hv]
      cases hs : (heap.objects ref).slots[tanhReadIndex index]? with
      | none => simp [tanhReadSlot, hs] at h
      | some slot => cases slot <;> simp_all [tanhReadSlot]

private def TanhTotal {E S A : Type} (action : ExceptT E (StateT S Option) A) : Prop :=
  ∀ state, ∃ outcome, action state = some outcome

private theorem tanhTotalBind {E S A B : Type}
    (action : ExceptT E (StateT S Option) A) (next : A → ExceptT E (StateT S Option) B)
    (ha : TanhTotal action) (hn : ∀ value, TanhTotal (next value)) :
    TanhTotal (action >>= next) := by
  intro state
  obtain ⟨⟨outcome, after⟩, hrun⟩ := ha state
  cases outcome with
  | error error => exact ⟨(.error error, after), by simp only [tanhBindRun, hrun]⟩
  | ok value =>
      obtain ⟨result, hr⟩ := hn value after
      exact ⟨result, by simp only [tanhBindRun, hrun, hr]⟩

private theorem tanhTotalField {E Ref V S : Type} (view : V → FieldDescriptor Ref V)
    (value : V) (index : FieldIndex) :
    TanhTotal (getfieldFixed (m := TanhReopenedM E Ref V S) (E := E) view value index) :=
  fun (heap, state) => ⟨_, tanhReadFixed view value heap index state⟩

private theorem tanhTotalPure {E S A : Type} (value : A) :
    TanhTotal (pure value : ExceptT E (StateT S Option) A) :=
  fun state => ⟨_, tanhPureRun value state⟩

private theorem tanhTotalCondition {E Ref A Tag V S : Type}
    (ops : TanhReopenedOps (TanhReopenedM E Ref V S) A Tag V) (value : V) :
    TanhTotal (tanhReopenedCondition (E := E) ops value) := by
  intro state
  unfold tanhReopenedCondition
  cases ops.boolValue value <;> exact ⟨_, rfl⟩

private theorem tanhTotalSelected {E Ref A Tag V S : Type}
    (ops : TanhReopenedOps (TanhReopenedM E Ref V S) A Tag V)
    (ht : TanhReopenedCallsTotal ops) (call : TanhReopenedCall A Tag V) :
    TanhTotal ((TanhReopenedObservedOps ops).selected call) := by
  rintro ⟨heap, state, history⟩
  cases h : ops.selected call (heap, state) with
  | none => exact False.elim (ht call (heap, state) h)
  | some result =>
      obtain ⟨outcome, finalHeap, finalState⟩ := result
      exact ⟨(outcome, (finalHeap, (finalState,
        history ++ [⟨call, outcome, (heap, state), (finalHeap, finalState)⟩]))),
        by simp only [TanhReopenedObservedOps, h]⟩

private theorem tanhModelTotal {E Ref A Tag V S : Type}
    (view : V → FieldDescriptor Ref V) (ops : TanhReopenedOps (TanhReopenedM E Ref V S) A Tag V)
    (ht : TanhReopenedCallsTotal ops) (tag : Tag) (original : Complex A) :
    TanhTotal (tanhComplexReopened (E := E) view (TanhReopenedObservedOps ops) tag original) := by
  unfold tanhComplexReopened
  dsimp only [destructureTwo]
  repeat' first
  | apply tanhTotalSelected _ ht
  | apply tanhTotalCondition
  | apply tanhTotalField
  | apply tanhTotalPure
  | apply tanhTotalBind
  | split
  | intro

private theorem tanhReadError {E Ref V : Type} (view : V → FieldDescriptor Ref V)
    (value : V) (heap : FieldHeap Ref V) (index : FieldIndex) (error : Error E)
    (h : tanhReadResult view value heap index = .error error) :
    error = .typeError "getglobal" ∨ error = .jl .boundsError ∨ error = .undefRefError := by
  unfold tanhReadResult at h
  split at h
  · cases h; simp
  all_goals
    unfold tanhReadSlot at h
    split at h
    · cases h; simp
    · cases h; simp
    · cases h

private theorem tanhReadBind {E Ref V S A : Type} (view : V → FieldDescriptor Ref V)
    (value : V) (heap : FieldHeap Ref V) (index : FieldIndex) (state : S)
    (next : V → TanhReopenedM E Ref V S A) :
    (getfieldFixed (E := E) view value index >>= next) (heap, state) =
      match tanhReadResult (E := E) view value heap index with
      | .error error => some (.error error, (heap, state))
      | .ok actual => next actual (heap, state) := by
  rw [tanhBindRun, tanhReadFixed]
  cases tanhReadResult (E := E) view value heap index <;> rfl

private theorem tanhBindAssoc {E S A B C : Type} (action : ExceptT E (StateT S Option) A)
    (next : A → ExceptT E (StateT S Option) B) (last : B → ExceptT E (StateT S Option) C)
    (state : S) :
    ((action >>= next) >>= last) state = (action >>= fun value => next value >>= last) state := by
  cases h : action state with
  | none => simp only [tanhBindRun, h]
  | some result =>
      obtain ⟨outcome, after⟩ := result
      cases outcome <;> simp only [tanhBindRun, h]

private theorem tanhObservedRun {E Ref A Tag V S : Type}
    (ops : TanhReopenedOps (TanhReopenedM E Ref V S) A Tag V)
    (call : TanhReopenedCall A Tag V) (heap : FieldHeap Ref V)
    (state : S) (history : TanhReopenedHistory E Ref A Tag V S) :
    (TanhReopenedObservedOps ops).selected call (heap, (state, history)) =
      match ops.selected call (heap, state) with
      | none => none
      | some (.error error, (afterHeap, afterState)) =>
          some (.error error, (afterHeap, (afterState,
            history ++ [⟨call, .error error, (heap, state), (afterHeap, afterState)⟩])))
      | some (.ok value, (afterHeap, afterState)) =>
          some (.ok value, (afterHeap, (afterState,
            history ++ [⟨call, .ok value, (heap, state), (afterHeap, afterState)⟩]))) := by
  cases he : ops.selected call (heap, state) with
  | none => simp only [TanhReopenedObservedOps, he]
  | some result =>
      obtain ⟨outcome, afterHeap, afterState⟩ := result
      cases outcome <;> simp only [TanhReopenedObservedOps, he]

private theorem tanhObservedBind {E Ref A Tag V S B : Type}
    (ops : TanhReopenedOps (TanhReopenedM E Ref V S) A Tag V)
    (call : TanhReopenedCall A Tag V) (heap : FieldHeap Ref V)
    (state : S) (history : TanhReopenedHistory E Ref A Tag V S)
    (next : V → TanhReopenedM E Ref V (S × TanhReopenedHistory E Ref A Tag V S) B) :
    ((TanhReopenedObservedOps ops).selected call >>= next) (heap, (state, history)) =
      match ops.selected call (heap, state) with
      | none => none
      | some (.error error, (afterHeap, afterState)) =>
          some (.error error, (afterHeap, (afterState,
            history ++ [⟨call, .error error, (heap, state), (afterHeap, afterState)⟩])))
      | some (.ok value, (afterHeap, afterState)) =>
          next value (afterHeap, (afterState,
            history ++ [⟨call, .ok value, (heap, state), (afterHeap, afterState)⟩])) := by
  rw [tanhBindRun, tanhObservedRun]
  cases he : ops.selected call (heap, state) with
  | none => rfl
  | some result =>
      obtain ⟨outcome, afterHeap, afterState⟩ := result
      cases outcome <;> rfl

private theorem tanhConditionBind {E Ref A Tag V S B : Type}
    (ops : TanhReopenedOps (TanhReopenedM E Ref V S) A Tag V)
    (value : V) (heap : FieldHeap Ref V) (state : S)
    (history : TanhReopenedHistory E Ref A Tag V S)
    (next : Bool → TanhReopenedM E Ref V (S × TanhReopenedHistory E Ref A Tag V S) B) :
    (tanhReopenedCondition (E := E) (TanhReopenedObservedOps ops) value >>= next)
      (heap, (state, history)) =
      match ops.boolValue value with
      | none => some (.error (.typeError "tanh Boolean condition"), (heap, (state, history)))
      | some false => next false (heap, (state, history))
      | some true => next true (heap, (state, history)) := by
  cases h : ops.boolValue value with
  | none => simp only [tanhReopenedCondition, TanhReopenedObservedOps, h] <;> rfl
  | some truth =>
      cases truth <;> simp only [tanhReopenedCondition, TanhReopenedObservedOps, h] <;> rfl

private theorem tanhIteRun {E S A : Type} (condition : Prop) [Decidable condition]
    (yes no : ExceptT E (StateT S Option) A) (state : S) :
    (if condition then yes else no) state = if condition then yes state else no state := by
  by_cases h : condition <;> simp [h]

private theorem tanhIteBind {E S A B : Type} (condition : Prop) [Decidable condition]
    (yes no : ExceptT E (StateT S Option) A)
    (next : A → ExceptT E (StateT S Option) B) (state : S) :
    ((if condition then yes else no) >>= next) state =
      if condition then (yes >>= next) state else (no >>= next) state := by
  by_cases h : condition <;> simp only [h, ite_true, ite_false]

local macro "tanh_replay" finish:tactic : tactic => `(tactic|
  (unfold tanhComplexReopened
   dsimp only [destructureTwo]
   rw [tanhObservedBind]
   split
   · $finish:tactic
   · $finish:tactic
   · rename_i floated afterHeap afterState hfloat
     letI : Inhabited _ := ⟨floated⟩
     repeat' first
     | contradiction
     | rw [tanhBindAssoc]
     | (rw [tanhObservedBind]; split)
     | (rw [tanhObservedRun]; split)
     | (rw [tanhReadBind]; split)
     | (rw [tanhConditionBind]; split <;>
         try simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false])
     | (rw [tanhIteBind]; split)
     | (rw [tanhIteRun]; split)
     | rw [tanhPureBind]
     | split
     all_goals $finish:tactic))

private theorem tanhIndexedCons {A : Type} (head : A) (tail : List A) (P : Nat → A → Prop) :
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

private theorem tanhIndexedNil {A : Type} (P : Nat → A → Prop) :
    (∀ i a, ([] : List A)[i]? = some a → P i a) ↔ True := by simp

private abbrev TanhRunResult (E Ref A Tag V S : Type) :=
  Option (Except (Error E) V × TanhReopenedState Ref V (S × TanhReopenedHistory E Ref A Tag V S))

private def tanhPredicateAudit {E Ref A Tag V S : Type} (decode : V → Option Bool)
    (observed : TanhRunResult E Ref A Tag V S) : Prop :=
  match observed with
  | none => True
  | some (outcome, (_, (_, history))) =>
      ∀ index receipt, history[index]? = some receipt → TanhReopenedPredicateFailure decode receipt →
        history.length = index + 1 ∧ outcome = .error (.typeError "tanh Boolean condition")

local macro "finish_tanh_predicates" : tactic => `(tactic|
  (dsimp only [tanhPredicateAudit] <;>
   (simp only [List.nil_append, List.cons_append, tanhIndexedCons, tanhIndexedNil] <;>
    simp [TanhReopenedPredicateFailure, TanhReopenedConditionCall, *])))

private theorem tanhPredicates_correct {E Ref A Tag V S : Type}
    (view : V → FieldDescriptor Ref V) (ops : TanhReopenedOps (TanhReopenedM E Ref V S) A Tag V)
    (tag : Tag) (original : Complex A) (heap : FieldHeap Ref V) (state : S) :
    tanhPredicateAudit ops.boolValue
      (tanhComplexReopened (E := E) view (TanhReopenedObservedOps ops) tag original
        (heap, (state, []))) := by
  tanh_replay finish_tanh_predicates

private def tanhGateAudit {E Ref A Tag V S : Type} (view : V → FieldDescriptor Ref V)
    (decode : V → Option Bool) (observed : TanhRunResult E Ref A Tag V S) : Prop :=
  match observed with
  | none => True
  | some (outcome, (_, (_, history))) =>
      ∀ tf omega, TanhReopenedValueAt history 1 = some tf → TanhReopenedValueAt history 3 = some omega →
        TanhReopenedGates view decode tf omega outcome history

local macro "finish_tanh_gates" : tactic => `(tactic|
  (dsimp only [tanhGateAudit] <;>
   (simp only [List.nil_append, List.cons_append] <;>
    (intro tf omega htf homega;
     simp [TanhReopenedValueAt] at htf homega <;>
        (subst tf
         subst omega
         intro first hfirst
         simp at hfirst <;>
           (subst first
            refine ⟨_, ?eta, _, rfl, rfl, ?_, ?_⟩
            rotate_left
            · refine ⟨_, _, _, _, _, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, ?_⟩
              all_goals first
              | (apply tanhReadStored _ _ _ .first _; assumption)
              | (apply tanhReadStored _ _ _ .second _; assumption)
            · simp [TanhReopenedAfterNaN, TanhReopenedOverflowWord, TanhReopenedNormalWord,
                TanhReopenedWord, TanhReopenedValueAt, TanhReopenedBoolAt, *]))))))

private theorem tanhGates_correct {E Ref A Tag V S : Type}
    (view : V → FieldDescriptor Ref V) (ops : TanhReopenedOps (TanhReopenedM E Ref V S) A Tag V)
    (tag : Tag) (original : Complex A) (heap : FieldHeap Ref V) (state : S) :
    tanhGateAudit view ops.boolValue
      (tanhComplexReopened (E := E) view (TanhReopenedObservedOps ops) tag original
        (heap, (state, []))) := by
  tanh_replay finish_tanh_gates

private theorem tanhErrorFromLast {E Ref A Tag V S : Type}
    (decode : V → Option Bool) (final : TanhReopenedState Ref V S) (error : Error E)
    (history : TanhReopenedHistory E Ref A Tag V S) (hne : history ≠ [])
    (hprior : ∀ receipt ∈ history.dropLast, TanhReopenedFailure receipt = none)
    (hfinal : final = (history.getLast hne).after)
    (hlast : TanhReopenedFailure (history.getLast hne) = some error ∨
      (TanhReopenedFailure (history.getLast hne) = none ∧
        TanhReopenedLocalFailure decode (history.getLast hne) error)) :
    ∃ earlier last, history = earlier ++ [last] ∧
      (∀ receipt ∈ earlier, TanhReopenedFailure receipt = none) ∧ final = last.after ∧
      (TanhReopenedFailure last = some error ∨
        (TanhReopenedFailure last = none ∧ TanhReopenedLocalFailure decode last error)) :=
  ⟨history.dropLast, history.getLast hne, (List.dropLast_concat_getLast hne).symm, hprior, hfinal, hlast⟩

private def tanhResultAudit {E Ref A Tag V S : Type} (decode : V → Option Bool)
    (tag : Tag) (original : Complex A) (initial : TanhReopenedState Ref V S)
    (observed : TanhRunResult E Ref A Tag V S) : Prop :=
  match observed with
  | none => True
  | some (outcome, (heap, (state, history))) =>
      TanhReopenedOpening tag original history ∧ TanhReopenedStateChain initial (heap, state) history ∧
      match outcome with
      | .ok value =>
          (∀ receipt ∈ history, TanhReopenedFailure receipt = none) ∧
          ∃ last, history.getLast? = some last ∧ last.outcome = .ok value ∧
            (match last.call with | .construct _ _ | .divide _ _ => True | _ => False)
      | .error error =>
          ∃ earlier last, history = earlier ++ [last] ∧
            (∀ receipt ∈ earlier, TanhReopenedFailure receipt = none) ∧ (heap, state) = last.after ∧
            (TanhReopenedFailure last = some error ∨
              (TanhReopenedFailure last = none ∧ TanhReopenedLocalFailure decode last error))

local macro "finish_tanh_results" : tactic => `(tactic|
  (dsimp only [tanhResultAudit] <;>
   (simp only [List.nil_append, List.cons_append] <;>
    (refine ⟨?_, ?_, ?_⟩
     · simp [TanhReopenedOpening, TanhReopenedValueAt]
     · simp [TanhReopenedStateChain]
     · first
       | (refine And.intro ?_ ?_
          · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
              TanhReopenedFailure, eq_self, true_and]
          · exact ⟨_, rfl, rfl, True.intro⟩)
       | (refine tanhErrorFromLast _ _ _ _ ?_ ?_ ?_ ?_
          · exact List.cons_ne_nil _ _
          · simp only [List.dropLast_cons_cons, List.dropLast_singleton, List.forall_mem_cons,
              List.not_mem_nil, false_implies, implies_true, TanhReopenedFailure, eq_self, true_and]
          · rfl
          · first
            | exact Or.inl rfl
            | (refine Or.inr ⟨rfl, ?_⟩
               simp [TanhReopenedLocalFailure, TanhReopenedPredicateFailure,
                 TanhReopenedConditionCall, *] <;>
                 exact tanhReadError _ _ _ _ _ (by assumption)))))))

private theorem tanhResults_correct {E Ref A Tag V S : Type}
    (view : V → FieldDescriptor Ref V) (ops : TanhReopenedOps (TanhReopenedM E Ref V S) A Tag V)
    (tag : Tag) (original : Complex A) (heap : FieldHeap Ref V) (state : S) :
    tanhResultAudit ops.boolValue tag original (heap, state)
      (tanhComplexReopened (E := E) view (TanhReopenedObservedOps ops) tag original
        (heap, (state, []))) := by
  tanh_replay finish_tanh_results

theorem TanhReopenedEvaluationAuditReasonable_proven : TanhReopenedEvaluationAudit := by
  intro E Ref A Tag V S view ops tag original heap state
  constructor
  · have hresult := tanhResults_correct view ops tag original heap state
    have hpred := tanhPredicates_correct view ops tag original heap state
    have hgate := tanhGates_correct view ops tag original heap state
    cases hr : tanhComplexReopened (E := E) view (TanhReopenedObservedOps ops) tag original
        (heap, (state, [])) with
    | none => exact True.intro
    | some result =>
        obtain ⟨outcome, finalHeap, finalState, history⟩ := result
        rw [hr] at hresult hpred hgate
        exact ⟨hresult.1, hresult.2.1, hgate, hpred, hresult.2.2⟩
  · intro htotal hnone
    obtain ⟨result, hr⟩ := tanhModelTotal view ops htotal tag original (heap, (state, []))
    rw [hnone] at hr
    cases hr

theorem TanhReopenedEvaluationAudit_proven : TanhReopenedEvaluationAudit :=
  TanhReopenedEvaluationAuditReasonable_proven

end JuliaLean.Proofs.base.complex.Models2Group9
