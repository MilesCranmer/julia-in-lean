import JuliaLean.Proofs.base.complex.foundations

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.base.complex JuliaLean.base.complex.Models2Group9

/-- A direct standard state/error interpretation for the closed primitive. -/
abbrev FieldPrimitiveM (E Ref V A : Type) := ExceptT (Error E) (StateM (FieldHeap Ref V)) A

/-- The native field position, used only to state storage provenance. -/
def FieldPosition : FieldIndex → Nat
  | .first => 0
  | .second => 1

/-- A returned field is present at its declared position in the receiver's
actual immutable storage or current mutable object store.  This is a relation
on data, independent of the primitive's computation and error algorithm. -/
def FieldStoredAt {Ref V : Type} (heap : FieldHeap Ref V)
    (view : V → FieldDescriptor Ref V) (receiver : V) (index : FieldIndex) (value : V) : Prop :=
  (∃ storage, view receiver = .immutableValue storage ∧
    storage.slots[FieldPosition index]? = some (.value value)) ∨
  (∃ reference, view receiver = .mutableValue reference ∧
    (heap.objects reference).slots[FieldPosition index]? = some (.value value))

/-- Every completed primitive leaves the object store unchanged.  Successful
returns have exact stored-value provenance; the primitive cannot fabricate a
value, run arbitrary user code, or produce an unrelated exception class.
Invariant: src/builtins.c:1173-1234,1572-1584; src/datatype.c:1886-1943. -/
def FieldReadStateAndProvenance : Prop :=
  ∀ (E Ref V : Type) (view : V → FieldDescriptor Ref V) (receiver : V)
      (index : FieldIndex) (heap : FieldHeap Ref V),
    let observed := ((getfieldFixed (m := FieldPrimitiveM E Ref V) (E := E) (Ref := Ref)
      view receiver index).run) heap
    observed.2 = heap ∧
      match observed.1 with
      | .ok value => FieldStoredAt heap view receiver index value
      | .error error => error = .typeError "getglobal" ∨ error = .jl .boundsError ∨
          error = .undefRefError

/-- Module receivers take getglobal's Symbol-type failure before bounds
checking, for either native index and every possible heap.
Invariant: src/builtins.c:1217-1220,1572-1584. -/
def FieldReadModuleError : Prop :=
  ∀ (E Ref V : Type) (view : V → FieldDescriptor Ref V) (receiver : V)
      (index : FieldIndex) (heap : FieldHeap Ref V),
    view receiver = .moduleValue →
      ((getfieldFixed (m := FieldPrimitiveM E Ref V) (E := E) (Ref := Ref)
        view receiver index).run) heap = (.error (.typeError "getglobal"), heap)

/-- Every present stored value is returned, and a stored null reference is
rejected.  Field count bounds are mathematical storage bounds constrained by
the native UInt32 layout representation.  The same contract applies through
a mutable reference to the current store, preserving aliasing.
Invariant: src/builtins.c:1173-1194; src/datatype.c:1886-1943. -/
def FieldReadStorageLaw : Prop :=
  ∀ (E Ref V : Type) (storage : FieldStorage V) (receiver : V)
      (index : FieldIndex) (heap : FieldHeap Ref V),
    let read := ((getfieldFixed (m := FieldPrimitiveM E Ref V) (E := E) (Ref := Ref)
      (fun _ => .immutableValue storage) receiver index).run) heap
    (∀ value, storage.slots[FieldPosition index]? = some (.value value) →
      read = (.ok value, heap)) ∧
    (storage.slots[FieldPosition index]? = some .nullReference →
      read = (.error .undefRefError, heap)) ∧
    (storage.slots.size ≤ FieldPosition index → read = (.error (.jl .boundsError), heap)) ∧
    (∀ reference, heap.objects reference = storage →
      ((getfieldFixed (m := FieldPrimitiveM E Ref V) (E := E) (Ref := Ref)
        (fun _ => .mutableValue reference) receiver index).run) heap = read)

/-- State and heap are separate standard transformer layers.  Iterator
callees can mutate both, throw with their final state retained, or diverge.
Core field reads use the actual FieldHeap state instance. -/
abbrev FieldM (E Ref V State A : Type) :=
  ExceptT (Error E) (StateT (FieldHeap Ref V) (StateT State Option)) A

structure FieldIterationReceipt (E Ref V State : Type) where
  second : Bool
  receiver : V
  index : JInt .i64
  stateArgument : Option V
  outcome : Except (Error E) V
  beforeHeap : FieldHeap Ref V
  afterHeap : FieldHeap Ref V
  beforeState : State
  afterState : State

/-- Observe an actual selected iterator invocation exactly once without
changing its heap, user state, result, exception, or termination behavior. -/
def FieldObserveIteration {E Ref V State : Type} (second : Bool)
    (receiver : V) (index : JInt .i64) (stateArgument : Option V)
    (action : FieldM E Ref V State V) :
    FieldM E Ref V (State × List (FieldIterationReceipt E Ref V State)) V :=
  fun heap (state, history) =>
    match action.run heap state with
    | none => none
    | some ((outcome, finalHeap), finalState) =>
        let receipt : FieldIterationReceipt E Ref V State :=
          { second, receiver, index, stateArgument, outcome
            beforeHeap := heap, afterHeap := finalHeap
            beforeState := state, afterState := finalState }
        some ((outcome, finalHeap), (finalState, history ++ [receipt]))

/-- These are precisely the source-independent classes of local numeric
getfield failure; selected iterator exceptions are tracked separately. -/
def FieldLocalError {E : Type} (error : Error E) : Prop :=
  error = .typeError "getglobal" ∨ error = .jl .boundsError ∨ error = .undefRefError

/-- A completed destructuring observation contains one or two selected
iterator invocations in order.  The second invocation has the original iterable,
native index2, and state obtained from the first result's actual second field.
Successful output coordinates come from the field reads at their respective
heap snapshots, even when the second iterator mutates an alias of the first.
Every first selected failure is terminal and keeps its post-call state.
This is a call-count/argument/provenance invariant, not an expected second
implementation of Julia's lowering. -/
def FieldUnpackAudit {E Ref V State : Type} (view : V → FieldDescriptor Ref V)
    (receiver : V) (initialHeap : FieldHeap Ref V) (initialState : State)
    (observed : Option ((Except (Error E) (V × V) × FieldHeap Ref V) ×
      (State × List (FieldIterationReceipt E Ref V State)))) : Prop :=
  match observed with
  | none => True
  | some ((outcome, finalHeap), (finalState, history)) =>
      ∃ first rest, history = first :: rest ∧
        first.second = false ∧ first.receiver = receiver ∧
        first.index = JInt.lit .i64 1 ∧ first.stateArgument = none ∧
        first.beforeHeap = initialHeap ∧ first.beforeState = initialState ∧
        match rest with
        | [] =>
            finalHeap = first.afterHeap ∧ finalState = first.afterState ∧
            match first.outcome with
            | .error error => outcome = .error error
            | .ok _ => ∃ error, outcome = .error error ∧ FieldLocalError error
        | [second] =>
            second.second = true ∧ second.receiver = receiver ∧
            second.index = JInt.lit .i64 2 ∧
            second.beforeHeap = first.afterHeap ∧ second.beforeState = first.afterState ∧
            finalHeap = second.afterHeap ∧ finalState = second.afterState ∧
            ∃ firstResult firstValue stateValue,
              first.outcome = .ok firstResult ∧
              FieldStoredAt first.afterHeap view firstResult .first firstValue ∧
              FieldStoredAt first.afterHeap view firstResult .second stateValue ∧
              second.stateArgument = some stateValue ∧
              match second.outcome with
              | .error error => outcome = .error error
              | .ok secondResult =>
                  match outcome with
                  | .error error => FieldLocalError error
                  | .ok (actualFirst, actualSecond) => actualFirst = firstValue ∧
                      FieldStoredAt second.afterHeap view secondResult .first actualSecond
        | _ => False

/-- Complete-domain invariant for actual two-value destructuring, including
arbitrary iterable/results, state mutation, aliases, exceptions, malformed
indexed_iterate result objects, and divergence.  No selected-callee correctness
law or tuple-result assumption is imposed.
Invariant: src/julia-syntax.scm:1888-1910,2564-2609. -/
def TwoValueDestructureEffects : Prop :=
  ∀ (E Ref V State : Type) (view : V → FieldDescriptor Ref V)
      (ops : IndexedIterateOps (FieldM E Ref V State) V)
      (receiver : V) (heap : FieldHeap Ref V) (state : State),
    let observed : IndexedIterateOps
        (FieldM E Ref V (State × List (FieldIterationReceipt E Ref V State))) V :=
      { first := fun value index => FieldObserveIteration false value index none (ops.first value index)
        next := fun value index argument =>
          FieldObserveIteration true value index (some argument) (ops.next value index argument) }
    FieldUnpackAudit view receiver heap state
      ((destructureTwo (E := E) view observed receiver).run heap (state, []))

/-- Runtime values for a concrete custom iterator whose final result has only
one field.  This is a valid selected-callee instance, not a restriction on the
generic invariant or an assumption about sincos/reim result types. -/
inductive FieldTailValue where
  | iterable
  | firstResult
  | secondResult
  | firstValue
  | stateValue
  | secondValue

/-- Constructible native layout witnesses for the selected iterator instance. -/
def FieldTailStorage (second : Bool) : FieldStorage FieldTailValue :=
  if second then
    { count := JInt.lit .u32 1, slots := #[.value .secondValue], count_eq := by decide }
  else
    { count := JInt.lit .u32 2, slots := #[.value .firstValue, .value .stateValue], count_eq := by decide }

def FieldTailView : FieldTailValue → FieldDescriptor Unit FieldTailValue
  | .firstResult => .immutableValue (FieldTailStorage false)
  | .secondResult => .immutableValue (FieldTailStorage true)
  | _ => .moduleValue

/-- A one-field final iterator result succeeds: lowering never requests its
missing second field.  This also asserts native termination and exact returned
coordinates for every initial heap and user state.
Invariant: src/julia-syntax.scm:2601-2609. -/
def TwoValueDestructureSingleFieldTail : Prop :=
  ∀ (E State : Type) (heap : FieldHeap Unit FieldTailValue) (state : State),
    let ops : IndexedIterateOps (FieldM E Unit FieldTailValue State) FieldTailValue :=
      { first := fun _ _ => pure .firstResult
        next := fun _ _ _ => pure .secondResult }
    (destructureTwo (E := E) FieldTailView ops .iterable).run heap state =
      some ((.ok (.firstValue, .secondValue), heap), state)

end JuliaLean.Proofs.base.complex.Models2Group9
