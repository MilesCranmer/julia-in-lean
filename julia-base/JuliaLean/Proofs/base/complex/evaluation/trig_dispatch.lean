import JuliaLean.Proofs.base.complex.evaluation.rounding_types_power
import JuliaLean.Proofs.base.complex.evaluation.field_destructuring

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.base.complex
open JuliaLean.base.complex.Models2Group9

/-!
The six destructuring callers are observed over arbitrary selected operations,
including changes to the same mutable heap used by Core.getfield.  This observer
adds only private call receipts and a terminal-return receipt.  It never supplies
a correctness law for a selected operation.  The independent invariants concern
call count/order, the native iteration indices, exact failure and heap state,
actual final-result provenance, and absence of new divergence in a finite caller.
-/

abbrev ReopenedBase (E Ref V State : Type) :=
  MiddleM (Error E) (FieldHeap Ref V × State)

abbrev ReopenedObserved (E Ref V State : Type) :=
  MiddleM (Error E)
    (MiddleWorld (Error E) ((FieldHeap Ref V × State) × Option V))

/-- Core reads the same heap that arbitrary selected callees can mutate.
Receipt fields are observer-owned and are unchanged by the native state access. -/
scoped instance {E Ref V State : Type} :
    MonadStateOf (FieldHeap Ref V) (ReopenedObserved E Ref V State) where
  get := ⟨fun world => some (.ok (world.1.1.1, world))⟩
  set heap := ⟨fun world =>
    some (.ok (PUnit.unit, (((heap, world.1.1.2), world.1.2), world.2)))⟩
  modifyGet f := ⟨fun world =>
    let (result, heap) := f world.1.1.1
    some (.ok (result, (((heap, world.1.1.2), world.1.2), world.2)))⟩

/-- Record the actual native index even when the selected iterator throws.
The receipt is private to the observer; arbitrary result, heap mutation and
exception values are left unchanged. -/
def ReopenedObserveIndex {E Ref V State : Type} (label : String)
    (index : JInt .i64) (action : ReopenedBase E Ref V State V) :
    ReopenedObserved E Ref V State V := ⟨fun (state, history) =>
  match (LateCarry (Result := V) action).run state with
  | none => none
  | some (.error (error, next)) =>
      some (.error (error,
        (next, history ++ [⟨label, some error, next, toString index.val⟩])))
  | some (.ok (value, next)) =>
      some (.ok (value,
        (next, history ++ [⟨label, none, next, toString index.val⟩])))⟩

/-- Observe actual native index arguments independently of the caller's returned
value.  Arbitrary iterator errors, heap mutations, and divergence are retained. -/
def ReopenedObserveIteration {E Ref V State : Type}
    (ops : IndexedIterateOps (ReopenedBase E Ref V State) V) :
    IndexedIterateOps (ReopenedObserved E Ref V State) V where
  first := fun value index => ReopenedObserveIndex "indexedFirst" index
    (ops.first value index)
  next := fun value index state => ReopenedObserveIndex "indexedNext" index
    (ops.next value index state)

/-- Both successful and failed selected iterator calls carry their actual
native literal argument; this assertion is independent of their result values. -/
def ReopenedIndexArguments {E State A : Type}
    (observation : Option (Except (E × MiddleWorld E State)
      (A × MiddleWorld E State))) : Prop :=
  MiddleOutcomeCheck (fun _ history =>
    ∀ call ∈ history,
      (call.label = "indexedFirst" → call.detail = "1") ∧
      (call.label = "indexedNext" → call.detail = "2")) observation

/-- The only native error sites are the three fixed Core field reads after
one of the two iterator calls.  They preserve the final heap of that call. -/
def ReopenedLocalError {E : Type} (before : List String)
    (error : Error E) (labels : List String) : Prop :=
  (error = .typeError "getglobal" ∨ error = .jl .boundsError ∨ error = .undefRefError) ∧
  (labels = before ++ ["indexedFirst"] ∨
    labels = before ++ ["indexedFirst", "indexedNext"])

/-- Full observations cover both arbitrary selected exceptions and the closed
Core exceptions; normal return comes from the actual final selected call. -/
def ReopenedAudit {E Ref V State : Type} (path before : List String)
    (initial : FieldHeap Ref V × State)
    (observation : Option (Except
      (Error E × MiddleWorld (Error E) ((FieldHeap Ref V × State) × Option V))
      (V × MiddleWorld (Error E) ((FieldHeap Ref V × State) × Option V)))) : Prop :=
  LateAudit path (ReopenedLocalError before) initial observation ∧
    ReopenedIndexArguments observation

def ReopenedIterationTotal {E Ref V State : Type}
    (ops : IndexedIterateOps (ReopenedBase E Ref V State) V) : Prop :=
  (∀ value index, MiddleTotal (ops.first value index)) ∧
    (∀ value index state, MiddleTotal (ops.next value index state))

def ReopenedObserveCisReal {E Ref V State : Type}
    (ops : CisRealOps (ReopenedBase E Ref V State) V) :
    CisRealOps (ReopenedObserved E Ref V State) V where
  sincos := fun value => LateObserved "sincos" (ops.sincos value)
  iteration := ReopenedObserveIteration ops.iteration
  construct := fun re im => LateReturned "construct" (ops.construct re im)

/-- Real cis preserves arbitrary sincos/iteration/constructor effects, exactly
two indexed calls with native indices 1 and 2, all Core destructuring failures,
and the final constructor value.  Total selected calls cannot introduce divergence.
Invariant: base/complex.jl:587-590. -/
def ReopenedCisRealAudit : Prop :=
  ∀ (E Ref V State : Type) (view : V → FieldDescriptor Ref V)
      (ops : CisRealOps (ReopenedBase E Ref V State) V)
      (theta : V) (heap : FieldHeap Ref V) (state : State),
    let observation := (cisReal (E := E) view (ReopenedObserveCisReal ops) theta).run
      (((heap, state), none), [])
    ReopenedAudit ["sincos", "indexedFirst", "indexedNext", "construct"]
      ["sincos"] (heap, state) observation ∧
    MiddleNoNewDivergence
      ((∀ value, MiddleTotal (ops.sincos value)) ∧
        ReopenedIterationTotal ops.iteration ∧
        (∀ re im, MiddleTotal (ops.construct re im))) observation

def ReopenedObserveCisComplex {E Ref V State : Type}
    (ops : CisComplexOps (ReopenedBase E Ref V State) V) :
    CisComplexOps (ReopenedObserved E Ref V State) V where
  negate := fun value => LateObserved "negate" (ops.negate value)
  exponential := fun value => LateObserved "exp" (ops.exponential value)
  sincos := fun value => LateObserved "sincos" (ops.sincos value)
  iteration := ReopenedObserveIteration ops.iteration
  multiply := fun a b => LateObserved "multiply" (ops.multiply a b)
  construct := fun re im => LateReturned "construct" (ops.construct re im)

/-- Complex cis computes damping before its real query, then one sincos,
two indexed calls, two ordered products and one terminal constructor.  Every
selected error and mutable heap is retained; native reads have only their fixed
error sites.  Finite selected calls imply finite caller execution.
Invariant: base/complex.jl:592-596. -/
def ReopenedCisComplexAudit : Prop :=
  ∀ (E Ref V State : Type) (view : V → FieldDescriptor Ref V)
      (ops : CisComplexOps (ReopenedBase E Ref V State) V)
      (parts : ComponentOps (ReopenedBase E Ref V State) V)
      (z : Complex V) (heap : FieldHeap Ref V) (state : State),
    let observation := (cisComplex (E := E) view (ReopenedObserveCisComplex ops) z
      (LateObserveParts parts)).run (((heap, state), none), [])
    ReopenedAudit ["imag", "negate", "exp", "real", "sincos", "indexedFirst",
      "indexedNext", "multiply", "multiply", "construct"]
      ["imag", "negate", "exp", "real", "sincos"] (heap, state) observation ∧
    MiddleNoNewDivergence
      (MiddlePartsTotal parts ∧ (∀ value, MiddleTotal (ops.negate value)) ∧
        (∀ value, MiddleTotal (ops.exponential value)) ∧
        (∀ value, MiddleTotal (ops.sincos value)) ∧
        ReopenedIterationTotal ops.iteration ∧
        (∀ a b, MiddleTotal (ops.multiply a b)) ∧
        (∀ re im, MiddleTotal (ops.construct re im))) observation

def ReopenedObserveCisPiComplex {E Ref V State : Type}
    (ops : CisPiComplexOps (ReopenedBase E Ref V State) V) :
    CisPiComplexOps (ReopenedObserved E Ref V State) V where
  multiplyPi := fun value => LateObserved "multiplyPi" (ops.multiplyPi value)
  negate := fun value => LateObserved "negate" (ops.negate value)
  exponential := fun value => LateObserved "exp" (ops.exponential value)
  sincospi := fun value => LateObserved "sincospi" (ops.sincospi value)
  iteration := ReopenedObserveIteration ops.iteration
  multiply := fun a b => LateObserved "multiply" (ops.multiply a b)
  construct := fun re im => LateReturned "construct" (ops.construct re im)

/-- Cispi observes the distinct actual-π multiplication before negation and
exponentiation.  Getter/iteration/product effects and all exact error states
remain observable on the full unfixed domain, with actual final-value provenance.
Invariant: base/complex.jl:620-624. -/
def ReopenedCisPiComplexAudit : Prop :=
  ∀ (E Ref V State : Type) (view : V → FieldDescriptor Ref V)
      (ops : CisPiComplexOps (ReopenedBase E Ref V State) V)
      (parts : ComponentOps (ReopenedBase E Ref V State) V)
      (z : Complex V) (heap : FieldHeap Ref V) (state : State),
    let observation := (cispiComplex (E := E) view (ReopenedObserveCisPiComplex ops) z
      (LateObserveParts parts)).run (((heap, state), none), [])
    ReopenedAudit ["imag", "multiplyPi", "negate", "exp", "real", "sincospi",
      "indexedFirst", "indexedNext", "multiply", "multiply", "construct"]
      ["imag", "multiplyPi", "negate", "exp", "real", "sincospi"]
      (heap, state) observation ∧
    MiddleNoNewDivergence
      (MiddlePartsTotal parts ∧ (∀ value, MiddleTotal (ops.multiplyPi value)) ∧
        (∀ value, MiddleTotal (ops.negate value)) ∧
        (∀ value, MiddleTotal (ops.exponential value)) ∧
        (∀ value, MiddleTotal (ops.sincospi value)) ∧
        ReopenedIterationTotal ops.iteration ∧
        (∀ a b, MiddleTotal (ops.multiply a b)) ∧
        (∀ re im, MiddleTotal (ops.construct re im))) observation

def ReopenedObserveTangent {E Ref V State : Type}
    (ops : TangentOps (ReopenedBase E Ref V State) V) :
    TangentOps (ReopenedObserved E Ref V State) V where
  reim := fun z => LateObserved "reim" (ops.reim z)
  iteration := ReopenedObserveIteration ops.iteration
  negateInput := fun value => LateObserved "negateInput" (ops.negateInput value)
  constructInput := fun re im => LateObserved "constructInput" (ops.constructInput re im)
  hyperbolicTangent := fun value => LateObserved "tanh" (ops.hyperbolicTangent value)
  imag := fun value => LateObserved "imag" (ops.imag value)
  real := fun value => LateObserved "real" (ops.real value)
  negateOutput := fun value => LateObserved "negateOutput" (ops.negateOutput value)
  constructOutput := fun re im => LateReturned "constructOutput" (ops.constructOutput re im)

/-- Tangent preserves the selected reim iteration, both rotations and tanh
call, querying its arbitrary result's imaginary part before real.  Exact errors,
heap mutations, terminal value and finite-call termination are all retained.
Invariant: base/complex.jl:943-947. -/
def ReopenedTangentAudit : Prop :=
  ∀ (E Ref V State : Type) (view : V → FieldDescriptor Ref V)
      (ops : TangentOps (ReopenedBase E Ref V State) V)
      (z : Complex V) (heap : FieldHeap Ref V) (state : State),
    let observation := (tangentComplex (E := E) view (ReopenedObserveTangent ops) z).run
      (((heap, state), none), [])
    ReopenedAudit ["reim", "indexedFirst", "indexedNext", "negateInput",
      "constructInput", "tanh", "imag", "real", "negateOutput", "constructOutput"]
      ["reim"] (heap, state) observation ∧
    MiddleNoNewDivergence
      ((∀ value, MiddleTotal (ops.reim value)) ∧ ReopenedIterationTotal ops.iteration ∧
        (∀ value, MiddleTotal (ops.negateInput value)) ∧
        (∀ re im, MiddleTotal (ops.constructInput re im)) ∧
        (∀ value, MiddleTotal (ops.hyperbolicTangent value)) ∧
        (∀ value, MiddleTotal (ops.imag value)) ∧
        (∀ value, MiddleTotal (ops.real value)) ∧
        (∀ value, MiddleTotal (ops.negateOutput value)) ∧
        (∀ re im, MiddleTotal (ops.constructOutput re im))) observation

def ReopenedObserveHyperbolicSine {E Ref V State : Type}
    (ops : HyperbolicSineOps (ReopenedBase E Ref V State) V) :
    HyperbolicSineOps (ReopenedObserved E Ref V State) V where
  reim := fun z => LateObserved "reim" (ops.reim z)
  iteration := ReopenedObserveIteration ops.iteration
  constructInput := fun re im => LateObserved "constructInput" (ops.constructInput re im)
  sine := fun value => LateObserved "sin" (ops.sine value)
  imag := fun value => LateObserved "imag" (ops.imag value)
  real := fun value => LateObserved "real" (ops.real value)
  constructOutput := fun re im => LateReturned "constructOutput" (ops.constructOutput re im)

/-- Hyperbolic sine makes one selected sin call between its two constructors,
with output imaginary-before-real queries; arbitrary returned runtime types,
heap mutations and exact errors are preserved, and no new divergence is added.
Invariant: base/complex.jl:991-995. -/
def ReopenedHyperbolicSineAudit : Prop :=
  ∀ (E Ref V State : Type) (view : V → FieldDescriptor Ref V)
      (ops : HyperbolicSineOps (ReopenedBase E Ref V State) V)
      (z : Complex V) (heap : FieldHeap Ref V) (state : State),
    let observation := (hyperbolicSineComplex (E := E) view
      (ReopenedObserveHyperbolicSine ops) z).run (((heap, state), none), [])
    ReopenedAudit ["reim", "indexedFirst", "indexedNext", "constructInput",
      "sin", "imag", "real", "constructOutput"] ["reim"] (heap, state) observation ∧
    MiddleNoNewDivergence
      ((∀ value, MiddleTotal (ops.reim value)) ∧ ReopenedIterationTotal ops.iteration ∧
        (∀ re im, MiddleTotal (ops.constructInput re im)) ∧
        (∀ value, MiddleTotal (ops.sine value)) ∧
        (∀ value, MiddleTotal (ops.imag value)) ∧
        (∀ value, MiddleTotal (ops.real value)) ∧
        (∀ re im, MiddleTotal (ops.constructOutput re im))) observation

def ReopenedObserveHyperbolicCosine {E Ref V State : Type}
    (ops : HyperbolicCosineOps (ReopenedBase E Ref V State) V) :
    HyperbolicCosineOps (ReopenedObserved E Ref V State) V where
  reim := fun z => LateObserved "reim" (ops.reim z)
  iteration := ReopenedObserveIteration ops.iteration
  negate := fun value => LateObserved "negate" (ops.negate value)
  construct := fun re im => LateObserved "construct" (ops.construct re im)
  cosine := fun value => LateReturned "cos" (ops.cosine value)

/-- Hyperbolic cosine performs one negation and one constructor after the
selected reim iteration, returns the actual cosine result directly, and retains
all arbitrary callee errors and mutable heaps plus the fixed Core read failures.
Invariant: base/complex.jl:997-1000. -/
def ReopenedHyperbolicCosineAudit : Prop :=
  ∀ (E Ref V State : Type) (view : V → FieldDescriptor Ref V)
      (ops : HyperbolicCosineOps (ReopenedBase E Ref V State) V)
      (z : Complex V) (heap : FieldHeap Ref V) (state : State),
    let observation := (hyperbolicCosineComplex (E := E) view
      (ReopenedObserveHyperbolicCosine ops) z).run (((heap, state), none), [])
    ReopenedAudit ["reim", "indexedFirst", "indexedNext", "negate", "construct", "cos"]
      ["reim"] (heap, state) observation ∧
    MiddleNoNewDivergence
      ((∀ value, MiddleTotal (ops.reim value)) ∧ ReopenedIterationTotal ops.iteration ∧
        (∀ value, MiddleTotal (ops.negate value)) ∧
        (∀ re im, MiddleTotal (ops.construct re im)) ∧
        (∀ value, MiddleTotal (ops.cosine value))) observation

def ReopenedCisRealAuditReasonable : Prop := ReopenedCisRealAudit

theorem ReopenedCisRealAuditReasonable_weaken :
    ReopenedCisRealAudit → ReopenedCisRealAuditReasonable := by
  intro h
  apply h

def ReopenedCisComplexAuditReasonable : Prop := ReopenedCisComplexAudit

theorem ReopenedCisComplexAuditReasonable_weaken :
    ReopenedCisComplexAudit → ReopenedCisComplexAuditReasonable := by
  intro h
  apply h

def ReopenedCisPiComplexAuditReasonable : Prop := ReopenedCisPiComplexAudit

theorem ReopenedCisPiComplexAuditReasonable_weaken :
    ReopenedCisPiComplexAudit → ReopenedCisPiComplexAuditReasonable := by
  intro h
  apply h

def ReopenedTangentAuditReasonable : Prop := ReopenedTangentAudit

theorem ReopenedTangentAuditReasonable_weaken :
    ReopenedTangentAudit → ReopenedTangentAuditReasonable := by
  intro h
  apply h

def ReopenedHyperbolicSineAuditReasonable : Prop := ReopenedHyperbolicSineAudit

theorem ReopenedHyperbolicSineAuditReasonable_weaken :
    ReopenedHyperbolicSineAudit → ReopenedHyperbolicSineAuditReasonable := by
  intro h
  apply h

def ReopenedHyperbolicCosineAuditReasonable : Prop := ReopenedHyperbolicCosineAudit

theorem ReopenedHyperbolicCosineAuditReasonable_weaken :
    ReopenedHyperbolicCosineAudit → ReopenedHyperbolicCosineAuditReasonable := by
  intro h
  apply h

private theorem nov21MiddleBindRun {E S A B : Type}
    (action : MiddleM E S A) (next : A → MiddleM E S B) (state : S) :
    (action >>= next).run state =
      match action.run state with
      | none => none
      | some (.error error) => some (.error error)
      | some (.ok (value, after)) => (next value).run after := rfl

private theorem nov21MiddlePureBindRun {E S A B : Type}
    (value : A) (next : A → MiddleM E S B) (state : S) :
    ((pure value : MiddleM E S A) >>= next).run state = (next value).run state := rfl

private theorem reopenedPureRun {E S A : Type} (value : A) (state : S) :
    (pure value : MiddleM E S A).run state = some (.ok (value, state)) := rfl

private theorem nov21CarryBindRun {E S A B R : Type} (label : String) (info : A → String)
    (action : MiddleM E S A) (next : A → MiddleM E (MiddleWorld E (S × Option R)) B)
    (world : MiddleWorld E (S × Option R)) :
    (MiddleObserveInfo label info (LateCarry action) >>= next).run world =
      match action.run world.1.1 with
      | none => none
      | some (.error (error, after)) =>
          let final := (after, world.1.2)
          some (.error (error, (final, world.2 ++ [⟨label, some error, final, ""⟩])))
      | some (.ok (value, after)) =>
          let final := (after, world.1.2)
          (next value).run (final, world.2 ++ [⟨label, none, final, info value⟩]) := by
  obtain ⟨⟨state, receipt⟩, history⟩ := world
  rw [middleObserveInfoBindRun]
  cases h : action.run state with
  | none => simp [LateCarry, h]
  | some outcome =>
      cases outcome <;> rename_i result <;> cases result <;> simp [LateCarry, h]

private theorem nov21CaptureRun {E S R : Type} (label : String) (info : R → String)
    (action : MiddleM E S R) (world : MiddleWorld E (S × Option R)) :
    (MiddleObserveInfo label info (LateCapture action)).run world =
      match action.run world.1.1 with
      | none => none
      | some (.error (error, after)) =>
          let final := (after, world.1.2)
          some (.error (error, (final, world.2 ++ [⟨label, some error, final, ""⟩])))
      | some (.ok (value, after)) =>
          let final := (after, some value)
          some (.ok (value, (final, world.2 ++ [⟨label, none, final, info value⟩]))) := by
  obtain ⟨⟨state, receipt⟩, history⟩ := world
  rw [middleObserveInfoRun]
  cases h : action.run state with
  | none => simp [LateCapture, h]
  | some outcome =>
      cases outcome <;> rename_i result <;> cases result <;> simp [LateCapture, h]

private theorem nov21IndexOne : (wrapInt .i64 1).repr = "1" := by decide

private theorem nov21IndexTwo : (wrapInt .i64 2).repr = "2" := by decide

private theorem nov21MiddleBindAssocRun {E S A B C : Type}
    (action : MiddleM E S A) (next : A → MiddleM E S B)
    (last : B → MiddleM E S C) (state : S) :
    ((action >>= next) >>= last).run state =
      (action >>= fun value => next value >>= last).run state := by
  cases h : action.run state with
  | none => simp [nov21MiddleBindRun, h]
  | some outcome =>
      cases outcome <;> rename_i pair <;> cases pair <;> simp [nov21MiddleBindRun, h]

private theorem nov21IndexBindRun {E Ref V S A : Type} (label : String)
    (index : JInt .i64) (action : ReopenedBase E Ref V S V)
    (next : V → ReopenedObserved E Ref V S A)
    (world : MiddleWorld (Error E) ((FieldHeap Ref V × S) × Option V)) :
    (ReopenedObserveIndex label index action >>= next).run world =
      match action.run world.1.1 with
      | none => none
      | some (.error (error, after)) =>
          let final := (after, world.1.2)
          some (.error (error,
            (final, world.2 ++ [⟨label, some error, final, toString index.val⟩])))
      | some (.ok (value, after)) =>
          let final := (after, world.1.2)
          (next value).run
            (final, world.2 ++ [⟨label, none, final, toString index.val⟩]) := by
  obtain ⟨⟨state, receipt⟩, history⟩ := world
  cases h : action.run state with
  | none => simp [nov21MiddleBindRun, ReopenedObserveIndex, LateCarry, h]
  | some outcome =>
      cases outcome <;> rename_i result <;> cases result <;>
        simp [nov21MiddleBindRun, ReopenedObserveIndex, LateCarry, h]
private inductive ReopenedFieldResult (V : Type) where
  | moduleError
  | boundsError
  | undefinedReference
  | value (actual : V)

private def reopenedSlot (storage : FieldStorage V) (index : FieldIndex) : ReopenedFieldResult V :=
  match storage.slots[FieldPosition index]? with
  | none => .boundsError
  | some .nullReference => .undefinedReference
  | some (.value actual) => .value actual

private def reopenedFieldResult {Ref V : Type} (view : V → FieldDescriptor Ref V)
    (value : V) (heap : FieldHeap Ref V) (index : FieldIndex) : ReopenedFieldResult V :=
  match view value with
  | .moduleValue => .moduleError
  | .immutableValue storage => reopenedSlot storage index
  | .mutableValue ref => reopenedSlot (heap.objects ref) index

private theorem reopenedFieldBindRun {E Ref V S A : Type}
    (view : V → FieldDescriptor Ref V) (value : V) (index : FieldIndex)
    (next : V → ReopenedObserved E Ref V S A)
    (world : MiddleWorld (Error E) ((FieldHeap Ref V × S) × Option V)) :
    ((getfieldFixed (m := ReopenedObserved E Ref V S) (E := E) view value index) >>= next).run world =
      match reopenedFieldResult view value world.1.1.1 index with
      | .moduleError => some (.error (.typeError "getglobal", world))
      | .boundsError => some (.error (.jl .boundsError, world))
      | .undefinedReference => some (.error (.undefRefError, world))
      | .value actual => (next actual).run world := by
  rcases world with ⟨⟨⟨heap, state⟩, receipt⟩, history⟩
  cases hv : view value with
  | moduleValue => simp only [getfieldFixed, reopenedFieldResult, hv]; rfl
  | immutableValue storage =>
      cases index <;> simp only [getfieldFixed, reopenedFieldResult, reopenedSlot, FieldPosition,
        hv, nov21MiddleBindAssocRun, nov21MiddlePureBindRun] <;>
        split <;> simp_all <;> rfl
  | mutableValue ref =>
      have hget : (getThe (FieldHeap Ref V) : ReopenedObserved E Ref V S (FieldHeap Ref V)).run
          (((heap, state), receipt), history) = some (.ok (heap, (((heap, state), receipt), history))) := rfl
      cases index <;> simp only [getfieldFixed, reopenedFieldResult, reopenedSlot, FieldPosition,
        hv, nov21MiddleBindAssocRun, nov21MiddlePureBindRun, nov21MiddleBindRun,
        reopenedPureRun, hget]
      · cases hs : (heap.objects ref).slots[0]? with
        | none => simp only [hs]; rfl
        | some slot => cases slot <;> simp only [hs] <;> rfl
      · cases hs : (heap.objects ref).slots[1]? with
        | none => simp only [hs]; rfl
        | some slot => cases slot <;> simp only [hs] <;> rfl

local macro "reopened_steps" : tactic => `(tactic|
  (dsimp only [ReopenedObserveCisReal, ReopenedObserveCisComplex,
      ReopenedObserveCisPiComplex, ReopenedObserveTangent,
      ReopenedObserveHyperbolicSine, ReopenedObserveHyperbolicCosine,
      ReopenedObserveIteration, LateObserveParts, LateObserved, LateReturned,
      MiddleObserve, destructureTwo]
   repeat' (first
     | rw [nov21MiddleBindAssocRun]
     | rw [nov21MiddlePureBindRun]
     | (rw [nov21CarryBindRun]; split)
     | (rw [nov21CaptureRun]; split)
     | (rw [nov21IndexBindRun]; split)
     | (rw [reopenedFieldBindRun]; split))))

local macro "nov21_finish_reopened_audit" : tactic => `(tactic|
  (simp [ReopenedAudit, LateAudit, LateFinalResult, ReopenedIndexArguments,
      MiddleOutcomeCheck, ReopenedLocalError, MiddleAudit, MiddlePrefix,
      MiddleOnePath, MiddleLabels, MiddleLastState, List.mem_cons,
      nov21IndexOne, nov21IndexTwo]
   all_goals repeat' apply And.intro
   all_goals try simp_all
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
   | refine ⟨[_, _, _, _, _, _, _, _, _, _], _, rfl, ?_⟩ <;> simp_all))

private theorem reopenedTotalNotNone {E S A : Type} (action : MiddleM E S A)
    (state : S) (htotal : MiddleTotal action) (hnone : action.run state = none) : False := by
  obtain ⟨result, hresult⟩ := htotal state
  rw [hnone] at hresult
  cases hresult
local macro "nov21_finish_reopened_total" : tactic => `(tactic|
  (unfold MiddleNoNewDivergence
   intro hnone htotal
   simp only [MiddlePartsTotal, ReopenedIterationTotal, and_assoc] at htotal
   first
   | contradiction
   | (rename_i hrun
      apply reopenedTotalNotNone _ _ ?_ hrun
      repeat' (first | solve_by_elim (maxDepth := 2) | obtain ⟨_, htotal⟩ := htotal))))

theorem ReopenedCisRealAuditReasonable_proven : ReopenedCisRealAuditReasonable := by
  intro E Ref V State view ops theta heap state
  constructor
  · unfold cisReal
    reopened_steps
    all_goals nov21_finish_reopened_audit
  · unfold cisReal
    reopened_steps
    all_goals nov21_finish_reopened_total

theorem ReopenedCisComplexAuditReasonable_proven : ReopenedCisComplexAuditReasonable := by
  intro E Ref V State view ops parts z heap state
  constructor
  · unfold cisComplex
    reopened_steps
    all_goals nov21_finish_reopened_audit
  · unfold cisComplex
    reopened_steps
    all_goals nov21_finish_reopened_total

theorem ReopenedCisPiComplexAuditReasonable_proven : ReopenedCisPiComplexAuditReasonable := by
  intro E Ref V State view ops parts z heap state
  constructor
  · unfold cispiComplex
    reopened_steps
    all_goals nov21_finish_reopened_audit
  · unfold cispiComplex
    reopened_steps
    all_goals nov21_finish_reopened_total

theorem ReopenedTangentAuditReasonable_proven : ReopenedTangentAuditReasonable := by
  intro E Ref V State view ops z heap state
  constructor
  · unfold tangentComplex
    reopened_steps
    all_goals nov21_finish_reopened_audit
  · unfold tangentComplex
    reopened_steps
    all_goals nov21_finish_reopened_total

theorem ReopenedHyperbolicSineAuditReasonable_proven : ReopenedHyperbolicSineAuditReasonable := by
  intro E Ref V State view ops z heap state
  constructor
  · unfold hyperbolicSineComplex
    reopened_steps
    all_goals nov21_finish_reopened_audit
  · unfold hyperbolicSineComplex
    reopened_steps
    all_goals nov21_finish_reopened_total

theorem ReopenedHyperbolicCosineAuditReasonable_proven : ReopenedHyperbolicCosineAuditReasonable := by
  intro E Ref V State view ops z heap state
  constructor
  · unfold hyperbolicCosineComplex
    reopened_steps
    all_goals nov21_finish_reopened_audit
  · unfold hyperbolicCosineComplex
    reopened_steps
    all_goals nov21_finish_reopened_total


theorem ReopenedCisRealAudit_proven : ReopenedCisRealAudit :=
  ReopenedCisRealAuditReasonable_proven

theorem ReopenedCisComplexAudit_proven : ReopenedCisComplexAudit :=
  ReopenedCisComplexAuditReasonable_proven

theorem ReopenedCisPiComplexAudit_proven : ReopenedCisPiComplexAudit :=
  ReopenedCisPiComplexAuditReasonable_proven

theorem ReopenedTangentAudit_proven : ReopenedTangentAudit :=
  ReopenedTangentAuditReasonable_proven

theorem ReopenedHyperbolicSineAudit_proven : ReopenedHyperbolicSineAudit :=
  ReopenedHyperbolicSineAuditReasonable_proven

theorem ReopenedHyperbolicCosineAudit_proven : ReopenedHyperbolicCosineAudit :=
  ReopenedHyperbolicCosineAuditReasonable_proven

end JuliaLean.Proofs.base.complex.Models2Group9
