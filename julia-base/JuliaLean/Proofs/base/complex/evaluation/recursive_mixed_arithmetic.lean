import JuliaLean.Proofs.base.complex.evaluation.mixed_arithmetic

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.base.complex
open JuliaLean.base.complex.Models2Group9

/-- A pure runtime dispatch classification whose every possible call selects
another method.  This is an observed condition used only to state the finite
body's no-new-divergence consequence; it is not an assumed callee law. -/
def MixedNoInherited {CallArgs MethodArgs Result OperationResult : Type}
    (self : SelfDispatch CallArgs MethodArgs Result OperationResult) : Prop :=
  ∀ arguments, self.classify arguments = .selectedOther

/-- A selected nonrecursive callee receipt for the full recursive interpreter.
The private natural-number counter measures observations, never Julia values. -/
def MixedRecursiveCall {E State Result A : Type} (label : String)
    (returned : A → Option Result) (action : MixedM E State A) :
    MixedObservedM E State Nat Result A :=
  MixedObserve (fun _ => label) (fun _ => True) (fun count _ => count + 1) returned action

/-- Observe queries throughout all inherited recursive invocations.  Initial
source receivers are checked at their mandated opening positions; later
recursive receivers are retained as arbitrary operands of the inherited call. -/
def MixedRecursiveParts {E State A Result : Type}
    (parts : ComponentOps (MixedM E State) A) (initialReceiver : Complex A)
    (realLabel imagLabel : String) (realIndex imagIndex : Option Nat) :
    ComponentOps (MixedObservedM E State Nat Result) A where
  real := fun value => MixedObserve (fun _ => realLabel)
    (fun count => realIndex = some count → value = initialReceiver)
    (fun count _ => count + 1) (fun _ => none) (parts.real value)
  imag := fun value => MixedObserve (fun _ => imagLabel)
    (fun count => imagIndex = some count → value = initialReceiver)
    (fun count _ => count + 1) (fun _ => none) (parts.imag value)

/-- Full recursive-method invariant.  Every finite execution retains its
mandatory opening queries, every callee exception is terminal with its identity
and post-call state, and the returned value comes from the final constructor.
All mutation is accounted for by selected calls.  Divergence is possible under
inherited reselection, but cannot be manufactured when all classifications are
other methods and every selected call terminates.

This does not duplicate the method's arithmetic.  The separately registered
per-body audits check all call sites and data dependencies within an invocation;
this invariant checks the complete least-fixed-point interpreter. -/
def MixedRecursiveAudit {E State Result : Type} (finiteDispatch : Prop)
    (opening : List String) (initial : State)
    (observation : Option (Except E Result × MixedWorld E State Nat Result)) : Prop :=
  match observation with
  | none => ¬ finiteDispatch
  | some (.ok value, world) =>
      (∃ rest, world.history.map (fun call => call.label) = opening ++ rest) ∧
      (∀ call ∈ world.history, call.arguments ∧ call.failure = none) ∧
      MixedStateChain initial world.user world.history ∧
      ∃ earlier last, world.history = earlier ++ [last] ∧ last.returned = some value
  | some (.error error, world) =>
      (∃ rest, (world.history.map (fun call => call.label)).take opening.length ++ rest = opening) ∧
      (∀ call ∈ world.history, call.arguments) ∧
      MixedStateChain initial world.user world.history ∧
      ∃ earlier last, world.history = earlier ++ [last] ∧
        (∀ call ∈ earlier, call.failure = none) ∧ last.failure = some error

/-- The full recursive method retains its source opening queries, first-error
identity and state, and final constructor return, for every selected operation,
component accessor, dispatch classification and representation injection.
Finite other-method dispatch with total callees cannot introduce divergence.
Invariant: base/complex.jl:318; its finite body has a separate detailed audit. -/
def MixedAddBoolComplexRecursiveEffects : Prop :=
  ∀ (E State A R Result : Type)
    (ops : ScalarLeftOps (MixedM E State) Bool A R Result)
    (self : SelfDispatch (Bool × A) (Bool × Complex A) Result R)
    (parts : ComponentOps (MixedM E State) A)
    (x : Bool) (z : Complex A) (state : State),
    let queries := MixedRecursiveParts (Result := Result) parts z "real" "imag" (some 0) none
    let observed : ScalarLeftOps (MixedObservedM E State Nat Result) Bool A R Result :=
      { operation := fun a b => MixedRecursiveCall "operation" (fun _ => none) (ops.operation a b)
        construct := fun a b => MixedRecursiveCall "construct" some (ops.construct a b) }
    MixedRecursiveAudit (MixedNoInherited self ∧ MixedComponentsTotal parts ∧
      (∀ a b, MixedTotal (ops.operation a b)) ∧
      (∀ a b, MixedTotal (ops.construct a b)))
      ["real"] state
      (addBoolComplexRecursive
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MixedWorld E State Nat Result) Option) (ε := E))
        observed self x z queries (MixedStart state 0))

/-- The full recursive method retains its source opening queries, first-error
identity and state, and final constructor return, for every selected operation,
component accessor, dispatch classification and representation injection.
Finite other-method dispatch with total callees cannot introduce divergence.
Invariant: base/complex.jl:319; its finite body has a separate detailed audit. -/
def MixedAddComplexBoolRecursiveEffects : Prop :=
  ∀ (E State A R Result : Type)
    (ops : ScalarRightOps (MixedM E State) A Bool R Result)
    (self : SelfDispatch (A × Bool) (Complex A × Bool) Result R)
    (parts : ComponentOps (MixedM E State) A)
    (z : Complex A) (x : Bool) (state : State),
    let queries := MixedRecursiveParts (Result := Result) parts z "real" "imag" (some 0) none
    let observed : ScalarRightOps (MixedObservedM E State Nat Result) A Bool R Result :=
      { operation := fun a b => MixedRecursiveCall "operation" (fun _ => none) (ops.operation a b)
        construct := fun a b => MixedRecursiveCall "construct" some (ops.construct a b) }
    MixedRecursiveAudit (MixedNoInherited self ∧ MixedComponentsTotal parts ∧
      (∀ a b, MixedTotal (ops.operation a b)) ∧
      (∀ a b, MixedTotal (ops.construct a b)))
      ["real"] state
      (addComplexBoolRecursive
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MixedWorld E State Nat Result) Option) (ε := E))
        observed self z x queries (MixedStart state 0))

/-- The full recursive method retains its source opening queries, first-error
identity and state, and final constructor return, for every selected operation,
component accessor, dispatch classification and representation injection.
Finite other-method dispatch with total callees cannot introduce divergence.
Invariant: base/complex.jl:320; its finite body has a separate detailed audit. -/
def MixedSubtractBoolComplexRecursiveEffects : Prop :=
  ∀ (E State A R I Result : Type)
    (ops : BoolSubtractOps (MixedM E State) A R I Result)
    (self : SelfDispatch (Bool × A) (Bool × Complex A) Result R)
    (parts : ComponentOps (MixedM E State) A)
    (x : Bool) (z : Complex A) (state : State),
    let queries := MixedRecursiveParts (Result := Result) parts z "real" "imag" (some 0) none
    let observed : BoolSubtractOps (MixedObservedM E State Nat Result) A R I Result :=
      { subtract := fun a b => MixedRecursiveCall "subtract" (fun _ => none) (ops.subtract a b)
        negate := fun a => MixedRecursiveCall "negate" (fun _ => none) (ops.negate a)
        construct := fun a b => MixedRecursiveCall "construct" some (ops.construct a b) }
    MixedRecursiveAudit (MixedNoInherited self ∧ MixedComponentsTotal parts ∧
      (∀ a b, MixedTotal (ops.subtract a b)) ∧
      (∀ a, MixedTotal (ops.negate a)) ∧
      (∀ a b, MixedTotal (ops.construct a b)))
      ["real"] state
      (subtractBoolComplexRecursive
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MixedWorld E State Nat Result) Option) (ε := E))
        observed self x z queries (MixedStart state 0))

/-- The full recursive method retains its source opening queries, first-error
identity and state, and final constructor return, for every selected operation,
component accessor, dispatch classification and representation injection.
Finite other-method dispatch with total callees cannot introduce divergence.
Invariant: base/complex.jl:321; its finite body has a separate detailed audit. -/
def MixedSubtractComplexBoolRecursiveEffects : Prop :=
  ∀ (E State A R Result : Type)
    (ops : ScalarRightOps (MixedM E State) A Bool R Result)
    (self : SelfDispatch (A × Bool) (Complex A × Bool) Result R)
    (parts : ComponentOps (MixedM E State) A)
    (z : Complex A) (x : Bool) (state : State),
    let queries := MixedRecursiveParts (Result := Result) parts z "real" "imag" (some 0) none
    let observed : ScalarRightOps (MixedObservedM E State Nat Result) A Bool R Result :=
      { operation := fun a b => MixedRecursiveCall "operation" (fun _ => none) (ops.operation a b)
        construct := fun a b => MixedRecursiveCall "construct" some (ops.construct a b) }
    MixedRecursiveAudit (MixedNoInherited self ∧ MixedComponentsTotal parts ∧
      (∀ a b, MixedTotal (ops.operation a b)) ∧
      (∀ a b, MixedTotal (ops.construct a b)))
      ["real"] state
      (subtractComplexBoolRecursive
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MixedWorld E State Nat Result) Option) (ε := E))
        observed self z x queries (MixedStart state 0))

/-- The full recursive method retains its source opening queries, first-error
identity and state, and final constructor return, for every selected operation,
component accessor, dispatch classification and representation injection.
Finite other-method dispatch with total callees cannot introduce divergence.
Invariant: base/complex.jl:323; its finite body has a separate detailed audit. -/
def MixedMultiplyComplexBoolRecursiveEffects : Prop :=
  ∀ (E State A Product Result : Type)
    (ops : ScaleRightOps (MixedM E State) A Bool Product Result)
    (self : SelfDispatch (A × Bool) (Complex A × Bool) Result Product)
    (parts : ComponentOps (MixedM E State) A)
    (z : Complex A) (x : Bool) (state : State),
    let queries := MixedRecursiveParts (Result := Result) parts z "real" "imag" (some 0) none
    let observed : ScaleRightOps (MixedObservedM E State Nat Result) A Bool Product Result :=
      { operation := fun a b => MixedRecursiveCall "operation" (fun _ => none) (ops.operation a b)
        construct := fun a b => MixedRecursiveCall "construct" some (ops.construct a b) }
    MixedRecursiveAudit (MixedNoInherited self ∧ MixedComponentsTotal parts ∧
      (∀ a b, MixedTotal (ops.operation a b)) ∧
      (∀ a b, MixedTotal (ops.construct a b)))
      ["real"] state
      (multiplyComplexBoolRecursive
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MixedWorld E State Nat Result) Option) (ε := E))
        observed self z x queries (MixedStart state 0))

/-- The full recursive method retains its source opening queries, first-error
identity and state, and final constructor return, for every selected operation,
component accessor, dispatch classification and representation injection.
Finite other-method dispatch with total callees cannot introduce divergence.
Invariant: base/complex.jl:337; its finite body has a separate detailed audit. -/
def MixedAddRealComplexRecursiveEffects : Prop :=
  ∀ (E State Scalar A R Result : Type)
    (ops : ScalarLeftOps (MixedM E State) Scalar A R Result)
    (self : SelfDispatch (Scalar × A) (Scalar × Complex A) Result R)
    (parts : ComponentOps (MixedM E State) A)
    (x : Scalar) (z : Complex A) (state : State),
    let queries := MixedRecursiveParts (Result := Result) parts z "real" "imag" (some 0) none
    let observed : ScalarLeftOps (MixedObservedM E State Nat Result) Scalar A R Result :=
      { operation := fun a b => MixedRecursiveCall "operation" (fun _ => none) (ops.operation a b)
        construct := fun a b => MixedRecursiveCall "construct" some (ops.construct a b) }
    MixedRecursiveAudit (MixedNoInherited self ∧ MixedComponentsTotal parts ∧
      (∀ a b, MixedTotal (ops.operation a b)) ∧
      (∀ a b, MixedTotal (ops.construct a b)))
      ["real"] state
      (addRealComplexRecursive
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MixedWorld E State Nat Result) Option) (ε := E))
        observed self x z queries (MixedStart state 0))

/-- The full recursive method retains its source opening queries, first-error
identity and state, and final constructor return, for every selected operation,
component accessor, dispatch classification and representation injection.
Finite other-method dispatch with total callees cannot introduce divergence.
Invariant: base/complex.jl:339; its finite body has a separate detailed audit. -/
def MixedSubtractRealComplexRecursiveEffects : Prop :=
  ∀ (E State Scalar A Difference Converted Negative Result : Type)
    (ops : RealSubtractOps (MixedM E State) Scalar A Difference Converted Negative Result)
    (self : SelfDispatch (Scalar × A) (Scalar × Complex A) Result Difference)
    (parts : ComponentOps (MixedM E State) A)
    (x : Scalar) (z : Complex A) (state : State),
    let queries := MixedRecursiveParts (Result := Result) parts z "real" "imag" (some 0) none
    let observed : RealSubtractOps (MixedObservedM E State Nat Result) Scalar A Difference Converted Negative Result :=
      { subtract := fun a b => MixedRecursiveCall "subtract" (fun _ => none) (ops.subtract a b)
        oftype := fun a b => MixedRecursiveCall "oftype" (fun _ => none) (ops.oftype a b)
        negate := fun a => MixedRecursiveCall "negate" (fun _ => none) (ops.negate a)
        construct := fun a b => MixedRecursiveCall "construct" some (ops.construct a b) }
    MixedRecursiveAudit (MixedNoInherited self ∧ MixedComponentsTotal parts ∧
      (∀ a b, MixedTotal (ops.subtract a b)) ∧
      (∀ a b, MixedTotal (ops.oftype a b)) ∧
      (∀ a, MixedTotal (ops.negate a)) ∧
      (∀ a b, MixedTotal (ops.construct a b)))
      ["real"] state
      (subtractRealComplexRecursive
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MixedWorld E State Nat Result) Option) (ε := E))
        observed self x z queries (MixedStart state 0))

/-- The full recursive method retains its source opening queries, first-error
identity and state, and final constructor return, for every selected operation,
component accessor, dispatch classification and representation injection.
Finite other-method dispatch with total callees cannot introduce divergence.
Invariant: base/complex.jl:344; its finite body has a separate detailed audit. -/
def MixedSubtractComplexRealRecursiveEffects : Prop :=
  ∀ (E State A Scalar R Result : Type)
    (ops : ScalarRightOps (MixedM E State) A Scalar R Result)
    (self : SelfDispatch (A × Scalar) (Complex A × Scalar) Result R)
    (parts : ComponentOps (MixedM E State) A)
    (z : Complex A) (x : Scalar) (state : State),
    let queries := MixedRecursiveParts (Result := Result) parts z "real" "imag" (some 0) none
    let observed : ScalarRightOps (MixedObservedM E State Nat Result) A Scalar R Result :=
      { operation := fun a b => MixedRecursiveCall "operation" (fun _ => none) (ops.operation a b)
        construct := fun a b => MixedRecursiveCall "construct" some (ops.construct a b) }
    MixedRecursiveAudit (MixedNoInherited self ∧ MixedComponentsTotal parts ∧
      (∀ a b, MixedTotal (ops.operation a b)) ∧
      (∀ a b, MixedTotal (ops.construct a b)))
      ["real"] state
      (subtractComplexRealRecursive
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MixedWorld E State Nat Result) Option) (ε := E))
        observed self z x queries (MixedStart state 0))

/-- The full recursive method retains its source opening queries, first-error
identity and state, and final constructor return, for every selected operation,
component accessor, dispatch classification and representation injection.
Finite other-method dispatch with total callees cannot introduce divergence.
Invariant: base/complex.jl:345; its finite body has a separate detailed audit. -/
def MixedMultiplyRealComplexRecursiveEffects : Prop :=
  ∀ (E State Scalar A Product Result : Type)
    (ops : ScaleLeftOps (MixedM E State) Scalar A Product Result)
    (self : SelfDispatch (Scalar × A) (Scalar × Complex A) Result Product)
    (parts : ComponentOps (MixedM E State) A)
    (x : Scalar) (z : Complex A) (state : State),
    let queries := MixedRecursiveParts (Result := Result) parts z "real" "imag" (some 0) none
    let observed : ScaleLeftOps (MixedObservedM E State Nat Result) Scalar A Product Result :=
      { operation := fun a b => MixedRecursiveCall "operation" (fun _ => none) (ops.operation a b)
        construct := fun a b => MixedRecursiveCall "construct" some (ops.construct a b) }
    MixedRecursiveAudit (MixedNoInherited self ∧ MixedComponentsTotal parts ∧
      (∀ a b, MixedTotal (ops.operation a b)) ∧
      (∀ a b, MixedTotal (ops.construct a b)))
      ["real"] state
      (multiplyRealComplexRecursive
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MixedWorld E State Nat Result) Option) (ε := E))
        observed self x z queries (MixedStart state 0))

/-- The full recursive method retains its source opening queries, first-error
identity and state, and final constructor return, for every selected operation,
component accessor, dispatch classification and representation injection.
Finite other-method dispatch with total callees cannot introduce divergence.
Invariant: base/complex.jl:349; its finite body has a separate detailed audit. -/
def MixedMuladdComplexRealRealRecursiveEffects : Prop :=
  ∀ (E State A X Y R I Result : Type)
    (ops : MuladdComplexRealRealOps (MixedM E State) A X Y R I Result)
    (self : SelfDispatch (A × X × Y) (Complex A × X × Y) Result R)
    (parts : ComponentOps (MixedM E State) A)
    (z : Complex A) (x : X) (y : Y) (state : State),
    let queries := MixedRecursiveParts (Result := Result) parts z "real" "imag" (some 0) none
    let observed : MuladdComplexRealRealOps (MixedObservedM E State Nat Result) A X Y R I Result :=
      { muladd := fun a b c => MixedRecursiveCall "muladd" (fun _ => none) (ops.muladd a b c)
        multiply := fun a b => MixedRecursiveCall "multiply" (fun _ => none) (ops.multiply a b)
        construct := fun a b => MixedRecursiveCall "construct" some (ops.construct a b) }
    MixedRecursiveAudit (MixedNoInherited self ∧ MixedComponentsTotal parts ∧
      (∀ a b c, MixedTotal (ops.muladd a b c)) ∧
      (∀ a b, MixedTotal (ops.multiply a b)) ∧
      (∀ a b, MixedTotal (ops.construct a b)))
      ["real"] state
      (muladdComplexRealRealRecursive
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MixedWorld E State Nat Result) Option) (ε := E))
        observed self z x y queries (MixedStart state 0))

/-- The full recursive method retains its source opening queries, first-error
identity and state, and final constructor return, for every selected operation,
component accessor, dispatch classification and representation injection.
Finite other-method dispatch with total callees cannot introduce divergence.
Invariant: base/complex.jl:350; its finite body has a separate detailed audit. -/
def MixedMuladdComplexRealComplexRecursiveEffects : Prop :=
  ∀ (E State A X B Part Result : Type)
    (ops : MuladdComplexRealComplexOps (MixedM E State) A X B Part Result)
    (self : SelfDispatch (A × X × B) (Complex A × X × Complex B) Result Part)
    (partsA : ComponentOps (MixedM E State) A) (partsB : ComponentOps (MixedM E State) B)
    (z : Complex A) (x : X) (w : Complex B) (state : State),
    let queriesA := MixedRecursiveParts (Result := Result) partsA z "z.real" "z.imag" (some 0) none
    let queriesB := MixedRecursiveParts (Result := Result) partsB w "w.real" "w.imag" (some 1) none
    let observed : MuladdComplexRealComplexOps (MixedObservedM E State Nat Result) A X B Part Result :=
      { muladd := fun a b c => MixedRecursiveCall "muladd" (fun _ => none) (ops.muladd a b c)
        construct := fun a b => MixedRecursiveCall "construct" some (ops.construct a b) }
    MixedRecursiveAudit (MixedNoInherited self ∧ MixedComponentsTotal partsA ∧ MixedComponentsTotal partsB ∧
      (∀ a b c, MixedTotal (ops.muladd a b c)) ∧
      (∀ a b, MixedTotal (ops.construct a b)))
      ["z.real", "w.real"] state
      (muladdComplexRealComplexRecursive
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MixedWorld E State Nat Result) Option) (ε := E))
        observed self z x w queriesA queriesB (MixedStart state 0))

/-- The full recursive method retains its source opening queries, first-error
identity and state, and final constructor return, for every selected operation,
component accessor, dispatch classification and representation injection.
Finite other-method dispatch with total callees cannot introduce divergence.
Invariant: base/complex.jl:352; its finite body has a separate detailed audit. -/
def MixedMuladdRealRealComplexRecursiveEffects : Prop :=
  ∀ (E State X Y A R Result : Type)
    (ops : MuladdRealRealComplexOps (MixedM E State) X Y A R Result)
    (self : SelfDispatch (X × Y × A) (X × Y × Complex A) Result R)
    (parts : ComponentOps (MixedM E State) A)
    (x : X) (y : Y) (z : Complex A) (state : State),
    let queries := MixedRecursiveParts (Result := Result) parts z "real" "imag" (some 0) none
    let observed : MuladdRealRealComplexOps (MixedObservedM E State Nat Result) X Y A R Result :=
      { muladd := fun a b c => MixedRecursiveCall "muladd" (fun _ => none) (ops.muladd a b c)
        construct := fun a b => MixedRecursiveCall "construct" some (ops.construct a b) }
    MixedRecursiveAudit (MixedNoInherited self ∧ MixedComponentsTotal parts ∧
      (∀ a b c, MixedTotal (ops.muladd a b c)) ∧
      (∀ a b, MixedTotal (ops.construct a b)))
      ["real"] state
      (muladdRealRealComplexRecursive
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MixedWorld E State Nat Result) Option) (ε := E))
        observed self x y z queries (MixedStart state 0))

/-- The full recursive method retains its source opening queries, first-error
identity and state, and final constructor return, for every selected operation,
component accessor, dispatch classification and representation injection.
Finite other-method dispatch with total callees cannot introduce divergence.
Invariant: base/complex.jl:353; its finite body has a separate detailed audit. -/
def MixedMuladdComplexComplexRealRecursiveEffects : Prop :=
  ∀ (E State A B X Difference Negative Product R I Result : Type)
    (ops : MuladdComplexComplexRealOps (MixedM E State) A B X Difference Negative Product R I Result)
    (selfReal : SelfDispatch (A × B × Negative) (Complex A × Complex B × X) Result R)
    (selfImag : SelfDispatch (A × B × Product) (Complex A × Complex B × X) Result I)
    (partsA : ComponentOps (MixedM E State) A) (partsB : ComponentOps (MixedM E State) B)
    (z : Complex A) (w : Complex B) (x : X) (state : State),
    let queriesA := MixedRecursiveParts (Result := Result) partsA z "z.real" "z.imag" (some 0) (some 2)
    let queriesB := MixedRecursiveParts (Result := Result) partsB w "w.real" "w.imag" (some 1) (some 3)
    let observed : MuladdComplexComplexRealOps (MixedObservedM E State Nat Result) A B X Difference Negative Product R I Result :=
      { mulsub := fun a b c => MixedRecursiveCall "mulsub" (fun _ => none) (ops.mulsub a b c)
        negate := fun a => MixedRecursiveCall "negate" (fun _ => none) (ops.negate a)
        muladdReal := fun a b c => MixedRecursiveCall "muladdReal" (fun _ => none) (ops.muladdReal a b c)
        multiply := fun a b => MixedRecursiveCall "multiply" (fun _ => none) (ops.multiply a b)
        muladdImag := fun a b c => MixedRecursiveCall "muladdImag" (fun _ => none) (ops.muladdImag a b c)
        construct := fun a b => MixedRecursiveCall "construct" some (ops.construct a b) }
    MixedRecursiveAudit (MixedNoInherited selfReal ∧ MixedNoInherited selfImag ∧ MixedComponentsTotal partsA ∧ MixedComponentsTotal partsB ∧
      (∀ a b c, MixedTotal (ops.mulsub a b c)) ∧
      (∀ a, MixedTotal (ops.negate a)) ∧
      (∀ a b c, MixedTotal (ops.muladdReal a b c)) ∧
      (∀ a b, MixedTotal (ops.multiply a b)) ∧
      (∀ a b c, MixedTotal (ops.muladdImag a b c)) ∧
      (∀ a b, MixedTotal (ops.construct a b)))
      ["z.real", "w.real", "z.imag", "w.imag"] state
      (muladdComplexComplexRealRecursive
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MixedWorld E State Nat Result) Option) (ε := E))
        observed selfReal selfImag z w x queriesA queriesB (MixedStart state 0))

/-- The full recursive method retains its source opening queries, first-error
identity and state, and final constructor return, for every selected operation,
component accessor, dispatch classification and representation injection.
Finite other-method dispatch with total callees cannot introduce divergence.
Invariant: base/complex.jl:358; its finite body has a separate detailed audit. -/
def MixedDivideComplexRealRecursiveEffects : Prop :=
  ∀ (E State A Scalar Product Result : Type)
    (ops : ScaleRightOps (MixedM E State) A Scalar Product Result)
    (self : SelfDispatch (A × Scalar) (Complex A × Scalar) Result Product)
    (parts : ComponentOps (MixedM E State) A)
    (z : Complex A) (x : Scalar) (state : State),
    let queries := MixedRecursiveParts (Result := Result) parts z "real" "imag" (some 0) none
    let observed : ScaleRightOps (MixedObservedM E State Nat Result) A Scalar Product Result :=
      { operation := fun a b => MixedRecursiveCall "operation" (fun _ => none) (ops.operation a b)
        construct := fun a b => MixedRecursiveCall "construct" some (ops.construct a b) }
    MixedRecursiveAudit (MixedNoInherited self ∧ MixedComponentsTotal parts ∧
      (∀ a b, MixedTotal (ops.operation a b)) ∧
      (∀ a b, MixedTotal (ops.construct a b)))
      ["real"] state
      (divideComplexRealRecursive
        (monotoneBind := Lean.Order.instMonoBindExceptT
          (m := StateT (MixedWorld E State Nat Result) Option) (ε := E))
        observed self z x queries (MixedStart state 0))

def MixedAddBoolComplexRecursiveEffectsReasonable : Prop := MixedAddBoolComplexRecursiveEffects

theorem MixedAddBoolComplexRecursiveEffectsReasonable_weaken :
    MixedAddBoolComplexRecursiveEffects → MixedAddBoolComplexRecursiveEffectsReasonable := by
  intro h
  apply h

def MixedAddComplexBoolRecursiveEffectsReasonable : Prop := MixedAddComplexBoolRecursiveEffects

theorem MixedAddComplexBoolRecursiveEffectsReasonable_weaken :
    MixedAddComplexBoolRecursiveEffects → MixedAddComplexBoolRecursiveEffectsReasonable := by
  intro h
  apply h

def MixedSubtractBoolComplexRecursiveEffectsReasonable : Prop := MixedSubtractBoolComplexRecursiveEffects

theorem MixedSubtractBoolComplexRecursiveEffectsReasonable_weaken :
    MixedSubtractBoolComplexRecursiveEffects → MixedSubtractBoolComplexRecursiveEffectsReasonable := by
  intro h
  apply h

def MixedSubtractComplexBoolRecursiveEffectsReasonable : Prop := MixedSubtractComplexBoolRecursiveEffects

theorem MixedSubtractComplexBoolRecursiveEffectsReasonable_weaken :
    MixedSubtractComplexBoolRecursiveEffects → MixedSubtractComplexBoolRecursiveEffectsReasonable := by
  intro h
  apply h

def MixedMultiplyComplexBoolRecursiveEffectsReasonable : Prop := MixedMultiplyComplexBoolRecursiveEffects

theorem MixedMultiplyComplexBoolRecursiveEffectsReasonable_weaken :
    MixedMultiplyComplexBoolRecursiveEffects → MixedMultiplyComplexBoolRecursiveEffectsReasonable := by
  intro h
  apply h

def MixedAddRealComplexRecursiveEffectsReasonable : Prop := MixedAddRealComplexRecursiveEffects

theorem MixedAddRealComplexRecursiveEffectsReasonable_weaken :
    MixedAddRealComplexRecursiveEffects → MixedAddRealComplexRecursiveEffectsReasonable := by
  intro h
  apply h

def MixedSubtractRealComplexRecursiveEffectsReasonable : Prop := MixedSubtractRealComplexRecursiveEffects

theorem MixedSubtractRealComplexRecursiveEffectsReasonable_weaken :
    MixedSubtractRealComplexRecursiveEffects → MixedSubtractRealComplexRecursiveEffectsReasonable := by
  intro h
  apply h

def MixedSubtractComplexRealRecursiveEffectsReasonable : Prop := MixedSubtractComplexRealRecursiveEffects

theorem MixedSubtractComplexRealRecursiveEffectsReasonable_weaken :
    MixedSubtractComplexRealRecursiveEffects → MixedSubtractComplexRealRecursiveEffectsReasonable := by
  intro h
  apply h

def MixedMultiplyRealComplexRecursiveEffectsReasonable : Prop := MixedMultiplyRealComplexRecursiveEffects

theorem MixedMultiplyRealComplexRecursiveEffectsReasonable_weaken :
    MixedMultiplyRealComplexRecursiveEffects → MixedMultiplyRealComplexRecursiveEffectsReasonable := by
  intro h
  apply h

def MixedMuladdComplexRealRealRecursiveEffectsReasonable : Prop := MixedMuladdComplexRealRealRecursiveEffects

theorem MixedMuladdComplexRealRealRecursiveEffectsReasonable_weaken :
    MixedMuladdComplexRealRealRecursiveEffects → MixedMuladdComplexRealRealRecursiveEffectsReasonable := by
  intro h
  apply h

def MixedMuladdComplexRealComplexRecursiveEffectsReasonable : Prop := MixedMuladdComplexRealComplexRecursiveEffects

theorem MixedMuladdComplexRealComplexRecursiveEffectsReasonable_weaken :
    MixedMuladdComplexRealComplexRecursiveEffects → MixedMuladdComplexRealComplexRecursiveEffectsReasonable := by
  intro h
  apply h

def MixedMuladdRealRealComplexRecursiveEffectsReasonable : Prop := MixedMuladdRealRealComplexRecursiveEffects

theorem MixedMuladdRealRealComplexRecursiveEffectsReasonable_weaken :
    MixedMuladdRealRealComplexRecursiveEffects → MixedMuladdRealRealComplexRecursiveEffectsReasonable := by
  intro h
  apply h

def MixedMuladdComplexComplexRealRecursiveEffectsReasonable : Prop := MixedMuladdComplexComplexRealRecursiveEffects

theorem MixedMuladdComplexComplexRealRecursiveEffectsReasonable_weaken :
    MixedMuladdComplexComplexRealRecursiveEffects → MixedMuladdComplexComplexRealRecursiveEffectsReasonable := by
  intro h
  apply h

def MixedDivideComplexRealRecursiveEffectsReasonable : Prop := MixedDivideComplexRealRecursiveEffects

theorem MixedDivideComplexRealRecursiveEffectsReasonable_weaken :
    MixedDivideComplexRealRecursiveEffects → MixedDivideComplexRealRecursiveEffectsReasonable := by
  intro h
  apply h

end JuliaLean.Proofs.base.complex.Models2Group9
