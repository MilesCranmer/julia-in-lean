import JuliaLean.Proofs.base.complex.foundations
import JuliaLean.Proofs.base.complex.ieee.integer_arithmetic

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.Float JuliaLean.base.complex
open JuliaLean.base.complex.Models2Group9

/-!
Independent observations for the mixed real/complex methods.  Every selected
callee is arbitrary: it may change state, throw any represented exception,
return any value of its result carrier, or diverge.  Receipts record actual
calls, arguments and outcomes.  Their contracts concern order, forwarding,
error identity and state conservation, not a second execution of the body.
A body may diverge only if at least one of its selected callees is not total.
The totality clause is an observation invariant, never a callee-correctness
hypothesis or a restriction on the quantified operation records.
-/

abbrev MixedM (E State : Type) := ExceptT E (StateT State Option)

/-- Each receipt is an external observation, with an independently checked
argument predicate and an optional terminal returned value. -/
structure MixedReceipt (E State Result : Type) where
  label : String
  arguments : Prop
  before : State
  after : State
  failure : Option E
  returned : Option Result

structure MixedWorld (E State Cache Result : Type) where
  user : State
  cache : Cache
  history : List (MixedReceipt E State Result)

abbrev MixedObservedM (E State Cache Result : Type) :=
  MixedM E (MixedWorld E State Cache Result)

/-- Instrument a selected call without changing its user state, result,
exception, or divergence.  A successful result updates only the observer's
private cache, enabling subsequent data-dependency checks. -/
def MixedObserve {E State Cache Result A : Type}
    (label : Cache → String) (arguments : Cache → Prop)
    (update : Cache → A → Cache) (returned : A → Option Result)
    (action : MixedM E State A) : MixedObservedM E State Cache Result A :=
  fun world =>
    match action world.user with
    | none => none
    | some (outcome, after) =>
      let receipt : MixedReceipt E State Result :=
        { label := label world.cache, arguments := arguments world.cache
          before := world.user, after := after
          failure := match outcome with | .ok _ => none | .error error => some error
          returned := match outcome with | .ok value => returned value | .error _ => none }
      let cache := match outcome with
        | .ok value => update world.cache value
        | .error _ => world.cache
      some (outcome, { user := after, cache := cache, history := world.history ++ [receipt] })

def MixedStart {E State Cache Result : Type} (state : State) (cache : Cache) :
    MixedWorld E State Cache Result := ⟨state, cache, []⟩

/-- Totality of an arbitrary selected call in every possible user state. -/
def MixedTotal {E State A : Type} (action : MixedM E State A) : Prop :=
  ∀ state, ∃ result, action state = some result

/-- No state transition is inserted, discarded or reordered around selected
calls, including the mutation performed by the final failing call. -/
def MixedStateChain {E State Result : Type} (initial final : State) :
    List (MixedReceipt E State Result) → Prop
  | [] => final = initial
  | call :: rest => call.before = initial ∧ MixedStateChain call.after final rest

/-- An independent finite-call protocol: exact successful call counts/order,
argument forwarding, final result identity, first-error propagation, and state
continuity.  Divergence cannot be manufactured from total selected callees. -/
def MixedAudit {E State Cache Result : Type} (allTotal : Prop)
    (expected : List String) (initial : State)
    (observation : Option (Except E Result × MixedWorld E State Cache Result)) : Prop :=
  match observation with
  | none => ¬ allTotal
  | some (.ok value, world) =>
      world.history.map (fun call => call.label) = expected ∧
      (∀ call ∈ world.history, call.arguments ∧ call.failure = none) ∧
      MixedStateChain initial world.user world.history ∧
      ∃ earlier last, world.history = earlier ++ [last] ∧ last.returned = some value
  | some (.error error, world) =>
      (∃ suffix, world.history.map (fun call => call.label) ++ suffix = expected) ∧
      (∀ call ∈ world.history, call.arguments) ∧
      MixedStateChain initial world.user world.history ∧
      ∃ earlier last, world.history = earlier ++ [last] ∧
        (∀ call ∈ earlier, call.failure = none) ∧ last.failure = some error

/-- Protocol for one scalar call followed by a constructor, retaining the
original imaginary field.  The expected scalar argument order is explicit. -/
def MixedScalarLeftAudit {E State Scalar A R Result : Type}
    (body : ScalarLeftOps (MixedObservedM E State (Option R) Result) Scalar A R Result →
      Scalar → Complex A → MixedObservedM E State (Option R) Result Result)
    (ops : ScalarLeftOps (MixedM E State) Scalar A R Result)
    (x : Scalar) (z : Complex A) (state : State) : Prop :=
  let observed : ScalarLeftOps (MixedObservedM E State (Option R) Result) Scalar A R Result :=
    { operation := fun a b => MixedObserve (fun _ => "operation")
        (fun _ => a = x ∧ b = z.re) (fun _ value => some value) (fun _ => none)
        (ops.operation a b)
      construct := fun r i => MixedObserve (fun _ => "construct")
        (fun previous => previous = some r ∧ i = z.im) (fun previous _ => previous) some
        (ops.construct r i) }
  MixedAudit ((∀ a b, MixedTotal (ops.operation a b)) ∧
      (∀ r i, MixedTotal (ops.construct r i))) ["operation", "construct"] state
    (body observed x z (MixedStart state none))

/-- The right-operand variant checks the original coordinate before scalar. -/
def MixedScalarRightAudit {E State Scalar A R Result : Type}
    (body : ScalarRightOps (MixedObservedM E State (Option R) Result) A Scalar R Result →
      Complex A → Scalar → MixedObservedM E State (Option R) Result Result)
    (ops : ScalarRightOps (MixedM E State) A Scalar R Result)
    (z : Complex A) (x : Scalar) (state : State) : Prop :=
  let observed : ScalarRightOps (MixedObservedM E State (Option R) Result) A Scalar R Result :=
    { operation := fun a b => MixedObserve (fun _ => "operation")
        (fun _ => a = z.re ∧ b = x) (fun _ value => some value) (fun _ => none)
        (ops.operation a b)
      construct := fun r i => MixedObserve (fun _ => "construct")
        (fun previous => previous = some r ∧ i = z.im) (fun previous _ => previous) some
        (ops.construct r i) }
  MixedAudit ((∀ a b, MixedTotal (ops.operation a b)) ∧
      (∀ r i, MixedTotal (ops.construct r i))) ["operation", "construct"] state
    (body observed z x (MixedStart state none))

/-- The private cache distinguishes the first and second coordinate calls. -/
def MixedPairLabel {Product : Type} (cache : Option Product × Option Product) : String :=
  match cache.1 with | none => "real" | some _ => "imag"

def MixedPairSave {Product : Type} (cache : Option Product × Option Product)
    (value : Product) : Option Product × Option Product :=
  match cache.1 with | none => (some value, cache.2) | some _ => (cache.1, some value)

/-- Coordinate-wise scalar-left protocol, with a separate receipt for each
call even when their input or returned values coincide. -/
def MixedScaleLeftAudit {E State Scalar A Product Result : Type}
    (body : ScaleLeftOps (MixedObservedM E State (Option Product × Option Product) Result)
        Scalar A Product Result → Scalar → Complex A →
        MixedObservedM E State (Option Product × Option Product) Result Result)
    (ops : ScaleLeftOps (MixedM E State) Scalar A Product Result)
    (x : Scalar) (z : Complex A) (state : State) : Prop :=
  let observed : ScaleLeftOps (MixedObservedM E State (Option Product × Option Product) Result)
      Scalar A Product Result :=
    { operation := fun a b => MixedObserve MixedPairLabel
        (fun previous => a = x ∧ b = (match previous.1 with | none => z.re | some _ => z.im))
        MixedPairSave (fun _ => none) (ops.operation a b)
      construct := fun r i => MixedObserve (fun _ => "construct")
        (fun previous => previous.1 = some r ∧ previous.2 = some i)
        (fun previous _ => previous) some (ops.construct r i) }
  MixedAudit ((∀ a b, MixedTotal (ops.operation a b)) ∧
      (∀ r i, MixedTotal (ops.construct r i))) ["real", "imag", "construct"] state
    (body observed x z (MixedStart state (none, none)))

/-- Coordinate-wise scalar-right protocol, also used by complex/scalar
source division.  It does not presume multiplication commutes. -/
def MixedScaleRightAudit {E State Scalar A Product Result : Type}
    (body : ScaleRightOps (MixedObservedM E State (Option Product × Option Product) Result)
        A Scalar Product Result → Complex A → Scalar →
        MixedObservedM E State (Option Product × Option Product) Result Result)
    (ops : ScaleRightOps (MixedM E State) A Scalar Product Result)
    (z : Complex A) (x : Scalar) (state : State) : Prop :=
  let observed : ScaleRightOps (MixedObservedM E State (Option Product × Option Product) Result)
      A Scalar Product Result :=
    { operation := fun a b => MixedObserve MixedPairLabel
        (fun previous => a = (match previous.1 with | none => z.re | some _ => z.im) ∧ b = x)
        MixedPairSave (fun _ => none) (ops.operation a b)
      construct := fun r i => MixedObserve (fun _ => "construct")
        (fun previous => previous.1 = some r ∧ previous.2 = some i)
        (fun previous _ => previous) some (ops.construct r i) }
  MixedAudit ((∀ a b, MixedTotal (ops.operation a b)) ∧
      (∀ r i, MixedTotal (ops.construct r i))) ["real", "imag", "construct"] state
    (body observed z x (MixedStart state (none, none)))

/-- oftype receives the actual difference and the stored imaginary field;
negation receives the actual selected oftype result.  No law about oftype,
conversion, negation, or either possible result type is assumed. -/
def MixedRealSubtractAudit {E State Scalar A Difference Converted Negative Result : Type}
    (body : RealSubtractOps
        (MixedObservedM E State (Option Difference × Option Converted × Option Negative) Result)
        Scalar A Difference Converted Negative Result → Scalar → Complex A →
        MixedObservedM E State (Option Difference × Option Converted × Option Negative) Result Result)
    (ops : RealSubtractOps (MixedM E State) Scalar A Difference Converted Negative Result)
    (x : Scalar) (z : Complex A) (state : State) : Prop :=
  let observed : RealSubtractOps
      (MixedObservedM E State (Option Difference × Option Converted × Option Negative) Result)
      Scalar A Difference Converted Negative Result :=
    { subtract := fun a b => MixedObserve (fun _ => "subtract")
        (fun _ => a = x ∧ b = z.re) (fun previous value => (some value, previous.2))
        (fun _ => none) (ops.subtract a b)
      oftype := fun r i => MixedObserve (fun _ => "oftype")
        (fun previous => previous.1 = some r ∧ i = z.im)
        (fun previous value => (previous.1, some value, previous.2.2))
        (fun _ => none) (ops.oftype r i)
      negate := fun value => MixedObserve (fun _ => "negate")
        (fun previous => previous.2.1 = some value)
        (fun previous result => (previous.1, previous.2.1, some result))
        (fun _ => none) (ops.negate value)
      construct := fun r i => MixedObserve (fun _ => "construct")
        (fun previous => previous.1 = some r ∧ previous.2.2 = some i)
        (fun previous _ => previous) some (ops.construct r i) }
  MixedAudit ((∀ a b, MixedTotal (ops.subtract a b)) ∧
      (∀ a b, MixedTotal (ops.oftype a b)) ∧ (∀ a, MixedTotal (ops.negate a)) ∧
      (∀ r i, MixedTotal (ops.construct r i))) ["subtract", "oftype", "negate", "construct"] state
    (body observed x z (MixedStart state (none, none, none)))

/-- Component-query totality is part of the no-new-divergence observation,
not a correctness law or a restriction on any quantified operation record. -/
def MixedComponentsTotal {E State A : Type}
    (parts : ComponentOps (MixedM E State) A) : Prop :=
  (∀ value, MixedTotal (parts.real value)) ∧ (∀ value, MixedTotal (parts.imag value))

/-- Observe both selected component queries without replacing their effects
or returned runtime values by stored fields.  Each receipt checks the actual
receiver against the original source expression's receiver. -/
def MixedObservedComponents {E State A Cache Result : Type}
    (parts : ComponentOps (MixedM E State) A) (expected : Complex A)
    (realLabel imagLabel : Cache → String)
    (saveReal saveImag : Cache → A → Cache) :
    ComponentOps (MixedObservedM E State Cache Result) A where
  real := fun value => MixedObserve realLabel (fun _ => value = expected)
    saveReal (fun _ => none) (parts.real value)
  imag := fun value => MixedObserve imagLabel (fun _ => value = expected)
    saveImag (fun _ => none) (parts.imag value)

structure MixedScalarQueryCache (A R : Type) where
  real : Option A := none
  imag : Option A := none
  scalar : Option R := none

/-- One scalar-left operation is bracketed by source-ordered real/imaginary
queries, which may themselves mutate, throw, diverge or change runtime type. -/
def MixedScalarLeftPartsAudit {E State Scalar A R Result : Type}
    (body : ScalarLeftOps (MixedObservedM E State (MixedScalarQueryCache A R) Result)
        Scalar A R Result → Scalar → Complex A →
        ComponentOps (MixedObservedM E State (MixedScalarQueryCache A R) Result) A →
        MixedObservedM E State (MixedScalarQueryCache A R) Result Result)
    (ops : ScalarLeftOps (MixedM E State) Scalar A R Result)
    (parts : ComponentOps (MixedM E State) A)
    (x : Scalar) (z : Complex A) (state : State) : Prop :=
  let queries := MixedObservedComponents (Result := Result) parts z
    (fun _ => "real") (fun _ => "imag")
    (fun (cache : MixedScalarQueryCache A R) value => { cache with real := some value })
    (fun cache value => { cache with imag := some value })
  let observed : ScalarLeftOps
      (MixedObservedM E State (MixedScalarQueryCache A R) Result) Scalar A R Result :=
    { operation := fun a b => MixedObserve (fun _ => "operation")
        (fun cache => a = x ∧ cache.real = some b)
        (fun cache value => { cache with scalar := some value }) (fun _ => none)
        (ops.operation a b)
      construct := fun r i => MixedObserve (fun _ => "construct")
        (fun cache => cache.scalar = some r ∧ cache.imag = some i)
        (fun cache _ => cache) some (ops.construct r i) }
  MixedAudit (MixedComponentsTotal parts ∧
      (∀ a b, MixedTotal (ops.operation a b)) ∧ (∀ r i, MixedTotal (ops.construct r i)))
    ["real", "operation", "imag", "construct"] state
    (body observed x z queries (MixedStart state {}))

/-- The coordinate/scalar order is retained independently of query behavior. -/
def MixedScalarRightPartsAudit {E State Scalar A R Result : Type}
    (body : ScalarRightOps (MixedObservedM E State (MixedScalarQueryCache A R) Result)
        A Scalar R Result → Complex A → Scalar →
        ComponentOps (MixedObservedM E State (MixedScalarQueryCache A R) Result) A →
        MixedObservedM E State (MixedScalarQueryCache A R) Result Result)
    (ops : ScalarRightOps (MixedM E State) A Scalar R Result)
    (parts : ComponentOps (MixedM E State) A)
    (z : Complex A) (x : Scalar) (state : State) : Prop :=
  let queries := MixedObservedComponents (Result := Result) parts z
    (fun _ => "real") (fun _ => "imag")
    (fun (cache : MixedScalarQueryCache A R) value => { cache with real := some value })
    (fun cache value => { cache with imag := some value })
  let observed : ScalarRightOps
      (MixedObservedM E State (MixedScalarQueryCache A R) Result) A Scalar R Result :=
    { operation := fun a b => MixedObserve (fun _ => "operation")
        (fun cache => cache.real = some a ∧ b = x)
        (fun cache value => { cache with scalar := some value }) (fun _ => none)
        (ops.operation a b)
      construct := fun r i => MixedObserve (fun _ => "construct")
        (fun cache => cache.scalar = some r ∧ cache.imag = some i)
        (fun cache _ => cache) some (ops.construct r i) }
  MixedAudit (MixedComponentsTotal parts ∧
      (∀ a b, MixedTotal (ops.operation a b)) ∧ (∀ r i, MixedTotal (ops.construct r i)))
    ["real", "operation", "imag", "construct"] state
    (body observed z x queries (MixedStart state {}))

structure MixedCoordinateQueryCache (A R I : Type) where
  real : Option A := none
  imag : Option A := none
  first : Option R := none
  second : Option I := none

def MixedCoordinateOperationLabel {A Product : Type}
    (cache : MixedCoordinateQueryCache A Product Product) : String :=
  match cache.first with | none => "real-operation" | some _ => "imag-operation"

def MixedCoordinateOperationSave {A Product : Type}
    (cache : MixedCoordinateQueryCache A Product Product) (value : Product) :
    MixedCoordinateQueryCache A Product Product :=
  match cache.first with
  | none => { cache with first := some value }
  | some _ => { cache with second := some value }

/-- Both selected component queries remain at their separate literal call
sites, and each product receives the actual corresponding query result. -/
def MixedScaleLeftPartsAudit {E State Scalar A Product Result : Type}
    (body : ScaleLeftOps
        (MixedObservedM E State (MixedCoordinateQueryCache A Product Product) Result)
        Scalar A Product Result → Scalar → Complex A →
        ComponentOps (MixedObservedM E State (MixedCoordinateQueryCache A Product Product) Result) A →
        MixedObservedM E State (MixedCoordinateQueryCache A Product Product) Result Result)
    (ops : ScaleLeftOps (MixedM E State) Scalar A Product Result)
    (parts : ComponentOps (MixedM E State) A)
    (x : Scalar) (z : Complex A) (state : State) : Prop :=
  let queries := MixedObservedComponents (Result := Result) parts z
    (fun _ => "real-query") (fun _ => "imag-query")
    (fun (cache : MixedCoordinateQueryCache A Product Product) value => { cache with real := some value })
    (fun cache value => { cache with imag := some value })
  let observed : ScaleLeftOps
      (MixedObservedM E State (MixedCoordinateQueryCache A Product Product) Result)
      Scalar A Product Result :=
    { operation := fun a b => MixedObserve MixedCoordinateOperationLabel
        (fun cache => a = x ∧ (match cache.first with | none => cache.real | some _ => cache.imag) = some b)
        MixedCoordinateOperationSave (fun _ => none) (ops.operation a b)
      construct := fun r i => MixedObserve (fun _ => "construct")
        (fun cache => cache.first = some r ∧ cache.second = some i)
        (fun cache _ => cache) some (ops.construct r i) }
  MixedAudit (MixedComponentsTotal parts ∧
      (∀ a b, MixedTotal (ops.operation a b)) ∧ (∀ r i, MixedTotal (ops.construct r i)))
    ["real-query", "real-operation", "imag-query", "imag-operation", "construct"] state
    (body observed x z queries (MixedStart state {}))

/-- Scalar-right operations retain source argument order even if the selected
queries return unrelated runtime types in the universal value carrier. -/
def MixedScaleRightPartsAudit {E State Scalar A Product Result : Type}
    (body : ScaleRightOps
        (MixedObservedM E State (MixedCoordinateQueryCache A Product Product) Result)
        A Scalar Product Result → Complex A → Scalar →
        ComponentOps (MixedObservedM E State (MixedCoordinateQueryCache A Product Product) Result) A →
        MixedObservedM E State (MixedCoordinateQueryCache A Product Product) Result Result)
    (ops : ScaleRightOps (MixedM E State) A Scalar Product Result)
    (parts : ComponentOps (MixedM E State) A)
    (z : Complex A) (x : Scalar) (state : State) : Prop :=
  let queries := MixedObservedComponents (Result := Result) parts z
    (fun _ => "real-query") (fun _ => "imag-query")
    (fun (cache : MixedCoordinateQueryCache A Product Product) value => { cache with real := some value })
    (fun cache value => { cache with imag := some value })
  let observed : ScaleRightOps
      (MixedObservedM E State (MixedCoordinateQueryCache A Product Product) Result)
      A Scalar Product Result :=
    { operation := fun a b => MixedObserve MixedCoordinateOperationLabel
        (fun cache => (match cache.first with | none => cache.real | some _ => cache.imag) = some a ∧ b = x)
        MixedCoordinateOperationSave (fun _ => none) (ops.operation a b)
      construct := fun r i => MixedObserve (fun _ => "construct")
        (fun cache => cache.first = some r ∧ cache.second = some i)
        (fun cache _ => cache) some (ops.construct r i) }
  MixedAudit (MixedComponentsTotal parts ∧
      (∀ a b, MixedTotal (ops.operation a b)) ∧ (∀ r i, MixedTotal (ops.construct r i)))
    ["real-query", "real-operation", "imag-query", "imag-operation", "construct"] state
    (body observed z x queries (MixedStart state {}))

structure MixedSubtractQueryCache (A Difference Converted Negative : Type) where
  real : Option A := none
  imag : Option A := none
  difference : Option Difference := none
  converted : Option Converted := none
  negative : Option Negative := none

structure MixedTwoComplexQueryCache (A B Part : Type) where
  zr : Option A := none
  wr : Option B := none
  zi : Option A := none
  wi : Option B := none
  real : Option Part := none
  imag : Option Part := none

structure MixedMuladdQueryCache (A B Difference Negative Product R I : Type) where
  zr₁ : Option A := none
  wr₁ : Option B := none
  zi₁ : Option A := none
  wi₁ : Option B := none
  zr₂ : Option A := none
  wi₂ : Option B := none
  zi₂ : Option A := none
  wr₂ : Option B := none
  difference : Option Difference := none
  negative : Option Negative := none
  product : Option Product := none
  real : Option R := none
  imag : Option I := none

/-- Every selected component query and scalar/constructor call is observed
with its source receiver, operand order, actual result, mutation and exception.
Repeated or delayed getter effects cannot be replaced by stored-field access.
Invariant: base/complex.jl:318. -/
def MixedAddBoolComplexEffects : Prop :=
  ∀ (E State A R Result : Type)
    (ops : ScalarLeftOps (MixedM E State) Bool A R Result)
    (parts : ComponentOps (MixedM E State) A)
    (x : Bool) (z : Complex A) (state : State),
    MixedScalarLeftPartsAudit (fun selected x z queries => addBoolComplex selected x z queries) ops parts x z state


/-- Every selected component query and scalar/constructor call is observed
with its source receiver, operand order, actual result, mutation and exception.
Repeated or delayed getter effects cannot be replaced by stored-field access.
Invariant: base/complex.jl:319. -/
def MixedAddComplexBoolEffects : Prop :=
  ∀ (E State A R Result : Type)
    (ops : ScalarRightOps (MixedM E State) A Bool R Result)
    (parts : ComponentOps (MixedM E State) A)
    (x : Bool) (z : Complex A) (state : State),
    MixedScalarRightPartsAudit (fun selected z x queries => addComplexBool selected z x queries) ops parts z x state


/-- Every selected component query and scalar/constructor call is observed
with its source receiver, operand order, actual result, mutation and exception.
Repeated or delayed getter effects cannot be replaced by stored-field access.
Invariant: base/complex.jl:321. -/
def MixedSubtractComplexBoolEffects : Prop :=
  ∀ (E State A R Result : Type)
    (ops : ScalarRightOps (MixedM E State) A Bool R Result)
    (parts : ComponentOps (MixedM E State) A)
    (x : Bool) (z : Complex A) (state : State),
    MixedScalarRightPartsAudit (fun selected z x queries => subtractComplexBool selected z x queries) ops parts z x state


/-- Every selected component query and scalar/constructor call is observed
with its source receiver, operand order, actual result, mutation and exception.
Repeated or delayed getter effects cannot be replaced by stored-field access.
Invariant: base/complex.jl:323. -/
def MixedMultiplyComplexBoolEffects : Prop :=
  ∀ (E State A Product Result : Type)
    (ops : ScaleRightOps (MixedM E State) A Bool Product Result)
    (parts : ComponentOps (MixedM E State) A)
    (x : Bool) (z : Complex A) (state : State),
    MixedScaleRightPartsAudit (fun selected z x queries => multiplyComplexBool selected z x queries) ops parts z x state


/-- Exact effect/error/argument protocol over every selected callee and input.
Invariant: base/complex.jl:325.  Success retains the selected constructor's
actual return value, failure retains its state, and coordinate calls keep their
source operand order without commutativity assumptions. -/
def MixedAddRealComplexBoolEffects : Prop :=
  ∀ (E State Scalar R Result : Type)
    (ops : ScalarLeftOps (MixedM E State) Scalar Bool R Result)
    (x : Scalar) (z : Complex Bool) (state : State),
    MixedScalarLeftAudit addRealComplexBool ops x z state

/-- Exact effect/error/argument protocol over every selected callee and input.
Invariant: base/complex.jl:326.  Success retains the selected constructor's
actual return value, failure retains its state, and coordinate calls keep their
source operand order without commutativity assumptions. -/
def MixedAddComplexBoolRealEffects : Prop :=
  ∀ (E State Scalar R Result : Type)
    (ops : ScalarRightOps (MixedM E State) Bool Scalar R Result)
    (x : Scalar) (z : Complex Bool) (state : State),
    MixedScalarRightAudit addComplexBoolReal ops z x state

/-- Exact effect/error/argument protocol over every selected callee and input.
Invariant: base/complex.jl:332.  Success retains the selected constructor's
actual return value, failure retains its state, and coordinate calls keep their
source operand order without commutativity assumptions. -/
def MixedSubtractComplexBoolRealEffects : Prop :=
  ∀ (E State Scalar R Result : Type)
    (ops : ScalarRightOps (MixedM E State) Bool Scalar R Result)
    (x : Scalar) (z : Complex Bool) (state : State),
    MixedScalarRightAudit subtractComplexBoolReal ops z x state

/-- Exact effect/error/argument protocol over every selected callee and input.
Invariant: base/complex.jl:333.  Success retains the selected constructor's
actual return value, failure retains its state, and coordinate calls keep their
source operand order without commutativity assumptions. -/
def MixedMultiplyRealComplexBoolEffects : Prop :=
  ∀ (E State Scalar Product Result : Type)
    (ops : ScaleLeftOps (MixedM E State) Scalar Bool Product Result)
    (x : Scalar) (z : Complex Bool) (state : State),
    MixedScaleLeftAudit multiplyRealComplexBool ops x z state

/-- Exact effect/error/argument protocol over every selected callee and input.
Invariant: base/complex.jl:334.  Success retains the selected constructor's
actual return value, failure retains its state, and coordinate calls keep their
source operand order without commutativity assumptions. -/
def MixedMultiplyComplexBoolRealEffects : Prop :=
  ∀ (E State Scalar Product Result : Type)
    (ops : ScaleRightOps (MixedM E State) Bool Scalar Product Result)
    (x : Scalar) (z : Complex Bool) (state : State),
    MixedScaleRightAudit multiplyComplexBoolReal ops z x state

/-- Every selected component query and scalar/constructor call is observed
with its source receiver, operand order, actual result, mutation and exception.
Repeated or delayed getter effects cannot be replaced by stored-field access.
Invariant: base/complex.jl:337. -/
def MixedAddRealComplexEffects : Prop :=
  ∀ (E State Scalar A R Result : Type)
    (ops : ScalarLeftOps (MixedM E State) Scalar A R Result)
    (parts : ComponentOps (MixedM E State) A)
    (x : Scalar) (z : Complex A) (state : State),
    MixedScalarLeftPartsAudit (fun selected x z queries => addRealComplex selected x z queries) ops parts x z state


/-- Every selected component query and scalar/constructor call is observed
with its source receiver, operand order, actual result, mutation and exception.
Repeated or delayed getter effects cannot be replaced by stored-field access.
Invariant: base/complex.jl:338. -/
def MixedAddComplexRealEffects : Prop :=
  ∀ (E State Scalar A R Result : Type)
    (ops : ScalarLeftOps (MixedM E State) Scalar A R Result)
    (parts : ComponentOps (MixedM E State) A)
    (x : Scalar) (z : Complex A) (state : State),
    MixedScalarLeftPartsAudit (fun selected x z queries => addComplexReal selected z x queries) ops parts x z state


/-- Every selected component query and scalar/constructor call is observed
with its source receiver, operand order, actual result, mutation and exception.
Repeated or delayed getter effects cannot be replaced by stored-field access.
Invariant: base/complex.jl:344. -/
def MixedSubtractComplexRealEffects : Prop :=
  ∀ (E State Scalar A R Result : Type)
    (ops : ScalarRightOps (MixedM E State) A Scalar R Result)
    (parts : ComponentOps (MixedM E State) A)
    (x : Scalar) (z : Complex A) (state : State),
    MixedScalarRightPartsAudit (fun selected z x queries => subtractComplexReal selected z x queries) ops parts z x state


/-- Every selected component query and scalar/constructor call is observed
with its source receiver, operand order, actual result, mutation and exception.
Repeated or delayed getter effects cannot be replaced by stored-field access.
Invariant: base/complex.jl:345. -/
def MixedMultiplyRealComplexEffects : Prop :=
  ∀ (E State Scalar A Product Result : Type)
    (ops : ScaleLeftOps (MixedM E State) Scalar A Product Result)
    (parts : ComponentOps (MixedM E State) A)
    (x : Scalar) (z : Complex A) (state : State),
    MixedScaleLeftPartsAudit (fun selected x z queries => multiplyRealComplex selected x z queries) ops parts x z state


/-- Every selected component query and scalar/constructor call is observed
with its source receiver, operand order, actual result, mutation and exception.
Repeated or delayed getter effects cannot be replaced by stored-field access.
Invariant: base/complex.jl:346. -/
def MixedMultiplyComplexRealEffects : Prop :=
  ∀ (E State Scalar A Product Result : Type)
    (ops : ScaleLeftOps (MixedM E State) Scalar A Product Result)
    (parts : ComponentOps (MixedM E State) A)
    (x : Scalar) (z : Complex A) (state : State),
    MixedScaleLeftPartsAudit (fun selected x z queries => multiplyComplexReal selected z x queries) ops parts x z state


/-- Every selected component query and scalar/constructor call is observed
with its source receiver, operand order, actual result, mutation and exception.
Repeated or delayed getter effects cannot be replaced by stored-field access.
Invariant: base/complex.jl:358. -/
def MixedDivideComplexRealEffects : Prop :=
  ∀ (E State A Scalar Product Result : Type)
    (ops : ScaleRightOps (MixedM E State) A Scalar Product Result)
    (parts : ComponentOps (MixedM E State) A)
    (x : Scalar) (z : Complex A) (state : State),
    MixedScaleRightPartsAudit (fun selected z x queries => divideComplexReal selected z x queries) ops parts z x state


/-- The real difference is evaluated before oftype, negation, and construction;
all arguments, type-changing results, errors, state and call counts are observed.
Invariant: base/complex.jl:327-331; selected oftype is not presumed lawful. -/
def MixedSubtractRealComplexBoolEffects : Prop :=
  ∀ (E State Scalar Difference Converted Negative Result : Type)
    (ops : RealSubtractOps (MixedM E State) Scalar Bool Difference Converted Negative Result)
    (x : Scalar) (z : Complex Bool) (state : State),
    MixedRealSubtractAudit subtractRealComplexBool ops x z state

/-- Real-minus-complex checks every selected query, arithmetic, oftype and
constructor call, including the difference-dependent conversion and delayed
imaginary query.  No getter or callee law is assumed.
Invariant: base/complex.jl:339-343. -/
def MixedSubtractRealComplexEffects : Prop :=
  ∀ (E State Scalar A Difference Converted Negative Result : Type)
    (ops : RealSubtractOps (MixedM E State) Scalar A Difference Converted Negative Result)
    (parts : ComponentOps (MixedM E State) A)
    (x : Scalar) (z : Complex A) (state : State),
    let queries := MixedObservedComponents (Result := Result) parts z
      (fun _ => "real") (fun _ => "imag")
      (fun (cache : MixedSubtractQueryCache A Difference Converted Negative) value =>
        { cache with real := some value })
      (fun cache value => { cache with imag := some value })
    let observed : RealSubtractOps
        (MixedObservedM E State (MixedSubtractQueryCache A Difference Converted Negative) Result)
        Scalar A Difference Converted Negative Result :=
      { subtract := fun a b => MixedObserve (fun _ => "subtract")
          (fun cache => a = x ∧ cache.real = some b)
          (fun cache value => { cache with difference := some value })
          (fun _ => none) (ops.subtract a b)
        oftype := fun r i => MixedObserve (fun _ => "oftype")
          (fun cache => cache.difference = some r ∧ cache.imag = some i)
          (fun cache value => { cache with converted := some value })
          (fun _ => none) (ops.oftype r i)
        negate := fun value => MixedObserve (fun _ => "negate")
          (fun cache => cache.converted = some value)
          (fun cache result => { cache with negative := some result })
          (fun _ => none) (ops.negate value)
        construct := fun r i => MixedObserve (fun _ => "construct")
          (fun cache => cache.difference = some r ∧ cache.negative = some i)
          (fun cache _ => cache) some (ops.construct r i) }
    MixedAudit (MixedComponentsTotal parts ∧
        (∀ a b, MixedTotal (ops.subtract a b)) ∧ (∀ a b, MixedTotal (ops.oftype a b)) ∧
        (∀ a, MixedTotal (ops.negate a)) ∧ (∀ r i, MixedTotal (ops.construct r i)))
      ["real", "subtract", "imag", "oftype", "negate", "construct"] state
      (subtractRealComplex observed x z queries (MixedStart state {}))


/-- Boolean-minus-complex retains selected real/imaginary dispatch at the
literal source sites, with subtraction before the imaginary query and negation.
Invariant: base/complex.jl:320. -/
def MixedSubtractBoolComplexEffects : Prop :=
  ∀ (E State A R I Result : Type) (ops : BoolSubtractOps (MixedM E State) A R I Result)
    (parts : ComponentOps (MixedM E State) A)
    (x : Bool) (z : Complex A) (state : State),
    let queries := MixedObservedComponents (Result := Result) parts z
      (fun _ => "real") (fun _ => "imag")
      (fun (cache : MixedCoordinateQueryCache A R I) value => { cache with real := some value })
      (fun cache value => { cache with imag := some value })
    let observed : BoolSubtractOps
        (MixedObservedM E State (MixedCoordinateQueryCache A R I) Result) A R I Result :=
      { subtract := fun a b => MixedObserve (fun _ => "subtract")
          (fun cache => a = x ∧ cache.real = some b)
          (fun cache value => { cache with first := some value })
          (fun _ => none) (ops.subtract a b)
        negate := fun value => MixedObserve (fun _ => "negate")
          (fun cache => cache.imag = some value)
          (fun cache result => { cache with second := some result })
          (fun _ => none) (ops.negate value)
        construct := fun r i => MixedObserve (fun _ => "construct")
          (fun cache => cache.first = some r ∧ cache.second = some i)
          (fun cache _ => cache) some (ops.construct r i) }
    MixedAudit (MixedComponentsTotal parts ∧
        (∀ a b, MixedTotal (ops.subtract a b)) ∧ (∀ a, MixedTotal (ops.negate a)) ∧
        (∀ r i, MixedTotal (ops.construct r i)))
      ["real", "subtract", "imag", "negate", "construct"] state
      (subtractBoolComplex observed x z queries (MixedStart state {}))


/-- Reuse of the installed complete forwarding body: exactly one call with
complex first, scalar second and original addend third.  The result and state
are returned unchanged, including any callee exception or divergence.
Invariant: base/complex.jl:348. -/
def MixedMuladdForwardingEffects : Prop :=
  ∀ (E State Scalar A Y Result : Type)
    (callee : Complex A → Scalar → Y → MixedM E State Result)
    (x : Scalar) (z : Complex A) (y : Y) (state : State),
    let observed := fun (a : Complex A) (b : Scalar) (c : Y) =>
      MixedObserve (E := E) (State := State) (Cache := Unit) (Result := Result)
        (fun _ => "muladd") (fun _ => a = z ∧ b = x ∧ c = y)
        (fun cache _ => cache) some (callee a b c)
    MixedAudit (∀ a b c, MixedTotal (callee a b c)) ["muladd"] state
      (muladd_Real_Complex_Union observed x z y (MixedStart state ()))

/-- The selected real query and muladd finish before the selected imaginary
query and multiplication, retaining their distinct actual results and effects.
Invariant: base/complex.jl:349. -/
def MixedMuladdComplexRealRealEffects : Prop :=
  ∀ (E State A X Y R I Result : Type)
    (ops : MuladdComplexRealRealOps (MixedM E State) A X Y R I Result)
    (parts : ComponentOps (MixedM E State) A)
    (z : Complex A) (x : X) (y : Y) (state : State),
    let queries := MixedObservedComponents (Result := Result) parts z
      (fun _ => "real") (fun _ => "imag")
      (fun (cache : MixedCoordinateQueryCache A R I) value => { cache with real := some value })
      (fun cache value => { cache with imag := some value })
    let observed : MuladdComplexRealRealOps
        (MixedObservedM E State (MixedCoordinateQueryCache A R I) Result) A X Y R I Result :=
      { muladd := fun a b c => MixedObserve (fun _ => "muladd")
          (fun cache => cache.real = some a ∧ b = x ∧ c = y)
          (fun cache value => { cache with first := some value })
          (fun _ => none) (ops.muladd a b c)
        multiply := fun a b => MixedObserve (fun _ => "multiply")
          (fun cache => cache.imag = some a ∧ b = x)
          (fun cache value => { cache with second := some value })
          (fun _ => none) (ops.multiply a b)
        construct := fun r i => MixedObserve (fun _ => "construct")
          (fun cache => cache.first = some r ∧ cache.second = some i)
          (fun cache _ => cache) some (ops.construct r i) }
    MixedAudit (MixedComponentsTotal parts ∧
        (∀ a b c, MixedTotal (ops.muladd a b c)) ∧
        (∀ a b, MixedTotal (ops.multiply a b)) ∧ (∀ r i, MixedTotal (ops.construct r i)))
      ["real", "muladd", "imag", "multiply", "construct"] state
      (muladdComplexRealReal observed z x y queries (MixedStart state {}))


/-- Each coordinate uses two selected getter results from their literal
left-to-right source calls; the imaginary pair is queried only after the real
muladd returns.  All types, state changes, failures and divergence are included.
Invariant: base/complex.jl:350-351. -/
def MixedMuladdComplexRealComplexEffects : Prop :=
  ∀ (E State A X B Part Result : Type)
    (ops : MuladdComplexRealComplexOps (MixedM E State) A X B Part Result)
    (partsA : ComponentOps (MixedM E State) A) (partsB : ComponentOps (MixedM E State) B)
    (z : Complex A) (x : X) (w : Complex B) (state : State),
    let queriesA := MixedObservedComponents (Result := Result) partsA z
      (fun _ => "z.real") (fun _ => "z.imag")
      (fun (cache : MixedTwoComplexQueryCache A B Part) value => { cache with zr := some value })
      (fun cache value => { cache with zi := some value })
    let queriesB := MixedObservedComponents (Result := Result) partsB w
      (fun _ => "w.real") (fun _ => "w.imag")
      (fun (cache : MixedTwoComplexQueryCache A B Part) value => { cache with wr := some value })
      (fun cache value => { cache with wi := some value })
    let observed : MuladdComplexRealComplexOps
        (MixedObservedM E State (MixedTwoComplexQueryCache A B Part) Result) A X B Part Result :=
      { muladd := fun a b c => MixedObserve
          (fun cache => match cache.real with | none => "real-muladd" | some _ => "imag-muladd")
          (fun cache => b = x ∧ match cache.real with
            | none => cache.zr = some a ∧ cache.wr = some c
            | some _ => cache.zi = some a ∧ cache.wi = some c)
          (fun cache value => match cache.real with
            | none => { cache with real := some value }
            | some _ => { cache with imag := some value })
          (fun _ => none) (ops.muladd a b c)
        construct := fun r i => MixedObserve (fun _ => "construct")
          (fun cache => cache.real = some r ∧ cache.imag = some i)
          (fun cache _ => cache) some (ops.construct r i) }
    MixedAudit (MixedComponentsTotal partsA ∧ MixedComponentsTotal partsB ∧
        (∀ a b c, MixedTotal (ops.muladd a b c)) ∧ (∀ r i, MixedTotal (ops.construct r i)))
      ["z.real", "w.real", "real-muladd", "z.imag", "w.imag", "imag-muladd", "construct"] state
      (muladdComplexRealComplex observed z x w queriesA queriesB (MixedStart state {}))


/-- The scalar muladd consumes the actual selected real result, while the
later imaginary query supplies the constructor's imaginary argument unchanged.
Invariant: base/complex.jl:352. -/
def MixedMuladdRealRealComplexEffects : Prop :=
  ∀ (E State X Y A R Result : Type)
    (ops : MuladdRealRealComplexOps (MixedM E State) X Y A R Result)
    (parts : ComponentOps (MixedM E State) A)
    (x : X) (y : Y) (z : Complex A) (state : State),
    let queries := MixedObservedComponents (Result := Result) parts z
      (fun _ => "real") (fun _ => "imag")
      (fun (cache : MixedScalarQueryCache A R) value => { cache with real := some value })
      (fun cache value => { cache with imag := some value })
    let observed : MuladdRealRealComplexOps
        (MixedObservedM E State (MixedScalarQueryCache A R) Result) X Y A R Result :=
      { muladd := fun a b c => MixedObserve (fun _ => "muladd")
          (fun cache => a = x ∧ b = y ∧ cache.real = some c)
          (fun cache value => { cache with scalar := some value })
          (fun _ => none) (ops.muladd a b c)
        construct := fun r i => MixedObserve (fun _ => "construct")
          (fun cache => cache.scalar = some r ∧ cache.imag = some i)
          (fun cache _ => cache) some (ops.construct r i) }
    MixedAudit (MixedComponentsTotal parts ∧
        (∀ a b c, MixedTotal (ops.muladd a b c)) ∧ (∀ r i, MixedTotal (ops.construct r i)))
      ["real", "muladd", "imag", "construct"] state
      (muladdRealRealComplex observed x y z queries (MixedStart state {}))


/-- All eight component queries execute at their separate literal call sites.
Each repeated query may return a different value or change state.  The audit
checks their order and exact causal use in the two muladds, cross-term and final
constructor, with no getter or arithmetic correctness law.
Invariant: base/complex.jl:353-355. -/
def MixedMuladdComplexComplexRealEffects : Prop :=
  ∀ (E State A B X Difference Negative Product R I Result : Type)
    (ops : MuladdComplexComplexRealOps (MixedM E State)
      A B X Difference Negative Product R I Result)
    (partsA : ComponentOps (MixedM E State) A) (partsB : ComponentOps (MixedM E State) B)
    (z : Complex A) (w : Complex B) (x : X) (state : State),
    let queriesA := MixedObservedComponents (Result := Result) partsA z
      (fun cache => match cache.real with | none => "z.real1" | some _ => "z.real2")
      (fun cache => match cache.real with | none => "z.imag1" | some _ => "z.imag2")
      (fun (cache : MixedMuladdQueryCache A B Difference Negative Product R I) value =>
        match cache.real with
        | none => { cache with zr₁ := some value }
        | some _ => { cache with zr₂ := some value })
      (fun cache value => match cache.real with
        | none => { cache with zi₁ := some value }
        | some _ => { cache with zi₂ := some value })
    let queriesB := MixedObservedComponents (Result := Result) partsB w
      (fun cache => match cache.real with | none => "w.real1" | some _ => "w.real2")
      (fun cache => match cache.real with | none => "w.imag1" | some _ => "w.imag2")
      (fun (cache : MixedMuladdQueryCache A B Difference Negative Product R I) value =>
        match cache.real with
        | none => { cache with wr₁ := some value }
        | some _ => { cache with wr₂ := some value })
      (fun cache value => match cache.real with
        | none => { cache with wi₁ := some value }
        | some _ => { cache with wi₂ := some value })
    let observed : MuladdComplexComplexRealOps
        (MixedObservedM E State (MixedMuladdQueryCache A B Difference Negative Product R I) Result)
        A B X Difference Negative Product R I Result :=
      { mulsub := fun a b c => MixedObserve (fun _ => "mulsub")
          (fun cache => cache.zi₁ = some a ∧ cache.wi₁ = some b ∧ c = x)
          (fun cache value => { cache with difference := some value })
          (fun _ => none) (ops.mulsub a b c)
        negate := fun value => MixedObserve (fun _ => "negate")
          (fun cache => cache.difference = some value)
          (fun cache result => { cache with negative := some result })
          (fun _ => none) (ops.negate value)
        muladdReal := fun a b c => MixedObserve (fun _ => "muladd-real")
          (fun cache => cache.zr₁ = some a ∧ cache.wr₁ = some b ∧ cache.negative = some c)
          (fun cache value => { cache with real := some value })
          (fun _ => none) (ops.muladdReal a b c)
        multiply := fun a b => MixedObserve (fun _ => "multiply")
          (fun cache => cache.zi₂ = some a ∧ cache.wr₂ = some b)
          (fun cache value => { cache with product := some value })
          (fun _ => none) (ops.multiply a b)
        muladdImag := fun a b c => MixedObserve (fun _ => "muladd-imag")
          (fun cache => cache.zr₂ = some a ∧ cache.wi₂ = some b ∧ cache.product = some c)
          (fun cache value => { cache with imag := some value })
          (fun _ => none) (ops.muladdImag a b c)
        construct := fun r i => MixedObserve (fun _ => "construct")
          (fun cache => cache.real = some r ∧ cache.imag = some i)
          (fun cache _ => cache) some (ops.construct r i) }
    MixedAudit (MixedComponentsTotal partsA ∧ MixedComponentsTotal partsB ∧
        (∀ a b c, MixedTotal (ops.mulsub a b c)) ∧ (∀ a, MixedTotal (ops.negate a)) ∧
        (∀ a b c, MixedTotal (ops.muladdReal a b c)) ∧
        (∀ a b, MixedTotal (ops.multiply a b)) ∧
        (∀ a b c, MixedTotal (ops.muladdImag a b c)) ∧
        (∀ r i, MixedTotal (ops.construct r i)))
      ["z.real1", "w.real1", "z.imag1", "w.imag1", "mulsub", "negate", "muladd-real",
       "z.real2", "w.imag2", "z.imag2", "w.real2", "multiply", "muladd-imag", "construct"] state
      (muladdComplexComplexReal observed z w x queriesA queriesB (MixedStart state {}))


/-- Promotion is the first selected call, only z is passed to its returned
callable, and the final multiplication uses original a.  Intermediate targets
and values may have arbitrary distinct types; effects and exceptions are retained.
Invariant: base/complex.jl:357. -/
def MixedDivideRealComplexEffects : Prop :=
  ∀ (E State Scalar A RealType ComplexType Target Converted Inverse Result : Type)
    (ops : DivideRealComplexOps (MixedM E State)
      Scalar A RealType ComplexType Target Converted Inverse Result)
    (rType : RealType) (sType : ComplexType) (a : Scalar) (z : Complex A) (state : State),
    let observed : DivideRealComplexOps
        (MixedObservedM E State (Option Target × Option Converted × Option Inverse) Result)
        Scalar A RealType ComplexType Target Converted Inverse Result :=
      { promoteType := fun r s => MixedObserve (fun _ => "promote-type")
          (fun _ => r = rType ∧ s = sType)
          (fun cache value => (some value, cache.2)) (fun _ => none) (ops.promoteType r s)
        construct := fun target value => MixedObserve (fun _ => "convert")
          (fun cache => cache.1 = some target ∧ value = z)
          (fun cache result => (cache.1, some result, cache.2.2))
          (fun _ => none) (ops.construct target value)
        inverse := fun value => MixedObserve (fun _ => "inverse")
          (fun cache => cache.2.1 = some value)
          (fun cache result => (cache.1, cache.2.1, some result))
          (fun _ => none) (ops.inverse value)
        multiply := fun scalar inverse => MixedObserve (fun _ => "multiply")
          (fun cache => scalar = a ∧ cache.2.2 = some inverse)
          (fun cache _ => cache) some (ops.multiply scalar inverse) }
    MixedAudit ((∀ r s, MixedTotal (ops.promoteType r s)) ∧
        (∀ target value, MixedTotal (ops.construct target value)) ∧
        (∀ value, MixedTotal (ops.inverse value)) ∧
        (∀ scalar inverse, MixedTotal (ops.multiply scalar inverse)))
      ["promote-type", "convert", "inverse", "multiply"] state
      (divideRealComplex observed rType sType a z (MixedStart state (none, none, none)))


/-- Independent mathematical residue specification for machine arithmetic:
the stored coordinate lies in the native type's range and represents the
unbounded mathematical coordinate modulo 2^bits.  No wrapping implementation
is used in this specification. -/
def MixedIntegerCoordinate (t : IntTy) (expected actual : Int) : Prop :=
  t.min ≤ actual ∧ actual ≤ t.max ∧ (actual - expected) % (2 : Int) ^ t.bits = 0

def MixedIntegerCoordinates (t s : IntTy) (real imag : Int)
    (outcome : Jl (Complex (JInt s))) : Prop :=
  match outcome with
  | .ok value => MixedIntegerCoordinate t real value.re.val ∧
      MixedIntegerCoordinate t imag value.im.val
  | .error _ => False

/-- All represented machine-integer widths and values, including overflow:
scalar addition/subtraction affect the prescribed coordinates; multiplication
scales both coordinates.  Uses installed native scalar and constructor callees.
Documentation: base/complex.jl:318-346; manual/integers-and-floating-point-numbers.md,
"Overflow behavior"; manual/complex-and-rational-numbers.md. -/
def MixedNativeIntegerArithmetic : Prop :=
  (∀ (t : IntTy) (b : Bool) (z : Complex (JInt t)),
    let addLeft : ScalarLeftOps Jl Bool (JInt t) (JInt t)
        (Complex (JInt (IntTy.promote t t))) :=
      { operation := fun x y => .ok (add_Bool_JInt x y)
        construct := JuliaLean.base.complex.Models1Group19.complexIntPair }
    let addRight : ScalarRightOps Jl (JInt t) Bool (JInt t)
        (Complex (JInt (IntTy.promote t t))) :=
      { operation := fun x y => .ok (add_JInt_Bool x y)
        construct := JuliaLean.base.complex.Models1Group19.complexIntPair }
    let subLeft : BoolSubtractOps Jl (JInt t) (JInt t) (JInt t)
        (Complex (JInt (IntTy.promote t t))) :=
      { subtract := fun x y => .ok (sub_Bool_JInt x y)
        negate := fun x => .ok (neg_JInt x)
        construct := JuliaLean.base.complex.Models1Group19.complexIntPair }
    let subRight : ScalarRightOps Jl (JInt t) Bool (JInt t)
        (Complex (JInt (IntTy.promote t t))) :=
      { operation := fun x y => .ok (sub_JInt_Bool x y)
        construct := JuliaLean.base.complex.Models1Group19.complexIntPair }
    let scale : ScaleRightOps Jl (JInt t) Bool (JInt t)
        (Complex (JInt (IntTy.promote t t))) :=
      { operation := fun x y => .ok (mul_JInt_Bool x y)
        construct := JuliaLean.base.complex.Models1Group19.complexIntPair }
    let bit : Int := if b then 1 else 0
    MixedIntegerCoordinates t (IntTy.promote t t) (bit + z.re.val) z.im.val
      (addBoolComplex addLeft b z) ∧
    MixedIntegerCoordinates t (IntTy.promote t t) (z.re.val + bit) z.im.val
      (addComplexBool addRight z b) ∧
    MixedIntegerCoordinates t (IntTy.promote t t) (bit - z.re.val) (-z.im.val)
      (subtractBoolComplex subLeft b z) ∧
    MixedIntegerCoordinates t (IntTy.promote t t) (z.re.val - bit) z.im.val
      (subtractComplexBool subRight z b) ∧
    MixedIntegerCoordinates t (IntTy.promote t t) (z.re.val * bit) (z.im.val * bit)
      (multiplyComplexBool scale z b)) ∧
  (∀ (t : IntTy) (x : JInt t) (z : Complex (JInt t)),
    let addOps : ScalarLeftOps Jl (JInt t) (JInt t) (JInt t)
        (Complex (JInt (IntTy.promote t t))) :=
      { operation := fun a b => .ok (add_JInt a b)
        construct := JuliaLean.base.complex.Models1Group19.complexIntPair }
    let subLeft : RealSubtractOps Jl (JInt t) (JInt t) (JInt t) (JInt t) (JInt t)
        (Complex (JInt (IntTy.promote t t))) :=
      { subtract := fun a b => .ok (sub_JInt a b)
        oftype := fun a b => .ok (oftype_JInt a b)
        negate := fun a => .ok (neg_JInt a)
        construct := JuliaLean.base.complex.Models1Group19.complexIntPair }
    let subRight : ScalarRightOps Jl (JInt t) (JInt t) (JInt t)
        (Complex (JInt (IntTy.promote t t))) :=
      { operation := fun a b => .ok (sub_JInt a b)
        construct := JuliaLean.base.complex.Models1Group19.complexIntPair }
    let scale : ScaleLeftOps Jl (JInt t) (JInt t) (JInt t)
        (Complex (JInt (IntTy.promote t t))) :=
      { operation := fun a b => .ok (mul_JInt a b)
        construct := JuliaLean.base.complex.Models1Group19.complexIntPair }
    MixedIntegerCoordinates t (IntTy.promote t t) (x.val + z.re.val) z.im.val
      (addRealComplex addOps x z) ∧
    MixedIntegerCoordinates t (IntTy.promote t t) (x.val + z.re.val) z.im.val
      (addComplexReal addOps z x) ∧
    MixedIntegerCoordinates t (IntTy.promote t t) (x.val - z.re.val) (-z.im.val)
      (subtractRealComplex subLeft x z) ∧
    MixedIntegerCoordinates t (IntTy.promote t t) (z.re.val - x.val) z.im.val
      (subtractComplexReal subRight z x) ∧
    MixedIntegerCoordinates t (IntTy.promote t t) (x.val * z.re.val) (x.val * z.im.val)
      (multiplyRealComplex scale x z) ∧
    MixedIntegerCoordinates t (IntTy.promote t t) (x.val * z.re.val) (x.val * z.im.val)
      (multiplyComplexReal scale z x))

/-- Concrete native muladd instantiation for a real final argument. -/
def MixedIntegerMuladdRealOps (t : IntTy) :
    MuladdComplexRealRealOps Jl (JInt t) (JInt t) (JInt t) (JInt t) (JInt t)
      (Complex (JInt (IntTy.promote t t))) where
  muladd := fun a b c => .ok (muladd_JInt a b c)
  multiply := fun a b => .ok (mul_JInt a b)
  construct := JuliaLean.base.complex.Models1Group19.complexIntPair

/-- Concrete native muladd instantiation for a complex final argument. -/
def MixedIntegerMuladdComplexOps (t : IntTy) :
    MuladdComplexRealComplexOps Jl (JInt t) (JInt t) (JInt t) (JInt t)
      (Complex (JInt (IntTy.promote t t))) where
  muladd := fun a b c => .ok (muladd_JInt a b c)
  construct := JuliaLean.base.complex.Models1Group19.complexIntPair

/-- Every native width/value is included.  Complex muladd agrees with the
Gaussian-integer product and sum modulo native arithmetic width, including all
intermediate overflows.  The forwarding method covers both real/complex addends.
Documentation: base/complex.jl:348-355; manual/complex-and-rational-numbers.md;
manual/integers-and-floating-point-numbers.md, "Overflow behavior". -/
def MixedNativeIntegerMuladd : Prop :=
  (∀ (t : IntTy) (z w : Complex (JInt t)) (x y : JInt t),
    let realOps := MixedIntegerMuladdRealOps t
    let complexOps := MixedIntegerMuladdComplexOps t
    let rrOps : MuladdRealRealComplexOps Jl (JInt t) (JInt t) (JInt t) (JInt t)
        (Complex (JInt (IntTy.promote t t))) :=
      { muladd := fun a b c => .ok (muladd_JInt a b c)
        construct := JuliaLean.base.complex.Models1Group19.complexIntPair }
    let ccOps : MuladdComplexComplexRealOps Jl
        (JInt t) (JInt t) (JInt t) (JInt t) (JInt t) (JInt t) (JInt t) (JInt t)
        (Complex (JInt (IntTy.promote t t))) :=
      { mulsub := fun a b c => .ok (JuliaLean.base.complex.Models1Group19.mulsubInt a b c)
        negate := fun a => .ok (neg_JInt a)
        muladdReal := fun a b c => .ok (muladd_JInt a b c)
        multiply := fun a b => .ok (mul_JInt a b)
        muladdImag := fun a b c => .ok (muladd_JInt a b c)
        construct := JuliaLean.base.complex.Models1Group19.complexIntPair }
    MixedIntegerCoordinates t (IntTy.promote t t) (z.re.val * x.val + y.val) (z.im.val * x.val)
      (muladdComplexRealReal realOps z x y) ∧
    MixedIntegerCoordinates t (IntTy.promote t t) (z.re.val * x.val + w.re.val)
      (z.im.val * x.val + w.im.val) (muladdComplexRealComplex complexOps z x w) ∧
    MixedIntegerCoordinates t (IntTy.promote t t) (x.val * y.val + z.re.val) z.im.val
      (muladdRealRealComplex rrOps x y z) ∧
    MixedIntegerCoordinates t (IntTy.promote t t)
      (z.re.val * w.re.val - z.im.val * w.im.val + x.val)
      (z.re.val * w.im.val + z.im.val * w.re.val) (muladdComplexComplexReal ccOps z w x)) ∧
  (∀ (t : IntTy) (x : JInt t) (z : Complex (JInt t))
      (y : RealOrComplex (JInt t) (Complex (JInt t))),
    let result := muladd_Real_Complex_Union
      (fun value scalar addend => match addend with
        | .real a => muladdComplexRealReal (MixedIntegerMuladdRealOps t) value scalar a
        | .complex w => muladdComplexRealComplex (MixedIntegerMuladdComplexOps t) value scalar w)
      x z y
    let addend : Int × Int := match y with
      | .real a => (a.val, 0)
      | .complex w => (w.re.val, w.im.val)
    MixedIntegerCoordinates t (IntTy.promote t t)
      (x.val * z.re.val + addend.1) (x.val * z.im.val + addend.2) result)

/-- Float64 Bool multiplication preserves all bits for true; false produces
a signed zero whose sign matches the original Float64, including infinite and
NaN inputs.  This specification does not call multiplication or copysign.
Documentation: base/bool.jl:161-165; base/complex.jl:323,333-334. -/
def MixedBoolFloatObservation (b : Bool) (original result : F64) : Prop :=
  if b then result = original
  else F64.iszero result = true ∧ F64.signbit result = F64.signbit original

/-- Strong-zero multiplication is preserved by the public mixed wrappers;
all Float64 bit patterns and both Boolean choices/components are included. -/
def MixedNativeBoolFloatMultiplication : Prop :=
  (∀ (b : Bool) (z : ComplexF64),
    let ops : ScaleRightOps Jl F64 Bool F64 ComplexF64 :=
      { operation := fun a c => .ok (Fl64.mulBoolRight a c)
        construct := JuliaLean.base.complex.Models1Group19.complexF64Pair }
    match multiplyComplexBool ops z b with
    | .ok value => MixedBoolFloatObservation b z.re value.re ∧
        MixedBoolFloatObservation b z.im value.im
    | .error _ => False) ∧
  (∀ (x : F64) (z : Complex Bool),
    let leftOps : ScaleLeftOps Jl F64 Bool F64 ComplexF64 :=
      { operation := fun a b => .ok (Fl64.mulBoolRight a b)
        construct := JuliaLean.base.complex.Models1Group19.complexF64Pair }
    let rightOps : ScaleRightOps Jl Bool F64 F64 ComplexF64 :=
      { operation := fun a b => .ok (Fl64.mulBool a b)
        construct := JuliaLean.base.complex.Models1Group19.complexF64Pair }
    (match multiplyRealComplexBool leftOps x z with
     | .ok value => MixedBoolFloatObservation z.re x value.re ∧
         MixedBoolFloatObservation z.im x value.im
     | .error _ => False) ∧
    (match multiplyComplexBoolReal rightOps z x with
     | .ok value => MixedBoolFloatObservation z.re x value.re ∧
         MixedBoolFloatObservation z.im x value.im
     | .error _ => False))

private theorem mixedIntPairCoordinates {t : IntTy} (r i : Int) (x y : JInt t) :
    MixedIntegerCoordinates t (IntTy.promote t t) r i
      (JuliaLean.base.complex.Models1Group19.complexIntPair x y) ↔
      (x.val - r) % (2 : Int) ^ t.bits = 0 ∧
      (y.val - i) % (2 : Int) ^ t.bits = 0 := by
  cases t <;> exact
    ⟨fun h => ⟨h.1.2.2, h.2.2.2⟩,
      fun h => ⟨⟨x.property.1, x.property.2, h.1⟩, y.property.1, y.property.2, h.2⟩⟩

open JuliaLean.base.complex.Models1Group19 JuliaLean.Derived.Topic10.Group1 in
theorem mixedNativeIntegerArithmetic_proven : MixedNativeIntegerArithmetic := by
  constructor
  · intro t b z
    simp only [addBoolComplex, addComplexBool, subtractBoolComplex, subtractComplexBool,
      multiplyComplexBool, nativeComponents, real_Complex, imag_Complex, pure, Except.pure,
      bind, Except.bind, mixedIntPairCoordinates,
      add_Bool_JInt, add_JInt_Bool, sub_Bool_JInt, sub_JInt_Bool,
      neg_JInt, jint_add_val, jint_sub_val, jint_neg_val,
      intArithBoolVal, JuliaLean.Proofs.base.complex.Models1Group19.BoolInteger,
      intArithWrapDifference, Int.sub_self, Int.zero_emod,
      and_self, and_true, true_and]
    exact ⟨intArithBoolRightDifference z.re b, intArithBoolRightDifference z.im b⟩
  · intro t x z
    simp only [addRealComplex, addComplexReal, subtractRealComplex, subtractComplexReal,
      multiplyRealComplex, multiplyComplexReal, nativeComponents, real_Complex, imag_Complex,
      pure, Except.pure, bind, Except.bind, mixedIntPairCoordinates,
      add_JInt, sub_JInt, mul_JInt, neg_JInt, oftype_JInt, jint_add_val, jint_sub_val,
      jint_mul_val, jint_neg_val, intArithWrapDifference, Int.sub_self, Int.zero_emod,
      and_self, and_true, true_and]

open JuliaLean.base.complex.Models1Group19 JuliaLean.Derived.Topic10.Group1 in
theorem mixedNativeIntegerMuladd_proven : MixedNativeIntegerMuladd := by
  constructor
  · intro t z w x y
    simp only [MixedIntegerMuladdRealOps, MixedIntegerMuladdComplexOps,
      muladdComplexRealReal, muladdComplexRealComplex, muladdRealRealComplex,
      muladdComplexComplexReal, nativeComponents, real_Complex, imag_Complex,
      pure, Except.pure, bind, Except.bind, mixedIntPairCoordinates, muladd_JInt,
      mul_JInt, neg_JInt, mulsubInt, _mulsub_Real, jint_add_val, jint_mul_val, jint_neg_val,
      wrapInt_add_left, wrapInt_add_right, wrapInt_neg, intArithNestedMulsub,
      intArithWrapSubAddLeft, intArithWrapDifference, Int.sub_self, Int.zero_emod,
      and_self, and_true, true_and]
  · intro t x z y
    cases y <;>
      simp only [muladd_Real_Complex_Union, MixedIntegerMuladdRealOps,
        MixedIntegerMuladdComplexOps, muladdComplexRealReal, muladdComplexRealComplex,
        nativeComponents, real_Complex, imag_Complex, pure, Except.pure, bind, Except.bind,
        mixedIntPairCoordinates, muladd_JInt, mul_JInt, jint_add_val, jint_mul_val,
        wrapInt_add_left, Int.add_zero, Int.mul_comm, intArithWrapDifference,
        Int.sub_self, Int.zero_emod, and_self, and_true, true_and]

private theorem boolFloatMulRight (b : Bool) (x : F64) :
    MixedBoolFloatObservation b x (Fl64.mulBoolRight x b) := by
  cases b
  · change F64.iszero (Fl64.copysign Fl64.pzero x) = true ∧
      F64.signbit (Fl64.copysign Fl64.pzero x) = F64.signbit x
    unfold Fl64.copysign
    cases F64.signbit x <;> decide
  · rfl

theorem mixedNativeBoolFloatMultiplication_proven : MixedNativeBoolFloatMultiplication := by
  refine ⟨?_, ?_⟩
  · intro b z
    exact ⟨boolFloatMulRight b z.re, boolFloatMulRight b z.im⟩
  · intro x z
    exact ⟨⟨boolFloatMulRight z.re x, boolFloatMulRight z.im x⟩,
      ⟨boolFloatMulRight z.re x, boolFloatMulRight z.im x⟩⟩

private theorem mixedBindRun {E S A B : Type} (action : MixedM E S A)
    (next : A → MixedM E S B) (state : S) :
    (action >>= next) state =
      match action state with
      | none => none
      | some (.error error, final) => some (.error error, final)
      | some (.ok value, final) => next value final := by
  cases h : action state with
  | none =>
    simp [bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run,
      ExceptT.pure, StateT.bind, StateT.pure, Option.bind, h]
  | some outcome =>
    obtain ⟨result, final⟩ := outcome
    cases result <;>
      simp [bind, pure, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run,
        ExceptT.pure, StateT.bind, StateT.pure, Option.bind, h]

private theorem mixedTotalAt {E S A : Type} {action : MixedM E S A}
    {state : S} (h : action state = none) (total : MixedTotal action) : False := by
  obtain ⟨_, hk⟩ := total state
  simp [h] at hk

private def mixedRecord {E S C R A : Type} (label : C → String)
    (arguments : C → Prop) (update : C → A → C) (returned : A → Option R)
    (world : MixedWorld E S C R) (after : S) (outcome : Except E A) :
    MixedWorld E S C R :=
  { user := after
    cache := match outcome with | .ok value => update world.cache value | .error _ => world.cache
    history := world.history ++
      [{ label := label world.cache, arguments := arguments world.cache
         before := world.user, after
         failure := match outcome with | .ok _ => none | .error error => some error
         returned := match outcome with | .ok value => returned value | .error _ => none }] }

private theorem mixedObserveRun {E S C R A : Type} (label : C → String)
    (arguments : C → Prop) (update : C → A → C) (returned : A → Option R)
    (action : MixedM E S A) (world : MixedWorld E S C R) :
    MixedObserve label arguments update returned action world =
      match action world.user with
      | none => none
      | some (.error error, after) =>
        some (.error error, mixedRecord label arguments update returned world after (.error error))
      | some (.ok value, after) =>
        some (.ok value, mixedRecord label arguments update returned world after (.ok value)) := by
  cases h : action world.user with
  | none => simp [MixedObserve, h]
  | some result =>
    obtain ⟨outcome, after⟩ := result
    cases outcome <;> simp [MixedObserve, mixedRecord, h]

private theorem mixedObserveBind {E S C R A B : Type} (label : C → String)
    (arguments : C → Prop) (update : C → A → C) (returned : A → Option R)
    (action : MixedM E S A) (next : A → MixedObservedM E S C R B)
    (world : MixedWorld E S C R) :
    (MixedObserve label arguments update returned action >>= next) world =
      match action world.user with
      | none => none
      | some (.error error, after) =>
        some (.error error, mixedRecord label arguments update returned world after (.error error))
      | some (.ok value, after) =>
        next value (mixedRecord label arguments update returned world after (.ok value)) := by
  rw [mixedBindRun, mixedObserveRun]
  cases h : action world.user with
  | none => rfl
  | some result =>
    obtain ⟨outcome, after⟩ := result
    cases outcome <;> rfl

local macro "step_mixed_audit" : tactic => `(tactic|
  (dsimp only [MixedObservedComponents, MixedStart, mixedRecord, MixedPairLabel,
      MixedPairSave, MixedCoordinateOperationLabel, MixedCoordinateOperationSave,
      real_Complex, imag_Complex]
   first | rw [mixedObserveBind] | rw [mixedObserveRun]
   split))

local macro "finish_mixed_audit" : tactic => `(tactic|
  (repeat' step_mixed_audit
   all_goals dsimp only [MixedAudit, MixedComponentsTotal, mixedRecord, MixedStart]
   all_goals first
   | (rename_i failure
      apply Not.intro
      intro total
      try simp only [and_assoc] at total
      repeat' obtain ⟨_, total⟩ := total
      exact mixedTotalAt failure (by solve_by_elim))
   | (simp [MixedStateChain, List.mem_cons, MixedPairLabel, MixedPairSave,
        MixedCoordinateOperationLabel, MixedCoordinateOperationSave]
      all_goals solve
      | refine ⟨[], _, rfl, ?_⟩ <;> simp
      | refine ⟨[_], _, rfl, ?_⟩ <;> simp
      | refine ⟨[_, _], _, rfl, ?_⟩ <;> simp
      | refine ⟨[_, _, _], _, rfl, ?_⟩ <;> simp
      | refine ⟨[_, _, _, _], _, rfl, ?_⟩ <;> simp
      | refine ⟨[_, _, _, _, _], _, rfl, ?_⟩ <;> simp)))

theorem mixedAddRealComplexBool_proven : MixedAddRealComplexBoolEffects := by
  intro E State Scalar R Result ops x z state
  unfold MixedScalarLeftAudit addRealComplexBool
  finish_mixed_audit

theorem mixedAddComplexBoolReal_proven : MixedAddComplexBoolRealEffects := by
  intro E State Scalar R Result ops x z state
  unfold MixedScalarRightAudit addComplexBoolReal
  finish_mixed_audit

theorem mixedSubtractComplexBoolReal_proven : MixedSubtractComplexBoolRealEffects := by
  intro E State Scalar R Result ops x z state
  unfold MixedScalarRightAudit subtractComplexBoolReal
  finish_mixed_audit

theorem mixedMultiplyRealComplexBool_proven : MixedMultiplyRealComplexBoolEffects := by
  intro E State Scalar R Result ops x z state
  unfold MixedScaleLeftAudit multiplyRealComplexBool
  finish_mixed_audit

theorem mixedMultiplyComplexBoolReal_proven : MixedMultiplyComplexBoolRealEffects := by
  intro E State Scalar R Result ops x z state
  unfold MixedScaleRightAudit multiplyComplexBoolReal
  finish_mixed_audit

theorem mixedSubtractRealComplexBool_proven : MixedSubtractRealComplexBoolEffects := by
  intro E State Scalar R C N Result ops x z state
  unfold MixedRealSubtractAudit subtractRealComplexBool
  finish_mixed_audit

theorem mixedAddComplexReal_proven : MixedAddComplexRealEffects := by
  intro E State Scalar A R Result ops parts x z state
  unfold MixedScalarLeftPartsAudit addComplexReal
  finish_mixed_audit

theorem mixedMultiplyComplexReal_proven : MixedMultiplyComplexRealEffects := by
  intro E State Scalar A R Result ops parts x z state
  unfold MixedScaleLeftPartsAudit multiplyComplexReal
  finish_mixed_audit

theorem mixedMuladdForwarding_proven : MixedMuladdForwardingEffects := by
  intro E State Scalar A Y Result callee x z y state
  unfold muladd_Real_Complex_Union
  finish_mixed_audit

theorem mixedDivideRealComplex_proven : MixedDivideRealComplexEffects := by
  intro E State Scalar A RT ST Target Converted Inverse Result ops r s a z state
  unfold divideRealComplex
  finish_mixed_audit

end JuliaLean.Proofs.base.complex.Models2Group9
