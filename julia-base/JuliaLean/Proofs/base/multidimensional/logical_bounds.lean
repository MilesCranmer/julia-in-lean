import JuliaLean.Proofs.base.multidimensional.logical_rank_protocol
import JuliaLean.Proofs.base.multidimensional.recovered_wrappers

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models2Group3

inductive LogicalForwardEvent (E Left Mask Value : Type) where
  | terminal (left : Left) (mask : Mask) (result : Except E Value)
  | selected (left : Left) (receiver : BooleanMaskRef Mask) (result : Except E Value)

/-- Static immutable logical ancestry excludes the terminal non-LogicalIndex
array. It does not run the forwarding algorithm or any selected action. -/
def logicalForwardAncestry {Mask : Type} : BooleanMaskRef Mask → List (BooleanMaskRef Mask)
  | .terminal _ => []
  | receiver@(.logical _ child _) => receiver :: logicalForwardAncestry child

def logicalForwardTerminal {Mask : Type} : BooleanMaskRef Mask → Mask
  | .terminal mask => mask
  | .logical _ child _ => logicalForwardTerminal child

def observeLogicalForwardOps {E S Left Mask Value : Type}
    (ops : LogicalForwardOps (DimensionObservationM E S) Left Mask Value) :
    LogicalForwardOps
      (DimensionObservationM E (S × List (S × S × LogicalForwardEvent E Left Mask Value)))
      Left Mask Value where
  terminal := fun left mask => observeDimensionAction (ops.terminal left mask) (.terminal left mask)
  selected := fun left receiver => (ops.selected left receiver).map fun action =>
    observeDimensionAction action (.selected left receiver)

/-- Exactly one actual leaf is reached: the earliest selected method in the
immutable logical ancestry, or the terminal mask. Original left-hand identity,
raw returns/throws and the complete state transition are retained. -/
def LogicalForwardObservation {E S Left Mask Value : Type}
    (ops : LogicalForwardOps (DimensionObservationM E S) Left Mask Value)
    (left : Left) (mask : BooleanMaskRef Mask) (initial : S)
    (outcome : Option (Except E Value ×
      (S × List (S × S × LogicalForwardEvent E Left Mask Value)))) : Prop :=
  match outcome with
  | none => True
  | some (result, (final, records)) =>
      match ((logicalForwardAncestry mask).filter fun receiver =>
          (ops.selected left receiver).isSome).head? with
      | some receiver => records = [(initial, final, .selected left receiver result)]
      | none => records = [(initial, final, .terminal left (logicalForwardTerminal mask) result)]

/-- Full finite LogicalIndex nesting, arbitrary cached native counts,
terminal mask references, left-hand subtypes, selected methods, exceptions,
mutations and raw result types. Only the outer cache can be replaced without
changing behavior: selected nested methods may inspect their own caches.
This covers the real recursive helper through both assigned public wrappers.
Source: base/multidimensional.jl:834-837,900,902. -/
def LogicalForwardObservations : Prop :=
  ∀ (E S Left Mask Value : Type)
    (ops : LogicalForwardOps (DimensionObservationM E S) Left Mask Value)
    (left : Left) (logical : LogicalIndex (BooleanMaskRef Mask))
    (replacement : I64) (state : S),
    let observed := observeLogicalForwardOps ops
    let replacementLogical : LogicalIndex (BooleanMaskRef Mask) := ⟨logical.mask, replacement⟩
    let bounds := (checkboundsLogicalOpen observed left logical).run (state, [])
    let index := (checkindexLogicalAxisOpen observed left logical).run (state, [])
    LogicalForwardObservation ops left logical.mask state bounds ∧
    LogicalForwardObservation ops left logical.mask state index ∧
    bounds = (checkboundsLogicalOpen observed left replacementLogical).run (state, []) ∧
    index = (checkindexLogicalAxisOpen observed left replacementLogical).run (state, [])

inductive MaskBoundsEvent (E Array Mask Axes Value : Type) where
  | axes (array : Array) (result : Except E Axes)
  | check (axes : Axes) (masks : List Mask) (result : Except E Value)

def observeMaskBoundsOps {E S Array Mask Axes Value : Type}
    (ops : BooleanMaskBoundsOps (DimensionObservationM E S) Array Mask Axes Value) :
    BooleanMaskBoundsOps
      (DimensionObservationM E (S × List (S × S × MaskBoundsEvent E Array Mask Axes Value)))
      Array Mask Axes Value where
  axes := fun array => observeDimensionAction (ops.axes array) (.axes array)
  checkboundsIndices := fun axes masks =>
    observeDimensionAction (ops.checkboundsIndices axes masks) (.check axes masks)

/-- The mask is one selector, even for nonstandard rank or axes. Metadata is
observed once before the check; its actual object is passed unchanged, and
no conversion, shape assertion, linearization or final Bool assertion occurs.
An axes throw prevents the check and preserves its mutation and exact error.
Source: base/multidimensional.jl:907-908. -/
def BooleanMaskBoundsObservations : Prop :=
  ∀ (E S Array Mask Axes Value : Type)
    (ops : BooleanMaskBoundsOps (DimensionObservationM E S) Array Mask Axes Value)
    (array : Array) (mask : Mask) (state : S),
    match (checkboundsMaskOpen (observeMaskBoundsOps ops) array mask).run (state, []) with
    | none => True
    | some (result, (final, records)) =>
        (∃ axes middle,
          records = [(state, middle, .axes array (.ok axes)),
            (middle, final, .check axes [mask] result)]) ∨
        (∃ error,
          result = .error error ∧ records = [(state, final, .axes array (.error error))])

theorem booleanMaskBoundsObservations_proven :
    Models2Group3.BooleanMaskBoundsObservations := by
  intro E S Array Mask Axes Value ops array mask state
  unfold Models2Group3.checkboundsMaskOpen Models2Group3.observeMaskBoundsOps
  dsimp only
  rw [observeDimensionAction_bind_run]
  cases (ops.axes array).run state with
  | none => trivial
  | some p1 =>
      rcases p1 with ⟨r1, s1⟩
      cases r1 with
      | error e => exact Or.inr ⟨e, rfl, rfl⟩
      | ok axes =>
          dsimp only
          rw [observeDimensionAction_run]
          cases (ops.checkboundsIndices axes [mask]).run s1 with
          | none => trivial
          | some p2 => exact Or.inl ⟨axes, s1, rfl⟩

inductive VectorMaskBoundsEvent (E Array Mask Indices Value : Type) where
  | eachindex (array : Array) (result : Except E Indices)
  | check (indices : Indices) (mask : Mask) (result : Except E Value)

def observeVectorMaskBoundsOps {E S Array Mask Indices Value : Type}
    (ops : BooleanVectorBoundsOps (DimensionObservationM E S) Array Mask Indices Value) :
    BooleanVectorBoundsOps
      (DimensionObservationM E
        (S × List (S × S × VectorMaskBoundsEvent E Array Mask Indices Value)))
      Array Mask Indices Value where
  eachindexLinear := fun array =>
    observeDimensionAction (ops.eachindexLinear array) (.eachindex array)
  checkindex := fun indices mask =>
    observeDimensionAction (ops.checkindex indices mask) (.check indices mask)

/-- The actual IndexLinear eachindex result and original Boolean-vector
reference reach one checkindex call in order, with arbitrary metadata type,
offset indexing, return values and shared mutations. A metadata throw is
terminal; a reached check's actual return or error becomes the wrapper result.
Source: base/multidimensional.jl:910-911. -/
def BooleanVectorBoundsObservations : Prop :=
  ∀ (E S Array Mask Indices Value : Type)
    (ops : BooleanVectorBoundsOps (DimensionObservationM E S) Array Mask Indices Value)
    (array : Array) (mask : Mask) (state : S),
    match (checkboundsVectorMaskOpen (observeVectorMaskBoundsOps ops) array mask).run (state, []) with
    | none => True
    | some (result, (final, records)) =>
        (∃ indices middle,
          records = [(state, middle, .eachindex array (.ok indices)),
            (middle, final, .check indices mask result)]) ∨
        (∃ error,
          result = .error error ∧ records = [(state, final, .eachindex array (.error error))])

theorem booleanVectorBoundsObservations_proven :
    Models2Group3.BooleanVectorBoundsObservations := by
  intro E S Array Mask Indices Value ops array mask state
  unfold Models2Group3.checkboundsVectorMaskOpen Models2Group3.observeVectorMaskBoundsOps
  dsimp only
  rw [observeDimensionAction_bind_run]
  cases (ops.eachindexLinear array).run state with
  | none => trivial
  | some p1 =>
      rcases p1 with ⟨r1, s1⟩
      cases r1 with
      | error e => exact Or.inr ⟨e, rfl, rfl⟩
      | ok ind =>
          dsimp only
          rw [observeDimensionAction_run]
          cases (ops.checkindex ind mask).run s1 with
          | none => trivial
          | some p2 => exact Or.inl ⟨ind, s1, rfl⟩

inductive BooleanAxisEvent (E Axis Mask Observed Value : Type) where
  | axes1 (mask : Mask) (result : Except E Observed)
  | equal (observed : Observed) (axis : Axis) (result : Except E Value)

def observeBooleanAxisOps {E S Axis Mask Observed Value : Type}
    (ops : BooleanAxisCheckOps (DimensionObservationM E S) Axis Mask Observed Value) :
    BooleanAxisCheckOps
      (DimensionObservationM E
        (S × List (S × S × BooleanAxisEvent E Axis Mask Observed Value)))
      Axis Mask Observed Value where
  axes1 := fun mask => observeDimensionAction (ops.axes1 mask) (.axes1 mask)
  equal := fun observed axis => observeDimensionAction (ops.equal observed axis) (.equal observed axis)

/-- Equality's left operand is precisely the mask's observed first axis and
its right operand is the original supplied unit range. Equality need not be
symmetric or Boolean-valued. Missing/custom returns and exceptions remain raw;
metadata failure suppresses equality. No mask element or cached count is read.
Full AbstractVector{Bool} and AbstractRange{Bool} selected-call domains are
covered without axis, equality, purity or success laws.
Source: base/multidimensional.jl:916-917. -/
def BooleanAxisCheckObservations : Prop :=
  ∀ (E S Axis Mask Observed Value : Type)
    (ops : BooleanAxisCheckOps (DimensionObservationM E S) Axis Mask Observed Value)
    (axis : Axis) (mask : Mask) (state : S),
    match (checkindexBooleanAxisOpen (observeBooleanAxisOps ops) axis mask).run (state, []) with
    | none => True
    | some (result, (final, records)) =>
        (∃ observed middle,
          records = [(state, middle, .axes1 mask (.ok observed)),
            (middle, final, .equal observed axis result)]) ∨
        (∃ error,
          result = .error error ∧ records = [(state, final, .axes1 mask (.error error))])

theorem booleanAxisCheckObservations_proven :
    Models2Group3.BooleanAxisCheckObservations := by
  intro E S Axis Mask Observed Value ops axis mask state
  unfold Models2Group3.checkindexBooleanAxisOpen Models2Group3.observeBooleanAxisOps
  dsimp only
  rw [observeDimensionAction_bind_run]
  cases (ops.axes1 mask).run state with
  | none => trivial
  | some p1 =>
      rcases p1 with ⟨r1, s1⟩
      cases r1 with
      | error e => exact Or.inr ⟨e, rfl, rfl⟩
      | ok obs =>
          dsimp only
          rw [observeDimensionAction_run]
          cases (ops.equal obs axis).run s1 with
          | none => trivial
          | some p2 => exact Or.inl ⟨obs, s1, rfl⟩

open JuliaLean.Registry

def OpenBoundsEntries : List Entry := [
  { id := "multidimensional-logical-bounds-forward-observations",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["checkbounds(::Type{Bool}, A::AbstractArray, i::LogicalIndex)",
      "checkindex(::Type{Bool}, inds::AbstractUnitRange, i::LogicalIndex)"],
    statement := "Logical bounds forwarding reaches exactly the first selected method in the immutable nested-mask ancestry, or the terminal non-LogicalIndex mask, preserving the original array/axis, raw return or error and exact shared-state transition. Replacing the outer cached count cannot affect behavior.",
    source := "base/multidimensional.jl:834-837,900,902",
    status := .proven, prop := ``LogicalForwardObservations, thm := some `JuliaLean.Proofs.base.multidimensional.Models2Group3.logicalForwardObservations_proven,
    notes := "Finite logical nesting retains the first selected overload or terminal mask call, its result and state. Only the outer LogicalIndex cache is ignored; nested selected methods still receive their original receiver." },
  { id := "multidimensional-boolean-mask-bounds-observations",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["checkbounds(::Type{Bool}, A::AbstractArray, i::AbstractArray{Bool})"],
    statement := "Boolean-array bounds checking evaluates axes once, then passes the exact returned object and a singleton containing the original mask to checkbounds_indices. Metadata failure prevents the check; all actual errors, raw results and mutations remain observable.",
    source := "base/multidimensional.jl:907-908",
    status := .proven, prop := ``BooleanMaskBoundsObservations, thm := some ``booleanMaskBoundsObservations_proven,
    notes := "Full unfixed array, mask and axes types; no tuple metadata assumption, linearization, success premise or absent Bool assertion." },
  { id := "multidimensional-boolean-vector-bounds-observations",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["checkbounds(::Type{Bool}, A::AbstractArray, i::AbstractVector{Bool})"],
    statement := "Boolean-vector bounds checking passes the actual IndexLinear eachindex result and original mask to checkindex exactly once, after metadata evaluation. It retains arbitrary return types, throws and shared-state transitions, including metadata failure before the check.",
    source := "base/multidimensional.jl:910-911",
    status := .proven, prop := ``BooleanVectorBoundsObservations, thm := some ``booleanVectorBoundsObservations_proven,
    notes := "All selected callees are unconstrained. The source fixes the style argument but neither concrete array type nor metadata result type; offset axes and arbitrary custom behavior are retained." },
  { id := "multidimensional-boolean-axis-check-observations",
    juliaFile := "base/multidimensional.jl",
    juliaFns := ["checkindex(::Type{Bool}, inds::AbstractUnitRange, I::AbstractVector{Bool})",
      "checkindex(::Type{Bool}, inds::AbstractUnitRange, I::AbstractRange{Bool})"],
    statement := "Boolean vector/range axis checking observes axes1 once and compares its actual result on the left with the original supplied unit axis on the right. It preserves raw non-Bool equality results, errors and shared mutations; metadata failure prevents equality.",
    source := "base/multidimensional.jl:916-917",
    status := .proven, prop := ``BooleanAxisCheckObservations, thm := some ``booleanAxisCheckObservations_proven,
    notes := "No equality symmetry, Bool-return, ordinary-indexing, metadata shape or callee-correctness law is assumed. Both assigned signatures share the complete source body." }
]

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.Registry

/-- The fast public overload consumes no axes, preserves every original
selector and calls the actual three-argument target once. This detects
reordering, dropped coordinates, conversion in the wrapper or a fabricated
return/error, while allowing arbitrary callee behavior. Source:
base/multidimensional.jl:928. -/
def MixedIndicesForwardObservations : Prop :=
  ∀ (E S A B C Value : Type)
    (ops : MixedIndicesForwardOps (DimensionObservationM E S) A B C Value)
    (array : A) (indices : List (Models1Group6.MixedIndex B C)) (initial : S),
    MixedForwardArity indices →
    let observed : MixedIndicesForwardOps
        (DimensionObservationM E (S × List (S × S ×
          (A × List Unit × List (Models1Group6.MixedIndex B C) × Except E Value)))) A B C Value := {
      toIndices := fun actual axes fields =>
        observeDimensionAction (ops.toIndices actual axes fields)
          (fun reply => (actual, axes, fields, reply)) }
    match (toIndicesMixedOpen observed array indices).run (initial, []) with
    | none => True
    | some (reply, (final, records)) => records = [(initial, final, (array, [], indices, reply))]

theorem MixedIndicesForwardObservations_proven : MixedIndicesForwardObservations := by
  intro E S A B C Value ops array indices initial _
  unfold toIndicesMixedOpen observeDimensionAction
  simp only [ExceptT.run_mk, List.nil_append]
  cases (ops.toIndices array [] indices).run initial with
  | none => trivial
  | some _ => rfl

inductive SingletonMaskEvent (E A Mask Style Value : Type) where
  | style (array : A) (reply : Except E Style)
  | convert (style : Style) (array : A) (mask : Mask) (reply : Except E Value)

def observeSingletonMaskOps {E S A Mask Style Value : Type}
    (ops : SingletonMaskIndexOps (DimensionObservationM E S) A Mask Style Value) :
    SingletonMaskIndexOps
      (DimensionObservationM E (S × List (S × S × SingletonMaskEvent E A Mask Style Value)))
      A Mask Style Value where
  indexStyle := fun array => observeDimensionAction (ops.indexStyle array) (.style array)
  maybeLinear := fun style array mask =>
    observeDimensionAction (ops.maybeLinear style array mask) (.convert style array mask)

/-- A Boolean mask remains exactly one output selector. The actual style,
array and mask identities reach conversion, and the conversion's return is
the sole field, including arbitrary custom values. First errors and mutations
are retained before tuple construction. Source: base/multidimensional.jl:947. -/
def SingletonMaskIndexObservations : Prop :=
  ∀ (E S A Mask Style Value : Type)
    (ops : SingletonMaskIndexOps (DimensionObservationM E S) A Mask Style Value)
    (array : A) (mask : Mask) (initial : S),
    match (toIndicesSingletonMaskOpen (observeSingletonMaskOps ops) array mask).run (initial, []) with
    | none => True
    | some (result, (final, records)) =>
        (∃ error, result = .error error ∧
          records = [(initial, final, .style array (.error error))]) ∨
        (∃ style middle reply,
          records = [(initial, middle, .style array (.ok style)),
            (middle, final, .convert style array mask reply)] ∧
          match reply with
          | .error error => result = .error error
          | .ok value => result = .ok [value])

theorem singletonMaskIndexObservations_proven :
    Models2Group3.SingletonMaskIndexObservations := by
  intro E S A Mask Style Value ops array mask initial
  unfold Models2Group3.toIndicesSingletonMaskOpen Models2Group3.observeSingletonMaskOps
  dsimp only
  rw [observeDimensionAction_bind_run]
  cases (ops.indexStyle array).run initial with
  | none => trivial
  | some p1 =>
      rcases p1 with ⟨r1, s1⟩
      cases r1 with
      | error e => exact Or.inl ⟨e, rfl, rfl⟩
      | ok style =>
          dsimp only
          rw [observeDimensionAction_bind_run]
          cases (ops.maybeLinear style array mask).run s1 with
          | none => trivial
          | some p2 =>
              rcases p2 with ⟨r2, s2⟩
              cases r2 with
              | error e => exact Or.inr ⟨style, s1, .error e, rfl, rfl⟩
              | ok val => exact Or.inr ⟨style, s1, .ok val, rfl, rfl⟩

/-- Narrow default-style invariant: every input type and callee is allowed;
style is observationally irrelevant, while original A/i and the complete
selected result/state transition are retained. Source:
base/multidimensional.jl:948. -/
def DefaultLogicalStyleObservations : Prop :=
  ∀ (E S Style A Index Value : Type)
    (ops : DefaultLogicalStyleOps (DimensionObservationM E S) A Index Value)
    (style replacement : Style) (array : A) (index : Index) (initial : S),
    let observed : DefaultLogicalStyleOps
        (DimensionObservationM E (S × List (S × S × (A × Index × Except E Value)))) A Index Value := {
      toIndex := fun actual argument => observeDimensionAction (ops.toIndex actual argument)
        (fun reply => (actual, argument, reply)) }
    let result := (maybeLogicalDefaultOpen observed style array index).run (initial, [])
    result = (maybeLogicalDefaultOpen observed replacement array index).run (initial, []) ∧
    match result with
    | none => True
    | some (reply, (final, records)) => records = [(initial, final, (array, index, reply))]

theorem DefaultLogicalStyleObservations_proven : DefaultLogicalStyleObservations := by
  intro E S Style A Index Value ops style replacement array index initial
  refine ⟨rfl, ?_⟩
  unfold maybeLogicalDefaultOpen observeDimensionAction
  simp only [ExceptT.run_mk, List.nil_append]
  cases (ops.toIndex array index).run initial with
  | none => trivial
  | some _ => rfl

/-- Narrow linear-style invariant: the Int-target constructor sees the exact
untyped i once; replacing the unused A cannot affect the result or effects.
No Boolean-mask, array, success or concrete return premise is imposed.
Source: base/multidimensional.jl:949. -/
def LinearLogicalStyleObservations : Prop :=
  ∀ (E S A Index Value : Type)
    (ops : LinearLogicalStyleOps (DimensionObservationM E S) Index Value)
    (array replacement : A) (index : Index) (initial : S),
    let observed : LinearLogicalStyleOps
        (DimensionObservationM E (S × List (S × S × (Index × Except E Value)))) Index Value := {
      constructInt := fun argument => observeDimensionAction (ops.constructInt argument)
        (fun reply => (argument, reply)) }
    let result := (maybeLogicalLinearOpen observed array index).run (initial, [])
    result = (maybeLogicalLinearOpen observed replacement index).run (initial, []) ∧
    match result with
    | none => True
    | some (reply, (final, records)) => records = [(initial, final, (index, reply))]

theorem LinearLogicalStyleObservations_proven : LinearLogicalStyleObservations := by
  intro E S A Index Value ops array replacement index initial
  refine ⟨rfl, ?_⟩
  unfold maybeLogicalLinearOpen observeDimensionAction
  simp only [ExceptT.run_mk, List.nil_append]
  cases (ops.constructInt index).run initial with
  | none => trivial
  | some _ => rfl

inductive AbstractGetEvent (E Style A Real Array Bound Reshaped Value : Type) where
  | bounds (array : A) (indices : List (Sum Real Array)) (reply : Except E Bound)
  | reshape (style : Style) (array : A) (indices : List (Sum Real Array)) (reply : Except E Reshaped)
  | get (style : Style) (reshaped : Reshaped) (indices : List (Sum Real Array)) (reply : Except E Value)

def observeAbstractGetOps {E S Style A Real Array Bound Reshaped Value : Type}
    (ops : AbstractGetindexOps (DimensionObservationM E S) Style A Real Array Bound Reshaped Value) :
    AbstractGetindexOps
      (DimensionObservationM E
        (S × List (S × S × AbstractGetEvent E Style A Real Array Bound Reshaped Value)))
      Style A Real Array Bound Reshaped Value where
  checkbounds := fun array indices => observeDimensionAction (ops.checkbounds array indices) (.bounds array indices)
  maybeReshape := fun style array indices =>
    observeDimensionAction (ops.maybeReshape style array indices) (.reshape style array indices)
  unsafeGetindex := fun style reshaped indices =>
    observeDimensionAction (ops.unsafeGetindex style reshaped indices) (.get style reshaped indices)

/-- Complete checked/elided sequencing and alias provenance: all selectors
and the style remain original, the actual reshape result reaches access,
and the first failing reached method suppresses every later call. checkbounds
may return any value; a false/non-Bool return is not itself an error because
this source ignores it. Source: base/multidimensional.jl:995-998. -/
def AbstractGetindexObservations : Prop :=
  ∀ (E S Style A Real Array Bound Reshaped Value : Type)
    (ops : AbstractGetindexOps (DimensionObservationM E S) Style A Real Array Bound Reshaped Value)
    (check : Bool) (style : Style) (array : A) (indices : List (Sum Real Array)) (initial : S),
    TupleArity indices →
    match (abstractGetindexOpen (observeAbstractGetOps ops) check style array indices).run (initial, []) with
    | none => True
    | some (result, (final, records)) =>
        (check = true ∧ ∃ error, result = .error error ∧
          records = [(initial, final, .bounds array indices (.error error))]) ∨
        ∃ (initialPart : List (S × S × AbstractGetEvent E Style A Real Array Bound Reshaped Value)) (afterCheck : S),
          ((check = false ∧ initialPart = [] ∧ afterCheck = initial) ∨
           (check = true ∧ ∃ ignored, initialPart = [(initial, afterCheck, .bounds array indices (.ok ignored))])) ∧
          ((∃ error, result = .error error ∧
              records = initialPart ++ [(afterCheck, final, .reshape style array indices (.error error))]) ∨
           (∃ reshaped middle,
              records = initialPart ++ [(afterCheck, middle, .reshape style array indices (.ok reshaped)),
                (middle, final, .get style reshaped indices result)]))

theorem abstractGetindexObservations_proven :
    Models2Group3.AbstractGetindexObservations := by
  intro E S Style A Real Array Bound Reshaped Value ops check style array indices initial _
  unfold Models2Group3.abstractGetindexOpen Models2Group3.observeAbstractGetOps
  cases check with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [observeDimensionAction_bind_run]
      cases (ops.maybeReshape style array indices).run initial with
      | none => trivial
      | some p1 =>
          rcases p1 with ⟨r1, s1⟩
          cases r1 with
          | error e =>
              exact Or.inr ⟨[], initial, Or.inl ⟨trivial, rfl, rfl⟩, Or.inl ⟨e, rfl, rfl⟩⟩
          | ok reshaped =>
              dsimp only
              rw [observeDimensionAction_run]
              cases (ops.unsafeGetindex style reshaped indices).run s1 with
              | none => trivial
              | some _ =>
                  exact Or.inr ⟨[], initial, Or.inl ⟨trivial, rfl, rfl⟩, Or.inr ⟨reshaped, s1, rfl⟩⟩
  | true =>
      simp only [↓reduceIte]
      rw [observeDimensionAction_bind_run]
      cases (ops.checkbounds array indices).run initial with
      | none => trivial
      | some p0 =>
          rcases p0 with ⟨r0, s0⟩
          cases r0 with
          | error e => exact Or.inl ⟨trivial, e, rfl, rfl⟩
          | ok ignored =>
              dsimp only
              change match (Bind.bind (Models2Group3.observeDimensionAction (ops.maybeReshape style array indices)
                  (Models2Group3.AbstractGetEvent.reshape style array indices)) (fun reshaped =>
                    Models2Group3.observeDimensionAction (ops.unsafeGetindex style reshaped indices)
                      (Models2Group3.AbstractGetEvent.get style reshaped indices))).run
                  (s0, [(initial, s0, Models2Group3.AbstractGetEvent.bounds array indices (.ok ignored))]) with
                | none => True
                | some (result, (final, records)) => _
              rw [observeDimensionAction_bind_run]
              cases (ops.maybeReshape style array indices).run s0 with
              | none => trivial
              | some p1 =>
                  rcases p1 with ⟨r1, s1⟩
                  cases r1 with
                  | error e =>
                      exact Or.inr ⟨[(initial, s0, .bounds array indices (.ok ignored))], s0,
                        Or.inr ⟨trivial, ignored, rfl⟩, Or.inl ⟨e, rfl, rfl⟩⟩
                  | ok reshaped =>
                      dsimp only
                      rw [observeDimensionAction_run]
                      cases (ops.unsafeGetindex style reshaped indices).run s1 with
                      | none => trivial
                      | some _ =>
                          exact Or.inr ⟨[(initial, s0, .bounds array indices (.ok ignored))], s0,
                            Or.inr ⟨trivial, ignored, rfl⟩, Or.inr ⟨reshaped, s1, rfl⟩⟩

inductive CartesianReshapeEvent (E A Index Dimensions Value : Type) where
  | dimensions (indices : List Index) (reply : Except E Dimensions)
  | reshape (array : A) (dimensions : Sum Unit Dimensions) (reply : Except E Value)

def observeCartesianReshapeOps {E S A Index Dimensions Value : Type}
    (ops : CartesianReshapeOps (DimensionObservationM E S) A Index Dimensions Value) :
    CartesianReshapeOps
      (DimensionObservationM E
        (S × List (S × S × CartesianReshapeEvent E A Index Dimensions Value)))
      A Index Dimensions Value where
  indexNdims := fun indices => observeDimensionAction (ops.indexNdims indices) (.dimensions indices)
  reshapeDispatch := fun array dimensions =>
    observeDimensionAction (ops.reshapeDispatch array dimensions) (.reshape array dimensions)

/-- Dimensional metadata is computed from the original ordered selector
tuple and its actual returned object reaches reshape with the original array.
No rank, shape, alias, purity or correctness premise is imposed on either
selected method. Source: base/multidimensional.jl:1002. -/
def CartesianReshapeObservations : Prop :=
  ∀ (E S A Index Dimensions Value : Type)
    (ops : CartesianReshapeOps (DimensionObservationM E S) A Index Dimensions Value)
    (array : A) (indices : List Index) (initial : S),
    TupleArity indices →
    match (maybeReshapeCartesianOpen (observeCartesianReshapeOps ops) array indices).run (initial, []) with
    | none => True
    | some (result, (final, records)) =>
        if indices.isEmpty then
          records = [(initial, final, .reshape array (.inl ()) result)]
        else
          (∃ error, result = .error error ∧ records = [(initial, final, .dimensions indices (.error error))]) ∨
          (∃ dimensions middle,
            records = [(initial, middle, .dimensions indices (.ok dimensions)),
              (middle, final, .reshape array (.inr dimensions) result)])

theorem cartesianReshapeObservations_proven :
    Models2Group3.CartesianReshapeObservations := by
  intro E S A Index Dimensions Value ops array indices initial _
  unfold Models2Group3.maybeReshapeCartesianOpen Models2Group3.observeCartesianReshapeOps
  cases h : indices.isEmpty with
  | true =>
      simp only [h, ↓reduceIte]
      rw [observeDimensionAction_run]
      cases (ops.reshapeDispatch array (.inl ())).run initial with
      | none => trivial
      | some _ => simp only [h, ↓reduceIte, List.nil_append]
  | false =>
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [observeDimensionAction_bind_run]
      cases (ops.indexNdims indices).run initial with
      | none => trivial
      | some p1 =>
          rcases p1 with ⟨r1, s1⟩
          cases r1 with
          | error e =>
              simp only [h, Bool.false_eq_true, ↓reduceIte, List.nil_append]
              exact Or.inl ⟨e, rfl, rfl⟩
          | ok dims =>
              dsimp only
              rw [observeDimensionAction_run]
              cases (ops.reshapeDispatch array (.inr dims)).run s1 with
              | none => trivial
              | some _ =>
                  simp only [h, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append]
                  exact Or.inr ⟨dims, s1, rfl⟩

/-- Only the witness tuple's exact arity selects Val(N); every element is
irrelevant. This observes the actual rank argument mathematically and retains
the original array, arbitrary return/error and state transition.
Source: base/multidimensional.jl:1004. -/
def RankReshapeObservations : Prop :=
  ∀ (E S A Witness OtherWitness Value : Type)
    (ops : RankReshapeOps (DimensionObservationM E S) A Value)
    (array : A) (witness : List Witness) (replacement : List OtherWitness) (initial : S),
    TupleArity witness → witness.length = replacement.length →
    let observed : RankReshapeOps
        (DimensionObservationM E (S × List (S × S × (A × I64 × Except E Value)))) A Value := {
      reshapeVal := fun actual rank => observeDimensionAction (ops.reshapeVal actual rank)
        (fun reply => (actual, rank, reply)) }
    let result := (reshapeRankOpen observed array witness).run (initial, [])
    result = (reshapeRankOpen observed array replacement).run (initial, []) ∧
    match result with
    | none => True
    | some (reply, (final, records)) =>
        ∃ rank : I64, rank.val = (witness.length : Int) ∧
          records = [(initial, final, (array, rank, reply))]

theorem RankReshapeObservations_proven : RankReshapeObservations := by
  intro E S A Witness OtherWitness Value ops array witness replacement initial harity hlen
  unfold reshapeRankOpen observeDimensionAction
  rw [← hlen]
  refine ⟨rfl, ?_⟩
  simp only [ExceptT.run_mk, List.nil_append]
  cases (ops.reshapeVal array (int (witness.length : Int))).run initial with
  | none => trivial
  | some _ =>
      refine ⟨int (witness.length : Int), ?_, rfl⟩
      have hmin : IntTy.min .i64 ≤ (0 : Int) := by decide
      have h0 : (0 : Int) ≤ (witness.length : Int) := Int.ofNat_le.mpr (Nat.zero_le _)
      exact wrapInt_of_inRange .i64 (witness.length : Int) ⟨Int.le_trans hmin h0, harity⟩

/-- The vector default supplies exactly the dims keyword with native Int one,
keeps the original vector reference, and preserves the one keyword call's
arbitrary result/error and state. Source: base/multidimensional.jl:1081. -/
def VectorDiffKeywordObservations : Prop :=
  ∀ (E S A Value : Type) (ops : VectorDiffOps (DimensionObservationM E S) A Value)
    (array : A) (initial : S),
    let observed : VectorDiffOps
        (DimensionObservationM E (S × List (S × S × (List (String × I64) × A × Except E Value))))
        A Value := {
      keywordDiff := fun keywords actual => observeDimensionAction (ops.keywordDiff keywords actual)
        (fun reply => (keywords, actual, reply)) }
    match (diffVectorOpen observed array).run (initial, []) with
    | none => True
    | some (reply, (final, records)) =>
        ∃ one : I64, one.val = 1 ∧ records = [(initial, final, ([("dims", one)], array, reply))]

theorem VectorDiffKeywordObservations_proven : VectorDiffKeywordObservations := by
  intro E S A Value ops array initial
  unfold diffVectorOpen observeDimensionAction
  simp only [ExceptT.run_mk, List.nil_append]
  cases (ops.keywordDiff [("dims", int 1)] array).run initial with
  | none => trivial
  | some _ => exact ⟨int 1, by decide, rfl⟩

def IndexWrapperEntries : List Entry := [
  { id := "multidimensional-mixed-indices-forward-observations", juliaFile := "base/multidimensional.jl", juliaFns := ["to_indices(A, I::Tuple{Vararg{Union{Integer, CartesianIndex}}})"],
    statement := "The fast mixed-index overload forwards the entire original tuple and original array once with empty axes, retaining every nested coordinate identity, arbitrary return, exception and shared-state transition.",
    source := "base/multidimensional.jl:928", status := .proven, prop := ``MixedIndicesForwardObservations, thm := some ``MixedIndicesForwardObservations_proven,
    notes := "Every Integer subtype and actual tuple/CartesianIndex arity is included; the different three-argument target is selected on source-unfixed A and tuple element types." },
  { id := "multidimensional-single-mask-index-observations", juliaFile := "base/multidimensional.jl", juliaFns := ["to_indices(A, I::Tuple{AbstractArray{Bool}})"],
    statement := "Singleton Boolean-mask indexing obtains the actual style before conversion, preserves original array/mask references, returns the conversion result as exactly one selector, and retains first errors and shared mutations.",
    source := "base/multidimensional.jl:947", status := .proven, prop := ``SingletonMaskIndexObservations, thm := some ``singletonMaskIndexObservations_proven },
  { id := "multidimensional-default-logical-style-observations", juliaFile := "base/multidimensional.jl", juliaFns := ["_maybe_linear_logical_index(::IndexStyle, A, i)"],
    statement := "The default helper ignores its style value, calls to_index on the original untyped A/i once, and preserves every return, error and state transition.",
    source := "base/multidimensional.jl:948", status := .proven, prop := ``DefaultLogicalStyleObservations, thm := some ``DefaultLogicalStyleObservations_proven,
    notes := "Own narrow internal invariant; no mask/array restriction or callee-correctness law." },
  { id := "multidimensional-linear-logical-style-observations", juliaFile := "base/multidimensional.jl", juliaFns := ["_maybe_linear_logical_index(::IndexLinear, A, i)"],
    statement := "The linear helper ignores A, calls the fixed LogicalIndex{Int} constructor on original untyped i once, and preserves arbitrary selected return/error and shared state.",
    source := "base/multidimensional.jl:949", status := .proven, prop := ``LinearLogicalStyleObservations, thm := some ``LinearLogicalStyleObservations_proven,
    notes := "Own narrow internal invariant over every i type; neither array type nor constructor return is assumed." },
  { id := "multidimensional-abstract-getindex-observations", juliaFile := "base/multidimensional.jl", juliaFns := ["_getindex(l::IndexStyle, A::AbstractArray, I::Union{Real, AbstractArray}...)"],
    statement := "Abstract indexing retains original selectors/style, checks bounds only in the enabled context before reshape, passes the actual reshaped object to unsafe access, ignores the bounds-call return and preserves first exceptions and shared mutations.",
    source := "base/multidimensional.jl:995-998", status := .proven, prop := ``AbstractGetindexObservations, thm := some ``abstractGetindexObservations_proven,
    notes := "All source-unfixed types and actual intermediate results are quantified without correctness laws; this models the wrapper's own body, not concrete selected target implementations." },
  { id := "multidimensional-cartesian-reshape-observations", juliaFile := "base/multidimensional.jl", juliaFns := ["_maybe_reshape(::IndexCartesian, A::AbstractArray, I...)"],
    statement := "Cartesian reshape selection uses the fixed empty-tuple dimensions or computes dimensions from the exact original nonempty selector tuple, then passes the actual dimension value with the original array to dispatch, preserving errors and shared mutation.",
    source := "base/multidimensional.jl:1002", status := .proven, prop := ``CartesianReshapeObservations, thm := some ``cartesianReshapeObservations_proven },
  { id := "multidimensional-rank-reshape-observations", juliaFile := "base/multidimensional.jl", juliaFns := ["__maybe_reshape(A::AbstractArray, ::NTuple{N,Any}) where {N}"],
    statement := "Rank reshape passes exactly the witness tuple's mathematical arity as Val(N), preserves the original array and selected return/error/state, and is unaffected by all witness element values.",
    source := "base/multidimensional.jl:1004", status := .proven, prop := ``RankReshapeObservations, thm := some ``RankReshapeObservations_proven },
  { id := "multidimensional-vector-diff-keyword-observations", juliaFile := "base/multidimensional.jl", juliaFns := ["diff(a::AbstractVector)"],
    statement := "Default vector diff sends exactly one dims keyword with native Int one and the original vector to the selected keyword method, preserving its arbitrary return, error and state transition.",
    source := "base/multidimensional.jl:1081", status := .proven, prop := ``VectorDiffKeywordObservations, thm := some ``VectorDiffKeywordObservations_proven }
]
end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

inductive LogicalConstructorEvent (M R B P O E : Type) where
  | count (mask : M) (reply : AccessResult E R)
  | conversion (value : R) (reply : AccessResult E (Sum I64 B))
  | selected (element : LogicalElementParameter P) (mask : M)
      (reply : AccessResult E (Sum (LogicalObject P M) O))

def observeLogicalConstructorOps {S E M R B P O : Type}
    (ops : LogicalConstructorOps (AccessEffects S E) M R B P O) :
    LogicalConstructorOps
      (AccessEffects (S × List (S × S × LogicalConstructorEvent M R B P O E)) E) M R B P O where
  inner := {
    count := fun mask => observeAccessAction (ops.inner.count mask) (.count mask)
    toInt := fun value => observeAccessAction (ops.inner.toInt value) (.conversion value) }
  selected := fun element mask => (ops.selected element mask).map fun action =>
    observeAccessAction action (.selected element mask)

/-- The independent finite observation protocol records the two operations,
the actual native cache, exact source mask/type identity and every first-error
case. A negative successful count is retained; a non-Int conversion result is
a TypeError only after both dispatches finish. -/
def LogicalInnerTerminal {S E M R B P O : Type} (element : LogicalElementParameter P) (mask : M)
    (initial final : S) (reply : AccessResult E (LogicalObject P M))
    (records : List (S × S × LogicalConstructorEvent M R B P O E)) : Prop :=
  AccessStateThread initial final records ∧
  match (records.map (fun record => record.2.2) : List (LogicalConstructorEvent M R B P O E)) with
  | [.count actual (.error error)] => actual = mask ∧ reply = .error error
  | [.count actual (.ok counted), .conversion converted (.error error)] =>
      actual = mask ∧ converted = counted ∧ reply = .error error
  | [.count actual (.ok counted), .conversion converted (.ok (.inr _))] =>
      actual = mask ∧ converted = counted ∧ reply = .error (.inl .typeError)
  | [.count actual (.ok counted), .conversion converted (.ok (.inl count))] =>
      actual = mask ∧ converted = counted ∧
      ∃ logical, reply = .ok logical ∧ logical.element = element ∧
        logical.fields.mask = mask ∧ logical.fields.sum = count
  | _ => False

/-- A selected user constructor remains one atomic call; the complete default
inner path obeys the count/conversion/cache protocol. No law about a custom
constructor's output type, returned object, mutation or errors is assumed. -/
def LogicalConstructorTerminal {S E M R B P O : Type}
    (ops : LogicalConstructorOps (AccessEffects S E) M R B P O)
    (element : LogicalElementParameter P) (mask : M) (initial final : S)
    (reply : AccessResult E (Sum (LogicalObject P M) O))
    (records : List (S × S × LogicalConstructorEvent M R B P O E)) : Prop :=
  match ops.selected element mask with
  | some _ => records = [(initial, final, .selected element mask reply)]
  | none => match reply with
      | .ok (.inl logical) => LogicalInnerTerminal element mask initial final (.ok logical) records
      | .ok (.inr _) => False
      | .error error => LogicalInnerTerminal element mask initial final (.error error) records

/-- All Boolean AbstractArray subtypes and every count/conversion result type
are quantified, including mutation, arbitrary errors, divergence, negative
counts and malformed conversion returns. Successful construction aliases the
original mask and stores the actual native conversion result and T parameter.
Source: base/multidimensional.jl:834-837; doc/src/manual/constructors.md:135-137. -/
def LogicalInnerObservations : Prop :=
  ∀ (S E M R B P : Type) (ops : LogicalCountOps (AccessEffects S E) M R B)
    (element : LogicalElementParameter P) (mask : M) (initial : S),
    let constructor : LogicalConstructorOps (AccessEffects S E) M R B P Empty := { inner := ops }
    match accessRun (logicalConstructInner (observeLogicalConstructorOps constructor).inner element mask)
        (initial, []) with
    | none => True
    | some (reply, (final, records)) => LogicalInnerTerminal element mask initial final reply records

private theorem accessStateThreadOne {S Event : Type} (s0 s1 : S) (event : Event) :
    AccessStateThread s0 s1 [(s0,s1,event)] := dimensionStateThread_one s0 s1 event
private theorem accessStateThreadTwo {S Event : Type} (s0 s1 s2 : S) (e1 e2 : Event) :
    AccessStateThread s0 s2 [(s0,s1,e1),(s1,s2,e2)] := dimensionStateThread_two s0 s1 s2 e1 e2

private theorem logicalInnerObserved (S E M R B P O : Type)
    (ops : LogicalConstructorOps (AccessEffects S E) M R B P O)
    (element : LogicalElementParameter P) (mask : M) (initial : S) :
    match accessRun (logicalConstructInner (observeLogicalConstructorOps ops).inner element mask) (initial, []) with
    | none => True
    | some (reply, (final, records)) => LogicalInnerTerminal (O := O) element mask initial final reply records := by
  unfold logicalConstructInner observeLogicalConstructorOps observeAccessAction accessRun
  simp only [ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
    StateT.bind, Option.bind, Pure.pure, ExceptT.pure, StateT.pure]
  cases h : ops.inner.count mask initial with
  | none => simp [h]
  | some pair =>
    rcases pair with ⟨reply,middle⟩
    cases reply with
    | error error => simp [h, accessResult, LogicalInnerTerminal, accessStateThreadOne, StateT.pure]
    | ok reply =>
      cases reply with
      | error error => simp [h, accessResult, LogicalInnerTerminal, accessStateThreadOne, StateT.pure]
      | ok counted =>
        simp only [h, StateT.bind, ExceptT.bindCont, Option.bind]
        cases h2 : ops.inner.toInt counted middle with
        | none => simp [h2]
        | some pair =>
          rcases pair with ⟨reply,final⟩
          cases reply with
          | error error => simp [h2, accessResult, LogicalInnerTerminal, accessStateThreadTwo, Pure.pure, StateT.pure]
          | ok reply =>
            cases reply with
            | error error => simp [h2, accessResult, LogicalInnerTerminal, accessStateThreadTwo, Pure.pure, ExceptT.pure, ExceptT.mk, StateT.pure]
            | ok converted =>
              cases converted with
              | inl count =>
                simp [h2, accessResult, LogicalInnerTerminal, accessStateThreadTwo,
                  Pure.pure, ExceptT.pure, StateT.pure]
              | inr other =>
                change AccessStateThread initial final
                  [(initial, middle, LogicalConstructorEvent.count mask (.ok counted)),
                   (middle, final, .conversion counted (.ok (.inr other)))] ∧
                  mask = mask ∧ counted = counted ∧
                  (Except.error (.inl Error.typeError) : AccessResult E (LogicalObject P M)) =
                    .error (.inl .typeError)
                exact ⟨accessStateThreadTwo _ _ _ _ _, rfl, rfl, rfl⟩

private theorem accessRun_map {S E A B : Type} (action : AccessEffects S E A)
    (f : A → B) (state : S) :
    accessRun (do return f (← action)) state =
      (accessRun action state).map (fun (reply, final) => (reply.map f, final)) := by
  unfold accessRun
  simp only [ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
    StateT.bind, Option.bind, Pure.pure, ExceptT.pure, StateT.pure]
  cases h : action state with
  | none => rfl
  | some pair =>
    rcases pair with ⟨reply, final⟩
    cases reply with
    | error error => rfl
    | ok reply => cases reply <;> rfl

private theorem logicalDispatchObserved (S E M R B P O : Type)
    (ops : LogicalConstructorOps (AccessEffects S E) M R B P O)
    (element : LogicalElementParameter P) (mask : M) (initial : S) :
    match accessRun (logicalConstructorDispatch (observeLogicalConstructorOps ops) element mask) (initial, []) with
    | none => True
    | some (reply, (final, records)) => LogicalConstructorTerminal ops element mask initial final reply records := by
  unfold logicalConstructorDispatch
  simp only [observeLogicalConstructorOps]
  cases hs : ops.selected element mask with
  | some action =>
    simp only [hs, Option.map_some]
    unfold observeAccessAction accessRun
    simp only [ExceptT.run_mk, List.nil_append]
    cases h : action.run.run initial with
    | none => trivial
    | some pair =>
      rcases pair with ⟨reply, final⟩
      simp [LogicalConstructorTerminal, hs]
  | none =>
    simp only [hs, Option.map_none]
    rw [accessRun_map]
    have hi := logicalInnerObserved S E M R B P O ops element mask initial
    cases h : accessRun
        (logicalConstructInner (observeLogicalConstructorOps ops).inner element mask) (initial, []) with
    | none => simp only [observeLogicalConstructorOps] at h; simp only [h, Option.map_none]
    | some pair =>
      rcases pair with ⟨reply, final, records⟩
      simp only [observeLogicalConstructorOps] at h
      cases reply <;>
        simpa [observeLogicalConstructorOps, h, LogicalConstructorTerminal, hs, Except.map] using hi

theorem logicalInnerObservations_proven : LogicalInnerObservations := by
  intro S E M R B P ops element mask initial
  unfold logicalConstructInner observeLogicalConstructorOps observeAccessAction accessRun
  simp only [ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
    StateT.bind, Option.bind, Pure.pure, ExceptT.pure, StateT.pure]
  cases h : ops.count mask initial with
  | none => simp [h]
  | some pair =>
    rcases pair with ⟨reply,middle⟩
    cases reply with
    | error error => simp [h, accessResult, LogicalInnerTerminal, accessStateThreadOne, StateT.pure]
    | ok reply =>
      cases reply with
      | error error => simp [h, accessResult, LogicalInnerTerminal, accessStateThreadOne, StateT.pure]
      | ok counted =>
        simp only [h, StateT.bind, ExceptT.bindCont, Option.bind]
        cases h2 : ops.toInt counted middle with
        | none => simp [h2]
        | some pair =>
          rcases pair with ⟨reply,final⟩
          cases reply with
          | error error => simp [h2, accessResult, LogicalInnerTerminal, accessStateThreadTwo, Pure.pure, StateT.pure]
          | ok reply =>
            cases reply with
            | error error => simp [h2, accessResult, LogicalInnerTerminal, accessStateThreadTwo, Pure.pure, ExceptT.pure, ExceptT.mk, StateT.pure]
            | ok converted =>
              cases converted with
              | inl count =>
                simp [h2, accessResult, LogicalInnerTerminal, accessStateThreadTwo,
                  Pure.pure, ExceptT.pure, StateT.pure]
              | inr other =>
                change AccessStateThread initial final
                  [(initial, middle, LogicalConstructorEvent.count mask (.ok counted)),
                   (middle, final, .conversion counted (.ok (.inr other)))] ∧
                  mask = mask ∧ counted = counted ∧
                  (Except.error (.inl Error.typeError) : AccessResult E (LogicalObject P M)) =
                    .error (.inl .typeError)
                exact ⟨accessStateThreadTwo _ _ _ _ _, rfl, rfl, rfl⟩



/-- Every Boolean vector subtype selects Int metadata while retaining the
same actual mask type and identity. Selected overrides and the actual inner
count/conversion body both preserve arbitrary return/error/state behavior.
Source: base/multidimensional.jl:839. -/
def LogicalVectorObservations : Prop :=
  ∀ (S E M R B P O : Type) (ops : LogicalConstructorOps (AccessEffects S E) M R B P O)
    (mask : M) (initial : S),
    match accessRun (logicalVectorConstructor (observeLogicalConstructorOps ops) mask) (initial, []) with
    | none => True
    | some (reply, (final, records)) => LogicalConstructorTerminal ops .nativeInt mask initial final reply records

/-- Non-Boolean array types fail the LogicalIndex A bound before any count,
conversion or custom constructor. Boolean subtypes preserve the complete
selected-constructor/default-inner protocol. No storage-content predicate
or stable-mask assumption substitutes for the actual array type relation.
Source: base/multidimensional.jl:834,841. -/
def LogicalExplicitIntObservations : Prop :=
  ∀ (S E M NonBoolean R B P O : Type)
    (ops : LogicalConstructorOps (AccessEffects S E) M R B P O)
    (mask : Sum M NonBoolean) (initial : S),
    match accessRun (logicalExplicitIntConstructor (observeLogicalConstructorOps ops) mask) (initial, []) with
    | none => True
    | some (reply, (final, records)) => match mask with
        | .inl value => LogicalConstructorTerminal ops .nativeInt value initial final reply records
        | .inr _ => records = [] ∧ final = initial ∧ reply = .error (.inl .typeError)

theorem logicalVectorObservations_proven : LogicalVectorObservations := by
  intro S E M R B P O ops mask initial
  exact logicalDispatchObserved S E M R B P O ops .nativeInt mask initial

theorem logicalExplicitIntObservations_proven : LogicalExplicitIntObservations := by
  intro S E M NonBoolean R B P O ops mask initial
  cases mask with
  | inl value => exact logicalDispatchObserved S E M R B P O ops .nativeInt value initial
  | inr value => exact ⟨rfl, rfl, rfl⟩



inductive LogicalArrayEvent (Rank M R B P O E : Type) where
  | formation (head : LogicalTypeHead) (parameters : List Rank)
      (reply : AccessResult E (LogicalElementParameter P))
  | constructor (event : LogicalConstructorEvent M R B P O E)

def observeLogicalArrayOps {S E Rank M R B P O : Type}
    (ops : LogicalArrayConstructorOps (AccessEffects S E) Rank M R B P O) :
    LogicalArrayConstructorOps
      (AccessEffects (S × List (S × S × LogicalArrayEvent Rank M R B P O E)) E) Rank M R B P O where
  applyType := fun head parameters =>
    observeAccessAction (ops.applyType head parameters) (.formation head parameters)
  constructor := {
    inner := {
      count := fun mask => observeAccessAction (ops.constructor.inner.count mask)
        (fun reply => .constructor (.count mask reply))
      toInt := fun value => observeAccessAction (ops.constructor.inner.toInt value)
        (fun reply => .constructor (.conversion value reply)) }
    selected := fun element mask => (ops.constructor.selected element mask).map fun action =>
      observeAccessAction action (fun reply => .constructor (.selected element mask reply)) }

/-- Type application happens once, before any constructor effect, with the
original rank as its sole parameter. Its actual returned element type selects
the constructor. This includes non-Int/negative rank parameters and every
formation exception; valid rank-one explicit invocation requests its actual
CartesianIndex type instead of silently selecting the vector overload.
Source: base/multidimensional.jl:840; base/boot.jl:apply_type. -/
def LogicalArrayObservations : Prop :=
  ∀ (S E Rank M R B P O : Type)
    (ops : LogicalArrayConstructorOps (AccessEffects S E) Rank M R B P O)
    (rank : Rank) (mask : M) (initial : S),
    match accessRun (logicalArrayConstructor (observeLogicalArrayOps ops) rank mask) (initial, []) with
    | none => True
    | some (reply, (final, records)) =>
        AccessStateThread initial final records ∧
        match records with
        | [(before, after, .formation head parameters (.error error))] =>
            before = initial ∧ after = final ∧ head = .cartesianIndex ∧ parameters = [rank] ∧
            reply = .error error
        | (before, after, .formation head parameters (.ok element)) :: rest =>
            before = initial ∧ head = .cartesianIndex ∧ parameters = [rank] ∧
            ∃ calls : List (S × S × LogicalConstructorEvent M R B P O E),
              rest = calls.map (fun call => (call.1, call.2.1, .constructor call.2.2)) ∧
              LogicalConstructorTerminal ops.constructor element mask after final reply calls
        | _ => False

inductive LogicalDisplayEvent (IO M P C Out E : Type) where
  | collect (logical : LogicalObject P M) (reply : Except E C)
  | print (io : IO) (collected : C) (reply : Except E Out)
  | printArray (io : IO) (collected : C) (reply : Except E Out)

def logicalDisplayPhase {IO M P C Out E : Type} : LogicalDisplayEvent IO M P C Out E → Nat
  | .collect _ _ => 0
  | _ => 1

def logicalDisplayError {IO M P C Out E : Type} : LogicalDisplayEvent IO M P C Out E → Option E
  | .collect _ (.error error) | .print _ _ (.error error) | .printArray _ _ (.error error) => some error
  | _ => none

def logicalDisplayReturn {IO M P C Out E : Type} :
    LogicalDisplayEvent IO M P C Out E → Option (Except E Out)
  | .print _ _ reply | .printArray _ _ reply => some reply
  | _ => none

def LogicalDisplayArguments {IO M P C Out E : Type} (array : Bool) (io : IO)
    (logical : LogicalObject P M) (events : List (LogicalDisplayEvent IO M P C Out E)) : Prop :=
  ∀ event ∈ events, match event with
    | .collect actual _ => actual = logical
    | .print actual collected _ => array = false ∧ actual = io ∧ .collect logical (.ok collected) ∈ events
    | .printArray actual collected _ => array = true ∧ actual = io ∧ .collect logical (.ok collected) ∈ events

def observeLogicalDisplayOps {E S IO M P C Out : Type}
    (ops : LogicalDisplayOps (DimensionObservationM E S) IO M P C Out) :
    LogicalDisplayOps
      (DimensionObservationM E (S × List (S × S × LogicalDisplayEvent IO M P C Out E))) IO M P C Out where
  collect := fun logical => observeDimensionAction (ops.collect logical) (.collect logical)
  print := fun io collected => observeDimensionAction (ops.print io collected) (.print io collected)
  printArray := fun io collected => observeDimensionAction (ops.printArray io collected) (.printArray io collected)

/-- Full logical T/A and IO domain: even a stale cache and arbitrary custom
collect return are preserved as actual objects. Collection precedes print;
its first error suppresses printing, and print retains its arbitrary return
and all effects. No Array result or nothing-return law is assumed.
Source: base/multidimensional.jl:844. -/
def LogicalShowObservations : Prop :=
  ∀ (E S IO M P C Out : Type) (ops : LogicalDisplayOps (DimensionObservationM E S) IO M P C Out)
    (io : IO) (logical : LogicalObject P M) (initial : S),
    EarlySequenceObservation [0, 1] logicalDisplayPhase logicalDisplayError logicalDisplayReturn
      (LogicalDisplayArguments false io logical) initial
      ((logicalShowGeneric (observeLogicalDisplayOps ops) io logical).run (initial, []))

theorem logicalShowObservations_proven :
    Models2Group3.LogicalShowObservations := by
  intro E S IO M P C Out ops io logical initial
  exact earlySequence_two
    Models2Group3.logicalDisplayPhase Models2Group3.logicalDisplayError Models2Group3.logicalDisplayReturn
    (Models2Group3.LogicalDisplayArguments false io logical)
    (ops.collect logical) (.collect logical)
    (fun collected => ops.print io collected) (fun collected => .print io collected)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (by intro e ev hev; simp only [List.mem_singleton] at hev; subst hev; rfl)
    (by intro x r ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl
        · rfl
        · exact ⟨rfl, rfl, List.mem_cons_self⟩)
    initial

/-- The same complete-domain collection/IO protocol with print_array as the
actual final callee. No print call is substituted and no output call occurs
when collect fails. Source: base/multidimensional.jl:845. -/
def LogicalPrintArrayObservations : Prop :=
  ∀ (E S IO M P C Out : Type) (ops : LogicalDisplayOps (DimensionObservationM E S) IO M P C Out)
    (io : IO) (logical : LogicalObject P M) (initial : S),
    EarlySequenceObservation [0, 1] logicalDisplayPhase logicalDisplayError logicalDisplayReturn
      (LogicalDisplayArguments true io logical) initial
      ((logicalPrintArrayGeneric (observeLogicalDisplayOps ops) io logical).run (initial, []))

theorem logicalPrintArrayObservations_proven :
    Models2Group3.LogicalPrintArrayObservations := by
  intro E S IO M P C Out ops io logical initial
  exact earlySequence_two
    Models2Group3.logicalDisplayPhase Models2Group3.logicalDisplayError Models2Group3.logicalDisplayReturn
    (Models2Group3.LogicalDisplayArguments true io logical)
    (ops.collect logical) (.collect logical)
    (fun collected => ops.printArray io collected) (fun collected => .printArray io collected)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (by intro e ev hev; simp only [List.mem_singleton] at hev; subst hev; rfl)
    (by intro x r ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl
        · rfl
        · exact ⟨rfl, rfl, List.mem_cons_self⟩)
    initial

/-- Concrete initialized native Array{Bool} instance, reusing the installed
word/tail count, wrapping arithmetic and exact Int conversion. The generic
model above covers every other raw/mutable/custom array behavior separately. -/
def nativeLogicalCountOps {Handle : Type} {rank : Nat} :
    LogicalCountOps Result (Models1Group6.NativeLogical.Mask Handle rank) I64 Empty where
  count := fun mask => (Models1Group6.NativeLogical.countMask mask.storage).mapError fromCoreError
  toInt := fun value => .ok (.inl value)

/-- Mathematical true-cell count and original handle/type conservation for
initialized native Boolean storage. The size/rank premises are the existing
native storage representation invariants. The generic observation companion
covers changing storage, custom dispatch, errors and malformed returns; no
callee correctness law or successful-execution premise is used here.
Source: base/multidimensional.jl:826-837; base/reduce.jl:1094-1116. -/
def NativeLogicalCacheConservation : Prop :=
  ∀ (Handle P : Type) (rank : Nat) (mask : Models1Group6.NativeLogical.Mask Handle rank)
    (element : LogicalElementParameter P),
    (rank : Int) ≤ IntTy.max .i64 →
    (mask.storage.elements.length : Int) < IntTy.max .i64 →
    (rank = 0 → mask.storage.elements.length = 1) →
    ∃ logical,
      logicalConstructInner nativeLogicalCountOps element mask = .ok logical ∧
      logical.element = element ∧ logical.fields.mask.handle = mask.handle ∧
      logical.fields.sum.val = ((mask.storage.elements.filter id).length : Int)

theorem nativeLogicalCacheConservation_proven :
    Models2Group3.NativeLogicalCacheConservation := by
  intro Handle P rank mask element hrank hlen hzero
  have hm : Models1Group6.NativeLogical.MaskRepresentation mask := ⟨hrank, hlen, hzero⟩
  unfold Models2Group3.logicalConstructInner Models2Group3.nativeLogicalCountOps
  dsimp only
  rw [Models1Group6.Topic9.lr_countMask_eq]
  simp only [Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  exact Models1Group6.Topic9.lr_count_fits mask hm

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean.Registry

def entriesModels2Group3Logical : List Entry := [
  { id := "multidimensional-logical-inner-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["LogicalIndex{T,A}(mask::A) where {T,A<:AbstractArray{Bool}}"],
    statement := "LogicalIndex counts the original mask once, converts the actual result to Int and checks its native field type before retaining the same mask, exact converted cache and original T parameter. All first errors and state updates survive, including wrong-type conversion results and negative counts.",
    source := "base/multidimensional.jl:834-837; doc/src/manual/constructors.md:135-137",
    status := .proven, prop := ``Models2Group3.LogicalInnerObservations, thm := some ``Models2Group3.logicalInnerObservations_proven,
    notes := "All Boolean AbstractArray subtypes and arbitrary count/convert results, errors, mutation and divergence. No count-correctness law; immutable allocation inherits the installed LogicalIndex value boundary." },
  { id := "multidimensional-logical-vector-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["LogicalIndex(mask::AbstractVector{Bool})"],
    statement := "Boolean vector construction selects native Int metadata and the unchanged mask; selected constructors preserve arbitrary returns/state/errors, and the default executes the complete count/conversion/field-check inner body.",
    source := "base/multidimensional.jl:839", status := .proven,
    prop := ``Models2Group3.LogicalVectorObservations, thm := some ``Models2Group3.logicalVectorObservations_proven,
    notes := "Covers logicalConstructorDispatch and every vector mask subtype without type-erasing copies." },
  { id := "multidimensional-logical-array-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["LogicalIndex(mask::AbstractArray{Bool, N}) where {N}"],
    statement := "Array construction forms CartesianIndex with exactly the original rank parameter before counting or constructing, then passes the actual returned element type and original mask to selected/default construction. Type-formation errors stop all later effects.",
    source := "base/multidimensional.jl:840; base/boot.jl:apply_type", status := .todo,
    prop := ``Models2Group3.LogicalArrayObservations, thm := none,
    notes := "Includes arbitrary non-Int and negative AbstractArray rank parameters through the exact existing CoreOps.applyType primitive projection, rather than assuming valid native ranks." },
  { id := "multidimensional-logical-explicit-int-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["LogicalIndex{Int}(mask::AbstractArray)"],
    statement := "Explicit Int logical construction rejects non-Boolean array types at LogicalIndex's A bound before any constructor/count/conversion effect. Boolean subtypes retain native Int metadata and the complete selected/default protocol.",
    source := "base/multidimensional.jl:834,841", status := .proven,
    prop := ``Models2Group3.LogicalExplicitIntObservations, thm := some ``Models2Group3.logicalExplicitIntObservations_proven,
    notes := "The input Sum records the actual AbstractArray{Bool} subtype relation, not current element contents; full AbstractArray domain is represented." },
  { id := "multidimensional-logical-show-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["show(io::IO, r::LogicalIndex)"],
    statement := "Logical display collects the identical logical object, including its original mask and stale cache, then prints the actual returned object on the original IO; first errors suppress later calls and all mutations and arbitrary returns are retained.",
    source := "base/multidimensional.jl:844", status := .proven,
    prop := ``Models2Group3.LogicalShowObservations, thm := some ``Models2Group3.logicalShowObservations_proven,
    notes := "collect dispatches on source-unfixed LogicalIndex T/A parameters under the literal rule. No Array-return, print-return or collect-correctness law is assumed." },
  { id := "multidimensional-logical-print-array-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["print_array(io::IO, X::LogicalIndex)"],
    statement := "print_array on a LogicalIndex first collects the identical logical object and then calls print_array with the actual collection result and original IO, preserving exact callee choice, first errors, state and arbitrary return.",
    source := "base/multidimensional.jl:845", status := .proven,
    prop := ``Models2Group3.LogicalPrintArrayObservations, thm := some ``Models2Group3.logicalPrintArrayObservations_proven,
    notes := "Full LogicalIndex/IO parameter domain, including custom collect returning non-Array objects and stale cached counts." },
  { id := "multidimensional-logical-native-cache-conservation", juliaFile := "base/multidimensional.jl",
    juliaFns := ["LogicalIndex{T,A}"],
    statement := "With the installed initialized native Array Bool count, LogicalIndex retains its original handle and T parameter and caches precisely the mathematical number of true storage cells.",
    source := "base/multidimensional.jl:826-837; base/reduce.jl:1094-1116", status := .proven,
    prop := ``Models2Group3.NativeLogicalCacheConservation, thm := some ``Models2Group3.nativeLogicalCacheConservation_proven,
    notes := "Independent mathematical counting complements the unrestricted effect/dispatch property. Uses actual native storage representation bounds, with no success or correctness hypothesis." }
]

end JuliaLean.Proofs.base.multidimensional

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models2Group3

private theorem logicalForward_observed (E S Left Mask Value : Type)
    (ops : LogicalForwardOps (DimensionObservationM E S) Left Mask Value)
    (left : Left) (mask : BooleanMaskRef Mask) (initial : S) :
    LogicalForwardObservation ops left mask initial
      ((logicalForwardDispatch (observeLogicalForwardOps ops) left mask).run (initial, [])) := by
  induction mask with
  | terminal mask =>
      unfold logicalForwardDispatch observeLogicalForwardOps observeDimensionAction
      simp only [ExceptT.run_mk, List.nil_append]
      cases (ops.terminal left mask).run initial with
      | none => trivial
      | some pair =>
          rcases pair with ⟨reply, final⟩
          rfl
  | logical rank child count ih =>
      simp only [logicalForwardDispatch, observeLogicalForwardOps]
      cases selected : ops.selected left (.logical rank child count) with
      | none =>
          simpa [observeLogicalForwardOps, selected, LogicalForwardObservation, logicalForwardAncestry,
            logicalForwardTerminal] using ih
      | some action =>
          simp only [selected, Option.map_some]
          unfold observeDimensionAction
          simp only [ExceptT.run_mk, List.nil_append]
          cases action.run initial with
          | none => trivial
          | some pair =>
              rcases pair with ⟨reply, final⟩
              simp [LogicalForwardObservation, logicalForwardAncestry, selected]

theorem logicalForwardObservations_proven : LogicalForwardObservations := by
  intro E S Left Mask Value ops left logical replacement initial
  have observed := logicalForward_observed E S Left Mask Value ops left logical.mask initial
  exact ⟨observed, observed, rfl, rfl⟩

end JuliaLean.Proofs.base.multidimensional.Models2Group3
