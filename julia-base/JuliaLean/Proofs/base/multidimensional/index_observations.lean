import JuliaLean.Proofs.base.multidimensional.cartesian_arithmetic

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.Registry

inductive ColonEvent (E A Axes Tail Selector Value : Type) where
  | uncolon (axes : Axes) (reply : Except E Value)
  | tail (axes : Axes) (reply : Except E Tail)
  | indices (array : A) (axes : Tail) (selectors : List Selector) (reply : Except E Value)
  | splat (operands : List (Sum (List Value) Value)) (reply : Except E Value)

def colonEventPhase {E A Axes Tail Selector Value : Type} :
    ColonEvent E A Axes Tail Selector Value → Nat
  | .uncolon _ _ => 0
  | .tail _ _ => 1
  | .indices _ _ _ _ => 2
  | .splat _ _ => 3

def colonEventError {E A Axes Tail Selector Value : Type} :
    ColonEvent E A Axes Tail Selector Value → Option E
  | .uncolon _ (.error error) | .tail _ (.error error)
  | .indices _ _ _ (.error error) | .splat _ (.error error) => some error
  | _ => none

def observeColonOps {E S A Axes Tail Selector Value : Type}
    (ops : ColonIndicesOps (DimensionObservationM E S) A Axes Tail Selector Value) :
    ColonIndicesOps
      (DimensionObservationM E (S × List (S × S × ColonEvent E A Axes Tail Selector Value)))
      A Axes Tail Selector Value where
  uncolon := fun axes => observeDimensionAction (ops.uncolon axes) (.uncolon axes)
  safeTail := fun axes => observeDimensionAction (ops.safeTail axes) (.tail axes)
  toIndices := fun array axes selectors =>
    observeDimensionAction (ops.toIndices array axes selectors) (.indices array axes selectors)
  applyTupleSplat := fun operands => observeDimensionAction (ops.applyTupleSplat operands) (.splat operands)

/-- Every reached call keeps exact source operands; the singleton head and
actual tail iterable reach Core only after both prior computations finish.
The invariant includes malformed axes/iterables, arbitrary selected replies,
all shared-state effects and first exceptions, with no callee laws.
Source: base/multidimensional.jl:952-953. -/
def ColonIndicesObservations : Prop :=
  ∀ (E S A Axes Tail Selector Value : Type)
    (ops : ColonIndicesOps (DimensionObservationM E S) A Axes Tail Selector Value)
    (array : A) (axes : Axes) (selectors : List Selector) (initial : S),
    ((selectors.length : Int) + 1 ≤ IntTy.max .i64) →
    match (toIndicesColonOpen (observeColonOps ops) array axes selectors).run (initial, []) with
    | none => True
    | some (result, (final, records)) =>
        let events := records.map (fun record => record.2.2)
        ConstructorStateThread initial final records ∧
        (∃ suffix, events.map colonEventPhase ++ suffix = [0, 1, 2, 3]) ∧
        (∀ event ∈ events, match event with
          | .uncolon actual _ | .tail actual _ => actual = axes
          | .indices actual remaining actualSelectors _ =>
              actual = array ∧ actualSelectors = selectors ∧ .tail axes (.ok remaining) ∈ events
          | .splat operands _ =>
              ∃ head remainingAxes remaining,
                .uncolon axes (.ok head) ∈ events ∧
                .indices array remainingAxes selectors (.ok remaining) ∈ events ∧
                operands = [.inl [head], .inr remaining]) ∧
        (∀ (k : Nat) (event : ColonEvent E A Axes Tail Selector Value),
          events[k]? = some event → ∀ error,
            colonEventError event = some error → k + 1 = events.length ∧ result = .error error) ∧
        (match result with
         | .ok value => ∃ operands, events.length = 4 ∧ events.getLast? = some (.splat operands (.ok value))
         | .error error => ∃ event, events.getLast? = some event ∧ colonEventError event = some error)

def ColonEntries : List Entry := [
  { id := "multidimensional-colon-indices-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["to_indices(A, inds, I::Tuple{Colon, Vararg})"],
    statement := "Colon indexing preserves original axes for uncolon and safe_tail, original array/selectors for the actual tail dispatch, and the exact singleton head plus returned iterable for the final Core tuple splat. Source order, first errors and shared mutations survive arbitrary selected returns.",
    source := "base/multidimensional.jl:952-953; base/boot.jl:1257",
    status := .todo, prop := ``ColonIndicesObservations, thm := none,
    notes := "The downstream selected method is on source-unfixed A/axes/tail types; it is not advertised as a closed native specialization. Existing Core.applyIterate and fixed-arity tuple representation boundaries are explicit, with no output-size or allocation-success premise." }
]
end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.Registry

inductive ChecksizeEvent (E A Size Expected Other : Type) where
  | size (array : A) (reply : Except (Sum Error E) Size)
  | interpolate (initialPart : String) (expected : Expected) (separator : String) (actual : Size)
      (reply : Except (Sum Error E) (Sum String Other))
  | construct (other : Other) (reply : Except (Sum Error E) (Sum Error E))

def observeChecksizeOps {E S A Size Expected Other : Type}
    (ops : ChecksizeThrowOps (ConstructorObservationM E S) A Size Expected Other E) :
    ChecksizeThrowOps
      (ConstructorObservationM E (S × List (S × S × ChecksizeEvent E A Size Expected Other)))
      A Size Expected Other E where
  size := fun array => observeConstructorAction (ops.size array) (.size array)
  interpolate := fun initialPart expected separator actual =>
    observeConstructorAction (ops.interpolate initialPart expected separator actual)
      (.interpolate initialPart expected separator actual)
  constructOther := fun other => observeConstructorAction (ops.constructOther other) (.construct other)

/-- Narrow internal invariant: the helper can only throw or diverge. The
first failing call is retained; size precedes any formatting, exact literal
segments and the original expected object reach interpolation, String replies
become the exact DimensionMismatch message, and other replies reach their
actual constructor before its returned value is thrown. All errors and
shared mutations are quantified without correctness laws. Source:
base/multidimensional.jl:1043; base/array.jl:11-13. -/
def ChecksizeThrowObservations : Prop :=
  ∀ (E S A Size Expected Other Value : Type)
    (ops : ChecksizeThrowOps (ConstructorObservationM E S) A Size Expected Other E)
    (array : A) (expected : Expected) (initial : S),
    match (throwChecksizeOpen (Value := Value) (observeChecksizeOps ops) array expected).run (initial, []) with
    | none => True
    | some (result, (final, records)) =>
        ∃ error : Sum Error E, result = .error error ∧
          ((records = [(initial, final, .size array (.error error))]) ∨
           (∃ actual afterSize,
             (records = [(initial, afterSize, .size array (.ok actual)),
                (afterSize, final, .interpolate "output array is the wrong size; expected " expected
                  ", got " actual (.error error))]) ∨
             (∃ message,
               error = .inl (.dimensionMismatch message) ∧
               records = [(initial, afterSize, .size array (.ok actual)),
                 (afterSize, final, .interpolate "output array is the wrong size; expected " expected
                   ", got " actual (.ok (.inl message)))]) ∨
             (∃ other afterString reply,
               records = [(initial, afterSize, .size array (.ok actual)),
                 (afterSize, afterString, .interpolate "output array is the wrong size; expected " expected
                   ", got " actual (.ok (.inr other))),
                 (afterString, final, .construct other reply)] ∧
               (reply = .ok error ∨ reply = .error error))))

theorem checksizeThrowObservations_proven
 : ChecksizeThrowObservations := by
  intro E S A Size Expected Other Value ops array expected initial
  unfold throwChecksizeOpen observeChecksizeOps
  dsimp only
  rw [observeConstructorAction_bind_run]
  cases (ops.size array).run initial with
  | none => trivial
  | some pair =>
    rcases pair with ⟨reply, afterSize⟩
    cases reply with
    | error error => exact ⟨error, rfl, Or.inl rfl⟩
    | ok actual =>
      dsimp only
      rw [observeConstructorAction_bind_run]
      cases (ops.interpolate "output array is the wrong size; expected " expected ", got " actual).run afterSize with
      | none => trivial
      | some pair =>
        rcases pair with ⟨reply, afterString⟩
        cases reply with
        | error error => exact ⟨error, rfl, Or.inr ⟨actual, afterSize, Or.inl rfl⟩⟩
        | ok rendered =>
          cases rendered with
          | inl message =>
            exact ⟨.inl (.dimensionMismatch message), rfl,
              Or.inr ⟨actual, afterSize, Or.inr (Or.inl ⟨message, rfl, rfl⟩)⟩⟩
          | inr other =>
            dsimp only
            rw [observeConstructorAction_bind_run]
            cases (ops.constructOther other).run afterString with
            | none => trivial
            | some pair =>
              rcases pair with ⟨reply, final⟩
              cases reply with
              | error error =>
                exact ⟨error, rfl, Or.inr ⟨actual, afterSize,
                  Or.inr (Or.inr ⟨other, afterString, .error error, rfl, Or.inr rfl⟩)⟩⟩
              | ok error =>
                exact ⟨error, rfl, Or.inr ⟨actual, afterSize,
                  Or.inr (Or.inr ⟨other, afterString, .ok error, rfl, Or.inl rfl⟩)⟩⟩

def ChecksizeEntries : List Entry := [
  { id := "multidimensional-checksize-error-observations", juliaFile := "base/multidimensional.jl", juliaFns := ["throw_checksize_error(A, sz)"],
    statement := "The error helper evaluates size before formatting, preserves exact literal segments and original values, throws DimensionMismatch with the actual String result or throws the actual selected constructor return, and retains earlier exceptions and shared mutations; it cannot return normally.",
    source := "base/multidimensional.jl:1043; base/array.jl:11-13", status := .proven, prop := ``ChecksizeThrowObservations, thm := some ``checksizeThrowObservations_proven,
    notes := "Own narrow helper invariant over all size/string/constructor dispatches, without correctness laws. Known String exception construction is concrete; non-String interpolation results and arbitrary thrown values are not excluded." }
]
end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

abbrev IndexObservationM (E S : Type) := ExceptT (Sum Error E) (StateT S Option)

local instance indexObservationError {E S : Type} : MonadExceptOf Error (IndexObservationM E S) where
  throw error := ExceptT.mk fun state => some (.error (.inl error), state)
  tryCatch action handler := ExceptT.mk fun state =>
    match action.run state with
    | none => none
    | some (.ok value, state') => some (.ok value, state')
    | some (.error (.inl error), state') => (handler error).run state'
    | some (.error error, state') => some (.error error, state')

def observeIndexAction {E S Event A : Type} (action : IndexObservationM E S A)
    (event : Except (Sum Error E) A → Event) :
    IndexObservationM E (S × List (S × S × Event)) A :=
  ExceptT.mk fun (state, events) =>
    match action.run state with
    | none => none
    | some (result, state') => some (result, (state', events ++ [(state, state', event result)]))

/-- Independent per-type dimension accounting from manual/arrays.md:534-547,
799-824,874-883. A checked rank is retained as metadata, not executed as a tuple
constructor. -/
inductive IndexRankContribution where
  | fixed (count : Nat)
  | checked (rank : Models1Group6.TypeRank)

def indexRankContribution (mode : IndexRankMode) : Models1Group6.IndexMetadata → IndexRankContribution
  | .cartesian coordinates => if mode = .consumed then .fixed coordinates.length else .fixed 0
  | .cartesianArray arrayRank elementRank =>
      .checked (if mode = .consumed then elementRank else arrayRank)
  | .array rank => if mode = .consumed then .fixed 1 else .checked rank
  | .colon | .boolArray _ => .fixed 1
  | .other => if mode = .consumed then .fixed 1 else .fixed 0

def indexRankContributionCount : IndexRankContribution → Nat
  | .fixed count => count
  | .checked (.machineInt value) => value.val.toNat
  | .checked .other => 0

/-- Zero denotes the native Int assertion failure; one denotes negative rank.
The corresponding error message is deliberately not used as an oracle. -/
def indexRankFailure : IndexRankContribution → Option Nat
  | .fixed _ => none
  | .checked .other => some 0
  | .checked (.machineInt value) => if value.val < 0 then some 1 else none

def indexRankFailureClass (failure : Nat) (error : Error) : Prop :=
  (failure = 0 ∧ error = .typeError) ∨
  (failure = 1 ∧ ∃ message, error = .argumentError message)

def indexRankRequirements {C : Type} (mode : IndexRankMode) (inputs : List (IndexRankInput C)) :=
  inputs.map fun input => indexRankContribution mode (indexRankMetadata input)

def indexRankCount {C : Type} (mode : IndexRankMode) (inputs : List (IndexRankInput C)) : Nat :=
  ((indexRankRequirements mode inputs).map indexRankContributionCount).sum

def IndexRankValid {C : Type} (mode : IndexRankMode) (inputs : List (IndexRankInput C)) : Prop :=
  (indexRankRequirements mode inputs).filterMap indexRankFailure = []

def IndexRankConstructible {C : Type} (inputs : List (IndexRankInput C)) : Prop :=
  (inputs.length : Int) ≤ IntTy.max .i64 ∧
  ∀ input ∈ inputs, ∀ coordinates,
    indexRankMetadata input = Models1Group6.IndexMetadata.cartesian coordinates →
      (coordinates.length : Int) ≤ IntTy.max .i64

def IndexRankMathematicalOutcome {C V T E : Type} (mode : IndexRankMode)
    (inputs : List (IndexRankInput C))
    (actual : Except (Sum Error E) (IndexRankResult V T)) : Prop :=
  match ((indexRankRequirements mode inputs).filterMap indexRankFailure).head? with
  | some failure => ∃ error, actual = .error (.inl error) ∧ indexRankFailureClass failure error
  | none => actual = .ok (.inl (List.replicate (indexRankCount mode inputs) (.inl true)))

inductive IndexRankEvent (E C V T : Type) where
  | selected (mode : IndexRankMode) (inputs : List (IndexRankInput C))
      (result : Except (Sum Error E) (IndexRankResult V T))
  | splat (initialPart : List (Sum Bool V)) (iterable : T)
      (result : Except (Sum Error E) (List (Sum Bool V)))

def observeIndexRankOps {E S C V T : Type} (ops : IndexRankOps (IndexObservationM E S) C V T) :
    IndexRankOps (IndexObservationM E (S × List (S × S × IndexRankEvent E C V T))) C V T where
  selected := fun mode inputs => (ops.selected mode inputs).map fun action =>
    observeIndexAction action (.selected mode inputs)
  applyIterateOther := fun initialPart iterable => observeIndexAction
    (ops.applyIterateOther initialPart iterable) (.splat initialPart iterable)

/-- A flat, nonrecursive trace specification. Before a selected recursive
call, the native prefix contributes its independent mathematical dimension
sum. Exactly one custom call is possible. A non-tuple return causes exactly
one later splat at its immediate parent; known tuple ancestors only prepend
their own true-marker counts. Every exception is preserved at its actual event.
No callee behavior is assumed. -/
def IndexRankTraceMeaning {E C V T : Type} (mode : IndexRankMode)
    (inputs : List (IndexRankInput C)) (events : List (IndexRankEvent E C V T))
    (actual : Except (Sum Error E) (IndexRankResult V T)) : Prop :=
  match events with
  | [] => IndexRankMathematicalOutcome mode inputs actual
  | [.selected observedMode selected result] =>
      observedMode = mode ∧ selected ≠ [] ∧ indexRankHasCustom selected = true ∧
      ∃ initialPart, initialPart ≠ [] ∧ inputs = initialPart ++ selected ∧ IndexRankValid mode initialPart ∧
        match result with
        | .error error => actual = .error error
        | .ok (.inl fields) => actual = .ok (.inl
            (List.replicate (indexRankCount mode initialPart) (.inl true) ++ fields))
        | .ok (.inr _) => False
  | [.selected observedMode selected (.ok (.inr iterable)), .splat markers argument result] =>
      observedMode = mode ∧ selected ≠ [] ∧ indexRankHasCustom selected = true ∧ argument = iterable ∧
      ∃ initialPart parent, inputs = initialPart ++ (parent :: selected) ∧
        IndexRankValid mode (initialPart ++ [parent]) ∧
        markers = List.replicate (indexRankCount mode [parent]) (.inl true) ∧
        match result with
        | .error error => actual = .error error
        | .ok fields => actual = .ok (.inl
            (List.replicate (indexRankCount mode initialPart) (.inl true) ++ fields))
  | _ => False

/-- Full-domain rank invariant for the seven source entries, including raw
rank errors, both optional-generated branches, custom recursive returns,
non-tuple iteration, state changes and exceptions. Only actual input/coordinate
tuple arities are bounded; there is no aggregate output bound. The ordinary
tuple representation/allocation abstraction is inherited. Source:
base/multidimensional.jl:792-809; base/ntuple.jl:65-72. -/
def IndexRankCompleteProtocol : Prop :=
  ∀ (E S C V T : Type) (ops : IndexRankOps (IndexObservationM E S) C V T)
    (mode : IndexRankMode) (generated : Bool) (head : IndexRankInput C)
    (tail : List (IndexRankInput C)) (initial : S),
    IndexRankConstructible (head :: tail) →
    match (indexRankMethod (observeIndexRankOps ops) mode generated head tail).run (initial, []) with
    | none => True
    | some (result, (final, records)) =>
        RegionConversionStateThread initial final records ∧
        IndexRankTraceMeaning mode (head :: tail) (records.map fun r => r.2.2) result

/-- Every native rank tuple has the documented sum of per-index contributions,
with first relevant invalid metadata selecting TypeError or ArgumentError.
Custom array payloads and data storage cannot affect this concrete instantiation.
This independently tests both marker computations and the full recursive
implementation. -/
def IndexRankNativeAccounting : Prop :=
  ∀ (mode : IndexRankMode) (generated : Bool) (head : Models1Group6.IndexMetadata)
    (tail : List Models1Group6.IndexMetadata),
    let inputs : List (IndexRankInput Empty) := (head :: tail).map IndexRankInput.native
    IndexRankConstructible inputs →
    let ops : IndexRankOps (IndexObservationM Empty Unit) Empty Empty Empty := {
      applyIterateOther := fun _ impossible => nomatch impossible }
    match (indexRankMethod ops mode generated (.native head) (tail.map IndexRankInput.native)).run () with
    | some (result, ()) => IndexRankMathematicalOutcome mode inputs result
    | none => False

inductive IndexMetadataEvent (E R A C V T : Type) where
  | length (reference : A) (result : Except (Sum Error E) (Models1Group6.MetadataValue V))
  | fields (mode : IndexMetadataMode) (reference : A)
      (result : Except (Sum Error E) (IndexMetadataResult V T))
  | selected (mode : IndexMetadataMode) (inputs : List (Models1Group6.MetadataInput R A C))
      (result : Except (Sum Error E) (IndexMetadataResult V T))
  | splat (mode : IndexMetadataMode) (head tail : IndexMetadataResult V T)
      (result : Except (Sum Error E) (List (Models1Group6.MetadataValue V)))

def observeIndexMetadataOps {E S R A C V T : Type}
    (ops : IndexMetadataOps (IndexObservationM E S) R A C V T) :
    IndexMetadataOps (IndexObservationM E (S × List (S × S × IndexMetadataEvent E R A C V T))) R A C V T where
  length := fun reference => observeIndexAction (ops.length reference) (.length reference)
  axes := fun reference => observeIndexAction (ops.axes reference) (.fields .shape reference)
  size := fun reference => observeIndexAction (ops.size reference) (.fields .sizes reference)
  selected := fun mode inputs => (ops.selected mode inputs).map fun action =>
    observeIndexAction action (.selected mode inputs)
  applyIterate := fun mode head tail => observeIndexAction
    (ops.applyIterate mode head tail) (.splat mode head tail)

def runIndexMetadataMethod {m : Type → Type} [Monad m] [MonadExceptOf Error m]
    {R A C V T : Type} (ops : IndexMetadataOps m R A C V T)
    (mode : IndexMetadataMode) (head : Sum R A) (tail : List (Models1Group6.MetadataInput R A C)) :=
  match mode with
  | .lengths => indexLengthsMethod ops head tail
  | .shape => indexShapeMethod ops head tail
  | .sizes => indexSizesMethod ops head tail

def indexMetadataHead {R A C : Type} : Sum R A → Models1Group6.MetadataInput R A C
  | .inl value => .real value
  | .inr reference => .array reference

def indexMetadataArrays {R A C : Type} (inputs : List (Models1Group6.MetadataInput R A C)) : List A :=
  inputs.filterMap fun input => match input with | .array reference => some reference | _ => none

def indexMetadataReadReferences {E R A C V T : Type}
    (events : List (IndexMetadataEvent E R A C V T)) : List A :=
  events.filterMap fun event => match event with
    | .length reference _ | .fields _ reference _ => some reference
    | _ => none

def indexMetadataEventError {E R A C V T : Type} : IndexMetadataEvent E R A C V T → Option (Sum Error E)
  | .length _ (.error error) | .fields _ _ (.error error)
  | .selected _ _ (.error error) | .splat _ _ _ (.error error) => some error
  | _ => none

def indexMetadataEventValues {E R A C V T : Type} :
    IndexMetadataEvent E R A C V T → List (Models1Group6.MetadataValue V)
  | .length _ (.ok value) => [value]
  | .fields _ _ (.ok (.inl values)) | .selected _ _ (.ok (.inl values))
  | .splat _ _ _ (.ok values) => values
  | _ => []

def indexMetadataEventStage {E R A C V T : Type} : IndexMetadataEvent E R A C V T → Nat
  | .length _ _ | .fields _ _ _ => 0
  | .selected _ _ _ => 1
  | .splat _ _ _ _ => 2

/-- Ordered observation invariant over arbitrary getters and selected methods.
Metadata reads form a prefix of original array references. A selected call
receives an exact nonempty suffix after its complete earlier metadata reads.
All splatting is delayed until recursive evaluation finishes, and known tuple
pairs never call the dynamic primitive. Returned elements retain their origin;
raw non-tuple final results arise only by scalar forwarding. -/
def IndexMetadataTraceMeaning {E R A C V T : Type} (mode : IndexMetadataMode)
    (inputs : List (Models1Group6.MetadataInput R A C))
    (events : List (IndexMetadataEvent E R A C V T))
    (actual : Except (Sum Error E) (IndexMetadataResult V T)) : Prop :=
  (∃ rest, indexMetadataArrays inputs = indexMetadataReadReferences events ++ rest) ∧
  (events.filterMap (fun event => match event with | .selected _ _ _ => some () | _ => none)).length ≤ 1 ∧
  (∀ (i j : Nat) (left right : IndexMetadataEvent E R A C V T), i < j → events[i]? = some left → events[j]? = some right →
    indexMetadataEventStage left ≤ indexMetadataEventStage right) ∧
  (∀ event ∈ events,
    match event with
    | .length _ _ => mode = .lengths
    | .fields observedMode _ _ => observedMode = mode ∧ mode ≠ .lengths
    | .selected observedMode suffix _ => observedMode = mode ∧ suffix ≠ [] ∧
        ∃ initialPart, initialPart ≠ [] ∧ inputs = initialPart ++ suffix ∧
          indexMetadataArrays initialPart = indexMetadataReadReferences events
    | .splat observedMode head tail _ => observedMode = mode ∧
        ¬ (∃ a b, head = .inl a ∧ tail = .inl b)) ∧
  (∀ i event error, events[i]? = some event → indexMetadataEventError event = some error →
    i + 1 = events.length ∧ actual = .error error) ∧
  (match actual with
    | .error _ => True
    | .ok (.inl values) => ∀ value ∈ values,
        value = .integer (int 1) ∨ value ∈ events.flatMap indexMetadataEventValues
    | .ok (.inr value) => mode ≠ .lengths ∧ indexMetadataReadReferences events = [] ∧
        ∃ suffix, events = [.selected mode suffix (.ok (.inr value))])

/-- Every metadata action, selected dispatch, primitive expansion, error and
mutable state is arbitrary. Successful and failing observations obey original
argument order and exact state/error preservation without a callee law. The
only size premise is the source argument tuple's machine arity. Source:
base/multidimensional.jl:813-824. -/
def IndexMetadataCompleteProtocol : Prop :=
  ∀ (E S R A C V T : Type)
    (ops : IndexMetadataOps (IndexObservationM E S) R A C V T)
    (mode : IndexMetadataMode) (head : Sum R A)
    (tail : List (Models1Group6.MetadataInput R A C)) (initial : S),
    ((tail.length + 1 : Nat) : Int) ≤ IntTy.max .i64 →
    match (runIndexMetadataMethod (observeIndexMetadataOps ops) mode head tail).run (initial, []) with
    | none => True
    | some (result, (final, records)) =>
        RegionConversionStateThread initial final records ∧
        IndexMetadataTraceMeaning mode (indexMetadataHead head :: tail)
          (records.map fun record => record.2.2) result

/-- Concrete documented tuple metadata instantiation at the inherited
AbstractArray interface. The primitive field is an unreachable adversarial
trap; the registered property requires no splat event, so an accidental call
cannot be hidden by a convenient concatenation implementation. -/
def indexMetadataTupleOps {E S R A C V : Type}
    (runtime : Models1Group6.ArrayMetadataRuntime (IndexObservationM E S) A V
      (Models1Group6.MetadataValue V)) : IndexMetadataOps (IndexObservationM E S) R A C V Empty where
  length := runtime.length
  axes := fun reference => return .inl (← runtime.axes reference)
  size := fun reference => return .inl (← runtime.size reference)
  applyIterate := fun _ _ _ => throw (.methodError "unreachable known tuple expansion")

def indexMetadataObservedChunks {E R A C V : Type}
    (events : List (IndexMetadataEvent E R A C V Empty)) : List (List (Models1Group6.MetadataValue V)) :=
  events.filterMap fun event => match event with
    | .length _ (.ok value) => some [value]
    | .fields _ _ (.ok (.inl values)) => some values
    | _ => none

/-- Positional source promise, independent of recursive execution: scalars
contribute one length and no shape/size fields; an array contributes the
metadata chunk observed at its ordinal among the original array arguments.
No axis contents or integer metadata magnitudes are restricted. -/
def IndexMetadataPositionalValues {R A C V : Type} (mode : IndexMetadataMode)
    (inputs : List (Models1Group6.MetadataInput R A C))
    (chunks : List (List (Models1Group6.MetadataValue V))) : List (Models1Group6.MetadataValue V) :=
  inputs.zipIdx.flatMap fun (input, position) =>
    match input with
    | .real _ => if mode = .lengths then [.integer (int 1)] else []
    | .array _ => chunks[(indexMetadataArrays (inputs.take position)).length]?.getD []
    | .unsupported _ => []

/-- Exact metadata ordering and returned values for the complete documented
Tuple-valued interface, including arbitrary errors/state changes and unsupported
reached tails. This tests every returned value position and every array receiver,
not merely result length. Raw metadata remains arbitrary, with no positivity,
one-based indexing, successful-getter, or allocation-size premise. Source:
base/multidimensional.jl:813-824; doc/src/manual/arrays.md:534-547. -/
def IndexMetadataTupleValuesCorrect : Prop :=
  ∀ (E S R A C V : Type)
    (runtime : Models1Group6.ArrayMetadataRuntime (IndexObservationM E S) A V
      (Models1Group6.MetadataValue V)) (mode : IndexMetadataMode) (head : Sum R A)
    (tail : List (Models1Group6.MetadataInput R A C)) (initial : S),
    ((tail.length + 1 : Nat) : Int) ≤ IntTy.max .i64 →
    let inputs := indexMetadataHead head :: tail
    match (runIndexMetadataMethod (observeIndexMetadataOps
        (indexMetadataTupleOps (R := R) (C := C) runtime)) mode head tail).run (initial, []) with
    | none => True
    | some (result, (final, records)) =>
        let events := records.map fun record => record.2.2
        RegionConversionStateThread initial final records ∧
        (∀ event ∈ events, indexMetadataEventStage event = 0) ∧
        (match result with
        | .ok (.inl values) =>
            (∀ input ∈ inputs, ∀ other, input ≠ Models1Group6.MetadataInput.unsupported other) ∧
            indexMetadataReadReferences events = indexMetadataArrays inputs ∧
            values = IndexMetadataPositionalValues mode inputs (indexMetadataObservedChunks events)
        | .ok (.inr impossible) => nomatch impossible
        | .error error =>
            (∃ event, events.getLast? = some event ∧ indexMetadataEventError event = some error) ∨
            (∃ other, Models1Group6.MetadataInput.unsupported other ∈ inputs) ∧
              error = .inl (.methodError (match mode with
                | .lengths => "index_lengths" | .shape => "index_shape" | .sizes => "index_sizes")))

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean.Registry

def entriesModels2Group3IndexMetadata : List Entry := [
  { id := "multidimensional-index-rank-protocol", juliaFile := "base/multidimensional.jl",
    juliaFns := ["index_ndims", "index_dimsum"],
    statement := "Every rank entry preserves first rank failure, exact selected recursive suffix, marker counts, delayed non-tuple splatting, raw results, exceptions and state for arbitrary custom dispatch.",
    source := "base/multidimensional.jl:792-809; base/ntuple.jl:65-72; doc/src/manual/arrays.md:534-547,799-824,874-883",
    status := .todo, prop := ``Models2Group3.IndexRankCompleteProtocol, thm := none,
    notes := "Concrete native marker map and Val-rank validation are installed; ordinary tuple allocation is the inherited representation abstraction. Dynamic non-tuple splat uses the established Core.applyIterate projection. No aggregate output-size premise or callee law." },
  { id := "multidimensional-index-rank-native-counts", juliaFile := "base/multidimensional.jl",
    juliaFns := ["index_ndims", "index_dimsum"],
    statement := "Native rank tuples have exactly the independent sum of per-type dimensions, all true markers, and the first relevant TypeError or negative-rank ArgumentError.",
    source := "base/multidimensional.jl:792-809; base/ntuple.jl:65-72; doc/src/manual/arrays.md:534-547,799-824,874-883",
    status := .todo, prop := ``Models2Group3.IndexRankNativeAccounting, thm := none,
    notes := "Includes both generated branches, all raw rank tags, ignored Boolean-array ranks and separate array/Cartesian element ranks. Only input tuple representation bounds." },
  { id := "multidimensional-index-metadata-protocol", juliaFile := "base/multidimensional.jl",
    juliaFns := ["index_lengths", "index_shape", "index_sizes"],
    statement := "All metadata methods preserve original references and recursive suffixes, delayed splat order, raw malformed returns, first exceptions and complete state changes for arbitrary effectful callees.",
    source := "base/multidimensional.jl:813-824",
    status := .todo, prop := ``Models2Group3.IndexMetadataCompleteProtocol, thm := none,
    notes := "Own recursion and empty/unsupported Base branches are explicit. AbstractArray metadata and genuinely selected nonempty recursive targets remain open interfaces with no correctness law. Known tuples concatenate structurally; non-tuples retain the established Core.applyIterate projection." },
  { id := "multidimensional-index-metadata-values", juliaFile := "base/multidimensional.jl",
    juliaFns := ["index_lengths", "index_shape", "index_sizes"],
    statement := "At the documented tuple-valued metadata interface every returned value has its exact positional source, arrays are observed in original order, scalars contribute native one only to lengths, and all errors retain earlier state.",
    source := "base/multidimensional.jl:813-824; doc/src/manual/arrays.md:534-547",
    status := .todo, prop := ``Models2Group3.IndexMetadataTupleValuesCorrect, thm := none,
    notes := "Independent positional/chunk formula covers arbitrary raw metadata, getter errors, unsupported tails and mutable state; no one-based, purity, positivity, no-overflow or successful-allocation assumptions." }
]
end JuliaLean.Proofs.base.multidimensional
