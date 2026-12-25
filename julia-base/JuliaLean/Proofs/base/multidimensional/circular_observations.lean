import JuliaLean.Proofs.base.multidimensional.recovered_wrappers

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.Registry

/-- Empty shifts preserve original operands and the actual copy call's
single transition, including arbitrary returns, aliases, errors after mutation
and divergence. No copy correctness law is assumed. Source:
base/multidimensional.jl:1246. -/
def CircshiftEmptyObservations : Prop :=
  ∀ (E S Dest Src Value : Type)
    (ops : EmptyCircshiftOps (DimensionObservationM E S) Dest Src Value)
    (dest : Dest) (src : Src) (initial : S),
    let observed : EmptyCircshiftOps
        (DimensionObservationM E (S × List (S × S × (Dest × Src × Except E Value)))) Dest Src Value := {
      copyto := fun destination source => observeDimensionAction (ops.copyto destination source)
        (fun reply => (destination, source, reply)) }
    match (circshiftEmptyOpen observed dest src).run (initial, []) with
    | none => True
    | some (reply, (final, records)) => records = [(initial, final, (dest, src, reply))]

theorem circshiftEmptyObservations_proven :
    Models2Group3.CircshiftEmptyObservations := by
  intro E S Dest Src Value ops dest src initial
  unfold Models2Group3.circshiftEmptyOpen Models2Group3.observeDimensionAction
  simp only [ExceptT.run_mk, List.nil_append]
  cases (ops.copyto dest src).run initial with
  | none => trivial
  | some _ => rfl

inductive CircshiftBaseEvent (E Dest Src Ranges Indices Value : Type) where
  | construct (ranges : Ranges) (reply : Except E Indices)
  | copy (dest : Dest) (destIndices : Indices) (src : Src) (srcIndices : Indices) (reply : Except E Value)

def observeCircshiftBaseOps {E S Dest Src Ranges Indices Value : Type}
    (ops : CircshiftBaseOps (DimensionObservationM E S) Dest Src Ranges Indices Value) :
    CircshiftBaseOps
      (DimensionObservationM E
        (S × List (S × S × CircshiftBaseEvent E Dest Src Ranges Indices Value)))
      Dest Src Ranges Indices Value where
  construct := fun ranges => observeDimensionAction (ops.construct ranges) (.construct ranges)
  copyto := fun dest di src si => observeDimensionAction (ops.copyto dest di src si) (.copy dest di src si)

/-- Narrow fallback invariant: destination construction precedes source
construction, copy receives their exact results and original arrays, and first
failures suppress later calls. Both unused arguments may be replaced without
any effect. Full arbitrary type/result/error/state domain, without callee laws.
Source: base/multidimensional.jl:1297-1299. -/
def CircshiftBaseObservations : Prop :=
  ∀ (E S Dest Src Ranges Indices Value Unused Shift : Type)
    (ops : CircshiftBaseOps (DimensionObservationM E S) Dest Src Ranges Indices Value)
    (dest : Dest) (rdest : Ranges) (src : Src) (rsrc : Ranges)
    (unused replacement : Unused) (shift replacementShift : Shift) (initial : S),
    let observed := observeCircshiftBaseOps ops
    let result := (circshiftBaseOpen observed dest rdest src rsrc unused shift).run (initial, [])
    result = (circshiftBaseOpen observed dest rdest src rsrc replacement replacementShift).run (initial, []) ∧
    match result with
    | none => True
    | some (reply, (final, records)) =>
        (∃ error, reply = .error error ∧ records = [(initial, final, .construct rdest (.error error))]) ∨
        (∃ di afterDest,
          (∃ error, reply = .error error ∧ records = [(initial, afterDest, .construct rdest (.ok di)),
              (afterDest, final, .construct rsrc (.error error))]) ∨
          (∃ si afterSrc,
            records = [(initial, afterDest, .construct rdest (.ok di)),
              (afterDest, afterSrc, .construct rsrc (.ok si)),
              (afterSrc, final, .copy dest di src si reply)]))

theorem circshiftBaseObservations_proven :
    Models2Group3.CircshiftBaseObservations := by
  intro E S Dest Src Ranges Indices Value Unused Shift ops dest rdest src rsrc unused replacement shift replacementShift initial
  refine ⟨rfl, ?_⟩
  unfold Models2Group3.circshiftBaseOpen Models2Group3.observeCircshiftBaseOps
  dsimp only
  rw [observeDimensionAction_bind_run]
  cases (ops.construct rdest).run initial with
  | none => trivial
  | some p1 =>
      rcases p1 with ⟨r1, s1⟩
      cases r1 with
      | error e => exact Or.inl ⟨e, rfl, rfl⟩
      | ok di =>
          dsimp only
          rw [observeDimensionAction_bind_run]
          cases (ops.construct rsrc).run s1 with
          | none => trivial
          | some p2 =>
              rcases p2 with ⟨r2, s2⟩
              cases r2 with
              | error e => exact Or.inr ⟨di, s1, Or.inl ⟨e, rfl, rfl⟩⟩
              | ok si =>
                  dsimp only
                  rw [observeDimensionAction_run]
                  cases (ops.copyto dest di src si).run s2 with
                  | none => trivial
                  | some _ => exact Or.inr ⟨di, s1, Or.inr ⟨si, s2, rfl⟩⟩

def CircshiftEntries : List Entry := [
  { id := "multidimensional-empty-circshift-observations", juliaFile := "base/multidimensional.jl", juliaFns := ["circshift!(dest::AbstractArray, src, ::Tuple{})"],
    statement := "Empty-shift circular copying calls the actual copyto! method once on original destination/source, retaining arbitrary return/error and the exact shared-state transition, including aliases and errors after mutation.",
    source := "base/multidimensional.jl:1246", status := .proven, prop := ``CircshiftEmptyObservations, thm := some ``circshiftEmptyObservations_proven,
    notes := "Full unfixed AbstractArray/source domain under the literal dispatch rule; no copy correctness law or native-only restriction." },
  { id := "multidimensional-circshift-fallback-observations", juliaFile := "base/multidimensional.jl", juliaFns := ["_circshift!(dest, rdest, src, rsrc, inds, shiftamt)"],
    statement := "Circular-copy fallback constructs destination indices before source indices, then copies with exact returned indices and original arrays; first failures retain mutations, and both unused arguments are irrelevant.",
    source := "base/multidimensional.jl:1297-1299", status := .proven, prop := ``CircshiftBaseObservations, thm := some ``circshiftBaseObservations_proven,
    notes := "Own narrow internal invariant over all actual types, selected constructor/copy targets and raw outcomes, without correctness laws." }
]
end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.Registry

inductive CircshiftEvent (E Dest Src Integer Rank V Output : Type) where
  | sourceAxes (src : Src) (reply : AccessResult E V)
  | destAxes (dest : Dest) (reply : AccessResult E V)
  | equal (left right : V) (reply : AccessResult E (Sum Bool V))
  | empty (src : Src) (reply : AccessResult E (Sum Bool V))
  | val (rank : Rank) (reply : AccessResult E V)
  | fill (shifts : List Integer) (zero : I64) (val : V) (reply : AccessResult E V)
  | shift (dest : Dest) (rdest : List Unit) (src : Src) (rsrc : List Unit)
      (axes padded : V) (reply : AccessResult E Output)
  | format (initialPart : String) (sourceAxes : V) (separator : String) (destAxes : V) (suffix : String)
      (reply : AccessResult E (Sum String V))
  | constructError (value : V) (reply : AccessResult E (Sum Error E))

def circshiftEventPhase {E Dest Src Integer Rank V Output : Type} :
    CircshiftEvent E Dest Src Integer Rank V Output → Nat
  | .sourceAxes _ _ => 0
  | .destAxes _ _ => 1
  | .equal _ _ _ => 2
  | .format _ _ _ _ _ _ => 3
  | .constructError _ _ => 4
  | .empty _ _ => 5
  | .val _ _ => 6
  | .fill _ _ _ _ => 7
  | .shift _ _ _ _ _ _ _ => 8

def circshiftEventError {E Dest Src Integer Rank V Output : Type} :
    CircshiftEvent E Dest Src Integer Rank V Output → Option (Sum Error E)
  | .sourceAxes _ (.error error) | .destAxes _ (.error error)
  | .equal _ _ (.error error) | .empty _ (.error error) | .val _ (.error error)
  | .fill _ _ _ (.error error) | .shift _ _ _ _ _ _ (.error error)
  | .format _ _ _ _ _ (.error error) | .constructError _ (.error error) => some error
  | _ => none

def circshiftControlNonBool {E Dest Src Integer Rank V Output : Type} :
    CircshiftEvent E Dest Src Integer Rank V Output → Prop
  | .equal _ _ (.ok (.inr _)) | .empty _ (.ok (.inr _)) => True
  | _ => False

def observeCircshiftGenericOps {E S Dest Src Integer Rank V Output : Type}
    (ops : CircshiftGenericOps (AccessEffects S E) Dest Src Integer Rank V Output E) :
    CircshiftGenericOps
      (AccessEffects (S × List (S × S × CircshiftEvent E Dest Src Integer Rank V Output)) E)
      Dest Src Integer Rank V Output E where
  same := ops.same
  axesSrc := fun src => observeAccessAction (ops.axesSrc src) (.sourceAxes src)
  axesDest := fun dest => observeAccessAction (ops.axesDest dest) (.destAxes dest)
  equalAxes := fun left right => observeAccessAction (ops.equalAxes left right) (.equal left right)
  isempty := fun src => observeAccessAction (ops.isempty src) (.empty src)
  val := fun rank => observeAccessAction (ops.val rank) (.val rank)
  fill := fun shifts zero val => observeAccessAction (ops.fill shifts zero val) (.fill shifts zero val)
  shift := fun dest rd src rs axes padded =>
    observeAccessAction (ops.shift dest rd src rs axes padded) (.shift dest rd src rs axes padded)
  formatMismatch := fun p source sep dest tail =>
    observeAccessAction (ops.formatMismatch p source sep dest tail) (.format p source sep dest tail)
  argumentError := fun value => observeAccessAction (ops.argumentError value) (.constructError value)

/-- Every event retains exact source argument provenance and the Boolean
branch decision required to reach it. Repeated destination axes are observed
again, not reused from the first call. -/
def CircshiftDataflow {E Dest Src Integer Rank V Output : Type}
    (dest : Dest) (src : Src) (rank : Rank) (shifts : List Integer)
    (events : List (CircshiftEvent E Dest Src Integer Rank V Output)) : Prop :=
  ∀ event ∈ events, match event with
  | .sourceAxes actual _ => actual = src
  | .destAxes actual _ => actual = dest
  | .equal left right _ =>
      .destAxes dest (.ok left) ∈ events ∧ .sourceAxes src (.ok right) ∈ events
  | .format initialPart source separator repeated suffix _ =>
      initialPart = "indices of src and dest must match (got " ∧ separator = " and " ∧ suffix = ")" ∧
      .sourceAxes src (.ok source) ∈ events ∧ events[3]? = some (.destAxes dest (.ok repeated)) ∧
      ∃ original, .equal original source (.ok (.inl false)) ∈ events
  | .constructError value _ =>
      ∃ source repeated, .format "indices of src and dest must match (got " source
        " and " repeated ")" (.ok (.inr value)) ∈ events
  | .empty actual _ =>
      actual = src ∧ ∃ left right, .equal left right (.ok (.inl true)) ∈ events
  | .val actual _ => actual = rank ∧ .empty src (.ok (.inl false)) ∈ events
  | .fill actual zero val _ =>
      actual = shifts ∧ zero.val = 0 ∧ .val rank (.ok val) ∈ events
  | .shift actualDest rd actualSrc rs axes padded _ =>
      actualDest = dest ∧ actualSrc = src ∧ rd = [] ∧ rs = [] ∧
      .sourceAxes src (.ok axes) ∈ events ∧
      ∃ val, .fill shifts (int 0) val (.ok padded) ∈ events

/-- First failures and branch outcomes from actual observations, including
non-Bool control values and constructor returns. -/
def CircshiftOutcome {E Dest Src Integer Rank V Output : Type}
    (dest : Dest) (src : Src)
    (events : List (CircshiftEvent E Dest Src Integer Rank V Output))
    (result : AccessResult E (Sum Dest Output)) : Prop :=
  (∀ (k : Nat) (event : CircshiftEvent E Dest Src Integer Rank V Output),
    events[k]? = some event →
    (∀ error, circshiftEventError event = some error → k + 1 = events.length ∧ result = .error error) ∧
    (circshiftControlNonBool event → k + 1 = events.length ∧ result = .error (.inl .typeError))) ∧
  (match result with
   | .ok (.inl value) => value = dest ∧ events.getLast? = some (.empty src (.ok (.inl true)))
   | .ok (.inr value) =>
       events.length = 7 ∧ ∃ axes padded,
         events.getLast? = some (.shift dest [] src [] axes padded (.ok value))
   | .error error =>
       ∃ event, events.getLast? = some event ∧
         (circshiftEventError event = some error ∨
          (circshiftControlNonBool event ∧ error = .inl .typeError) ∨
          (∃ source repeated message,
            event = .format "indices of src and dest must match (got " source " and " repeated ")"
              (.ok (.inl message)) ∧ error = .inl (.argumentError message)) ∨
          (∃ value, event = .constructError value (.ok error))))

/-- Full selected DimsInteger body: no input is restricted to one-based axes,
native metadata, a nonempty source, nonaliasing or successful dispatch. The
Core identity branch has no effects. Rank and Integer subtype are unfixed;
only actual input tuple arity is bounded. Source:
base/multidimensional.jl:1257-1263. -/
def CircshiftGenericObservations : Prop :=
  ∀ (E S Dest Src Integer Rank V Output : Type)
    (ops : CircshiftGenericOps (AccessEffects S E) Dest Src Integer Rank V Output E)
    (dest : Dest) (src : Src) (rank : Rank) (shifts : List Integer) (initial : S),
    TupleArity shifts →
    let observed := accessRun (circshiftGeneric (observeCircshiftGenericOps ops) dest src rank shifts)
      (initial, [])
    if ops.same dest src then
      observed = some (.error (.inl (.argumentError "dest and src must be separate arrays")), (initial, []))
    else
      match observed with
      | none => True
      | some (result, (final, records)) =>
          let events := records.map (fun record => record.2.2)
          AccessStateThread initial final records ∧
          ((∃ suffix, events.map circshiftEventPhase ++ suffix = [0, 1, 2, 1, 3, 4]) ∨
           (∃ suffix, events.map circshiftEventPhase ++ suffix = [0, 1, 2, 5, 6, 7, 8])) ∧
          CircshiftDataflow dest src rank shifts events ∧ CircshiftOutcome dest src events result

def GenericCircshiftEntries : List Entry := [
  { id := "multidimensional-circshift-generic-observations", juliaFile := "base/multidimensional.jl",
    juliaFns := ["circshift!(dest::AbstractArray{T,N}, src, shiftamt::DimsInteger) where {T,N}"],
    statement := "Circular-shift setup rejects identical objects before effects, preserves source/destination axes order and mismatch rereads, returns the original destination for empty source, otherwise forms actual Val/padding and invokes _circshift! with original objects and empty accumulators. Raw results, first errors, Boolean failures, formatting effects and shared mutations survive.",
    source := "base/multidimensional.jl:1257-1263", status := .todo, prop := ``CircshiftGenericObservations, thm := none,
    notes := "All source-unfixed types, Integer fields, ranks and operations are quantified without correctness laws. Existing Core identity/type boundaries remain explicit; no success, nonaliasing, no-overflow or output-size premise." }
]
end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

inductive CircularCopyEvent (D S AS AD R L Z F H HS B M E O : Type) where
  | axesSrc (source : S) (reply : Except (Sum Error E) AS)
  | axesDest (destination : D) (reply : Except (Sum Error E) AD)
  | sizeSrc (axes : AS) (reply : Except (Sum Error E) Z)
  | sizeDest (axes : AD) (reply : Except (Sum Error E) Z)
  | different (source destination : Z) (reply : Except (Sum Error E) (Sum Bool B))
  | format (opening : String) (source : Z) (middle : String) (destination : Z) (closing : String)
      (reply : Except (Sum Error E) M)
  | exception (message : M) (reply : Except (Sum Error E) (Sum Error E))
  | shifts (source : AS) (destination : AD) (reply : Except (Sum Error E) HS)
  | all (shifts : HS) (reply : Except (Sum Error E) (Sum Bool B))
  | copy (destination : D) (source : S) (reply : Except (Sum Error E) O)
  | recursive (destination : D) (destinationEmpty : Unit) (destinationAxes : AD)
      (source : S) (sourceEmpty : Unit) (sourceAxes : AS) (reply : Except (Sum Error E) O)
  | first (range : R) (reply : Except (Sum Error E) F)
  | subtract (source destination : F) (reply : Except (Sum Error E) H)
  | zero (shift : H) (literal : I64) (reply : Except (Sum Error E) (Sum Bool B))
  | length (range : R) (reply : Except (Sum Error E) L)

def observeCircularCopyOps {W D S AS AD R L Z F H HS B M E O : Type}
    (ops : CircularCopyOps (ConstructorObservationM E W) D S AS AD R L Z F H HS B M E O) :
    CircularCopyOps
      (ConstructorObservationM E (W × List (W × W × CircularCopyEvent D S AS AD R L Z F H HS B M E O)))
      D S AS AD R L Z F H HS B M E O where
  same := ops.same
  axesSrc := fun source => observeConstructorAction (ops.axesSrc source) (.axesSrc source)
  axesDest := fun destination => observeConstructorAction (ops.axesDest destination) (.axesDest destination)
  length := fun range => observeConstructorAction (ops.length range) (.length range)
  mapLengthSrc := fun _ axes => observeConstructorAction (ops.mapLengthSrc ops.length axes) (.sizeSrc axes)
  mapLengthDest := fun _ axes => observeConstructorAction (ops.mapLengthDest ops.length axes) (.sizeDest axes)
  different := fun source destination =>
    observeConstructorAction (ops.different source destination) (.different source destination)
  formatMismatch := fun opening source middle destination closing => observeConstructorAction
    (ops.formatMismatch opening source middle destination closing) (.format opening source middle destination closing)
  dimensionMismatch := fun message => observeConstructorAction (ops.dimensionMismatch message) (.exception message)
  first := fun range => observeConstructorAction (ops.first range) (.first range)
  subtract := fun source destination => observeConstructorAction (ops.subtract source destination) (.subtract source destination)
  mapShift := fun _ source destination =>
    observeConstructorAction (ops.mapShift (circularCopyShift ops) source destination) (.shifts source destination)
  equalZero := fun shift literal => observeConstructorAction (ops.equalZero shift literal) (.zero shift literal)
  all := fun _ shifts => observeConstructorAction (ops.all (circularCopyZero ops) shifts) (.all shifts)
  copy := fun destination source => observeConstructorAction (ops.copy destination source) (.copy destination source)
  recursive := fun destination destinationEmpty destinationAxes source sourceEmpty sourceAxes =>
    observeConstructorAction (ops.recursive destination destinationEmpty destinationAxes source sourceEmpty sourceAxes)
      (.recursive destination destinationEmpty destinationAxes source sourceEmpty sourceAxes)

def circularCopyPhase {D S AS AD R L Z F H HS B M E O : Type} :
    CircularCopyEvent D S AS AD R L Z F H HS B M E O → Nat
  | .axesSrc _ _ => 0 | .axesDest _ _ => 1 | .sizeSrc _ _ => 2 | .sizeDest _ _ => 3
  | .different _ _ _ => 4 | .format _ _ _ _ _ _ => 5 | .exception _ _ => 6
  | .shifts _ _ _ => 7 | .all _ _ => 8 | .copy _ _ _ => 9 | .recursive _ _ _ _ _ _ _ => 10
  | .first _ _ => 11 | .subtract _ _ _ => 12 | .zero _ _ _ => 13 | .length _ _ => 14

def circularCopyEventError {D S AS AD R L Z F H HS B M E O : Type} :
    CircularCopyEvent D S AS AD R L Z F H HS B M E O → Option (Sum Error E)
  | .axesSrc _ (.error error) | .axesDest _ (.error error)
  | .sizeSrc _ (.error error) | .sizeDest _ (.error error)
  | .different _ _ (.error error) | .format _ _ _ _ _ (.error error)
  | .exception _ (.error error) | .shifts _ _ (.error error) | .all _ (.error error)
  | .copy _ _ (.error error) | .recursive _ _ _ _ _ _ (.error error)
  | .first _ (.error error) | .subtract _ _ (.error error) | .zero _ _ (.error error)
  | .length _ (.error error) => some error
  | _ => none

def CircularCopyArguments {D S AS AD R L Z F H HS B M E O : Type}
    (destination : D) (source : S) (events : List (CircularCopyEvent D S AS AD R L Z F H HS B M E O)) : Prop :=
  ∀ event ∈ events, match event with
    | .axesSrc actual _ => actual = source
    | .axesDest actual _ => actual = destination
    | .sizeSrc axes _ => .axesSrc source (.ok axes) ∈ events
    | .sizeDest axes _ => .axesDest destination (.ok axes) ∈ events
    | .different sourceSize destinationSize _ =>
        (∃ axes, .sizeSrc axes (.ok sourceSize) ∈ events) ∧
        (∃ axes, .sizeDest axes (.ok destinationSize) ∈ events)
    | .format opening sourceSize middle destinationSize closing _ =>
        opening = "src and dest must have the same sizes (got " ∧ middle = " and " ∧ closing = ")" ∧
        .different sourceSize destinationSize (.ok (.inl true)) ∈ events
    | .exception message _ => ∃ a b c d e, .format a b c d e (.ok message) ∈ events
    | .shifts sourceAxes destinationAxes _ =>
        .axesSrc source (.ok sourceAxes) ∈ events ∧ .axesDest destination (.ok destinationAxes) ∈ events ∧
        ∃ a b, .different a b (.ok (.inl false)) ∈ events
    | .all shifts _ => ∃ a b, .shifts a b (.ok shifts) ∈ events
    | .copy actualDestination actualSource _ => actualDestination = destination ∧ actualSource = source ∧
        ∃ shifts, .all shifts (.ok (.inl true)) ∈ events
    | .recursive actualDestination _ destinationAxes actualSource _ sourceAxes _ =>
        actualDestination = destination ∧ actualSource = source ∧
        .axesSrc source (.ok sourceAxes) ∈ events ∧ .axesDest destination (.ok destinationAxes) ∈ events ∧
        ∃ shifts, .all shifts (.ok (.inl false)) ∈ events
    | _ => False

def CircularCopyFinalError {D S AS AD R L Z F H HS B M E O : Type}
    (event : CircularCopyEvent D S AS AD R L Z F H HS B M E O) (error : Sum Error E) : Prop :=
  circularCopyEventError event = some error ∨
  (match event with
   | .different _ _ (.ok (.inr _)) | .all _ (.ok (.inr _)) => error = .inl .typeError
   | .exception _ (.ok actual) => error = actual
   | _ => False)

/-- Independently enumerated branch language and actual-value dataflow. A
mismatch constructs its exception only after interpolation; a no-shift answer
selects direct copy, and a shifted answer retains both original references
and actual axes in the recursive call. No leaf purity or correctness law is
assumed, and all prior mutations survive the first failure. -/
def CircularCopyTerminal {W D S AS AD R L Z F H HS B M E O : Type}
    (ops : CircularCopyOps (ConstructorObservationM E W) D S AS AD R L Z F H HS B M E O)
    (destination : D) (source : S) (initial final : W) (reply : Except (Sum Error E) O)
    (records : List (W × W × CircularCopyEvent D S AS AD R L Z F H HS B M E O)) : Prop :=
  if ops.same destination source then
    records = [] ∧ final = initial ∧ reply = .error (.inl (.argumentError "dest and src must be separate arrays"))
  else
    let events := records.map (fun record => record.2.2)
    let phases := events.map circularCopyPhase
    ConstructorStateThread initial final records ∧ CircularCopyArguments destination source events ∧
    (phases.IsPrefix [0, 1, 2, 3, 4, 5, 6] ∨ phases.IsPrefix [0, 1, 2, 3, 4, 7, 8, 9] ∨
      phases.IsPrefix [0, 1, 2, 3, 4, 7, 8, 10]) ∧
    (∀ event ∈ events, ∀ error, CircularCopyFinalError event error →
      events.getLast? = some event ∧ reply = .error error) ∧
    match reply with
    | .ok value =>
        (events.getLast? = some (.copy destination source (.ok value))) ∨
        ∃ destinationAxes sourceAxes,
          events.getLast? = some (.recursive destination () destinationAxes source () sourceAxes (.ok value))
    | .error error => ∃ event, events.getLast? = some event ∧ CircularCopyFinalError event error

/-- Full Any source/destination domain, nonstandard or malformed axes and map
returns, arbitrary custom predicates, shared aliases, first errors and state.
Core identity rejection runs before axes, and both size maps finish before the
inequality branch. The message constructor may itself return any thrown value.
Source: base/multidimensional.jl:1337-1346. -/
def CircularCopyObservations : Prop :=
  ∀ (W D S AS AD R L Z F H HS B M E O : Type)
    (ops : CircularCopyOps (ConstructorObservationM E W) D S AS AD R L Z F H HS B M E O)
    (destination : D) (source : S) (initial : W),
    match (circularCopyGeneric (observeCircularCopyOps ops) destination source).run (initial, []) with
    | none => True
    | some (reply, (final, records)) => CircularCopyTerminal ops destination source initial final reply records

/-- Actual shift-closure order and intermediate values are checked separately
from selected map implementations. The two reads may observe different state,
even when both range arguments alias the same object. -/
def CircularShiftObservations : Prop :=
  ∀ (W D S AS AD R L Z F H HS B M E O : Type)
    (ops : CircularCopyOps (ConstructorObservationM E W) D S AS AD R L Z F H HS B M E O)
    (source destination : R) (initial : W),
    match (circularCopyShift (observeCircularCopyOps ops) source destination).run (initial, []) with
    | none => True
    | some (reply, (final, records)) =>
        ConstructorStateThread initial final records ∧
        match (records.map (fun record => record.2.2) : List (CircularCopyEvent D S AS AD R L Z F H HS B M E O)) with
        | [.first actual (.error error)] => actual = source ∧ reply = .error error
        | [.first actualSource (.ok left), .first actualDestination (.error error)] =>
            actualSource = source ∧ actualDestination = destination ∧ reply = .error error
        | [.first actualSource (.ok left), .first actualDestination (.ok right),
            .subtract actualLeft actualRight result] =>
            actualSource = source ∧ actualDestination = destination ∧
            actualLeft = left ∧ actualRight = right ∧ reply = result
        | _ => False

theorem circularShiftObservations_proven :
    Models2Group3.CircularShiftObservations := by
  intro W D S AS AD R L Z F H HS B M E O ops source destination initial
  unfold Models2Group3.circularCopyShift Models2Group3.observeCircularCopyOps
  dsimp only
  rw [observeConstructorAction_bind_run]
  cases (ops.first source).run initial with
  | none => trivial
  | some p1 =>
      rcases p1 with ⟨r1, s1⟩
      cases r1 with
      | error e =>
          refine ⟨⟨rfl, ?_, ?_⟩, rfl, rfl⟩
          · intro r hr; injection hr with hr; subst hr; rfl
          · intro k l r hl hr; cases k with | zero => cases hr | succ k => cases hl
      | ok left =>
          dsimp only
          rw [observeConstructorAction_bind_run]
          cases (ops.first destination).run s1 with
          | none => trivial
          | some p2 =>
              rcases p2 with ⟨r2, s2⟩
              cases r2 with
              | error e =>
                  refine ⟨⟨rfl, ?_, ?_⟩, rfl, rfl, rfl⟩
                  · intro r hr; injection hr with hr; subst hr; rfl
                  · intro k l r hl hr
                    cases k with
                    | zero => injection hl with hl; injection hr with hr; subst hl hr; rfl
                    | succ k => cases k with | zero => cases hr | succ k => cases hl
              | ok right =>
                  dsimp only
                  rw [observeConstructorAction_run]
                  cases (ops.subtract left right).run s2 with
                  | none => trivial
                  | some p3 =>
                      rcases p3 with ⟨r3, s3⟩
                      refine ⟨⟨rfl, ?_, ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
                      · intro r hr; injection hr with hr; subst hr; rfl
                      · intro k l r hl hr
                        cases k with
                        | zero => injection hl with hl; injection hr with hr; subst hl hr; rfl
                        | succ k =>
                            cases k with
                            | zero => injection hl with hl; injection hr with hr; subst hl hr; rfl
                            | succ k => cases k with | zero => cases hr | succ k => cases hl

/-- The all predicate always compares the actual shift to native Int zero,
retaining raw equality returns, exceptions and mutation without assertion.
Source: base/multidimensional.jl:1344. -/
def CircularZeroPredicateObservations : Prop :=
  ∀ (W D S AS AD R L Z F H HS B M E O : Type)
    (ops : CircularCopyOps (ConstructorObservationM E W) D S AS AD R L Z F H HS B M E O)
    (shift : H) (initial : W),
    match (circularCopyZero (observeCircularCopyOps ops) shift).run (initial, []) with
    | none => True
    | some (reply, (final, records)) => records = [(initial, final, .zero shift (int 0) reply)]

theorem circularZeroPredicateObservations_proven :
    Models2Group3.CircularZeroPredicateObservations := by
  intro W D S AS AD R L Z F H HS B M E O ops shift initial
  unfold Models2Group3.circularCopyZero Models2Group3.observeCircularCopyOps
    Models2Group3.observeConstructorAction
  simp only [ExceptT.run_mk, List.nil_append]
  cases (ops.equalZero shift (int 0)).run initial with
  | none => trivial
  | some _ => rfl

inductive CircularBaseEvent (D S RD RS CD CS Out E : Type) where
  | destination (ranges : RD) (reply : Except E CD)
  | source (ranges : RS) (reply : Except E CS)
  | copy (destination : D) (destinationRegion : CD) (source : S) (sourceRegion : CS) (reply : Except E Out)

def circularBasePhase {D S RD RS CD CS Out E : Type} : CircularBaseEvent D S RD RS CD CS Out E → Nat
  | .destination _ _ => 0 | .source _ _ => 1 | .copy _ _ _ _ _ => 2

def circularBaseError {D S RD RS CD CS Out E : Type} : CircularBaseEvent D S RD RS CD CS Out E → Option E
  | .destination _ (.error error) | .source _ (.error error) | .copy _ _ _ _ (.error error) => some error
  | _ => none

def circularBaseReturn {D S RD RS CD CS Out E : Type} : CircularBaseEvent D S RD RS CD CS Out E → Option (Except E Out)
  | .copy _ _ _ _ reply => some reply
  | _ => none

def CircularBaseArguments {D S RD RS CD CS Out E : Type} (destination : D) (source : S)
    (destinationRanges : RD) (sourceRanges : RS) (events : List (CircularBaseEvent D S RD RS CD CS Out E)) : Prop :=
  ∀ event ∈ events, match event with
    | .destination actual _ => actual = destinationRanges
    | .source actual _ => actual = sourceRanges
    | .copy actualDestination destinationRegion actualSource sourceRegion _ =>
        actualDestination = destination ∧ actualSource = source ∧
        .destination destinationRanges (.ok destinationRegion) ∈ events ∧
        .source sourceRanges (.ok sourceRegion) ∈ events

/-- Every source argument type is admitted, including non-tuple accumulators
and ignored remaining-index objects. Destination construction precedes source
construction, then copy receives the actual regions and original references;
arbitrary return, first errors, state mutation and aliasing are preserved.
Source: base/multidimensional.jl:1364-1366. -/
def CircularBaseObservations : Prop :=
  ∀ (E W D S RD RS CD CS ID IS Out : Type)
    (ops : CircularCopyBaseOps (DimensionObservationM E W) D S RD RS CD CS Out)
    (destination : D) (source : S) (destinationRanges : RD) (sourceRanges : RS)
    (destinationIndices : ID) (sourceIndices : IS) (initial : W),
    let observed : CircularCopyBaseOps
        (DimensionObservationM E (W × List (W × W × CircularBaseEvent D S RD RS CD CS Out E)))
        D S RD RS CD CS Out := {
      constructDestination := fun ranges => observeDimensionAction (ops.constructDestination ranges) (.destination ranges)
      constructSource := fun ranges => observeDimensionAction (ops.constructSource ranges) (.source ranges)
      copy := fun actualDestination destinationRegion actualSource sourceRegion =>
        observeDimensionAction (ops.copy actualDestination destinationRegion actualSource sourceRegion)
          (.copy actualDestination destinationRegion actualSource sourceRegion) }
    EarlySequenceObservation [0, 1, 2] circularBasePhase circularBaseError circularBaseReturn
      (CircularBaseArguments destination source destinationRanges sourceRanges) initial
      ((circularCopyBaseGeneric observed destination destinationRanges destinationIndices
        source sourceRanges sourceIndices).run (initial, []))

theorem circularBaseObservations_proven :
    Models2Group3.CircularBaseObservations := by
  intro E W D S RD RS CD CS ID IS Out ops destination source destinationRanges sourceRanges destinationIndices sourceIndices initial
  exact earlySequence_three
    Models2Group3.circularBasePhase Models2Group3.circularBaseError Models2Group3.circularBaseReturn
    (Models2Group3.CircularBaseArguments destination source destinationRanges sourceRanges)
    (ops.constructDestination destinationRanges) (.destination destinationRanges)
    (fun _ => ops.constructSource sourceRanges) (fun _ => .source sourceRanges)
    (fun cd cs => ops.copy destination cd source cs) (fun cd cs => .copy destination cd source cs)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (by intro e ev hev; simp only [List.mem_singleton] at hev; subst hev; rfl)
    (by intro x e ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl <;> rfl)
    (by intro x y r ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl
        · rfl
        · rfl
        · exact ⟨rfl, rfl, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    initial

structure RealEqualityEvent (R V E : Type) where
  value : R
  literal : I64
  reply : AccessResult E V

def observeRealEqualityOps {S E R V : Type} (ops : RealBoolEqualityOps (AccessEffects S E) R V) :
    RealBoolEqualityOps (AccessEffects (S × List (S × S × RealEqualityEvent R V E)) E) R V where
  equal := fun value literal => observeAccessAction (ops.equal value literal) (fun reply => ⟨value, literal, reply⟩)

/-- Exact short-circuit protocol for every Real subtype and arbitrary equality
return: zero is checked first; one is checked only after false. Both reached
non-Bool results fail at their actual Boolean context; only false/false raises
InexactError and every success returns true. All first errors/state survive.
Source: base/multidimensional.jl:1455-1456. -/
def TryBoolConversionObservations : Prop :=
  ∀ (S E R Other : Type) (ops : RealBoolEqualityOps (AccessEffects S E) R (Sum Bool Other))
    (value : R) (initial : S),
    match accessRun (tryBoolConversionRaw (observeRealEqualityOps ops) value) (initial, []) with
    | none => True
    | some (reply, (final, records)) =>
        AccessStateThread initial final records ∧
        match records.map (fun record => record.2.2) with
        | [first] => first.value = value ∧ first.literal.val = 0 ∧
            match first.reply with
            | .error error => reply = .error error
            | .ok (.inl true) => reply = .ok true
            | .ok (.inl false) => False
            | .ok (.inr _) => reply = .error (.inl .typeError)
        | [first, second] =>
            first.value = value ∧ first.literal.val = 0 ∧ first.reply = .ok (.inl false) ∧
            second.value = value ∧ second.literal.val = 1 ∧
            match second.reply with
            | .error error => reply = .error error
            | .ok (.inl true) => reply = .ok true
            | .ok (.inl false) => reply = .error (.inl (.inexactError "try_bool_conversion"))
            | .ok (.inr _) => reply = .error (.inl .typeError)
        | _ => False

/-- Every equality result type, including non-Bool, is returned unchanged
from one comparison with native Int one; state and exceptions are conserved.
Source: base/multidimensional.jl:1457. -/
def UncheckedBoolConversionObservations : Prop :=
  ∀ (S E R V : Type) (ops : RealBoolEqualityOps (AccessEffects S E) R V)
    (value : R) (initial : S),
    match accessRun (uncheckedBoolConversionRaw (observeRealEqualityOps ops) value) (initial, []) with
    | none => True
    | some (reply, (final, records)) => records = [(initial, final, ⟨value, int 1, reply⟩)]

theorem uncheckedBoolConversionObservations_proven :
    Models2Group3.UncheckedBoolConversionObservations := by
  intro S E R V ops value initial
  unfold Models2Group3.uncheckedBoolConversionRaw
    Models1Group6.uncheckedBoolConvertGeneric
    Models2Group3.observeRealEqualityOps
    Models2Group3.observeAccessAction Models2Group3.accessRun
  simp only [ExceptT.run_mk, List.nil_append]
  cases (ops.equal value (int 1)).run.run initial with
  | none => trivial
  | some _ => rfl

/-- Concrete comparisons use installed mixed-width/signedness integer equality.
The independent expected condition is mathematical zero/one membership, with
no representation narrowing or overflow premise. Source:1455-1457. -/
def NativeBoolConversionConservation : Prop :=
  ∀ (type : IntTy) (value : JInt type),
    let checked : RealBoolEqualityOps Result (JInt type) (Sum Bool Empty) := {
      equal := fun actual literal => .ok (.inl (JuliaLean.base.int.eq actual literal)) }
    let unchecked : RealBoolEqualityOps Result (JInt type) Bool := {
      equal := fun actual literal => .ok (JuliaLean.base.int.eq actual literal) }
    tryBoolConversionRaw checked value =
      (if value.val = 0 ∨ value.val = 1 then .ok true else .error (.inexactError "try_bool_conversion")) ∧
    uncheckedBoolConversionRaw unchecked value = .ok (decide (value.val = 1))

theorem nativeBoolConversionConservation_proven : NativeBoolConversionConservation := by
  intro type value
  simp only [tryBoolConversionRaw, Models1Group6.tryBoolConversionChecked,
    uncheckedBoolConversionRaw, Models1Group6.uncheckedBoolConvertGeneric,
    JuliaLean.Proofs.base.int.eq_eq]
  have h0 : (int 0).val = 0 := by decide
  have h1 : (int 1).val = 1 := by decide
  simp only [h0, h1]
  by_cases hz : value.val = 0 <;> by_cases ho : value.val = 1 <;>
    simp [hz, ho, regionQueryBool, Bind.bind, Except.bind, throwThe,
      MonadExceptOf.throw] <;> rfl


end JuliaLean.Proofs.base.multidimensional.Models2Group3
namespace JuliaLean.Proofs.base.multidimensional.Models2Group3
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

@[simp] private theorem bool_int_zero : (int 0).val = 0 := by decide
@[simp] private theorem bool_int_one : (int 1).val = 1 := by decide
@[simp] private theorem bool_throw_run {S E A : Type} (error : Error) (state : S) :
    (throw error : AccessEffects S E A) state = some (.ok (.error error), state) := by
  rfl
private theorem boolState_one {S Event : Type} (s0 s1 : S) (event : Event) :
    AccessStateThread s0 s1 [(s0,s1,event)] := dimensionStateThread_one s0 s1 event
private theorem boolState_two {S Event : Type} (s0 s1 s2 : S) (e1 e2 : Event) :
    AccessStateThread s0 s2 [(s0,s1,e1),(s1,s2,e2)] := dimensionStateThread_two s0 s1 s2 e1 e2

theorem tryBoolConversionObservations_proven : TryBoolConversionObservations := by
  intro S E R Other ops value initial
  unfold tryBoolConversionRaw Models1Group6.tryBoolConversionChecked
    observeRealEqualityOps observeAccessAction accessRun
  simp only [ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
    StateT.bind, Option.bind, Pure.pure, ExceptT.pure, StateT.pure]
  cases h0 : ops.equal value (int 0) initial with
  | none => simp [h0]
  | some pair =>
    rcases pair with ⟨reply,middle⟩
    cases reply with
    | error error =>
      simp [h0, accessResult, boolState_one, Pure.pure, ExceptT.pure, ExceptT.mk, StateT.pure]
    | ok reply =>
      cases reply with
      | error error =>
        simp [h0, accessResult, boolState_one, Pure.pure, ExceptT.pure, ExceptT.mk, StateT.pure]
      | ok answer =>
        cases answer with
        | inr other =>
          simp [h0, accessResult, regionQueryBool, boolState_one, Pure.pure,
            ExceptT.pure, ExceptT.mk, StateT.pure]
        | inl answer =>
          cases answer with
          | true =>
            simp [h0, accessResult, regionQueryBool, boolState_one, Pure.pure,
              ExceptT.pure, ExceptT.mk, StateT.pure]
          | false =>
            simp only [h0, accessResult, List.nil_append, regionQueryBool,
              Pure.pure, ExceptT.pure, ExceptT.mk, StateT.pure,
              StateT.bind, ExceptT.bindCont, Option.bind, Bool.false_eq_true, ↓reduceIte]
            cases h1 : ops.equal value (int 1) middle with
            | none => simp [h1]
            | some pair =>
              rcases pair with ⟨reply,final⟩
              cases reply with
              | error error =>
                simp [h1, accessResult, boolState_two, Pure.pure,
                  ExceptT.pure, ExceptT.mk, StateT.pure]
              | ok reply =>
                cases reply with
                | error error =>
                  simp [h1, accessResult, boolState_two, Pure.pure,
                    ExceptT.pure, ExceptT.mk, StateT.pure]
                | ok answer =>
                  cases answer with
                  | inr other =>
                    simp [h1, accessResult, regionQueryBool, boolState_two,
                      Pure.pure, ExceptT.pure, ExceptT.mk, StateT.pure]
                  | inl answer =>
                    cases answer <;>
                      simp [h1, accessResult, regionQueryBool, boolState_two,
                        Pure.pure, ExceptT.pure, ExceptT.mk, StateT.pure]
end JuliaLean.Proofs.base.multidimensional.Models2Group3
