import JuliaLean.Proofs.base.multidimensional.access_and_display
import JuliaLean.Proofs.base.multidimensional.circular_observations

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.Reasonable

private def novemberReasonableCI (xs : CI) : Prop :=
  ReasonableInt (xs.length : Int) ∧ ∀ x ∈ xs, ReasonableJInt x

attribute [local instance] utilityObservationError in
def SimdOuterObservationsReasonable : Prop :=
  ∀ (Extra S R Native Other : Type)
    (ops : RegionOuterOps (ConstructorObservationM Extra S) R Native Other)
    (head : R) (tail : List R) (state : S),
    ReasonableInt ((head :: tail).length : Int) → TupleArity (head :: tail) →
    match (simdOuterGeneric (observeRegionOuterOps ops) head tail).run (state, []) with
    | none => True
    | some (result, (final, records)) =>
        (∃ ordinalRecords : List (RegionRecord Extra S R Native Other),
          records = ordinalRecords.map (fun record =>
            (record.1, record.2.1, OuterRegionEvent.ordinal record.2.2)) ∧
          RegionObservation tail state (some (result, (final, ordinalRecords)))) ∨
        (tail ≠ [] ∧ records = [(state, final, .selected tail result)])

attribute [local instance] utilityObservationError in
def SimdIndexObservationsReasonable : Prop :=
  ∀ (Extra S R First Subscript Value Output : Type)
    (ops : RegionSimdIndexOps (ConstructorObservationM Extra S) R First Subscript Value Output)
    (checkBounds : Bool) (head : R) (tail : List R) (outer : CI) (inner : I64) (state : S),
    ReasonableInt ((head :: tail).length : Int) →
    novemberReasonableCI outer → ReasonableJInt inner →
    TupleArity (head :: tail) → TupleArity outer →
    SimdIndexObservation checkBounds head outer inner state
      ((simdIndexGeneric (observeRegionSimdOps ops) checkBounds head tail outer inner).run (state, []))

attribute [local instance] partitionObservationError in
def PartitionIndexedObservationsReasonable : Prop :=
  ∀ (E S A O V D C H X : Type)
    (ops : PartitionSkipIndexedOps (ConstructorObservationM E S) A O V D C H X)
    (axis : A) (outer : O) (fl fr : V) (i : I64) (index : CI) (initial : S),
    ReasonableJInt i → novemberReasonableCI index → TupleArity index →
    let observed :=
      (partitionSkipIndexed (observePartitionIndexed ops) axis outer fl fr i index).run (initial, [])
    (observed.map fun (result, (state, _)) => (result, state)) =
      (partitionSkipIndexed ops axis outer fl fr i index).run initial ∧
    match observed with
    | none => True
    | some (result, (final, records)) =>
        PartitionSkipCommon axis outer initial final 8 records result ∧
        (∀ answer, result = .ok answer →
          PartitionIndexedSuccess axis outer fl fr i index
            (records.map (fun record => record.2.2)) answer)

attribute [local instance] partitionObservationError in
def PartitionCartesianObservationsReasonable : Prop :=
  ∀ (E S A O V D C H X : Type)
    (ops : PartitionSkipCartesianOps (ConstructorObservationM E S) A O V D C H X)
    (axis : A) (outer : O) (fl fr : V) (coordinate : I64) (initial : S),
    ReasonableJInt coordinate →
    let observed :=
      (partitionSkipCartesian (observePartitionCartesian ops) axis outer fl fr coordinate).run (initial, [])
    (observed.map fun (result, (state, _)) => (result, state)) =
      (partitionSkipCartesian ops axis outer fl fr coordinate).run initial ∧
    match observed with
    | none => True
    | some (result, (final, records)) =>
        PartitionSkipCommon axis outer initial final 10 records result ∧
        (∀ answer, result = .ok answer →
          PartitionCartesianSuccess axis outer fl fr coordinate
            (records.map (fun record => record.2.2)) answer)

attribute [local instance] partitionObservationError in
def PartitionNativeIndexedConservationReasonable : Prop :=
  ∀ (E S A O : Type)
    (first last : A → ConstructorObservationM E S I64)
    (length : O → ConstructorObservationM E S I64)
    (axis : A) (outer : O) (fl fr i : I64) (index : CI) (initial : S),
    ReasonableJInt fl → ReasonableJInt fr → ReasonableJInt i →
    novemberReasonableCI index → TupleArity index →
    let ops : PartitionSkipIndexedOps (ConstructorObservationM E S) A O I64 I64 I64 I64 Empty := {
      arithmetic := partitionNativeArithmetic first last
      length := length
      equal := fun index count => pure (.inl (JuliaLean.base.int.eqSame index count)) }
    match (partitionSkipIndexed (observePartitionIndexed ops) axis outer fl fr i index).run (initial, []) with
    | some (.ok answer, (_, records)) =>
        answer.2.2 = index ∧
        PartitionNativeConservation axis (records.map (fun record => record.2.2)) answer
    | _ => True

attribute [local instance] partitionObservationError in
def PartitionNativeCartesianConservationReasonable : Prop :=
  ∀ (E S A O : Type)
    (first last : A → ConstructorObservationM E S I64)
    (firstOuter lastOuter : O → ConstructorObservationM E S CI)
    (axis : A) (outer : O) (fl fr coordinate : I64) (initial : S),
    ReasonableJInt fl → ReasonableJInt fr → ReasonableJInt coordinate →
    let ops : PartitionSkipCartesianOps (ConstructorObservationM E S) A O I64 I64 I64 CI Empty := {
      arithmetic := partitionNativeArithmetic first last
      first := firstOuter
      last := lastOuter
      equal := fun left right => pure (.inl (cartesianEq left right)) }
    match (partitionSkipCartesian (observePartitionCartesian ops) axis outer fl fr coordinate).run (initial, []) with
    | some (.ok answer, (_, records)) =>
        answer.2.2 = [coordinate] ∧
        PartitionNativeConservation axis (records.map (fun record => record.2.2)) answer
    | _ => True

attribute [local instance] partitionObservationError in
def PartitionSimdIndexObservationsReasonable : Prop :=
  ∀ (E S R First Subscript Value Output : Type)
    (ops : PartitionSimdOps (ConstructorObservationM E S) R First Subscript Value Output)
    (check : Bool) (parent : List R) (skip ignored n : I64) (outer : CI) (initial : S),
    ReasonableInt (parent.length : Int) → ReasonableJInt skip →
    ReasonableJInt ignored → ReasonableJInt n → novemberReasonableCI outer →
    TupleArity parent → TupleArity outer →
    PartitionSimdDispatchObservation ops check parent skip n outer initial
      ((partitionSimdIndexGeneric (observePartitionSimdOps ops) check parent (skip, ignored, outer) n).run
        (initial, []))

attribute [local instance] precheckedObservationError in
def PrecheckedCartesianFirstObservationsReasonable : Prop :=
  ∀ (Extra S Range Field Other Value : Type)
    (ops : PrecheckedCartesianFirstOps (ConstructorObservationM Extra S) Range Field Other Value)
    (ranges : List Range) (state : S),
    ReasonableInt (ranges.length : Int) → TupleArity ranges →
    PrecheckedTwoReads (PrecheckedCartesianFirstObservation ops ranges) state
      ((precheckedCartesianFirstGeneric (observePrecheckedCartesianFirstOps ops) ranges).run (state, []))

attribute [local instance] lateWrapperError in
def IntegerAssignedObservationsReasonable : Prop :=
  ∀ (Extra S A Integer Value Other : Type)
    (ops : IntegerAssignedOps (ConstructorObservationM Extra S) A Integer Value Other)
    (check : Bool) (array : A) (indices : List Integer) (initial : S),
    ReasonableInt (indices.length : Int) → TupleArity indices →
    match (isassignedIntegersOpen (Extra := Extra) (observeIntegerAssignedOps ops) check array indices).run (initial, []) with
    | none => True
    | some (result, (final, records)) =>
        ConstructorStateThread initial final records ∧
        IntegerAssignedOrder check (records.map (fun record => record.2.2)) ∧
        IntegerAssignedDataflow array indices (records.map (fun record => record.2.2)) ∧
        IntegerAssignedTerminal result (records.map (fun record => record.2.2))

def CircshiftGenericObservationsReasonable : Prop :=
  ∀ (E S Dest Src Integer Rank V Output : Type)
    (ops : CircshiftGenericOps (AccessEffects S E) Dest Src Integer Rank V Output E)
    (dest : Dest) (src : Src) (rank : Rank) (shifts : List Integer) (initial : S),
    ReasonableInt (shifts.length : Int) → TupleArity shifts →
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

def ParentMatchDenseObservationsReasonable : Prop := ParentMatchProtocol false

def ParentMatchStridedObservationsReasonable : Prop := ParentMatchProtocol true

attribute [local instance] precheckedObservationError in
def PrecheckedSpecialNextObservationsReasonable : Prop :=
  ∀ (Extra World Parameter Range State I J Other NextI NextJ Value : Type)
    (ops : PrecheckedSpecialNextOps (ConstructorObservationM Extra World)
      Parameter State I J Other NextI NextJ Value)
    (parameter : Parameter) (range : Range) (state : State) (world : World),
    match (precheckedSpecialNextGeneric (observePrecheckedSpecialNextOps ops)
        parameter range state).run (world, []) with
    | none => True
    | some (result, (final, records)) =>
        let events := records.map (fun record => record.2.2)
        let phases := events.map precheckedSpecialNextPhase
        ConstructorStateThread world final records ∧
        PrecheckedSpecialNextArguments parameter state events ∧
        ((∃ suffix, phases ++ suffix = [0, 1, 2, 3, 4]) ∨
         (∃ suffix, phases ++ suffix = [0, 1, 2, 5, 6])) ∧
        (∀ (k : Nat) event, events[k]? = some event → ∀ error,
          precheckedSpecialNextError event = some error →
            k + 1 = events.length ∧ result = .error error) ∧
        match result with
        | .ok (value, nextState) =>
            nextState = value ∧
            ((phases = [0, 1, 2, 3, 4] ∧
              ∃ i j, .left parameter i j (.ok value) ∈ events) ∨
             (phases = [0, 1, 2, 5, 6] ∧
              ∃ one j, .right parameter one j (.ok value) ∈ events))
        | .error error =>
            (∃ event, events.getLast? = some event ∧ precheckedSpecialNextError event = some error) ∨
            (error = .inl .typeError ∧ phases = [0, 1, 2] ∧
              ∃ i other, events.getLast? = some (.less i parameter (.ok (.inr other))))

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.Reasonable

theorem SimdOuterObservationsReasonable_weaken :
    SimdOuterObservations → SimdOuterObservationsReasonable := by
  intro full Extra S R Native Other ops head tail state _ arity
  apply full Extra S R Native Other ops head tail state arity

theorem SimdIndexObservationsReasonable_weaken :
    SimdIndexObservations → SimdIndexObservationsReasonable := by
  intro full Extra S R First Subscript Value Output ops check head tail outer inner state _ _ _ arity oarity
  apply full Extra S R First Subscript Value Output ops check head tail outer inner state arity oarity

theorem PartitionIndexedObservationsReasonable_weaken :
    PartitionIndexedObservations → PartitionIndexedObservationsReasonable := by
  intro full E S A O V D C H X ops axis outer fl fr i index initial _ _ arity
  apply full E S A O V D C H X ops axis outer fl fr i index initial arity

theorem PartitionCartesianObservationsReasonable_weaken :
    PartitionCartesianObservations → PartitionCartesianObservationsReasonable := by
  intro full E S A O V D C H X ops axis outer fl fr coordinate initial _
  apply full E S A O V D C H X ops axis outer fl fr coordinate initial

theorem PartitionNativeIndexedConservationReasonable_weaken :
    PartitionNativeIndexedConservation → PartitionNativeIndexedConservationReasonable := by
  intro full E S A O first last length axis outer fl fr i index initial _ _ _ _ arity
  apply full E S A O first last length axis outer fl fr i index initial arity

theorem PartitionNativeCartesianConservationReasonable_weaken :
    PartitionNativeCartesianConservation → PartitionNativeCartesianConservationReasonable := by
  intro full E S A O first last firstOuter lastOuter axis outer fl fr coordinate initial _ _ _
  apply full E S A O first last firstOuter lastOuter axis outer fl fr coordinate initial

theorem PartitionSimdIndexObservationsReasonable_weaken :
    PartitionSimdIndexObservations → PartitionSimdIndexObservationsReasonable := by
  intro full E S R First Subscript Value Output ops check parent skip ignored n outer initial _ _ _ _ _ arity oarity
  apply full E S R First Subscript Value Output ops check parent skip ignored n outer initial arity oarity

theorem PrecheckedCartesianFirstObservationsReasonable_weaken :
    PrecheckedCartesianFirstObservations → PrecheckedCartesianFirstObservationsReasonable := by
  intro full Extra S Range Field Other Value ops ranges state _ arity
  apply full Extra S Range Field Other Value ops ranges state arity

theorem IntegerAssignedObservationsReasonable_weaken :
    IntegerAssignedObservations → IntegerAssignedObservationsReasonable := by
  intro full Extra S A Integer Value Other ops check array indices initial _ arity
  apply full Extra S A Integer Value Other ops check array indices initial arity

theorem CircshiftGenericObservationsReasonable_weaken :
    CircshiftGenericObservations → CircshiftGenericObservationsReasonable := by
  intro full E S Dest Src Integer Rank V Output ops dest src rank shifts initial _ arity
  apply full E S Dest Src Integer Rank V Output ops dest src rank shifts initial arity

theorem ParentMatchDenseObservationsReasonable_weaken :
    ParentMatchDenseObservations → ParentMatchDenseObservationsReasonable := by
  intro full
  apply full

theorem ParentMatchStridedObservationsReasonable_weaken :
    ParentMatchStridedObservations → ParentMatchStridedObservationsReasonable := by
  intro full
  apply full

theorem PrecheckedSpecialNextObservationsReasonable_weaken :
    PrecheckedSpecialNextObservations → PrecheckedSpecialNextObservationsReasonable := by
  intro full
  apply full

end JuliaLean.Proofs.base.multidimensional.Models2Group3
