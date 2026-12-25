import JuliaLean.Proofs.base.multidimensional.index_observations
import JuliaLean.Proofs.base.multidimensional.overlap_observations
import JuliaLean.Proofs.base.multidimensional.region_dispatch
import JuliaLean.Proofs.base.multidimensional.recovered_wrappers

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.Reasonable

private def middleReasonableCI (xs : CI) : Prop :=
  ReasonableInt (xs.length : Int) ∧ ∀ x ∈ xs, ReasonableJInt x

private def middleReasonableTypeRank : Models1Group6.TypeRank → Prop
  | .machineInt value => ReasonableJInt value
  | .other => True

private def middleReasonableMetadata : Models1Group6.IndexMetadata → Prop
  | .cartesian coordinates => middleReasonableCI coordinates
  | .array rank | .boolArray rank => middleReasonableTypeRank rank
  | .cartesianArray rank elementRank =>
      middleReasonableTypeRank rank ∧ middleReasonableTypeRank elementRank
  | .other | .colon => True

private def middleReasonableInteger : Models1Group6.NativePrechecked.IntegerValue → Prop
  | .bits _ value => ReasonableJInt value
  | .boolean _ => True

private def middleReasonableOverlapValue {V : Type} : OverlapValue V → Prop
  | .native value => middleReasonableInteger value
  | .other _ => True

private def middleReasonableOverlapIndex {V A U R C : Type} :
    OverlapIndex V A U R C → Prop
  | .scalar value => middleReasonableOverlapValue value
  | .array _ | .other _ => True

private def middleReasonableOverlapEntry {V A U R : Type} :
    OverlapEntry V A U R → Prop
  | .scalars left right =>
      middleReasonableOverlapValue left ∧ middleReasonableOverlapValue right
  | .scalarArray value _ | .arrayScalar _ value => middleReasonableOverlapValue value
  | .arrays _ _ => True

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.Collection
open JuliaLean.Reasonable

attribute [local instance] constructorObservationError overlapObservationError overlapObservationRangeError

-- multidimensional-index-rank-protocol: reasonable-input tier.
attribute [local instance] indexObservationError in
def IndexRankCompleteProtocolReasonable : Prop :=
  ∀ (E S C V T : Type) (ops : IndexRankOps (IndexObservationM E S) C V T)
    (mode : IndexRankMode) (generated : Bool) (head : IndexRankInput C)
    (tail : List (IndexRankInput C)) (initial : S),
    (ReasonableInt ((tail.length + 1 : Nat) : Int) ∧
      ∀ input ∈ head :: tail, middleReasonableMetadata (indexRankMetadata input)) →
    IndexRankConstructible (head :: tail) →
    match (indexRankMethod (observeIndexRankOps ops) mode generated head tail).run (initial, []) with
    | none => True
    | some (result, (final, records)) =>
        RegionConversionStateThread initial final records ∧
        IndexRankTraceMeaning mode (head :: tail) (records.map fun r => r.2.2) result

attribute [local instance] indexObservationError in
def IndexRankNativeAccountingReasonable : Prop :=
  ∀ (mode : IndexRankMode) (generated : Bool) (head : Models1Group6.IndexMetadata)
    (tail : List Models1Group6.IndexMetadata),
    (ReasonableInt ((tail.length + 1 : Nat) : Int) ∧
      ∀ input ∈ head :: tail, middleReasonableMetadata input) →
    let inputs : List (IndexRankInput Empty) := (head :: tail).map IndexRankInput.native
    IndexRankConstructible inputs →
    let ops : IndexRankOps (IndexObservationM Empty Unit) Empty Empty Empty := {
      applyIterateOther := fun _ impossible => nomatch impossible }
    match (indexRankMethod ops mode generated (.native head) (tail.map IndexRankInput.native)).run () with
    | some (result, ()) => IndexRankMathematicalOutcome mode inputs result
    | none => False

attribute [local instance] indexObservationError in
def IndexMetadataCompleteProtocolReasonable : Prop :=
  ∀ (E S R A C V T : Type)
    (ops : IndexMetadataOps (IndexObservationM E S) R A C V T)
    (mode : IndexMetadataMode) (head : Sum R A)
    (tail : List (Models1Group6.MetadataInput R A C)) (initial : S),
    (ReasonableInt ((tail.length + 1 : Nat) : Int)) →
    ((tail.length + 1 : Nat) : Int) ≤ IntTy.max .i64 →
    match (runIndexMetadataMethod (observeIndexMetadataOps ops) mode head tail).run (initial, []) with
    | none => True
    | some (result, (final, records)) =>
        RegionConversionStateThread initial final records ∧
        IndexMetadataTraceMeaning mode (indexMetadataHead head :: tail)
          (records.map fun record => record.2.2) result

attribute [local instance] indexObservationError in
def IndexMetadataTupleValuesCorrectReasonable : Prop :=
  ∀ (E S R A C V : Type)
    (runtime : Models1Group6.ArrayMetadataRuntime (IndexObservationM E S) A V
      (Models1Group6.MetadataValue V)) (mode : IndexMetadataMode) (head : Sum R A)
    (tail : List (Models1Group6.MetadataInput R A C)) (initial : S),
    (ReasonableInt ((tail.length + 1 : Nat) : Int)) →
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

def OverlapCompleteProtocolReasonable : Prop :=
  ∀ (E S V A U R C I O : Type)
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (entry : OverlapEntry V A U R) (leftTail rightTail : List (OverlapIndex V A U R C))
    (initial : S),
    (middleReasonableOverlapEntry entry ∧
      ReasonableInt ((leftTail.length + 1 : Nat) : Int) ∧
      ReasonableInt ((rightTail.length + 1 : Nat) : Int) ∧
      (∀ input ∈ leftTail, middleReasonableOverlapIndex input) ∧
      (∀ input ∈ rightTail, middleReasonableOverlapIndex input)) →
    ((leftTail.length + 1 : Nat) : Int) ≤ IntTy.max .i64 →
    ((rightTail.length + 1 : Nat) : Int) ≤ IntTy.max .i64 →
    match (overlapMethod (observeOverlapOps ops) entry leftTail rightTail).run (initial, []) with
    | none => True
    | some (result, (final, records)) =>
        RegionConversionStateThread initial final records ∧
        OverlapTerminalObservations (records.map fun record => record.2.2) result ∧
        OverlapArgumentObservations entry leftTail rightTail (records.map fun record => record.2.2)

def OverlapNativeScalarsCorrectReasonable : Prop :=
  ∀ (E S V A U R C I O : Type)
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (leftHead rightHead : Models1Group6.NativePrechecked.IntegerValue)
    (leftTail rightTail : List Models1Group6.NativePrechecked.IntegerValue) (initial : S),
    (ReasonableInt ((leftTail.length + 1 : Nat) : Int) ∧
      ReasonableInt ((rightTail.length + 1 : Nat) : Int) ∧
      (∀ input ∈ leftHead :: leftTail, middleReasonableInteger input) ∧
      (∀ input ∈ rightHead :: rightTail, middleReasonableInteger input)) →
    ((leftTail.length + 1 : Nat) : Int) ≤ IntTy.max .i64 →
    ((rightTail.length + 1 : Nat) : Int) ≤ IntTy.max .i64 →
    let left := leftHead :: leftTail
    let right := rightHead :: rightTail
    let mismatch := (left.zip right).any fun pair =>
      decide (overlapIntegerMathematical pair.1 ≠ overlapIntegerMathematical pair.2)
    let expected : Except (OverlapObservedError E) (RegionTruth O) :=
      if mismatch then .ok (.bool false)
      else if left.length = right.length then .ok (.bool true)
      else .error (.inl (.inl (.errorException "malformed subarray")))
    (overlapMethod (observeOverlapOps ops) (.scalars (.native leftHead) (.native rightHead))
      (leftTail.map fun value => OverlapIndex.scalar (.native value))
      (rightTail.map fun value => OverlapIndex.scalar (.native value))).run (initial, []) =
        some (expected, (initial, []))

def OverlapOwnHeadProtocolReasonable : Prop :=
  ∀ (E S V A U R C I O : Type)
    (ops : OverlapOps (OverlapObservationM E S) V A U R C I O)
    (entry : OverlapEntry V A U R) (leftTail rightTail : List (OverlapIndex V A U R C))
    (initial : S),
    (middleReasonableOverlapEntry entry ∧
      ReasonableInt ((leftTail.length + 1 : Nat) : Int) ∧
      ReasonableInt ((rightTail.length + 1 : Nat) : Int) ∧
      (∀ input ∈ leftTail, middleReasonableOverlapIndex input) ∧
      (∀ input ∈ rightTail, middleReasonableOverlapIndex input)) →
    ((leftTail.length + 1 : Nat) : Int) ≤ IntTy.max .i64 →
    ((rightTail.length + 1 : Nat) : Int) ≤ IntTy.max .i64 →
    match (overlapMethod (observeOverlapOps ops) entry leftTail rightTail).run (initial, []) with
    | none => True
    | some (result, (_, records)) =>
        OverlapEntryPrefix entry (records.map fun record => record.2.2) result

def CartesianScaleLeftObservationsReasonable : Prop :=
  ∀ (W E A P N Out : Type) (ops : CartesianScaleOps (AccessEffects W E) A P N Out)
    (scalar : A) (index : CI) (world : W),
    (middleReasonableCI index) → TupleArity index →
    match accessRun (scaleCartesianLeftOpen (observeEarlyScaleOps ops) scalar index) (world, []) with
    | none => True
    | some (reply, (final, records)) => EarlyScaleTerminal ops scalar index world final reply records

def CartesianScaleRightObservationsReasonable : Prop :=
  ∀ (W E A P N Out : Type) (ops : CartesianScaleOps (AccessEffects W E) A P N Out)
    (scalar : A) (index : CI) (world : W),
    (middleReasonableCI index) → TupleArity index →
    match accessRun (scaleCartesianRightOpen (observeEarlyScaleOps ops) index scalar) (world, []) with
    | none => True
    | some (reply, (final, records)) =>
        match ops.selectedLeft scalar index with
        | some _ => records = [(world, final, .left scalar index reply)]
        | none => EarlyScaleTerminal ops scalar index world final reply records

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.Collection
open JuliaLean.Reasonable

theorem IndexRankCompleteProtocolReasonable_weaken : IndexRankCompleteProtocol → IndexRankCompleteProtocolReasonable := by
  intro full E S C V T ops mode generated head tail initial _
  apply full E S C V T ops mode generated head tail initial

-- multidimensional-index-rank-native-counts: reasonable-input tier.

theorem IndexRankNativeAccountingReasonable_weaken : IndexRankNativeAccounting → IndexRankNativeAccountingReasonable := by
  intro full mode generated head tail _
  apply full mode generated head tail

-- multidimensional-index-metadata-protocol: reasonable-input tier.

theorem IndexMetadataCompleteProtocolReasonable_weaken : IndexMetadataCompleteProtocol → IndexMetadataCompleteProtocolReasonable := by
  intro full E S R A C V T ops mode head tail initial _
  apply full E S R A C V T ops mode head tail initial

-- multidimensional-index-metadata-values: reasonable-input tier.

theorem IndexMetadataTupleValuesCorrectReasonable_weaken : IndexMetadataTupleValuesCorrect → IndexMetadataTupleValuesCorrectReasonable := by
  intro full E S R A C V runtime mode head tail initial _
  apply full E S R A C V runtime mode head tail initial

-- multidimensional-logical-array-observations: reasonable-input tier.

theorem OverlapCompleteProtocolReasonable_weaken : OverlapCompleteProtocol → OverlapCompleteProtocolReasonable := by
  intro full E S V A U R C I O ops entry leftTail rightTail initial _
  apply full E S V A U R C I O ops entry leftTail rightTail initial

-- multidimensional-overlap-native-scalars: reasonable-input tier.

theorem OverlapNativeScalarsCorrectReasonable_weaken : OverlapNativeScalarsCorrect → OverlapNativeScalarsCorrectReasonable := by
  intro full E S V A U R C I O ops leftHead rightHead leftTail rightTail initial _
  apply full E S V A U R C I O ops leftHead rightHead leftTail rightTail initial

-- multidimensional-overlap-own-head: reasonable-input tier.

theorem OverlapOwnHeadProtocolReasonable_weaken : OverlapOwnHeadProtocol → OverlapOwnHeadProtocolReasonable := by
  intro full E S V A U R C I O ops entry leftTail rightTail initial _
  apply full E S V A U R C I O ops entry leftTail rightTail initial

-- multidimensional-cartesian-range-membership-observations: reasonable-input tier.

theorem CartesianScaleLeftObservationsReasonable_weaken : CartesianScaleLeftObservations → CartesianScaleLeftObservationsReasonable := by
  intro full W E A P N Out ops scalar index world _
  apply full W E A P N Out ops scalar index world

-- multidimensional-cartesian-scale-right-observations: reasonable-input tier.

theorem CartesianScaleRightObservationsReasonable_weaken : CartesianScaleRightObservations → CartesianScaleRightObservationsReasonable := by
  intro full W E A P N Out ops scalar index world _
  apply full W E A P N Out ops scalar index world

-- multidimensional-cartesian-scale-native-conservation: reasonable-input tier.

end JuliaLean.Proofs.base.multidimensional.Models2Group3
