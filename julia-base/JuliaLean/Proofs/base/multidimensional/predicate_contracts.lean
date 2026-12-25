import JuliaLean.Proofs.base.multidimensional.range_membership
import JuliaLean.Proofs.base.multidimensional.region_collection
import JuliaLean.Proofs.base.multidimensional.region_dispatch
import JuliaLean.Proofs.base.multidimensional.recovered_wrappers

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Reasonable

private def earlyReasonableLength {A : Type} (xs : List A) : Prop :=
  ReasonableInt (xs.length : Int)

private def earlyReasonableCI (xs : CI) : Prop :=
  earlyReasonableLength xs ∧ ∀ value ∈ xs, ReasonableJInt value

private def earlyReasonableRange : OrdinalRange64 → Prop
  | .oneTo range => ReasonableJInt range.stop
  | .unit range => ReasonableJInt range.start ∧ ReasonableJInt range.stop
  | .stepped range =>
      ReasonableJInt range.start ∧ ReasonableJInt range.step ∧ ReasonableJInt range.stop

private def earlyReasonableRanges (xs : List OrdinalRange64) : Prop :=
  earlyReasonableLength xs ∧ ∀ range ∈ xs, earlyReasonableRange range

private def earlyReasonableRegionFields {C : Type}
    (xs : List (RegionConversionField C)) : Prop :=
  earlyReasonableLength xs ∧ ∀ field ∈ xs,
    match field with | .inl range => earlyReasonableRange range | .inr _ => True

section
attribute [local instance] regionPredicateError regionPredicateRangeError

def RegionEqualityObservationsReasonable : Prop :=
  ∀ (E S C Tag O T : Type) (inst : DecidableEq Tag),
    letI := inst
    ∀ (ops : RegionEqualityOps (RegionPredicateM E S) C Tag O T)
      (left right : List (RegionConversionField C)) (initial : S),
      earlyReasonableRegionFields left → earlyReasonableRegionFields right →
      left.length = right.length → (left.length : Int) ≤ IntTy.max .i64 →
      let observed :=
        (JuliaLean.base.multidimensional.Models2Group3.regionEqual
          (observeRegionEqualityOps ops) left right).run (initial, [])
      (observed.map fun (result, (state, _)) => (result, state)) =
        (JuliaLean.base.multidimensional.Models2Group3.regionEqual ops left right).run initial ∧
      match observed with
      | none => True
      | some (result, (final, records)) =>
          RegionConversionStateThread initial final records ∧
          RegionBinaryObservationContract left right
            ((left.zip right).filter fun pair => match pair with
              | (.inl _, .inl _) => false | _ => true)
            (records.map fun record => record.2.2) result

end

section
attribute [local instance] regionPredicateError regionPredicateRangeError

def RegionMembershipObservationsReasonable : Prop :=
  ∀ (E S C Tag O T : Type) (inst : DecidableEq Tag),
    letI := inst
    ∀ (ops : RegionMembershipOps (RegionPredicateM E S) C Tag O T)
      (index : CI) (fields : List (RegionConversionField C)) (initial : S),
      earlyReasonableCI index → earlyReasonableRegionFields fields →
      index.length = fields.length → (index.length : Int) ≤ IntTy.max .i64 →
      let observed :=
        (JuliaLean.base.multidimensional.Models2Group3.regionContains
          (observeRegionMembershipOps ops) index fields).run (initial, [])
      (observed.map fun (result, (state, _)) => (result, state)) =
        (JuliaLean.base.multidimensional.Models2Group3.regionContains ops index fields).run initial ∧
      match observed with
      | none => True
      | some (result, (final, records)) =>
          RegionConversionStateThread initial final records ∧
          RegionBinaryObservationContract index fields
            ((index.zip fields).filter fun pair => match pair.2 with | .inl _ => false | .inr _ => true)
            (records.map fun record => record.2.2) result

end

section
attribute [local instance] regionPredicateError regionPredicateRangeError

def RegionEqualityNativeCorrectReasonable : Prop :=
  ∀ (left right : List RegionPredicateNative),
    earlyReasonableRanges left → earlyReasonableRanges right →
    left.length = right.length → (left.length : Int) ≤ IntTy.max .i64 →
    (∀ range ∈ left, Models1Group5.RangeDependencies.RangeConstructible range) →
    (∀ range ∈ right, Models1Group5.RangeDependencies.RangeConstructible range) →
    match (JuliaLean.base.multidimensional.Models2Group3.regionEqual nativeRegionEqualityOps
        (left.map Sum.inl) (right.map Sum.inl)).run () with
    | some (.ok (.bool answer), ()) =>
        answer = true ↔ RegionForall2 RegionNativeEqualPromise left right
    | _ => False

end

section
attribute [local instance] regionPredicateError regionPredicateRangeError

def RegionMembershipNativeCorrectReasonable : Prop :=
  ∀ (index : CI) (fields : List RegionPredicateNative),
    earlyReasonableCI index → earlyReasonableRanges fields →
    index.length = fields.length → (index.length : Int) ≤ IntTy.max .i64 →
    (∀ range ∈ fields, Models1Group5.RangeDependencies.RangeConstructible range) →
    match (JuliaLean.base.multidimensional.Models2Group3.regionContains nativeRegionMembershipOps
        index (fields.map Sum.inl)).run () with
    | some (.ok (.bool answer), ()) =>
        answer = true ↔ RegionForall2 RegionNativePointMember index fields
    | _ => False

end

section
attribute [local instance] regionPredicateError regionPredicateRangeError

def RegionAllObservationsReasonable : Prop :=
  ∀ (E S Tag O T : Type) (inst : DecidableEq Tag),
    letI := inst
    ∀ (ops : RegionAllOps (RegionPredicateM E S) Tag O T)
      (argument : Sum (List (RegionTruth O)) T) (initial : S),
      (match argument with | .inl fields => earlyReasonableLength fields | .inr _ => True) →
      (match argument with | .inl fields => (fields.length : Int) ≤ IntTy.max .i64 | .inr _ => True) →
      let observed := (regionAllResult (observeRegionAllOps id ops) argument).run (initial, [])
      (observed.map fun (result, (state, _)) => (result, state)) =
        (regionAllResult ops argument).run initial ∧
      (match argument with
        | .inl fields => regionTruthHasOther fields = false →
            observed = some (.ok (regionTruthNativeAnswer fields), (initial, []))
        | .inr _ => True) ∧
      match observed with
      | none => True
      | some (result, (final, records)) =>
          RegionConversionStateThread initial final records ∧
          let events := records.map fun record => record.2.2
          match argument with
          | .inl fields => RegionAllCallOrder fields events result
          | .inr other => events = [.other other result]

end

section
attribute [local instance] regionPredicateError regionPredicateRangeError

def RegionAllDefaultTruthCorrectReasonable : Prop :=
  ∀ (E S Tag O : Type) (inst : DecidableEq Tag),
    letI := inst
    ∀ (tag : O → Tag) (fields : List (RegionTruth O)) (state : S),
      earlyReasonableLength fields →
      (fields.length : Int) ≤ IntTy.max .i64 →
      match (regionAllResult (defaultRegionAllOps (E := E) tag) (.inl fields)).run state with
      | some (result, final) => final = state ∧ RegionDefaultAllResult fields result
      | none => False

end

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.Reasonable

private def middleReasonableCI (xs : CI) : Prop :=
  ReasonableInt (xs.length : Int) ∧ ∀ x ∈ xs, ReasonableJInt x

private def middleReasonableRange : RegionConversionNative → Prop
  | .oneTo range => ReasonableJInt range.stop
  | .unit range => ReasonableJInt range.start ∧ ReasonableJInt range.stop
  | .stepped range =>
      ReasonableJInt range.start ∧ ReasonableJInt range.step ∧ ReasonableJInt range.stop

private def middleReasonableConversionField {C : Type} : RegionConversionField C → Prop
  | .inl range => middleReasonableRange range
  | .inr _ => True

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.Collection
open JuliaLean.Reasonable


attribute [local instance] constructorObservationError regionConversionObservationError unitCollectObservedLift
-- multidimensional-index-rank-protocol: reasonable-input tier.
def RangeMembershipObservationsReasonable : Prop :=
  ∀ (W E R V S Q K O : Type)
    (ops : RangeMembershipOps (MembershipEffects W E) R V S Q K O)
    (x : CI) (range : R) (initial : W),
    (middleReasonableCI x) → MembershipTupleArity x →
    MembershipObservation x range initial
      (membershipRun (cartesianRangeMembership (observeMembershipOps ops) x range) (initial, []))

def RangeMembershipConcreteGeometryReasonable : Prop :=
  ∀ (x : CI) (range : CartesianStepRange64),
    (middleReasonableCI x ∧ middleReasonableCI range.ref ∧
      middleReasonableCI range.step ∧ ReasonableJInt range.len ∧ ReasonableJInt range.offset) → MembershipLineValid range →
    x.length = range.ref.length →
    match cartesianRangeMembership concreteMembershipOps x range with
    | .ok (.inl answer) =>
        answer = true ↔ ∃ position : Int, 1 ≤ position ∧ position ≤ range.len.val ∧
          x.map (fun coordinate => coordinate.val) = MembershipLinePoint range position
    | .ok (.inr impossible) => nomatch impossible
    | .error _ => False

def NativeCartesianScaleConservationReasonable : Prop :=
  ∀ (scalar : I64) (index : CI),
    (ReasonableJInt scalar ∧ middleReasonableCI index) → TupleArity index →
    ∃ (output : CI),
      scaleCartesianLeftOpen nativeEarlyScaleOps scalar index = .ok output ∧
      scaleCartesianRightOpen nativeEarlyScaleOps index scalar = .ok output ∧
      output.length = index.length ∧
      ∀ (position : Nat) (original : I64), index[position]? = some original →
        ∃ (returned : I64), output[position]? = some returned ∧
          (returned.val - scalar.val * original.val) % (2 ^ 64 : Int) = 0

def UnitRegionCollectObservationsReasonable : Prop :=
  ∀ (Extra S R Axis NotTuple Output : Type)
    (ops : UnitRegionCollectOps
      (ConstructorObservationM (Sum CollectionFailure Extra) (CollectionHeap × S))
      R Axis NotTuple Output)
    (layout : JuliaLean.base.array.MemoryLayout) (ranges : List R)
    (heap : CollectionHeap) (state : S),
    (ReasonableInt (layout.size : Int) ∧ ReasonableInt (ranges.length : Int) ∧
      ReasonableInt (heap.length : Int) ∧
      (∀ slots ∈ heap, ReasonableInt (slots.length : Int) ∧
        ∀ item ∈ slots, ∀ fields, item = some fields → middleReasonableCI fields)) →
    TupleArity ranges →
    (∀ slots ∈ heap, (slots.length : Int) ≤ IntTy.max .i64) →
    (ranges = [] → layout.size = 0 ∧ layout.isboxed = false ∧ layout.isunion = false) →
    match (collectUnitRegionGeneric (observeUnitCollectOps ops) layout ranges).run ((heap, state), []) with
    | none => ranges ≠ []
    | some (result, (final, records)) =>
        if ranges = [] then
          records = [] ∧ final.2 = state ∧
          ∃ array : CollectionArray,
            result = .ok (.inl array) ∧
            array.elementType = 0 ∧ array.dimensions = [] ∧ array.axes = [] ∧
            array.handle = heap.length ∧ final.1 = heap ++ [[some ([] : CI)]]
        else UnitCollectNonemptyObservation ranges (heap, state) final result records

def RegionConversionObservationsReasonable : Prop :=
  ∀ (E S C O T : Type) (entry : RegionConversionEntry)
    (ops : RegionConversionOps (RegionConversionM E S) C O T)
    (fields : List (RegionConversionField C)) (initial : S),
    (ReasonableInt (fields.length : Int) ∧
      (∀ field ∈ fields, middleReasonableConversionField field)) →
    (fields.length : Int) ≤ IntTy.max .i64 →
    let observed := (runRegionConversion entry (observeRegionConversionOps ops) fields).run (initial, [])
    (observed.map fun (result, (state, _)) => (result, state)) =
      (runRegionConversion entry ops fields).run initial ∧
    match observed with
    | none => True
    | some (result, (final, records)) =>
        let events := records.map fun record => record.2.2
        RegionConversionStateThread initial final records ∧
        RegionConversionCallOrder entry fields events ∧
        (∀ i event error, events[i]? = some event →
          regionConversionEventError event = some error →
          i + 1 = events.length ∧ result = .error error) ∧
        (match result with
          | .error _ => True
          | .ok output => RegionConversionReturn entry fields events output)

def RegionConversionNativeCorrectReasonable : Prop :=
  ∀ (entry : RegionConversionEntry) (fields : List RegionConversionNative),
    (ReasonableInt (fields.length : Int) ∧
      (∀ field ∈ fields, middleReasonableRange field)) →
    (fields.length : Int) ≤ IntTy.max .i64 →
    match runRegionConversion entry nativeRegionConversionOps (fields.map Sum.inl) with
    | .ok (.inl output) =>
        RegionForall2 (RegionNativeConverted (regionConversionEntryKind entry)) fields output
    | .ok (.inr impossible) => nomatch impossible
    | .error error =>
        regionConversionEntryKind entry = .abstractUnit ∧
        error = .jl (.methodError "AbstractUnitRange{Int64}") ∧
        ∃ stepped, (.stepped stepped : RegionConversionNative) ∈ fields

def RegionUnitConversionObservationsReasonable : Prop :=
  ∀ (E S C O T BC : Type) (entry : RegionUnitEntry)
    (ops : RegionUnitConversionOps (RegionConversionM E S) C O T BC)
    (fields : List (RegionConversionField C)) (initial : S),
    (ReasonableInt (fields.length : Int) ∧
      (∀ field ∈ fields, middleReasonableConversionField field)) →
    (fields.length : Int) ≤ IntTy.max .i64 →
    let observed := (runRegionUnitConversion entry (observeRegionUnitOps ops) fields).run (initial, [])
    (observed.map fun (result, (state, _)) => (result, state)) =
      (runRegionUnitConversion entry ops fields).run initial ∧
    match observed with
    | none => True
    | some (result, (final, records)) =>
        let events := records.map fun record => record.2.2
        let ordinary := events.filterMap fun event => match event with
          | .base (.forward _ _ _) => none
          | .base event => some event
          | _ => none
        RegionConversionStateThread initial final records ∧
        RegionConversionCallOrder (.generated .abstractUnit) fields ordinary ∧
        (∀ i event error, events[i]? = some event → regionUnitEventError event = some error →
          i + 1 = events.length ∧ result = .error error) ∧
        (∀ (i : Nat) (event : RegionUnitEvent E C O T BC), events[i]? = some event → match event with
          | .base (.forward target actual reply) =>
              actual = fields ∧ regionConversionHasCustom fields = true ∧
              RegionUnitForwardTarget entry fields.length target ∧
              (regionUnitRootForward target = true → events = [event] ∧ result = reply) ∧
              ∀ j earlier, j < i → events[j]? = some earlier → False
          | .base _ => ∀ j earlier, j < i → events[j]? = some earlier →
              ∃ base, earlier = .base base
          | .broadcasted target argument reply =>
              target = regionUnitEntryTarget entry ∧ regionConvertedNative argument = none ∧
              (∀ j earlier, j < i → events[j]? = some earlier → ∃ base, earlier = .base base) ∧
              (∀ convertedTarget convertedReply,
                .base (.forward convertedTarget fields convertedReply) ∈ events →
                convertedReply = .ok argument) ∧
              (∀ bc, reply = .ok (.other bc) →
                ∀ output, result = .ok output → .materialize bc (.ok output) ∈ events) ∧
              (∀ nativeTarget nativeFields output,
                reply = .ok (.native nativeTarget nativeFields) → result = .ok output →
                ∃ values, output = .inl values ∧
                  RegionForall2 (RegionNativeUnitConverted nativeTarget) nativeFields values)
          | .materialize value reply =>
              i + 1 = events.length ∧ result = reply ∧
              ∃ target argument,
                events[i - 1]? = some (.broadcasted target argument (.ok (.other value))))

def RegionUnitConversionNativeCorrectReasonable : Prop :=
  ∀ (entry : RegionUnitEntry) (fields : List RegionConversionNative),
    (ReasonableInt (fields.length : Int) ∧
      (∀ field ∈ fields, middleReasonableRange field)) →
    (fields.length : Int) ≤ IntTy.max .i64 →
    match runRegionUnitConversion entry nativeRegionUnitOps (fields.map Sum.inl) with
    | .ok (.inl output) =>
        RegionForall2 (RegionNativeUnitConverted (regionUnitEntryTarget entry)) fields output
    | .ok (.inr impossible) => nomatch impossible
    | .error error =>
        error = .jl (.methodError "AbstractUnitRange{Int64}") ∧
        ∃ stepped, (.stepped stepped : RegionConversionNative) ∈ fields

def RegionAxesObservationsReasonable : Prop :=
  ∀ (S E R A N : Type) (ops : TupleMapOps (AccessEffects S E) R A N)
    (ranges : List R) (initial : S),
    (ReasonableInt (ranges.length : Int)) → TupleArity ranges →
    match accessRun (regionAxesGeneric (observeMapQueryOps ops) ranges) (initial, []) with
    | none => True
    | some (reply, (final, records)) => MapQueryTerminal ops ranges initial final reply records

def RegionOffsetObservationsReasonable : Prop :=
  ∀ (S E R Other : Type) (ops : RegionOffsetOps (AccessEffects S E) R Other)
    (ranges : List R) (initial : S),
    (ReasonableInt (ranges.length : Int)) → TupleArity ranges →
    match accessRun (regionHasOffsetGeneric (observeOffsetQueryOps ops) ranges) (initial, []) with
    | none => True
    | some (reply, (final, records)) => OffsetQueryTerminal ranges initial final reply records

def RegionAssignedObservationsReasonable : Prop :=
  ∀ (S E R Other : Type) (ops : RegionAssignedOps (AccessEffects S E) R Other)
    (arguments : RegionScalarArguments R) (initial : S),
    (middleReasonableCI arguments.indices ∧
      ReasonableInt (arguments.ranges.length : Int)) →
    match accessRun (regionAssignedGeneric (observeAssignedQueryOps ops) arguments) (initial, []) with
    | none => True
    | some (reply, (final, records)) => AssignedQueryTerminal arguments initial final reply records

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Reasonable
attribute [local instance] regionPredicateError regionPredicateRangeError

theorem RegionEqualityObservationsReasonable_weaken :
    RegionEqualityObservations → RegionEqualityObservationsReasonable := by
  intro full E S C Tag O T inst ops left right initial _ _ rank arity
  apply full E S C Tag O T inst ops left right initial rank arity

theorem RegionMembershipObservationsReasonable_weaken :
    RegionMembershipObservations → RegionMembershipObservationsReasonable := by
  intro full E S C Tag O T inst ops index fields initial _ _ rank arity
  apply full E S C Tag O T inst ops index fields initial rank arity

theorem RegionEqualityNativeCorrectReasonable_weaken :
    RegionEqualityNativeCorrect → RegionEqualityNativeCorrectReasonable := by
  intro full left right _ _ rank arity leftValid rightValid
  apply full left right rank arity leftValid rightValid

theorem RegionMembershipNativeCorrectReasonable_weaken :
    RegionMembershipNativeCorrect → RegionMembershipNativeCorrectReasonable := by
  intro full index fields _ _ rank arity valid
  apply full index fields rank arity valid

theorem RegionAllObservationsReasonable_weaken :
    RegionAllObservations → RegionAllObservationsReasonable := by
  intro full E S Tag O T inst ops argument initial _ arity
  apply full E S Tag O T inst ops argument initial arity

theorem RegionAllDefaultTruthCorrectReasonable_weaken :
    RegionAllDefaultTruthCorrect → RegionAllDefaultTruthCorrectReasonable := by
  intro full E S Tag O inst tag fields state _ arity
  apply full E S Tag O inst tag fields state arity

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.Collection
open JuliaLean.Reasonable

theorem RangeMembershipObservationsReasonable_weaken : RangeMembershipObservations → RangeMembershipObservationsReasonable := by
  intro full W E R V S Q K O ops x range initial _
  apply full W E R V S Q K O ops x range initial

-- multidimensional-cartesian-range-membership-native-geometry: reasonable-input tier.

theorem RangeMembershipConcreteGeometryReasonable_weaken : RangeMembershipConcreteGeometry → RangeMembershipConcreteGeometryReasonable := by
  intro full x range _
  apply full x range

-- multidimensional-sized-integer-native-padding: reasonable-input tier.

theorem NativeCartesianScaleConservationReasonable_weaken : NativeCartesianScaleConservation → NativeCartesianScaleConservationReasonable := by
  intro full scalar index _
  apply full scalar index

-- multidimensional-unit-region-collect-observations: reasonable-input tier.

theorem UnitRegionCollectObservationsReasonable_weaken : UnitRegionCollectObservations → UnitRegionCollectObservationsReasonable := by
  intro full Extra S R Axis NotTuple Output ops layout ranges heap state _
  apply full Extra S R Axis NotTuple Output ops layout ranges heap state

-- multidimensional-region-conversion-observations: reasonable-input tier.

theorem RegionConversionObservationsReasonable_weaken : RegionConversionObservations → RegionConversionObservationsReasonable := by
  intro full E S C O T entry ops fields initial _
  apply full E S C O T entry ops fields initial

-- multidimensional-region-conversion-native: reasonable-input tier.

theorem RegionConversionNativeCorrectReasonable_weaken : RegionConversionNativeCorrect → RegionConversionNativeCorrectReasonable := by
  intro full entry fields _
  apply full entry fields

-- multidimensional-region-unit-conversion-observations: reasonable-input tier.

theorem RegionUnitConversionObservationsReasonable_weaken : RegionUnitConversionObservations → RegionUnitConversionObservationsReasonable := by
  intro full E S C O T BC entry ops fields initial _
  apply full E S C O T BC entry ops fields initial

-- multidimensional-region-unit-conversion-native: reasonable-input tier.

theorem RegionUnitConversionNativeCorrectReasonable_weaken : RegionUnitConversionNativeCorrect → RegionUnitConversionNativeCorrectReasonable := by
  intro full entry fields _
  apply full entry fields

-- multidimensional-region-axes-observations: reasonable-input tier.

theorem RegionAxesObservationsReasonable_weaken : RegionAxesObservations → RegionAxesObservationsReasonable := by
  intro full S E R A N ops ranges initial _
  apply full S E R A N ops ranges initial

-- multidimensional-region-offset-observations: reasonable-input tier.

theorem RegionOffsetObservationsReasonable_weaken : RegionOffsetObservations → RegionOffsetObservationsReasonable := by
  intro full S E R Other ops ranges initial _
  apply full S E R Other ops ranges initial

-- multidimensional-region-assigned-observations: reasonable-input tier.

theorem RegionAssignedObservationsReasonable_weaken : RegionAssignedObservations → RegionAssignedObservationsReasonable := by
  intro full S E R Other ops arguments initial _
  apply full S E R Other ops arguments initial

-- multidimensional-circular-copy-observations: reasonable-input tier.

end JuliaLean.Proofs.base.multidimensional.Models2Group3
