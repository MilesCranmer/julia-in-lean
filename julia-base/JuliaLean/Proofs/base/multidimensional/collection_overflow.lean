import JuliaLean.Proofs.base.multidimensional.collection_allocation
import JuliaLean.Proofs.base.multidimensional.stored_region_membership

namespace JuliaLean.Proofs.base.multidimensional.Models1Group5
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open Topic9

namespace Collection
open JuliaLean.base.multidimensional.Models1Group5.Collection

private def fullStep : JuliaLean.base.range.StepRange I64 I64 :=
  ⟨int (-9223372036854775808), int 1, int 9223372036854775807⟩

private def fullRegion : Region64 := [.stepped fullStep]

private def layout : JuliaLean.base.array.MemoryLayout := ⟨8, false, false⟩

private theorem stepNonempty : rangeIsEmpty (.stepped fullStep) = false := by decide

private theorem fullStepDomain : RangeConstructible (.stepped fullStep) := by
  change fullStep.step.val ≠ 0 ∧ (if rangeIsEmpty (.stepped fullStep) then _ else _)
  rw [stepNonempty]
  exact ⟨by decide, by decide⟩

private theorem fullStepCardinality : rangeCardinality (.stepped fullStep) = 18446744073709551616 := by
  unfold rangeCardinality
  rw [stepNonempty]
  change ((((fullStep.stop.val - fullStep.start.val) / fullStep.step.val).toNat + 1) : Nat) = _
  decide

private theorem fullStepLength : rangeLength (.stepped fullStep) = .ok (int 0) := by
  obtain ⟨n, run, count⟩ := scalar7_step_length fullStep fullStepDomain
  have expected : MachineAxisCount (.stepped fullStep) (int 0) := by
    change ((int 0).val - (rangeCardinality (.stepped fullStep) : Int)) % ((2 : Int)^64) = 0
    rw [fullStepCardinality]; decide
  rw [run, scalar7_count_unique count expected]

private theorem allocation : allocate layout fullRegion [int 0] [] =
    .ok (⟨0, 1, [0], [(1, 0)]⟩, [[]]) := by
  unfold allocate liftArray
  change ((JuliaLean.base.array.heapArrayUndef (fun _ : Nat => some layout)
    fullRegion.length [int 0]).run []).mapError Sum.inl = _
  rw [collect7_heapArrayUndef_run (fun _ : Nat => some layout) fullRegion.length layout rfl [int 0] []]
  rfl

private theorem firstPoint : iterateFirst fullRegion =
    .ok (some ([fullStep.start], .positive [fullStep.start])) := by
  have nonempty : 0 < Models1Group5.RegionCardinality fullRegion := by
    change 0 < rangeCardinality (.stepped fullStep) * 1
    rw [fullStepCardinality]; decide
  have domain : Models1Group5.RegionDomain fullRegion := by
    refine ⟨by unfold TupleFits; decide, ?_⟩
    intro a ha
    have h : a = .stepped fullStep := List.mem_singleton.mp ha
    rw [h]; exact fullStepDomain
  have geom := storedIterationFirstCorrect_proven fullRegion domain
  cases run : iterateStoredFirst fullRegion with
  | error e => rw [run] at geom; exact False.elim geom
  | ok item =>
    cases item with
    | none =>
      rw [run] at geom
      exact False.elim (Nat.ne_of_gt nonempty geom)
    | some pair =>
      obtain ⟨index, state⟩ := pair
      rw [run] at geom
      obtain ⟨rfl, h⟩ := geom
      cases state with
      | nil => exact False.elim h
      | cons x xs =>
        obtain ⟨d, q, _, hx, hp, eq⟩ := h
        have hz : d = 0 := by omega
        have hxs : xs = [] := by cases xs with | nil => rfl | cons => exact False.elim hp
        have ex : x = fullStep.start := by
          subst d
          apply Subtype.ext
          simpa only [rangeFirst, Int.natCast_zero, Int.zero_mul, Int.add_zero] using hx
        subst x xs
        change (iterateStoredFirst fullRegion).map _ = _
        rw [run]
        rfl

private theorem firstWrite (dest : CollectionArray) (h : dest.handle = 0) :
    setDestination dest [fullStep.start] (JuliaLean.base.int.add (int 0) (int 1)) [[]] =
      .error (.inr .inboundsViolation) := by
  unfold setDestination JuliaLean.base.array.setindexScalar JuliaLean.base.array.setindexTyped
  simp only [ite_true, id_eq, collect7_stored_bind_run]
  simp only [StateT.pure, Pure.pure, Except.pure]
  have fail : storeInbounds (dest.handle, JuliaLean.base.int.add (int 0) (int 1)) [fullStep.start] [[]] =
      .error (.inr .inboundsViolation) := by
    rw [h]
    rfl
  rw [fail]

private theorem collectionFails : RunCollection .general layout fullRegion [] =
    some (.error (.inr .inboundsViolation)) := by
  have dimensions : regionSize fullRegion = .ok [int 0] := by
    simp only [regionSize, fullRegion, List.mapM_cons, fullStepLength, List.mapM_nil,
      bind, Except.bind, pure, Except.pure]
  unfold RunCollection collectGeneral
  rw [collect7_collect_bind_run]
  simp only [liftStored, liftRegion, dimensions, Except.map, Except.mapError, ExceptT.mk, ExceptT.run,
    Option.bind_some]
  change ((liftStored (allocate layout fullRegion [int 0]) >>= fun dest =>
    fillDestination dest fullRegion (int 0)) []).run = _
  rw [collect7_collect_bind_run]
  simp only [liftStored, allocation, ExceptT.mk, ExceptT.run, Option.bind_some, fillDestination]
  rw [JuliaLean.base.reduce.whileLoop]
  simp only [firstPoint, Except.mapError, bind, Except.bind]
  rw [firstWrite ⟨0, 1, [0], [(1, 0)]⟩ rfl]

theorem collectionMemorySafety_refuted : ¬ CollectionMemorySafety := by
  intro claim
  have domain : Collection.RegionDomain fullRegion := by
    refine ⟨by decide, ?_⟩
    intro a ha
    have h : a = .stepped fullStep := List.mem_singleton.mp ha
    rw [h]; exact fullStepDomain
  exact claim .general layout fullRegion [] domain (by simp [HeapDomain]) (by unfold LayoutForRegion; decide)
    ⟨.stepped fullStep, List.mem_cons_self .., trivial⟩ collectionFails

end Collection

namespace CollectionPartition
open JuliaLean.base.multidimensional.Models1Group5.CollectionPartition

/-- Public Julia witness:
`p = Base.ReshapedArray(CartesianIndices((1:1,)), (1,), ())`,
`s = axes(0:typemax(Int), 1)`, and `view(p, s)`. The view is accepted with
wrapped length `typemin(Int)`, is nonempty, and yields `CartesianIndex(1)`. -/
private def overflowPartitionView : CartesianPartitionVector64 where
  parent := ⟨.unit ⟨int 1, int 1⟩, int 1⟩
  selection := .base (.oneTo (int (-9223372036854775808)))
  offset1 := int 0
  stride1 := int 1

private theorem overflowPartitionDomain :
    PartitionVectorDomain overflowPartitionView := by
  unfold PartitionVectorDomain overflowPartitionView baseRangeOrdinal selectorBase RangeConstructible
  constructor <;> decide

private theorem overflowPartitionRun :
    partitionVectorIterateFirst overflowPartitionView =
      .ok (some ([int 1], ([int 1], int 1))) := by
  decide

private theorem overflowPartitionCardinality :
    SelectorCardinality overflowPartitionView.selection = 0 := by
  decide

theorem partitionVectorFirstGeometry_refuted : ¬ PartitionVectorFirstGeometry := by
  intro claim
  have result := claim overflowPartitionView overflowPartitionDomain
  rw [overflowPartitionRun] at result
  exact Nat.not_lt_zero _ (overflowPartitionCardinality ▸ result.1)

end CollectionPartition

end JuliaLean.Proofs.base.multidimensional.Models1Group5
