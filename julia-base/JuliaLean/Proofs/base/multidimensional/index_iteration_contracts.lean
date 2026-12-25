import JuliaLean.Proofs.base.multidimensional.index_observations
import JuliaLean.Proofs.base.multidimensional.logical_bounds
import JuliaLean.Proofs.base.multidimensional.circular_observations
import JuliaLean.Proofs.base.multidimensional.overlap_observations
import JuliaLean.Proofs.base.multidimensional.region_collection

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.Collection
open JuliaLean.Reasonable

attribute [local instance] constructorObservationError overlapObservationError
  overlapObservationRangeError regionConversionObservationError unitCollectObservedLift

-- multidimensional-index-rank-protocol: reasonable-input tier.
def LogicalArrayObservationsReasonable : Prop := LogicalArrayObservations

def CircularCopyObservationsReasonable : Prop := CircularCopyObservations

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.Reasonable

def ColonIndicesObservationsReasonable : Prop :=
  ∀ (E S A Axes Tail Selector Value : Type)
    (ops : ColonIndicesOps (DimensionObservationM E S) A Axes Tail Selector Value)
    (array : A) (axes : Axes) (selectors : List Selector) (initial : S),
    ReasonableInt ((selectors.length : Int) + 1) →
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

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.Collection
open JuliaLean.Reasonable
attribute [local instance] constructorObservationError overlapObservationError
  overlapObservationRangeError regionConversionObservationError unitCollectObservedLift

theorem LogicalArrayObservationsReasonable_weaken : LogicalArrayObservations → LogicalArrayObservationsReasonable := by
  intro full
  apply full

-- multidimensional-overlap-complete-protocol: reasonable-input tier.

theorem CircularCopyObservationsReasonable_weaken : CircularCopyObservations → CircularCopyObservationsReasonable := by
  intro full
  apply full

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.Reasonable

theorem ColonIndicesObservationsReasonable_weaken :
    ColonIndicesObservations → ColonIndicesObservationsReasonable := by
  intro full E S A Axes Tail Selector Value ops array axes selectors initial _ arity
  apply full E S A Axes Tail Selector Value ops array axes selectors initial arity

end JuliaLean.Proofs.base.multidimensional.Models2Group3
