import JuliaLean.Proofs.base.multidimensional.construction_contracts

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Reasonable

private def earlyUnitPhase {E I F L V : Type} :
    DimensionEvent E I F Unit L V → Nat
  | .first _ _ => 0
  | .last _ _ => 1
  | _ => 2

private def earlyUnitStage : Nat → DimensionStage
  | 0 => .first
  | 1 => .last
  | _ => .unitColon

private def earlyOrdinalPhase {E I F T L V : Type} :
    DimensionEvent E I F T L V → Nat
  | .first _ _ => 0
  | .step _ _ => 1
  | .last _ _ => 2
  | _ => 3

private def earlyOrdinalStage : Nat → DimensionStage
  | 0 => .first
  | 1 => .step
  | 2 => .last
  | _ => .ordinalColon

private theorem earlyDimensionOfSequence {E S I F T L V : Type}
    (phase : DimensionEvent E I F T L V → Nat)
    (decode : Nat → DimensionStage) (expected : List Nat) (input : I) (initial : S)
    (outcome : Option (Except E V ×
      (S × List (DimensionRecord E S I F T L V))))
    (h : EarlySequenceObservation expected phase dimensionError dimensionReturn
      (fun events => DimensionArgumentCoherence input events ∧
        ∀ event ∈ events, dimensionStage event = decode (phase event)) initial outcome) :
    DimensionObservation (expected.map decode) input initial outcome := by
  cases outcome with
  | none => trivial
  | some pair =>
      rcases pair with ⟨result, final, records⟩
      rcases h with ⟨thread, coherence, prior, errors, terminal⟩
      have stages :
          (records.map (fun record => record.2.2)).map dimensionStage =
            ((records.map (fun record => record.2.2)).map phase).map decode := by
        rw [List.map_map (f := phase) (g := decode)]
        apply List.map_congr_left
        intro event present
        apply coherence.2 event present
      refine ⟨thread, coherence.1, ?_, errors, ?_⟩
      · rcases prior with ⟨rest, equality⟩
        refine ⟨rest.map decode, ?_⟩
        rw [stages, ← List.map_append, equality]
      · cases result with
        | error error => exact terminal
        | ok value =>
            refine ⟨?_, terminal.2⟩
            rw [stages, terminal.1]

private theorem earlyIntegerDimensionObservation
    (E S I V : Type) (ops : IntegerDimensionOps (DimensionObservationM E S) I V)
    (input : I) (state : S) :
    DimensionObservation [.oneto] input state
      ((normalizeIntegerDimension (observeIntegerDimensionOps ops) input).run (state, [])) := by
  change DimensionObservation [.oneto] input state
    ((observeDimensionAction (ops.oneto input) (DimensionEvent.oneto input)).run (state, []))
  rw [observeDimensionAction_run]
  cases (ops.oneto input).run state with
  | none => trivial
  | some pair =>
      rcases pair with ⟨reply, final⟩
      refine ⟨dimensionStateThread_one state final _, ?_, ⟨[], rfl⟩, ?_, ?_⟩
      · simp [DimensionArgumentCoherence]
      · intro k event hk error he
        cases k with
        | zero =>
            injection hk with hk
            subst hk
            cases reply with
            | ok value => cases he
            | error thrown =>
                injection he with he
                subst he
                exact ⟨rfl, rfl⟩
        | succ k => cases hk
      · cases reply with
        | ok value => exact ⟨rfl, _, rfl, rfl⟩
        | error error => exact ⟨_, rfl, rfl⟩

private theorem earlyUnitDimensionObservation
    (E S R First Last V : Type)
    (ops : UnitDimensionOps (DimensionObservationM E S) R First Last V)
    (input : R) (state : S) :
    DimensionObservation [.first, .last, .unitColon] input state
      ((normalizeUnitDimension (observeUnitDimensionOps ops) input).run (state, [])) := by
  apply earlyDimensionOfSequence earlyUnitPhase earlyUnitStage [0, 1, 2] input state
  change EarlySequenceObservation [0, 1, 2] earlyUnitPhase dimensionError dimensionReturn
    (fun events => DimensionArgumentCoherence input events ∧
      ∀ event ∈ events, dimensionStage event = earlyUnitStage (earlyUnitPhase event)) state
    ((Bind.bind (observeDimensionAction (ops.first input) (DimensionEvent.first input))
      (fun first => Bind.bind (observeDimensionAction (ops.last input) (DimensionEvent.last input))
        (fun last => observeDimensionAction (ops.colon first last)
          (DimensionEvent.unitColon first last)))).run (state, []))
  apply earlySequence_three
    earlyUnitPhase dimensionError dimensionReturn
    (fun events => DimensionArgumentCoherence input events ∧
      ∀ event ∈ events, dimensionStage event = earlyUnitStage (earlyUnitPhase event))
    (ops.first input) (DimensionEvent.first input)
    (fun _ => ops.last input) (fun _ => DimensionEvent.last input)
    (fun first last => ops.colon first last)
    (fun first last => DimensionEvent.unitColon first last)
  all_goals intros
  all_goals simp [earlyUnitPhase, earlyUnitStage, dimensionStage,
    dimensionError, dimensionReturn, DimensionArgumentCoherence]

private theorem earlyOrdinalDimensionObservation
    (E S R First StepValue Last V : Type)
    (ops : OrdinalDimensionOps (DimensionObservationM E S) R First StepValue Last V)
    (input : R) (state : S) :
    DimensionObservation [.first, .step, .last, .ordinalColon] input state
      ((normalizeOrdinalDimension (observeOrdinalDimensionOps ops) input).run (state, [])) := by
  apply earlyDimensionOfSequence earlyOrdinalPhase earlyOrdinalStage [0, 1, 2, 3] input state
  change EarlySequenceObservation [0, 1, 2, 3] earlyOrdinalPhase dimensionError dimensionReturn
    (fun events => DimensionArgumentCoherence input events ∧
      ∀ event ∈ events, dimensionStage event = earlyOrdinalStage (earlyOrdinalPhase event)) state
    ((Bind.bind (observeDimensionAction (ops.first input) (DimensionEvent.first input))
      (fun first => Bind.bind (observeDimensionAction (ops.step input) (DimensionEvent.step input))
        (fun stride => Bind.bind (observeDimensionAction (ops.last input) (DimensionEvent.last input))
          (fun last => observeDimensionAction (ops.colon first stride last)
            (DimensionEvent.ordinalColon first stride last))))).run (state, []))
  apply earlySequence_four
    earlyOrdinalPhase dimensionError dimensionReturn
    (fun events => DimensionArgumentCoherence input events ∧
      ∀ event ∈ events, dimensionStage event = earlyOrdinalStage (earlyOrdinalPhase event))
    (ops.first input) (DimensionEvent.first input)
    (fun _ => ops.step input) (fun _ => DimensionEvent.step input)
    (fun _ _ => ops.last input) (fun _ _ => DimensionEvent.last input)
    (fun first stride last => ops.colon first stride last)
    (fun first stride last => DimensionEvent.ordinalColon first stride last)
  all_goals intros
  all_goals simp [earlyOrdinalPhase, earlyOrdinalStage, dimensionStage,
    dimensionError, dimensionReturn, DimensionArgumentCoherence]

end JuliaLean.Proofs.base.multidimensional.Models2Group3

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group6
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models2Group3
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Reasonable

theorem DimensionNormalizationObservationsReasonable_proven :
    DimensionNormalizationObservationsReasonable := by
  apply And.intro
  · apply earlyIntegerDimensionObservation
  · apply And.intro
    · apply earlyUnitDimensionObservation
    · apply earlyOrdinalDimensionObservation

theorem DimensionNormalizationObservations_proven :
    DimensionNormalizationObservations := DimensionNormalizationObservationsReasonable_proven

end JuliaLean.Proofs.base.multidimensional.Models2Group3
