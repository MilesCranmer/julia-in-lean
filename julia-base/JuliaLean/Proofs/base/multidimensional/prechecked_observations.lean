import JuliaLean.Proofs.base.multidimensional.cartesian_arithmetic

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

set_option maxRecDepth 4096

local macro "finishObservedIndex" : tactic =>
  `(tactic| (
    intro k event hk error he
    cases k with
    | zero => cases hk <;> simp_all
    | succ k =>
      cases k with
      | zero => cases hk <;> simp_all
      | succ k =>
        cases k with
        | zero => cases hk <;> simp_all
        | succ k =>
          cases k with
          | zero => cases hk <;> simp_all
          | succ k => cases hk))

local macro "finishIncrementObservation" : tactic =>
  `(tactic| (
    simp_all [SingletonIncrementObservation, SingletonIncrementArguments,
      singletonIncrementPhase, singletonIncrementError, dimensionStateThread_one,
      dimensionStateThread_two, dimensionStateThread_three, dimensionStateThread_four,
      ExceptT.run, ExceptT.mk, Pure.pure, ExceptT.pure, StateT.pure]
    all_goals finishObservedIndex))

theorem singletonIncrementObservations_proven : SingletonIncrementObservations := by
  intro E S R StepValue LastValue Coordinate Valid ops state range world
  unfold incrementSingleton observeSingletonIncrementOps
  simp only [observeDimensionAction_bind_run]
  cases h0 : (ops.step range).run world with
  | none => finishIncrementObservation
  | some p0 =>
    rcases p0 with ⟨r0, s1⟩
    cases r0 with
    | error e => finishIncrementObservation
    | ok stride =>
      cases h1 : (ops.wrappingAdd state stride).run s1 with
      | none => finishIncrementObservation
      | some p1 =>
        rcases p1 with ⟨r1, s2⟩
        cases r1 with
        | error e => finishIncrementObservation
        | ok coordinate =>
          cases h2 : (ops.last range).run s2 with
          | none => finishIncrementObservation
          | some p2 =>
            rcases p2 with ⟨r2, s3⟩
            cases r2 with
            | error e => finishIncrementObservation
            | ok last =>
              cases h3 : (ops.notEqual state last).run s3 with
              | none => finishIncrementObservation
              | some p3 => rcases p3 with ⟨r3, s4⟩; cases r3 <;> finishIncrementObservation

local macro "finishDecrementObservation" : tactic =>
  `(tactic| (
    simp_all [SingletonDecrementObservation, SingletonDecrementArguments,
      singletonDecrementPhase, singletonDecrementError, dimensionStateThread_one,
      dimensionStateThread_two, dimensionStateThread_three, dimensionStateThread_four,
      ExceptT.run, ExceptT.mk, Pure.pure, ExceptT.pure, StateT.pure]
    all_goals finishObservedIndex))

theorem singletonDecrementObservations_proven : SingletonDecrementObservations := by
  intro E S R StepValue FirstValue Coordinate Valid ops state range world
  unfold decrementSingleton observeSingletonDecrementOps
  simp only [observeDimensionAction_bind_run]
  cases h0 : (ops.step range).run world with
  | none => finishDecrementObservation
  | some p0 =>
    rcases p0 with ⟨r0, s1⟩
    cases r0 with
    | error e => finishDecrementObservation
    | ok stride =>
      cases h1 : (ops.wrappingSub state stride).run s1 with
      | none => finishDecrementObservation
      | some p1 =>
        rcases p1 with ⟨r1, s2⟩
        cases r1 with
        | error e => finishDecrementObservation
        | ok coordinate =>
          cases h2 : (ops.first range).run s2 with
          | none => finishDecrementObservation
          | some p2 =>
            rcases p2 with ⟨r2, s3⟩
            cases r2 with
            | error e => finishDecrementObservation
            | ok first =>
              cases h3 : (ops.notEqual state first).run s3 with
              | none => finishDecrementObservation
              | some p3 => rcases p3 with ⟨r3, s4⟩; cases r3 <;> finishDecrementObservation

local macro "finishPrecheckedUnitObservation" : tactic =>
  `(tactic| (
    simp_all [PrecheckedUnitNextArguments, precheckedUnitNextPhase, precheckedUnitNextError,
      dimensionStateThread_one, dimensionStateThread_two, dimensionStateThread_three,
      dimensionStateThread_four, ExceptT.run, ExceptT.mk, Pure.pure, ExceptT.pure, StateT.pure]
    all_goals finishObservedIndex))

theorem precheckedUnitNextObservations_proven : PrecheckedUnitNextObservations := by
  intro E World Range State Target Step SumValue Value ops range state world
  unfold precheckedUnitNextGeneric observePrecheckedUnitNextOps
  simp only [observeDimensionAction_bind_run]
  cases h0 : (ops.eltype range).run world with
  | none => finishPrecheckedUnitObservation
  | some p0 =>
    rcases p0 with ⟨r0, s1⟩
    cases r0 with
    | error e => finishPrecheckedUnitObservation
    | ok target =>
      cases h1 : (ops.step range).run s1 with
      | none => finishPrecheckedUnitObservation
      | some p1 =>
        rcases p1 with ⟨r1, s2⟩
        cases r1 with
        | error e => finishPrecheckedUnitObservation
        | ok stride =>
          cases h2 : (ops.add state stride).run s2 with
          | none => finishPrecheckedUnitObservation
          | some p2 =>
            rcases p2 with ⟨r2, s3⟩
            cases r2 with
            | error e => finishPrecheckedUnitObservation
            | ok sum =>
              cases h3 : (ops.convert target sum).run s3 with
              | none => finishPrecheckedUnitObservation
              | some p3 => rcases p3 with ⟨r3, s4⟩; cases r3 <;> finishPrecheckedUnitObservation

end JuliaLean.Proofs.base.multidimensional.Models2Group3
