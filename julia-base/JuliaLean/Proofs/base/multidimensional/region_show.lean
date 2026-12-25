import JuliaLean.Proofs.base.multidimensional.access_contracts

namespace JuliaLean.Proofs.base.multidimensional.Models2Group3

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models2Group3

/-- Plain display delegates to the two-argument contract when no override is
selected. A selected method supplies the sole observed reply and final state. -/
theorem regionPlainShowOfShow (showCorrect : RegionShowRuntime) : RegionPlainShowRuntime := by
  intro World IO R V N Return Error ops io ranges world
  have dispatch : (regionShowObserveOps ops).showSelected io ranges.values =
      (ops.showSelected io ranges.values).map
        (fun action => regionShowObserve action (.direct io ranges.values)) := rfl
  unfold showRegionPlain
  rw [dispatch]
  cases selected : ops.showSelected io ranges.values with
  | none => exact showCorrect World IO R V N Return Error ops io ranges world
  | some action =>
      simp only [Option.map_some, regionShowObserve, ExceptT.mk, ExceptT.run,
        StateT.run, Bind.bind, Option.bind, Pure.pure]
      cases executed : action world with
      | none => trivial
      | some pair =>
          obtain ⟨reply, next⟩ := pair
          exact ⟨rfl, rfl⟩

/-- If the opening print throws, display makes no map or value-show calls. -/
theorem regionShowOpeningError {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (ranges : RegionShowArguments R) (world after : World) (error : Error)
    (opened : (ops.printString io "CartesianIndices(").run world =
      some (.error error, after)) :
    (showRegion (regionShowObserveOps ops) io ranges).run
      ({ world := world } : RegionShowAudit World IO R V N Return Error) =
      some (.error error,
        { world := after, events := [.print io "CartesianIndices(" (.error error)],
          lastWorld := some after }) := by
  change ops.printString io "CartesianIndices(" world = some (.error error, after) at opened
  simp only [showRegion, regionShowObserveOps, regionShowObserve, ExceptT.mk, ExceptT.run,
    StateT.run, Bind.bind, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind,
    opened, List.nil_append, Pure.pure, StateT.pure]

private theorem regionShowMapEmpty {m : Type → Type} [Monad m]
    {IO R V N Return : Type} (ops : RegionShowOps m IO R V N Return) :
    tupleMapDispatch (regionShowMapOps ops) [] = pure (.inl []) := by
  rw [tupleMapDispatch.eq_def]
  rfl

/-- A rank-zero region shows the empty tuple. Its closing print determines
the result and supplies the final state, including when that print throws. -/
theorem regionShowEmptyClosing {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (ranges : RegionShowArguments R) (world opened shown final : World)
    (openValue showValue : Return) (reply : Except Error Return)
    (empty : ranges.values = [])
    (openRun : ops.printString io "CartesianIndices(" world = some (.ok openValue, opened))
    (showRun : ops.showMapped io (.inl []) opened = some (.ok showValue, shown))
    (closeRun : ops.printString io ")" shown = some (reply, final)) :
    (showRegion (regionShowObserveOps ops) io ranges).run
      ({ world := world } : RegionShowAudit World IO R V N Return Error) =
      some (reply, { world := final, lastWorld := some final, events :=
        [.print io "CartesianIndices(" (.ok openValue),
          .valueShow io (.inl []) (.ok showValue), .print io ")" reply] }) := by
  simp only [showRegion, empty, regionShowMapEmpty, pure_bind, regionShowObserveOps,
    regionShowObserve, ExceptT.mk, ExceptT.run, StateT.run, Bind.bind, ExceptT.bind,
    ExceptT.bindCont, StateT.bind, Option.bind, List.nil_append, Pure.pure, ExceptT.pure, StateT.pure,
    openRun, showRun, closeRun] <;> rfl

private theorem regionShowTerminalOpeningError {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (input : List (RegionShowRange R)) (world final : World) (error : Error) :
    RegionShowTerminal ops io input world (.error error)
      { world := final, lastWorld := some final,
        events := [.print io "CartesianIndices(" (.error error)] } := by
  simp [RegionShowTerminal, regionPrintCalls, regionTransformCalls, regionMapCalls,
    regionSplatCalls, regionValueShowCalls, regionShowEventError, regionReplyError]

/-- A failure on the first print satisfies the complete display contract at
every rank, regardless of the selected methods for the fields. -/
theorem regionShowOpeningErrorTerminal {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (ranges : RegionShowArguments R) (world after : World) (error : Error)
    (opened : (ops.printString io "CartesianIndices(").run world =
      some (.error error, after)) :
    match (showRegion (regionShowObserveOps ops) io ranges).run
      ({ world := world } : RegionShowAudit World IO R V N Return Error) with
    | none => True
    | some (reply, audit) => RegionShowTerminal ops io ranges.values world reply audit := by
  rw [regionShowOpeningError ops io ranges world after error opened]
  exact regionShowTerminalOpeningError ops io ranges.values world after error

private abbrev OrdinalRange := Models1Group5.RangeDependencies.OrdinalRange64

private def regionStoredField {R V : Type} : OrdinalRange → RegionShowField R V
  | .oneTo range => .integer range.stop
  | range => .stored range

private theorem regionStoredHasNoOther {R : Type} (fields : List OrdinalRange) :
    regionShowHasOther (fields.map (RegionShowRange.stored (OtherRange := R))) = false := by
  induction fields with
  | nil => rfl
  | cons _ _ ih => simpa only [regionShowHasOther, List.map_cons, List.any_cons,
      Bool.false_or] using ih

private theorem regionStoredTransform {m : Type → Type} [Monad m] {IO R V N Return : Type}
    (ops : RegionShowOps m IO R V N Return) (range : OrdinalRange) :
    (regionShowMapOps ops).element (.stored range) = pure (regionStoredField range) := by
  cases range <;> rfl

private theorem regionStoredMapM {m : Type → Type} [Monad m] [LawfulMonad m] {IO R V N Return : Type}
    (ops : RegionShowOps m IO R V N Return) (fields : List OrdinalRange) :
    (fields.map RegionShowRange.stored).mapM (regionShowMapOps ops).element =
      pure (fields.map regionStoredField) := by
  induction fields with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.map_cons, List.mapM_cons, regionStoredTransform, ih, pure_bind]

/-- Built-in range tags never select an overload. The native tuple map
preserves their order and projects OneTo to its stored stop at every rank. -/
theorem regionShowMapStored {m : Type → Type} [Monad m] [LawfulMonad m] {IO R V N Return : Type}
    (ops : RegionShowOps m IO R V N Return) (fields : List OrdinalRange) :
    tupleMapDispatch (regionShowMapOps ops) (fields.map RegionShowRange.stored) =
      pure (.inl (fields.map regionStoredField)) := by
  cases fields with
  | nil => exact regionShowMapEmpty ops
  | cons a fields =>
    have selected : (regionShowMapOps ops).selected (regionShowMapOps ops).element
        ((a :: fields).map RegionShowRange.stored) = none := by
      simp only [regionShowMapOps, regionStoredHasNoOther, Bool.false_eq_true, if_false]
    rw [tupleMapDispatch.eq_def, selected]
    simp only [List.isEmpty_map, List.isEmpty_cons, Bool.false_eq_true, if_false]
    split
    · rw [regionStoredMapM, pure_bind]
    · cases fields with
      | nil => simp only [List.map_cons, List.map_nil, regionStoredTransform, pure_bind]
      | cons b fields =>
        cases fields with
        | nil => simp only [List.map_cons, List.map_nil, regionStoredTransform, pure_bind]
        | cons c fields =>
          cases fields with
          | nil => simp only [List.map_cons, List.map_nil, regionStoredTransform, pure_bind]
          | cons d rest =>
            simp only [List.map_cons, regionStoredTransform, pure_bind]
            rw [← List.map_cons, ← List.map_cons, ← List.map_cons,
              regionShowMapStored ops (b :: c :: d :: rest), pure_bind, List.map_cons]
            rfl
termination_by fields.length
decreasing_by simp

private theorem regionStoredMapDepth {m : Type → Type} [Monad m] {IO R V N Return : Type}
    (ops : RegionShowOps m IO R V N Return) (fields : List OrdinalRange) :
    regionMapSelectedDepth ops (fields.map RegionShowRange.stored) = none := by
  have noOther (depth : Nat) :
      regionShowHasOther ((fields.map (RegionShowRange.stored (OtherRange := R))).drop depth) =
        false := by
    rw [← List.map_drop, regionStoredHasNoOther]
  simp [regionMapSelectedDepth, noOther]

private theorem regionStoredNoTransforms {m : Type → Type} {IO R V N Return : Type}
    (ops : RegionShowOps m IO R V N Return) (fields : List OrdinalRange) :
    regionSelectedTransforms ops (fields.map RegionShowRange.stored) = [] := by
  induction fields with
  | nil => rfl
  | cons _ _ ih => simpa [regionSelectedTransforms, List.map_cons] using ih

private theorem regionExpectedFieldsStoredCons {m : Type → Type} {IO R V N Return Error : Type}
    (ops : RegionShowOps m IO R V N Return) (head : OrdinalRange) (tail : List (RegionShowRange R))
    (conversions : List (R × Except Error (RegionShowField R V))) :
    regionExpectedFields ops (.stored head :: tail) conversions =
      (regionExpectedFields ops tail conversions).map (regionStoredField head :: ·) := by
  unfold regionExpectedFields
  rw [List.length_cons, List.range_succ_eq_map, List.mapM_cons, List.mapM_map]
  simp only [Function.comp_def, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.take_succ_cons, regionSelectedTransforms, List.filterMap_cons]
  rw [Option.map_eq_bind]
  cases head <;> rfl

private theorem regionExpectedFieldsSelectedCons {m : Type → Type} {IO R V N Return Error : Type}
    (ops : RegionShowOps m IO R V N Return) (head : R) (tail : List (RegionShowRange R))
    (action : m (RegionShowField R V)) (selected : ops.transform head = some action)
    (value : RegionShowField R V) (conversions : List (R × Except Error (RegionShowField R V))) :
    regionExpectedFields ops (.other head :: tail) ((head, .ok value) :: conversions) =
      (regionExpectedFields ops tail conversions).map (value :: ·) := by
  unfold regionExpectedFields
  rw [List.length_cons, List.range_succ_eq_map, List.mapM_cons, List.mapM_map]
  simp only [Function.comp_def, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.take_succ_cons, regionSelectedTransforms, List.filterMap_cons, selected,
    Option.isSome_some, Bool.true_eq, ite_true, List.length_cons, Nat.succ_eq_add_one]
  rw [Option.map_eq_bind]
  simp [List.take_zero, selected, Bind.bind, Option.bind, Pure.pure, Function.comp_def]

private theorem regionExpectedFieldsFallbackCons {m : Type → Type} {IO R V N Return Error : Type}
    (ops : RegionShowOps m IO R V N Return) (head : R) (tail : List (RegionShowRange R))
    (unselected : ops.transform head = none)
    (conversions : List (R × Except Error (RegionShowField R V))) :
    regionExpectedFields ops (.other head :: tail) conversions =
      (regionExpectedFields ops tail conversions).map (.range head :: ·) := by
  unfold regionExpectedFields
  rw [List.length_cons, List.range_succ_eq_map, List.mapM_cons, List.mapM_map]
  simp only [Function.comp_def, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.take_succ_cons, regionSelectedTransforms, List.filterMap_cons, unselected,
    Option.isSome_none, Bool.false_eq_true, ite_false, Option.map_eq_bind]
  simp [Bind.bind, Option.bind, Pure.pure, Function.comp_def, unselected]

private theorem regionStoredExpectedFields {m : Type → Type} {IO R V N Return Error : Type}
    (ops : RegionShowOps m IO R V N Return) (fields : List OrdinalRange)
    (conversions : List (R × Except Error (RegionShowField R V))) :
    regionExpectedFields ops (fields.map RegionShowRange.stored) conversions =
      some (fields.map regionStoredField) := by
  induction fields with
  | nil => rfl
  | cons first rest ih =>
    unfold regionExpectedFields at ih ⊢
    rw [List.length_map, List.length_cons, List.range_succ_eq_map, List.mapM_cons, List.mapM_map]
    simp only [Function.comp_def, List.map_cons, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.length_map, List.take_succ_cons, regionSelectedTransforms, List.filterMap_cons] at ih ⊢
    rw [ih]
    cases first <;> rfl

private theorem regionStoredExpectedMapped {m : Type → Type} [Monad m]
    {IO R V N Return Error : Type}
    (ops : RegionShowOps m IO R V N Return) (fields : List OrdinalRange) :
    regionExpectedMapped (Error := Error) ops (fields.map RegionShowRange.stored) [] [] [] =
      some (.inl (fields.map regionStoredField)) := by
  simp [regionExpectedMapped, regionStoredMapDepth, regionStoredExpectedFields]

private theorem regionStoredShowErrorTerminal {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (fields : List OrdinalRange) (world final : World) (openValue : Return)
    (error : Error) :
    RegionShowTerminal ops io (fields.map RegionShowRange.stored) world (.error error)
      { world := final, lastWorld := some final,
        events := [.print io "CartesianIndices(" (.ok openValue),
          .valueShow io (.inl (fields.map regionStoredField)) (.error error)] } := by
  simp [RegionShowTerminal, regionPrintCalls, regionTransformCalls, regionMapCalls,
    regionSplatCalls, regionValueShowCalls, regionShowEventError, regionReplyError,
    regionStoredMapDepth, regionStoredNoTransforms, regionStoredExpectedMapped]

private theorem regionStoredClosingTerminal {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (fields : List OrdinalRange) (world final : World) (openValue showValue : Return)
    (reply : Except Error Return) :
    RegionShowTerminal ops io (fields.map RegionShowRange.stored) world reply
      { world := final, lastWorld := some final,
        events := [.print io "CartesianIndices(" (.ok openValue),
          .valueShow io (.inl (fields.map regionStoredField)) (.ok showValue), .print io ")" reply] } := by
  cases reply <;>
    simp [RegionShowTerminal, regionPrintCalls, regionTransformCalls, regionMapCalls,
      regionSplatCalls, regionValueShowCalls, regionShowEventError, regionReplyError,
      regionStoredMapDepth, regionStoredNoTransforms, regionStoredExpectedMapped]

/-- With only built-in range tags, the complete display invariant holds at
every rank for any printing and value-show methods. -/
theorem regionShowStoredTerminal {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (ranges : RegionShowArguments R) (world : World) (fields : List OrdinalRange)
    (stored : ranges.values = fields.map RegionShowRange.stored) :
    match (showRegion (regionShowObserveOps ops) io ranges).run
      ({ world := world } : RegionShowAudit World IO R V N Return Error) with
    | none => True
    | some (reply, audit) => RegionShowTerminal ops io ranges.values world reply audit := by
  have mapRun : tupleMapDispatch (regionShowMapOps (regionShowObserveOps ops)) ranges.values =
      pure (.inl (fields.map regionStoredField)) := by
    rw [stored]
    exact regionShowMapStored (regionShowObserveOps ops) fields
  simp only [showRegion, mapRun, pure_bind]
  rw [stored]
  cases opened : ops.printString io "CartesianIndices(" world with
  | none =>
    simp [regionShowObserveOps, regionShowObserve, ExceptT.run, StateT.run, Bind.bind,
      ExceptT.mk, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind, opened]
  | some opening =>
    obtain ⟨opening, afterOpen⟩ := opening
    cases opening with
    | error error =>
      simpa [regionShowObserveOps, regionShowObserve, ExceptT.run, StateT.run, Bind.bind,
        ExceptT.mk, ExceptT.bind, ExceptT.bindCont, StateT.bind, StateT.pure, Pure.pure, Option.bind, opened] using
        regionShowTerminalOpeningError ops io (fields.map RegionShowRange.stored) world afterOpen error
    | ok openValue =>
      cases shown : ops.showMapped io (.inl (fields.map regionStoredField)) afterOpen with
      | none =>
        simp [regionShowObserveOps, regionShowObserve, ExceptT.run, StateT.run, Bind.bind,
          ExceptT.mk, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind, opened, shown]
      | some display =>
        obtain ⟨display, afterShow⟩ := display
        cases display with
        | error error =>
          simpa [regionShowObserveOps, regionShowObserve, ExceptT.run, StateT.run, Bind.bind,
            ExceptT.mk, ExceptT.bind, ExceptT.bindCont, StateT.bind, StateT.pure, Pure.pure,
            Option.bind, opened, shown] using
            regionStoredShowErrorTerminal ops io fields world afterShow openValue error
        | ok showValue =>
          cases closed : ops.printString io ")" afterShow with
          | none =>
            simp [regionShowObserveOps, regionShowObserve, ExceptT.run, StateT.run, Bind.bind,
              ExceptT.mk, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind, opened, shown, closed]
          | some closing =>
            obtain ⟨reply, final⟩ := closing
            simpa [regionShowObserveOps, regionShowObserve, ExceptT.run, StateT.run, Bind.bind,
              ExceptT.mk, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind, opened, shown, closed] using
              regionStoredClosingTerminal ops io fields world final openValue showValue reply

private theorem regionShowSelectedAtRoot {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (fields : List (RegionShowRange R))
    (mapAction : RegionShowPrimitive World Error (RegionMapped R V N))
    (hasCustom : regionShowHasOther fields = true)
    (selected : ops.mapSelected (regionShowTransform ops) fields = some mapAction) :
    regionMapSelectedDepth ops fields = some 0 := by
  unfold regionMapSelectedDepth
  dsimp only
  rw [List.range_succ_eq_map]
  simp [hasCustom, selected]

private theorem regionShowTailDepth {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (head : RegionShowRange R) (tail : List (RegionShowRange R))
    (small : (head :: tail).length < 32) (recur : 3 ≤ tail.length)
    (unselected : (regionShowHasOther (head :: tail) &&
      (ops.mapSelected (regionShowTransform ops) (head :: tail)).isSome) = false) :
    regionMapSelectedDepth ops (head :: tail) =
      (regionMapSelectedDepth ops tail).map Nat.succ := by
  have smallTail : tail.length < 32 := by
    simp only [List.length_cons] at small
    omega
  unfold regionMapSelectedDepth
  dsimp only
  rw [if_pos small, if_pos smallTail]
  have depth : (head :: tail).length - 3 + 1 = (tail.length - 3 + 1) + 1 := by
    simp only [List.length_cons]
    omega
  rw [depth, List.range_succ_eq_map, List.find?_cons]
  simp only [List.drop_zero, unselected, List.find?_map, Function.comp_def,
    Nat.succ_eq_add_one, List.drop_succ_cons]

private theorem regionShowMapCons {m : Type → Type} [Monad m] {IO R V N Return : Type}
    (ops : RegionShowOps m IO R V N Return)
    (head a b c : RegionShowRange R) (rest : List (RegionShowRange R))
    (small : (head :: a :: b :: c :: rest).length < 32)
    (unselected : (regionShowMapOps ops).selected (regionShowTransform ops)
      (head :: a :: b :: c :: rest) = none) :
    tupleMapDispatch (regionShowMapOps ops) (head :: a :: b :: c :: rest) = (do
      let first ← regionShowTransform ops head
      match ← tupleMapDispatch (regionShowMapOps ops) (a :: b :: c :: rest) with
      | .inl fields => return .inl (first :: fields)
      | .inr other => return .inl (← ops.applyIterateOther first other)) := by
  rw [tupleMapDispatch.eq_def]
  have notLong : ¬ 32 ≤ (head :: a :: b :: c :: rest).length := by omega
  have selected : (regionShowMapOps ops).selected (regionShowMapOps ops).element
      (head :: a :: b :: c :: rest) = none := unselected
  simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, selected, notLong]
  simp only [regionShowMapOps]
  congr 1
  funext first
  congr 1
  funext mapped
  cases mapped <;> rfl

private theorem regionShowMapWithoutOverride {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (input : List (RegionShowRange R))
    (noOverride : regionMapSelectedDepth ops input = none) :
    tupleMapDispatch (regionShowMapOps (regionShowObserveOps ops)) input = (do
      let fields ← input.mapM (regionShowTransform (regionShowObserveOps ops))
      pure (.inl fields)) := by
  induction input with
  | nil => rw [regionShowMapEmpty]; rfl
  | cons head tail ih =>
    let observed := regionShowObserveOps ops
    have unselected : (regionShowHasOther (head :: tail) &&
        (ops.mapSelected (regionShowTransform ops) (head :: tail)).isSome) = false := by
      cases hasOther : regionShowHasOther (head :: tail)
      · simp only [Bool.false_and]
      · cases selected : ops.mapSelected (regionShowTransform ops) (head :: tail) with
        | none => rfl
        | some action =>
          have depth := regionShowSelectedAtRoot ops (head :: tail) action hasOther selected
          rw [depth] at noOverride
          cases noOverride
    have root : (regionShowMapOps observed).selected (regionShowMapOps observed).element
        (head :: tail) = none := by
      cases h : regionShowHasOther (head :: tail)
      · simp [regionShowMapOps, h]
      · cases selected : ops.mapSelected (regionShowTransform ops) (head :: tail) with
        | none => simp [regionShowMapOps, observed, regionShowObserveOps, h, selected]
        | some action => simp [h, selected] at unselected
    change tupleMapDispatch (regionShowMapOps observed) (head :: tail) = _
    rw [tupleMapDispatch.eq_def]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, root]
    by_cases long : 32 ≤ (head :: tail).length
    · simp only [long, ite_true, regionShowMapOps, observed]
    · simp only [long, ite_false]
      cases tail with
      | nil => simp [List.mapM_cons, regionShowMapOps, observed]
      | cons a tail =>
        cases tail with
        | nil => simp [List.mapM_cons, regionShowMapOps, bind_assoc, observed]
        | cons b tail =>
          cases tail with
          | nil => simp [List.mapM_cons, regionShowMapOps, bind_assoc, observed]
          | cons c rest =>
            have depth := regionShowTailDepth ops head (a :: b :: c :: rest) (by omega)
              (by simp) unselected
            have tailNone : regionMapSelectedDepth ops (a :: b :: c :: rest) = none := by
              rw [depth] at noOverride
              cases h : regionMapSelectedDepth ops (a :: b :: c :: rest) with
              | none => rfl
              | some n => rw [h] at noOverride; cases noOverride
            dsimp only [observed]
            rw [ih tailNone]
            simp [List.mapM_cons, regionShowMapOps, bind_assoc]

private theorem regionShowTopDepthPositive {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (input : List (RegionShowRange R))
    (unselected : (regionShowHasOther input &&
      (ops.mapSelected (regionShowTransform ops) input).isSome) = false) :
    regionMapSelectedDepth ops input ≠ some 0 := by
  unfold regionMapSelectedDepth
  dsimp only
  rw [List.range_succ_eq_map, List.find?_cons]
  simp only [List.drop_zero, unselected, List.find?_map]
  intro zero
  obtain ⟨n, _, impossible⟩ := Option.map_eq_some_iff.mp zero
  exact Nat.noConfusion impossible

private theorem regionShowHeadErrorTerminal {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (head : R) (tail : List (RegionShowRange R))
    (world final : World) (openValue : Return) (error : Error)
    (action : RegionShowPrimitive World Error (RegionShowField R V))
    (selected : ops.transform head = some action)
    (depth : regionMapSelectedDepth ops (.other head :: tail) ≠ some 0) :
    RegionShowTerminal ops io (.other head :: tail) world (.error error)
      { world := final, lastWorld := some final,
        events := [.print io "CartesianIndices(" (.ok openValue), .transform head (.error error)] } := by
  have headPrefix : [head].IsPrefix (regionSelectedTransforms ops
      (match regionMapSelectedDepth ops (.other head :: tail) with
        | none => .other head :: tail
        | some n => (.other head :: tail).take n)) := by
    cases selectedDepth : regionMapSelectedDepth ops (.other head :: tail) with
    | none => simp [regionSelectedTransforms, selected]
    | some n =>
      cases n with
      | zero => exact False.elim (depth selectedDepth)
      | succ n => simp [regionSelectedTransforms, selected]
  simp [RegionShowTerminal, regionPrintCalls, regionTransformCalls, regionMapCalls,
    regionSplatCalls, regionValueShowCalls, regionShowEventError, regionReplyError]
  exact headPrefix

private theorem regionShowBindOk {World IO R V N Return Error A B : Type}
    (action : RegionShowObserved World IO R V N Return Error A)
    (next : A → RegionShowObserved World IO R V N Return Error B)
    (audit after : RegionShowAudit World IO R V N Return Error) (value : A)
    (ran : action.run audit = some (.ok value, after)) :
    (action >>= next).run audit = (next value).run after := by
  change action audit = _ at ran
  simp only [ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
    StateT.bind, Option.bind, ran]

private theorem regionShowBindError {World IO R V N Return Error A B : Type}
    (action : RegionShowObserved World IO R V N Return Error A)
    (next : A → RegionShowObserved World IO R V N Return Error B)
    (audit after : RegionShowAudit World IO R V N Return Error) (error : Error)
    (failed : action.run audit = some (.error error, after)) :
    (action >>= next).run audit = some (.error error, after) := by
  change action audit = _ at failed
  simp only [ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
    StateT.bind, Option.bind, StateT.pure, Pure.pure, failed]

private def RegionFieldTrace {m : Type → Type} {IO R V N Return Error : Type}
    (ops : RegionShowOps m IO R V N Return) (input : List (RegionShowRange R))
    (calls : List (R × Except Error (RegionShowField R V)))
    (result : Except Error (List (RegionShowField R V))) : Prop :=
  (calls.map Prod.fst).IsPrefix (regionSelectedTransforms ops input) ∧
  match result with
  | .ok fields => calls.map Prod.fst = regionSelectedTransforms ops input ∧
      regionExpectedFields ops input calls = some fields ∧
      ∀ call ∈ calls, regionReplyError call.2 = none
  | .error error => ∃ earlier range, calls = earlier ++ [(range, .error error)] ∧
      ∀ call ∈ earlier, regionReplyError call.2 = none

private theorem regionFieldTracePrepend {m : Type → Type} {IO R V N Return Error : Type}
    (ops : RegionShowOps m IO R V N Return) (head : RegionShowRange R)
    (tail : List (RegionShowRange R))
    (calls added : List (R × Except Error (RegionShowField R V)))
    (value : RegionShowField R V) (result : Except Error (List (RegionShowField R V)))
    (arguments : regionSelectedTransforms ops (head :: tail) =
      added.map Prod.fst ++ regionSelectedTransforms ops tail)
    (fields : regionExpectedFields ops (head :: tail) (added ++ calls) =
      (regionExpectedFields ops tail calls).map (value :: ·))
    (clean : ∀ call ∈ added, regionReplyError call.2 = none)
    (h : RegionFieldTrace ops tail calls result) :
    RegionFieldTrace ops (head :: tail) (added ++ calls) (result.map (value :: ·)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨rest, prefixEq⟩ := h.1
    refine ⟨rest, ?_⟩
    rw [List.map_append, List.append_assoc, prefixEq, arguments]
  · cases result with
    | ok values =>
      obtain ⟨ran, valuesAt, earlierClean⟩ := h.2
      refine ⟨by rw [List.map_append, ran, arguments], by rw [fields, valuesAt]; rfl, ?_⟩
      intro call mem
      exact (List.mem_append.mp mem).elim (clean call) (earlierClean call)
    | error error =>
      obtain ⟨earlier, range, failed, earlierClean⟩ := h.2
      refine ⟨added ++ earlier, range, by rw [List.append_assoc, ← failed], ?_⟩
      intro call mem
      exact (List.mem_append.mp mem).elim (clean call) (earlierClean call)

private theorem regionShowBindNone {World IO R V N Return Error A B : Type}
    (action : RegionShowObserved World IO R V N Return Error A)
    (next : A → RegionShowObserved World IO R V N Return Error B)
    (audit : RegionShowAudit World IO R V N Return Error)
    (ran : action.run audit = none) :
    (action >>= next).run audit = none := by
  change action audit = _ at ran
  simp only [ExceptT.run, ExceptT.mk, Bind.bind, ExceptT.bind, ExceptT.bindCont,
    StateT.bind, Option.bind, ran]

private theorem regionShowMapRun {World IO R V N Return Error A B : Type}
    (action : RegionShowObserved World IO R V N Return Error A) (f : A → B)
    (audit : RegionShowAudit World IO R V N Return Error) :
    (action >>= fun value => pure (f value)).run audit =
      (action.run audit).map (fun (reply, after) => (reply.map f, after)) := by
  cases ran : action.run audit with
  | none => rw [regionShowBindNone _ _ _ ran]; rfl
  | some run =>
    obtain ⟨reply, after⟩ := run
    cases reply with
    | ok value => rw [regionShowBindOk _ _ _ _ _ ran]; rfl
    | error error => rw [regionShowBindError _ _ _ _ _ ran]; rfl

private theorem regionShowFieldTraceRun {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (input : List (RegionShowRange R))
    (start : RegionShowAudit World IO R V N Return Error)
    (state : start.lastWorld = some start.world) :
    match (input.mapM (regionShowTransform (regionShowObserveOps ops))).run start with
    | none => True
    | some (result, finish) =>
        ∃ calls, finish.events = start.events ++ calls.map (fun call => .transform call.1 call.2) ∧
          finish.lastWorld = some finish.world ∧ RegionFieldTrace ops input calls result := by
  induction input generalizing start with
  | nil =>
    simp only [List.mapM_nil]
    exact ⟨[], by simp, state, List.nil_prefix, rfl, rfl, by simp⟩
  | cons head tail ih =>
    rw [List.mapM_cons]
    let rest := tail.mapM (regionShowTransform (regionShowObserveOps ops))
    have prepend (before : RegionShowAudit World IO R V N Return Error)
        (value : RegionShowField R V) (added : List (R × Except Error (RegionShowField R V)))
        (headRun : (regionShowTransform (regionShowObserveOps ops) head).run start =
          some (.ok value, before))
        (events : before.events = start.events ++ added.map (fun call => .transform call.1 call.2))
        (beforeState : before.lastWorld = some before.world)
        (arguments : regionSelectedTransforms ops (head :: tail) =
          added.map Prod.fst ++ regionSelectedTransforms ops tail)
        (fieldSpec : ∀ calls, regionExpectedFields ops (head :: tail) (added ++ calls) =
          (regionExpectedFields ops tail calls).map (value :: ·))
        (clean : ∀ call ∈ added, regionReplyError call.2 = none) :
        match ((do
          let first ← regionShowTransform (regionShowObserveOps ops) head
          let remaining ← rest
          pure (first :: remaining))).run start with
        | none => True
        | some (result, finish) =>
            ∃ calls, finish.events = start.events ++ calls.map (fun call => .transform call.1 call.2) ∧
              finish.lastWorld = some finish.world ∧ RegionFieldTrace ops (head :: tail) calls result := by
      rw [regionShowBindOk _ _ _ _ _ headRun, regionShowMapRun]
      have traced := ih before beforeState
      change (match rest.run before with | none => True | some (result, finish) => _) at traced
      cases ran : rest.run before with
      | none => trivial
      | some witness =>
        obtain ⟨result, finish⟩ := witness
        rw [ran] at traced
        obtain ⟨calls, recorded, final, valid⟩ := traced
        refine ⟨added ++ calls, ?_, final, regionFieldTracePrepend ops head tail calls added
          value result arguments (fieldSpec calls) clean valid⟩
        rw [recorded, events, List.map_append, List.append_assoc]
    cases head with
    | stored range =>
      refine prepend start (regionStoredField range) [] ?_ (by simp) state rfl
        (regionExpectedFieldsStoredCons ops range tail) (by simp)
      cases range <;> rfl
    | other range =>
      cases selected : ops.transform range with
      | none =>
        refine prepend start (.range range) [] ?_ (by simp) state
          (by simp [regionSelectedTransforms, selected])
          (regionExpectedFieldsFallbackCons ops range tail selected) (by simp)
        simp [regionShowTransform, regionShowObserveOps, selected] <;> rfl
      | some action =>
        have described : regionShowTransform (regionShowObserveOps ops) (.other range) =
            regionShowObserve action (.transform range) := by
          simp [regionShowTransform, regionShowObserveOps, selected]
        cases ran : action start.world with
        | none =>
          have empty : (regionShowTransform (regionShowObserveOps ops) (.other range)).run start =
              none := by
            simp [described, regionShowObserve, ExceptT.run, ExceptT.mk, StateT.run, ran]
          rw [regionShowBindNone _ _ _ empty]
          trivial
        | some witness =>
          obtain ⟨reply, nextWorld⟩ := witness
          let before : RegionShowAudit World IO R V N Return Error :=
            { world := nextWorld, events := start.events ++ [.transform range reply],
              lastWorld := some nextWorld }
          have ranHead : (regionShowTransform (regionShowObserveOps ops) (.other range)).run
              start = some (reply, before) := by
            simp [described, regionShowObserve, ExceptT.run, ExceptT.mk, StateT.run, ran, before]
          cases reply with
          | ok value =>
            exact prepend before value [(range, .ok value)] ranHead rfl rfl
              (by simp [regionSelectedTransforms, selected])
              (regionExpectedFieldsSelectedCons ops range tail action selected value)
              (by simp [regionReplyError])
          | error error =>
            rw [regionShowBindError _ _ _ _ _ ranHead]
            refine ⟨[(range, .error error)], rfl, rfl, ?_, ⟨[], range, rfl, by simp⟩⟩
            simp [regionSelectedTransforms, selected]

private theorem regionShowMapHeadErrorRun {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowObserved World IO R V N Return Error) IO R V N Return)
    (head : RegionShowRange R) (tail : List (RegionShowRange R))
    (audit after : RegionShowAudit World IO R V N Return Error) (error : Error)
    (unselected : (regionShowMapOps ops).selected (regionShowMapOps ops).element
      (head :: tail) = none)
    (failed : ((regionShowMapOps ops).element head).run audit = some (.error error, after)) :
    (tupleMapDispatch (regionShowMapOps ops) (head :: tail)).run audit =
      some (.error error, after) := by
  rw [tupleMapDispatch.eq_def]
  simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, unselected]
  split
  · rw [List.mapM_cons, bind_assoc]
    exact regionShowBindError _ _ _ _ _ failed
  · cases tail with
    | nil => exact regionShowBindError _ _ _ _ _ failed
    | cons a tail =>
      cases tail with
      | nil => exact regionShowBindError _ _ _ _ _ failed
      | cons b tail => cases tail <;> exact regionShowBindError _ _ _ _ _ failed

/-- If the first selected field transform throws, no later transform, map,
display, or closing print runs. -/
theorem regionShowHeadTransformError {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (ranges : RegionShowArguments R) (world opened final : World)
    (head : R) (tail : List (RegionShowRange R))
    (openValue : Return) (error : Error)
    (action : RegionShowPrimitive World Error (RegionShowField R V))
    (fields : ranges.values = .other head :: tail)
    (noOverride : ops.mapSelected (regionShowTransform ops) ranges.values = none)
    (selected : ops.transform head = some action)
    (openRun : ops.printString io "CartesianIndices(" world = some (.ok openValue, opened))
    (failed : action.run opened = some (.error error, final)) :
    match (showRegion (regionShowObserveOps ops) io ranges).run
      ({ world := world } : RegionShowAudit World IO R V N Return Error) with
    | none => True
    | some (reply, audit) => RegionShowTerminal ops io ranges.values world reply audit := by
  let opening : RegionShowEvent IO R V N Return Error :=
    .print io "CartesianIndices(" (.ok openValue)
  let before : RegionShowAudit World IO R V N Return Error :=
    { world := opened, lastWorld := some opened, events := [opening] }
  let after : RegionShowAudit World IO R V N Return Error :=
    { world := final, lastWorld := some final, events := [opening, .transform head (.error error)] }
  have noRoot := noOverride
  rw [fields] at noRoot
  have headRun : ((regionShowMapOps (regionShowObserveOps ops)).element (.other head)).run before =
      some (.error error, after) := by
    change action opened = _ at failed
    simp [regionShowMapOps, regionShowTransform, regionShowObserveOps, regionShowObserve,
      selected, ExceptT.run, ExceptT.mk, StateT.run, before, after, failed]
  have noSelected : (regionShowMapOps (regionShowObserveOps ops)).selected
      (regionShowMapOps (regionShowObserveOps ops)).element (.other head :: tail) = none := by
    simp [regionShowMapOps, regionShowObserveOps, noRoot]
  have mapRun := regionShowMapHeadErrorRun (regionShowObserveOps ops) (.other head)
    tail before after error noSelected headRun
  have recipe : (showRegion (regionShowObserveOps ops) io ranges).run
      ({ world := world } : RegionShowAudit World IO R V N Return Error) =
        some (.error error, after) := by
    have openedObserved : ((regionShowObserveOps ops).printString io "CartesianIndices(").run
        { world := world } = some (.ok openValue, before) := by
      simp [regionShowObserveOps, regionShowObserve, ExceptT.run, ExceptT.mk, StateT.run,
        before, opening, openRun]
    unfold showRegion
    rw [fields, regionShowBindOk _ _ _ _ _ openedObserved]
    exact regionShowBindError _ _ _ _ _ mapRun
  rw [recipe, fields]
  have depth := regionShowTopDepthPositive ops (.other head :: tail) (by simp [noRoot])
  exact regionShowHeadErrorTerminal ops io head tail world final openValue error action selected depth

private theorem regionShowRootMapRun {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (fields : List (RegionShowRange R))
    (mapAction : RegionShowPrimitive World Error (RegionMapped R V N))
    (hasCustom : regionShowHasOther fields = true)
    (selected : ops.mapSelected (regionShowTransform ops) fields = some mapAction) :
    tupleMapDispatch (regionShowMapOps (regionShowObserveOps ops)) fields =
      regionShowObserve mapAction (.map fields) := by
  cases fields with
  | nil => cases hasCustom
  | cons first rest =>
    rw [tupleMapDispatch.eq_def]
    simp [regionShowMapOps, regionShowObserveOps, hasCustom, selected]

private theorem regionShowRootMapTerminal {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (fields : List (RegionShowRange R)) (world final : World) (openValue : Return)
    (error : Error) (depth : regionMapSelectedDepth ops fields = some 0) :
    RegionShowTerminal ops io fields world (.error error)
      { world := final, lastWorld := some final,
        events := [.print io "CartesianIndices(" (.ok openValue), .map fields (.error error)] } := by
  simp [RegionShowTerminal, regionPrintCalls, regionTransformCalls, regionMapCalls,
    regionSplatCalls, regionValueShowCalls, regionShowEventError, regionReplyError,
    depth, regionSelectedTransforms]

private theorem regionShowRootMapShowTerminal {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (fields : List (RegionShowRange R)) (world final : World) (openValue : Return)
    (mapped : RegionMapped R V N) (error : Error)
    (depth : regionMapSelectedDepth ops fields = some 0) :
    RegionShowTerminal ops io fields world (.error error)
      { world := final, lastWorld := some final,
        events := [.print io "CartesianIndices(" (.ok openValue),
          .map fields (.ok mapped), .valueShow io mapped (.error error)] } := by
  cases mapped <;>
    simp [RegionShowTerminal, regionPrintCalls, regionTransformCalls, regionMapCalls,
      regionSplatCalls, regionValueShowCalls, regionShowEventError, regionReplyError,
      depth, regionSelectedTransforms, regionExpectedMapped, regionExpectedFields]
  all_goals exact ⟨fields, _, ⟨rfl, rfl⟩, trivial⟩

private theorem regionShowRootMapCloseTerminal {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (fields : List (RegionShowRange R)) (world final : World) (openValue showValue : Return)
    (mapped : RegionMapped R V N) (reply : Except Error Return)
    (depth : regionMapSelectedDepth ops fields = some 0) :
    RegionShowTerminal ops io fields world reply
      { world := final, lastWorld := some final,
        events := [.print io "CartesianIndices(" (.ok openValue), .map fields (.ok mapped),
          .valueShow io mapped (.ok showValue), .print io ")" reply] } := by
  cases mapped <;> cases reply <;>
    simp [RegionShowTerminal, regionPrintCalls, regionTransformCalls, regionMapCalls,
      regionSplatCalls, regionValueShowCalls, regionShowEventError, regionReplyError,
      depth, regionSelectedTransforms, regionExpectedMapped, regionExpectedFields]
  all_goals exact ⟨fields, _, ⟨rfl, rfl⟩, trivial⟩

/-- A selected whole-region map bypasses the coordinate transforms. Display
passes the map's actual return to show without splatting even a non-Tuple. -/
theorem regionShowRootSelectedTerminal {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (ranges : RegionShowArguments R) (world : World)
    (mapAction : RegionShowPrimitive World Error (RegionMapped R V N))
    (hasCustom : regionShowHasOther ranges.values = true)
    (selected : ops.mapSelected (regionShowTransform ops) ranges.values = some mapAction) :
    match (showRegion (regionShowObserveOps ops) io ranges).run
      ({ world := world } : RegionShowAudit World IO R V N Return Error) with
    | none => True
    | some (reply, audit) => RegionShowTerminal ops io ranges.values world reply audit := by
  have depth := regionShowSelectedAtRoot ops ranges.values mapAction hasCustom selected
  simp only [showRegion, regionShowRootMapRun ops ranges.values mapAction hasCustom selected]
  cases opened : ops.printString io "CartesianIndices(" world with
  | none =>
    simp [regionShowObserveOps, regionShowObserve, ExceptT.run, StateT.run, Bind.bind,
      ExceptT.mk, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind, opened]
  | some opening =>
    obtain ⟨opening, afterOpen⟩ := opening
    cases opening with
    | error error =>
      simpa [regionShowObserveOps, regionShowObserve, ExceptT.run, StateT.run, Bind.bind,
        ExceptT.mk, ExceptT.bind, ExceptT.bindCont, StateT.bind, StateT.pure, Pure.pure,
        Option.bind, opened] using
        regionShowTerminalOpeningError ops io ranges.values world afterOpen error
    | ok openValue =>
      cases mapped : mapAction afterOpen with
      | none =>
        simp [regionShowObserveOps, regionShowObserve, ExceptT.run, StateT.run, Bind.bind,
          ExceptT.mk, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind, opened, mapped]
      | some mapping =>
        obtain ⟨mapping, afterMap⟩ := mapping
        cases mapping with
        | error error =>
          simpa [regionShowObserveOps, regionShowObserve, ExceptT.run, StateT.run, Bind.bind,
            ExceptT.mk, ExceptT.bind, ExceptT.bindCont, StateT.bind, StateT.pure, Pure.pure,
            Option.bind, opened, mapped] using
            regionShowRootMapTerminal ops io ranges.values world afterMap openValue error depth
        | ok output =>
          cases shown : ops.showMapped io output afterMap with
          | none =>
            simp [regionShowObserveOps, regionShowObserve, ExceptT.run, StateT.run, Bind.bind,
              ExceptT.mk, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind, opened, mapped, shown]
          | some display =>
            obtain ⟨display, afterShow⟩ := display
            cases display with
            | error error =>
              simpa [regionShowObserveOps, regionShowObserve, ExceptT.run, StateT.run, Bind.bind,
                ExceptT.mk, ExceptT.bind, ExceptT.bindCont, StateT.bind, StateT.pure, Pure.pure,
                Option.bind, opened, mapped, shown] using
                regionShowRootMapShowTerminal ops io ranges.values world afterShow openValue output error depth
            | ok showValue =>
              cases closed : ops.printString io ")" afterShow with
              | none =>
                simp [regionShowObserveOps, regionShowObserve, ExceptT.run, StateT.run, Bind.bind,
                  ExceptT.mk, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind, opened, mapped, shown, closed]
              | some closing =>
                obtain ⟨reply, final⟩ := closing
                simpa [regionShowObserveOps, regionShowObserve, ExceptT.run, StateT.run, Bind.bind,
                  ExceptT.mk, ExceptT.bind, ExceptT.bindCont, StateT.bind, Option.bind, opened, mapped, shown, closed] using
                  regionShowRootMapCloseTerminal ops io ranges.values world final openValue showValue output reply depth

private abbrev regionFieldEvents {IO R V N Return Error : Type}
    (calls : List (R × Except Error (RegionShowField R V))) :
    List (RegionShowEvent IO R V N Return Error) :=
  calls.map (fun call => .transform call.1 call.2)

private theorem regionFilterMapNone {A B : Type} (xs : List A) :
    xs.filterMap (fun _ => (none : Option B)) = [] := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [List.filterMap_cons, ih]

private theorem regionShowFieldErrorTerminal {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (input : List (RegionShowRange R)) (world final : World)
    (openValue : Return) (error : Error)
    (calls : List (R × Except Error (RegionShowField R V)))
    (depth : regionMapSelectedDepth ops input = none)
    (trace : RegionFieldTrace ops input calls (.error error)) :
    RegionShowTerminal ops io input world (.error error)
      { world := final, lastWorld := some final,
        events := .print io "CartesianIndices(" (.ok openValue) :: regionFieldEvents calls } := by
  obtain ⟨prefixOf, earlier, range, ended, clean⟩ := trace
  rw [ended] at prefixOf ⊢
  simp [RegionShowTerminal, regionPrintCalls, regionTransformCalls, regionMapCalls,
    regionSplatCalls, regionValueShowCalls, List.filterMap_map, List.filterMap_append,
    regionFilterMapNone, List.getLast?_cons, Function.comp_def, regionShowEventError,
    regionReplyError, depth, List.map_append] at prefixOf ⊢
  refine ⟨prefixOf, ?_⟩
  intro event mem err failed
  rcases mem with ⟨r, reply, inEarlier, rfl⟩ | rfl
  · cases (clean (r, reply) inEarlier).symm.trans failed
  · cases failed
    exact ⟨rfl, rfl⟩

private theorem regionShowFieldsShownTerminal {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (input : List (RegionShowRange R)) (world final : World)
    (openValue : Return) (fields : List (RegionShowField R V)) (error : Error)
    (calls : List (R × Except Error (RegionShowField R V)))
    (depth : regionMapSelectedDepth ops input = none)
    (trace : RegionFieldTrace ops input calls (.ok fields)) :
    RegionShowTerminal ops io input world (.error error)
      { world := final, lastWorld := some final,
        events := .print io "CartesianIndices(" (.ok openValue) ::
          (regionFieldEvents calls ++ [.valueShow io (.inl fields) (.error error)]) } := by
  obtain ⟨prefixOf, args, values, clean⟩ := trace
  simp [RegionShowTerminal, regionPrintCalls, regionTransformCalls, regionMapCalls,
    regionSplatCalls, regionValueShowCalls, List.filterMap_map, List.filterMap_append,
    regionFilterMapNone, List.getLast?_cons, Function.comp_def, regionShowEventError,
    regionReplyError, regionExpectedMapped, depth, args, values]
  intro event mem err failed
  rcases mem with ⟨r, reply, inCalls, rfl⟩ | rfl
  · cases (clean (r, reply) inCalls).symm.trans failed
  · cases failed
    exact ⟨rfl, rfl⟩

private theorem regionShowFieldsClosedTerminal {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (input : List (RegionShowRange R)) (world final : World)
    (openValue showValue : Return) (fields : List (RegionShowField R V)) (reply : Except Error Return)
    (calls : List (R × Except Error (RegionShowField R V)))
    (depth : regionMapSelectedDepth ops input = none)
    (trace : RegionFieldTrace ops input calls (.ok fields)) :
    RegionShowTerminal ops io input world reply
      { world := final, lastWorld := some final,
        events := .print io "CartesianIndices(" (.ok openValue) ::
          (regionFieldEvents calls ++ [.valueShow io (.inl fields) (.ok showValue),
            .print io ")" reply]) } := by
  obtain ⟨prefixOf, args, values, clean⟩ := trace
  cases reply <;>
    simp [RegionShowTerminal, regionPrintCalls, regionTransformCalls, regionMapCalls,
      regionSplatCalls, regionValueShowCalls, List.filterMap_map, List.filterMap_append,
      regionFilterMapNone, List.getLast?_cons, Function.comp_def, regionShowEventError,
      regionReplyError, regionExpectedMapped, depth, args, values]
  · intro event mem err failed
    rcases mem with ⟨r, reply, inCalls, rfl⟩ | rfl | rfl
    · cases (clean (r, reply) inCalls).symm.trans failed
    · cases failed
    · cases failed
      exact ⟨rfl, rfl⟩
  · have noError : ∀ event : RegionShowEvent IO R V N Return Error,
        ((∃ r result, (r, result) ∈ calls ∧ .transform r result = event) ∨
            event = .valueShow io (.inl fields) (.ok showValue) ∨
              event = .print io ")" (.ok ‹Return›)) → regionShowEventError event = none := by
      intro event mem
      rcases mem with ⟨r, result, inCalls, rfl⟩ | rfl | rfl
      · exact clean (r, result) inCalls
      · rfl
      · rfl
    refine ⟨?_, noError⟩
    intro event mem err failed
    cases (noError event mem).symm.trans failed

private theorem regionShowObserveRun {World IO R V N Return Error A : Type}
    (action : RegionShowPrimitive World Error A)
    (event : Except Error A → RegionShowEvent IO R V N Return Error)
    (audit : RegionShowAudit World IO R V N Return Error) :
    (regionShowObserve action event).run audit =
      (action.run audit.world).map (fun (reply, next) => (reply,
        { world := next, events := audit.events ++ [event reply], lastWorld := some next })) := by
  change (do
    let (reply, next) ← action.run audit.world
    pure (reply, ({ world := next, events := audit.events ++ [event reply], lastWorld := some next } :
      RegionShowAudit World IO R V N Return Error))) = _
  rw [Option.map_eq_bind]
  rfl

/-- With no selected tuple-map suffix, the complete display contract holds
for arbitrary custom field conversions, including errors and divergence. -/
theorem regionShowNoMapTerminal {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (ranges : RegionShowArguments R) (world : World)
    (noOverride : regionMapSelectedDepth ops ranges.values = none) :
    match (showRegion (regionShowObserveOps ops) io ranges).run
      ({ world := world } : RegionShowAudit World IO R V N Return Error) with
    | none => True
    | some (reply, audit) => RegionShowTerminal ops io ranges.values world reply audit := by
  let initial : RegionShowAudit World IO R V N Return Error := { world := world }
  change (match (showRegion (regionShowObserveOps ops) io ranges).run initial with
    | none => True | some (reply, audit) => _)
  cases opened : (ops.printString io "CartesianIndices(").run world with
  | none =>
    have ran : ((regionShowObserveOps ops).printString io "CartesianIndices(").run initial = none := by
      change (regionShowObserve _ _).run initial = _
      rw [regionShowObserveRun, show initial.world = world from rfl, opened]
      rfl
    unfold showRegion
    rw [regionShowBindNone _ _ _ ran]
    trivial
  | some opening =>
    obtain ⟨openReply, openWorld⟩ := opening
    cases openReply with
    | error error => exact regionShowOpeningErrorTerminal ops io ranges world openWorld error opened
    | ok openValue =>
      let afterOpen : RegionShowAudit World IO R V N Return Error :=
        { world := openWorld, lastWorld := some openWorld,
          events := [.print io "CartesianIndices(" (.ok openValue)] }
      have ran : ((regionShowObserveOps ops).printString io "CartesianIndices(").run initial =
          some (.ok openValue, afterOpen) := by
        change (regionShowObserve _ _).run initial = _
        rw [regionShowObserveRun, show initial.world = world from rfl, opened]
        rfl
      unfold showRegion
      rw [regionShowBindOk _ _ _ _ _ ran, regionShowMapWithoutOverride ops _ noOverride]
      let mapFields := ranges.values.mapM (regionShowTransform (regionShowObserveOps ops))
      have traced := regionShowFieldTraceRun ops ranges.values afterOpen rfl
      change (match mapFields.run afterOpen with | none => True | some (result, finish) => _) at traced
      have mappedRun := regionShowMapRun mapFields (Sum.inl (β := N)) afterOpen
      cases mapped : mapFields.run afterOpen with
      | none =>
        rw [mapped] at mappedRun
        rw [regionShowBindNone _ _ _ mappedRun]
        trivial
      | some mapping =>
        rw [mapped] at traced mappedRun
        obtain ⟨reply, afterMap⟩ := mapping
        obtain ⟨calls, events, state, trace⟩ := traced
        cases reply with
        | error error =>
          rw [regionShowBindError _ _ _ _ _ mappedRun]
          have auditEq : afterMap =
              { world := afterMap.world, lastWorld := some afterMap.world,
                events := afterOpen.events ++ regionFieldEvents calls } := by
            cases afterMap
            simp_all
          rw [auditEq]
          exact regionShowFieldErrorTerminal ops io ranges.values world _ openValue error
            calls noOverride trace
        | ok fields =>
          rw [regionShowBindOk _ _ _ _ _ mappedRun]
          cases shown : (ops.showMapped io (.inl fields)).run afterMap.world with
          | none =>
            have stopped : ((regionShowObserveOps ops).showMapped io (.inl fields)).run afterMap = none := by
              change (regionShowObserve _ _).run afterMap = _
              rw [regionShowObserveRun, shown]
              rfl
            rw [regionShowBindNone _ _ _ stopped]
            trivial
          | some showing =>
            obtain ⟨showReply, nextWorld⟩ := showing
            let afterShow : RegionShowAudit World IO R V N Return Error :=
              { world := nextWorld, lastWorld := some nextWorld,
                events := afterMap.events ++ [.valueShow io (.inl fields) showReply] }
            have showed : ((regionShowObserveOps ops).showMapped io (.inl fields)).run afterMap =
                some (showReply, afterShow) := by
              change (regionShowObserve _ _).run afterMap = _
              rw [regionShowObserveRun, shown]
              rfl
            cases showReply with
            | error error =>
              rw [regionShowBindError _ _ _ _ _ showed]
              dsimp only [afterShow]
              rw [events, List.append_assoc]
              exact regionShowFieldsShownTerminal ops io ranges.values world nextWorld openValue
                fields error calls noOverride trace
            | ok showValue =>
              rw [regionShowBindOk _ _ _ _ _ showed]
              change (match (regionShowObserve (ops.printString io ")") (.print io ")")).run
                afterShow with | none => True | some (reply, audit) => _)
              rw [regionShowObserveRun, show afterShow.world = nextWorld from rfl]
              cases closed : (ops.printString io ")").run nextWorld with
              | none => trivial
              | some closing =>
                obtain ⟨reply, final⟩ := closing
                dsimp [afterShow]
                rw [events, List.append_assoc, List.append_assoc]
                exact regionShowFieldsClosedTerminal ops io ranges.values world final openValue
                  showValue fields reply calls noOverride trace

private theorem regionShowSelectedSuffix {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (input : List (RegionShowRange R)) (n : Nat)
    (depth : regionMapSelectedDepth ops input = some n) :
    n ≤ input.length ∧
      (0 < n → input.length < 32 ∧ n + 3 ≤ input.length) ∧
      regionShowHasOther (input.drop n) = true ∧
      ∃ action, ops.mapSelected (regionShowTransform ops) (input.drop n) = some action := by
  unfold regionMapSelectedDepth at depth
  dsimp only at depth
  have index := List.mem_range.mp (List.mem_of_find?_eq_some depth)
  have selected := List.find?_some depth
  rw [Bool.and_eq_true] at selected
  refine ⟨?_, ?_, selected.1, ?_⟩
  · split at index <;> omega
  · intro positive
    split at index <;> omega
  · cases found : ops.mapSelected (regionShowTransform ops) (input.drop n) with
    | none =>
      have impossible := selected.2
      rw [found] at impossible
      cases impossible
    | some action => exact ⟨action, rfl⟩

private def regionJoinSelected {m : Type → Type} [Monad m] {IO R V N Return : Type}
    (ops : RegionShowOps m IO R V N Return)
    (fields : List (RegionShowField R V)) (mapped : RegionMapped R V N) : m (RegionMapped R V N) :=
  match fields, mapped with
  | [], mapped => pure mapped
  | head :: tail, .inl values => pure (.inl (head :: (tail ++ values)))
  | head :: tail, .inr other => do
    let values ← ops.applyIterateOther (tail.getLast?.getD head) other
    pure (.inl ((head :: tail).dropLast ++ values))

private theorem regionJoinSelectedCons {m : Type → Type} [Monad m] [LawfulMonad m]
    {IO R V N Return : Type} (ops : RegionShowOps m IO R V N Return)
    (head : RegionShowField R V) (tail : List (RegionShowField R V)) (mapped : RegionMapped R V N) :
    (do
      match ← regionJoinSelected ops tail mapped with
      | .inl fields => return .inl (head :: fields)
      | .inr other => return .inl (← ops.applyIterateOther head other)) =
    regionJoinSelected ops (head :: tail) mapped := by
  cases tail with
  | nil =>
    cases mapped <;> simp [regionJoinSelected]
  | cons first tail =>
    cases mapped <;> simp [regionJoinSelected, List.getLast?_cons, bind_assoc]

private theorem regionShowMapAtDepth {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (input : List (RegionShowRange R)) (n : Nat)
    (depth : regionMapSelectedDepth ops input = some n)
    (action : RegionShowPrimitive World Error (RegionMapped R V N))
    (selected : ops.mapSelected (regionShowTransform ops) (input.drop n) = some action) :
    tupleMapDispatch (regionShowMapOps (regionShowObserveOps ops)) input = (do
      let fields ← (input.take n).mapM (regionShowTransform (regionShowObserveOps ops))
      let mapped ← regionShowObserve action (.map (input.drop n))
      regionJoinSelected (regionShowObserveOps ops) fields mapped) := by
  induction input generalizing n with
  | nil =>
    have custom := (regionShowSelectedSuffix ops [] n depth).2.2.1
    cases n <;> cases custom
  | cons head tail ih =>
    cases n with
    | zero =>
      have hasCustom := (regionShowSelectedSuffix ops (head :: tail) 0 depth).2.2.1
      simp only [List.drop_zero] at hasCustom selected ⊢
      rw [regionShowRootMapRun ops _ action hasCustom selected]
      simp [regionJoinSelected, bind_pure]
    | succ n =>
      obtain ⟨_, domain, _, _⟩ := regionShowSelectedSuffix ops (head :: tail) (n + 1) depth
      obtain ⟨short, enough⟩ := domain (by omega)
      have recur : 3 ≤ tail.length := by simp only [List.length_cons] at enough; omega
      have unselected : (regionShowHasOther (head :: tail) &&
          (ops.mapSelected (regionShowTransform ops) (head :: tail)).isSome) = false := by
        cases custom : regionShowHasOther (head :: tail)
        · rfl
        · cases whole : ops.mapSelected (regionShowTransform ops) (head :: tail) with
          | none => rfl
          | some override =>
            rw [regionShowSelectedAtRoot ops _ override custom whole] at depth
            cases depth
      have root : (regionShowMapOps (regionShowObserveOps ops)).selected
          (regionShowTransform (regionShowObserveOps ops)) (head :: tail) = none := by
        cases custom : regionShowHasOther (head :: tail)
        · simp [regionShowMapOps, custom]
        · cases whole : ops.mapSelected (regionShowTransform ops) (head :: tail) with
          | none => simp [regionShowMapOps, regionShowObserveOps, custom, whole]
          | some override => simp [custom, whole] at unselected
      have shifted := regionShowTailDepth ops head tail short recur unselected
      rw [shifted] at depth
      obtain ⟨prior, tailDepth, index⟩ := Option.map_eq_some_iff.mp depth
      have same : prior = n := Nat.succ.inj index
      subst prior
      cases tail with
      | nil => simp at recur
      | cons a tail =>
        cases tail with
        | nil => simp at recur
        | cons b tail =>
          cases tail with
          | nil => simp at recur
          | cons c rest =>
            rw [regionShowMapCons (regionShowObserveOps ops) head a b c rest short root]
            simp only [List.take_succ_cons, List.drop_succ_cons, List.mapM_cons]
            rw [ih n tailDepth selected]
            simp only [bind_assoc, pure_bind]
            congr 1
            funext first
            congr 1
            funext fields
            congr 1
            funext mapped
            exact regionJoinSelectedCons (regionShowObserveOps ops) first fields mapped

private theorem regionListMapMLength {A B : Type} (f : A → Option B)
    (xs : List A) (ys : List B) (ran : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ran; rfl
  | cons head tail ih =>
    rw [List.mapM_cons] at ran
    cases first : f head with
    | none => simp [first, Bind.bind, Option.bind] at ran
    | some value =>
      cases rest : tail.mapM f with
      | none => simp [first, rest, Bind.bind, Option.bind] at ran
      | some values =>
        have eq : value :: values = ys := by
          simpa [first, rest, Bind.bind, Option.bind, Pure.pure] using ran
        rw [← eq, List.length_cons, List.length_cons, ih values rest]

private theorem regionExpectedPrefixLength {m : Type → Type}
    {IO R V N Return Error : Type} (ops : RegionShowOps m IO R V N Return)
    (input : List (RegionShowRange R)) (n : Nat)
    (within : n ≤ input.length)
    (calls : List (R × Except Error (RegionShowField R V)))
    (fields : List (RegionShowField R V))
    (expected : regionExpectedFields ops (input.take n) calls = some fields) :
    fields.length = n := by
  unfold regionExpectedFields at expected
  have length := regionListMapMLength _ _ _ expected
  simpa only [List.length_range, List.length_take, Nat.min_eq_left within] using length

private theorem regionSelectedSplatFields {R V : Type}
    (fields : List (RegionShowField R V)) (n : Nat)
    (length : fields.length = n) (positive : 0 < n) :
    ∃ head, fields[n - 1]? = some head ∧ fields.dropLast = fields.take (n - 1) := by
  have nonempty : fields ≠ [] := by intro nil; rw [nil, List.length_nil] at length; omega
  cases last : fields.getLast? with
  | none => exact False.elim (nonempty (List.getLast?_eq_none_iff.mp last))
  | some head =>
    refine ⟨head, ?_, ?_⟩
    · rwa [← length, ← List.getLast?_eq_getElem?]
    · rw [List.dropLast_eq_take, length]

private theorem regionSelectedPrefixErrorTerminal {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (input : List (RegionShowRange R)) (world final : World)
    (openValue : Return) (error : Error) (n : Nat)
    (calls : List (R × Except Error (RegionShowField R V)))
    (depth : regionMapSelectedDepth ops input = some n)
    (trace : RegionFieldTrace ops (input.take n) calls (.error error)) :
    RegionShowTerminal ops io input world (.error error)
      { world := final, lastWorld := some final,
        events := .print io "CartesianIndices(" (.ok openValue) :: regionFieldEvents calls } := by
  obtain ⟨prefixOf, earlier, range, ended, clean⟩ := trace
  rw [ended] at prefixOf ⊢
  simp [RegionShowTerminal, regionPrintCalls, regionTransformCalls, regionMapCalls,
    regionSplatCalls, regionValueShowCalls, List.filterMap_map, List.filterMap_append,
    regionFilterMapNone, List.getLast?_cons, Function.comp_def, regionShowEventError,
    regionReplyError, depth, List.map_append] at prefixOf ⊢
  refine ⟨prefixOf, ?_⟩
  intro event mem err failed
  rcases mem with ⟨r, reply, inEarlier, rfl⟩ | rfl
  · cases (clean (r, reply) inEarlier).symm.trans failed
  · cases failed
    exact ⟨rfl, rfl⟩

private theorem regionSelectedMapErrorTerminal {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (input : List (RegionShowRange R)) (world final : World)
    (openValue : Return) (error : Error) (n : Nat) (fields : List (RegionShowField R V))
    (calls : List (R × Except Error (RegionShowField R V)))
    (depth : regionMapSelectedDepth ops input = some n)
    (trace : RegionFieldTrace ops (input.take n) calls (.ok fields)) :
    RegionShowTerminal ops io input world (.error error)
      { world := final, lastWorld := some final,
        events := .print io "CartesianIndices(" (.ok openValue) ::
          (regionFieldEvents calls ++ [.map (input.drop n) (.error error)]) } := by
  obtain ⟨prefixOf, args, values, clean⟩ := trace
  simp [RegionShowTerminal, regionPrintCalls, regionTransformCalls, regionMapCalls,
    regionSplatCalls, regionValueShowCalls, List.filterMap_map, List.filterMap_append,
    regionFilterMapNone, List.getLast?_cons, Function.comp_def, regionShowEventError,
    regionReplyError, depth, args]
  intro event mem err failed
  rcases mem with ⟨r, reply, inCalls, rfl⟩ | rfl
  · cases (clean (r, reply) inCalls).symm.trans failed
  · cases failed
    exact ⟨rfl, rfl⟩

private theorem regionSelectedSplatErrorTerminal {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (input : List (RegionShowRange R)) (world final : World)
    (openValue : Return) (error : Error) (n : Nat) (fields : List (RegionShowField R V))
    (calls : List (R × Except Error (RegionShowField R V))) (head : RegionShowField R V) (other : N)
    (depth : regionMapSelectedDepth ops input = some n) (positive : 0 < n)
    (trace : RegionFieldTrace ops (input.take n) calls (.ok fields))
    (headAt : fields[n - 1]? = some head) :
    RegionShowTerminal ops io input world (.error error)
      { world := final, lastWorld := some final,
        events := .print io "CartesianIndices(" (.ok openValue) ::
          (regionFieldEvents calls ++ [.map (input.drop n) (.ok (.inr other)),
            .splat head other (.error error)]) } := by
  obtain ⟨prefixOf, args, values, clean⟩ := trace
  simp [RegionShowTerminal, regionPrintCalls, regionTransformCalls, regionMapCalls,
    regionSplatCalls, regionValueShowCalls, List.filterMap_map, List.filterMap_append,
    regionFilterMapNone, List.getLast?_cons, Function.comp_def, regionShowEventError,
    regionReplyError, depth, positive, args, values, headAt]
  intro event mem err failed
  rcases mem with ⟨r, reply, inCalls, rfl⟩ | rfl | rfl
  · cases (clean (r, reply) inCalls).symm.trans failed
  · cases failed
  · cases failed
    exact ⟨rfl, rfl⟩

private inductive RegionSelectedOutput {R V N Error : Type}
    (n : Nat) (fields : List (RegionShowField R V)) :
    RegionMapped R V N → List (RegionSplatCall R V N Error) → RegionMapped R V N → Prop
  | tuple (rest : List (RegionShowField R V)) :
      RegionSelectedOutput n fields (.inl rest) [] (.inl (fields ++ rest))
  | splat (other : N) (head : RegionShowField R V) (rest : List (RegionShowField R V))
      (headAt : fields[n - 1]? = some head) :
      RegionSelectedOutput n fields (.inr other) [⟨head, other, .ok rest⟩]
        (.inl (fields.take (n - 1) ++ rest))

private abbrev regionDisplaySplatEvents {IO R V N Return Error : Type}
    (splats : List (RegionSplatCall R V N Error)) : List (RegionShowEvent IO R V N Return Error) :=
  splats.map (fun call => .splat call.head call.tail call.reply)

private theorem regionSelectedOutputExpected {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (input : List (RegionShowRange R)) (n : Nat) (fields : List (RegionShowField R V))
    (calls : List (R × Except Error (RegionShowField R V)))
    (mapped output : RegionMapped R V N) (splats : List (RegionSplatCall R V N Error))
    (depth : regionMapSelectedDepth ops input = some n) (positive : 0 < n)
    (projection : regionExpectedFields ops (input.take n) calls = some fields)
    (valid : RegionSelectedOutput n fields mapped splats output) :
    regionExpectedMapped ops input calls [(input.drop n, .ok mapped)] splats = some output := by
  cases valid <;> simp [regionExpectedMapped, depth, projection, Nat.ne_of_gt positive]

private theorem regionSelectedShowTerminal {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (input : List (RegionShowRange R)) (world final : World)
    (openValue : Return) (shown : Except Error Return) (closed : Return → Except Error Return)
    (n : Nat) (fields : List (RegionShowField R V))
    (calls : List (R × Except Error (RegionShowField R V)))
    (mapped output : RegionMapped R V N) (splats : List (RegionSplatCall R V N Error))
    (depth : regionMapSelectedDepth ops input = some n) (positive : 0 < n)
    (trace : RegionFieldTrace ops (input.take n) calls (.ok fields))
    (valid : RegionSelectedOutput n fields mapped splats output) :
    RegionShowTerminal ops io input world (shown >>= closed)
      { world := final, lastWorld := some final,
        events := .print io "CartesianIndices(" (.ok openValue) ::
          (regionFieldEvents calls ++ [.map (input.drop n) (.ok mapped)] ++
            regionDisplaySplatEvents splats ++ [.valueShow io output shown] ++
            (match shown with | .error _ => [] | .ok value => [.print io ")" (closed value)])) } := by
  obtain ⟨_, args, values, clean⟩ := trace
  have expected := regionSelectedOutputExpected ops input n fields calls mapped output splats
    depth positive values valid
  have nonzero := Nat.ne_of_gt positive
  cases shown
  case' ok value => cases closing : closed value
  all_goals
    cases valid <;>
      simp [RegionShowTerminal, regionPrintCalls, regionTransformCalls, regionMapCalls,
        regionSplatCalls, regionValueShowCalls, List.filterMap_map, List.filterMap_append,
        regionFilterMapNone, List.getLast?_cons, Function.comp_def, regionShowEventError,
        regionReplyError, depth, positive, args, values, expected, Except.bind,
        Bind.bind, List.append_assoc, *]
  all_goals
    refine ⟨⟨_, _, ⟨rfl, rfl⟩, by first | trivial | exact nonzero⟩, ?_⟩
  all_goals
    (first | constructor | skip) <;> intro event mem
  all_goals
    rcases mem with ⟨r, reply, inCalls, rfl⟩ | tailMem
    · first
      | exact clean (r, reply) inCalls
      | intro err failed
        change regionReplyError reply = some err at failed
        cases (clean (r, reply) inCalls).symm.trans failed
    · repeat' (first | subst event | rcases tailMem with tailMem | tailMem)
      all_goals simp

private theorem regionSelectedFinish {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (input : List (RegionShowRange R)) (world : World) (openValue : Return)
    (n : Nat) (fields : List (RegionShowField R V))
    (calls : List (R × Except Error (RegionShowField R V)))
    (mapped output : RegionMapped R V N) (splats : List (RegionSplatCall R V N Error))
    (audit : RegionShowAudit World IO R V N Return Error)
    (depth : regionMapSelectedDepth ops input = some n) (positive : 0 < n)
    (trace : RegionFieldTrace ops (input.take n) calls (.ok fields))
    (valid : RegionSelectedOutput n fields mapped splats output)
    (events : audit.events = .print io "CartesianIndices(" (.ok openValue) ::
      (regionFieldEvents calls ++ [.map (input.drop n) (.ok mapped)] ++
        regionDisplaySplatEvents splats)) :
    match ((do
      let _ ← (regionShowObserveOps ops).showMapped io output
      (regionShowObserveOps ops).printString io ")")).run audit with
    | none => True
    | some (reply, finish) => RegionShowTerminal ops io input world reply finish := by
  let showAction := regionShowObserve (ops.showMapped io output) (.valueShow io output)
  change (match (showAction >>= fun _ =>
    regionShowObserve (ops.printString io ")") (.print io ")")).run audit with
    | none => True | some (reply, finish) => _)
  cases shownRun : (ops.showMapped io output).run audit.world with
  | none =>
    have stopped : showAction.run audit = none := by
      exact (regionShowObserveRun _ _ _).trans (congrArg (Option.map _) shownRun)
    rw [regionShowBindNone _ _ _ stopped]
    trivial
  | some showing =>
    obtain ⟨shown, next⟩ := showing
    let afterShow : RegionShowAudit World IO R V N Return Error :=
      { world := next, lastWorld := some next, events := audit.events ++ [.valueShow io output shown] }
    have ran : showAction.run audit = some (shown, afterShow) := by
      unfold showAction
      rw [regionShowObserveRun, shownRun]
      rfl
    cases shown with
    | error error =>
      rw [regionShowBindError _ _ _ _ _ ran]
      dsimp only [afterShow]
      rw [events]
      simpa only [List.append_assoc, List.cons_append, List.append_nil, Bind.bind, Except.bind] using
        (regionSelectedShowTerminal ops io input world next openValue (.error error)
          (fun _ => .error error) n fields calls mapped output splats depth positive trace valid)
    | ok value =>
      rw [regionShowBindOk _ _ _ _ _ ran, regionShowObserveRun,
        show afterShow.world = next from rfl]
      cases closing : (ops.printString io ")").run next with
      | none => trivial
      | some closed =>
        obtain ⟨reply, final⟩ := closed
        dsimp [afterShow]
        rw [events]
        simpa only [List.append_assoc, List.cons_append, List.append_nil, Bind.bind, Except.bind] using
          (regionSelectedShowTerminal ops io input world final openValue (.ok value)
            (fun _ => reply) n fields calls mapped output splats depth positive trace valid)

private theorem regionSelectedAfterMap {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (input : List (RegionShowRange R)) (world : World) (openValue : Return)
    (n : Nat) (fields : List (RegionShowField R V))
    (calls : List (R × Except Error (RegionShowField R V)))
    (mapped : RegionMapped R V N) (audit : RegionShowAudit World IO R V N Return Error)
    (depth : regionMapSelectedDepth ops input = some n) (positive : 0 < n)
    (trace : RegionFieldTrace ops (input.take n) calls (.ok fields))
    (events : audit.events = .print io "CartesianIndices(" (.ok openValue) ::
      (regionFieldEvents calls ++ [.map (input.drop n) (.ok mapped)])) :
    match ((do
      let output ← regionJoinSelected (regionShowObserveOps ops) fields mapped
      let _ ← (regionShowObserveOps ops).showMapped io output
      (regionShowObserveOps ops).printString io ")")).run audit with
    | none => True
    | some (reply, finish) => RegionShowTerminal ops io input world reply finish := by
  have length := regionExpectedPrefixLength ops input n
    (regionShowSelectedSuffix ops input n depth).1 calls fields trace.2.2.1
  cases fields with
  | nil => simp at length; omega
  | cons first rest =>
    cases mapped with
    | inl suffix =>
      simp only [regionJoinSelected, pure_bind]
      exact regionSelectedFinish ops io input world openValue n _ calls
        (.inl suffix) _ [] audit depth positive trace (.tuple suffix) (by simpa using events)
    | inr other =>
      let head := rest.getLast?.getD first
      have headAt : (first :: rest)[n - 1]? = some head := by
        rw [← length, ← List.getLast?_eq_getElem?, List.getLast?_cons]
      have retained : (first :: rest).dropLast = (first :: rest).take (n - 1) := by
        rw [List.dropLast_eq_take, length]
      let splat := regionShowObserve (IO := IO) (Return := Return)
        (ops.applyIterateOther head other) (.splat head other)
      simp only [regionJoinSelected, bind_assoc, pure_bind]
      change (match (splat >>= fun values => do
        let _ ← (regionShowObserveOps ops).showMapped io
          (.inl ((first :: rest).dropLast ++ values))
        (regionShowObserveOps ops).printString io ")").run audit with
        | none => True
        | some (reply, finish) => RegionShowTerminal ops io input world reply finish)
      cases ran : (ops.applyIterateOther head other).run audit.world with
      | none =>
        have stopped : splat.run audit = none := by
          exact (regionShowObserveRun _ _ _).trans (congrArg (Option.map _) ran)
        rw [regionShowBindNone _ _ _ stopped]
        trivial
      | some result =>
        obtain ⟨reply, next⟩ := result
        let after : RegionShowAudit World IO R V N Return Error :=
          { world := next, lastWorld := some next, events := audit.events ++ [.splat head other reply] }
        have ranSplat : splat.run audit = some (reply, after) := by
          unfold splat
          rw [regionShowObserveRun, ran]
          rfl
        cases reply with
        | error error =>
          rw [regionShowBindError _ _ _ _ _ ranSplat]
          dsimp only [after]
          rw [events]
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            regionSelectedSplatErrorTerminal ops io input world next openValue error n
              (first :: rest) calls head other depth positive trace headAt
        | ok values =>
          rw [regionShowBindOk _ _ _ _ _ ranSplat, retained]
          exact regionSelectedFinish ops io input world openValue n (first :: rest) calls
            (.inr other) _ [⟨head, other, .ok values⟩] after depth positive trace
            (.splat other head values headAt)
            (by simp only [after, events, regionDisplaySplatEvents, List.map_cons, List.map_nil,
              List.cons_append, List.append_assoc])

private theorem regionShowPositiveDepth {World IO R V N Return Error : Type}
    (ops : RegionShowOps (RegionShowPrimitive World Error) IO R V N Return)
    (io : IO) (ranges : RegionShowArguments R) (world : World) (n : Nat)
    (depth : regionMapSelectedDepth ops ranges.values = some n) (positive : 0 < n) :
    match (showRegion (regionShowObserveOps ops) io ranges).run
      ({ world := world } : RegionShowAudit World IO R V N Return Error) with
    | none => True
    | some (reply, audit) => RegionShowTerminal ops io ranges.values world reply audit := by
  obtain ⟨_, _, _, action, selected⟩ := regionShowSelectedSuffix ops ranges.values n depth
  let initial : RegionShowAudit World IO R V N Return Error := { world := world }
  cases opened : (ops.printString io "CartesianIndices(").run world with
  | none =>
    have ran : ((regionShowObserveOps ops).printString io "CartesianIndices(").run initial = none := by
      change (regionShowObserve _ _).run initial = _
      rw [regionShowObserveRun, show initial.world = world from rfl, opened]
      rfl
    unfold showRegion
    rw [regionShowBindNone _ _ _ ran]
    trivial
  | some opening =>
    obtain ⟨reply, openWorld⟩ := opening
    cases reply with
    | error error => exact regionShowOpeningErrorTerminal ops io ranges world openWorld error opened
    | ok openValue =>
      let afterOpen : RegionShowAudit World IO R V N Return Error :=
        { world := openWorld, lastWorld := some openWorld,
          events := [.print io "CartesianIndices(" (.ok openValue)] }
      have ran : ((regionShowObserveOps ops).printString io "CartesianIndices(").run initial =
          some (.ok openValue, afterOpen) := by
        change (regionShowObserve _ _).run initial = _
        rw [regionShowObserveRun, show initial.world = world from rfl, opened]
        rfl
      unfold showRegion
      rw [regionShowBindOk _ _ _ _ _ ran, regionShowMapAtDepth ops _ n depth action selected]
      simp only [bind_assoc]
      let prefixRun := (ranges.values.take n).mapM (regionShowTransform (regionShowObserveOps ops))
      have traced := regionShowFieldTraceRun ops (ranges.values.take n) afterOpen rfl
      change (match prefixRun.run afterOpen with | none => True | some (result, finish) => _) at traced
      cases transformed : prefixRun.run afterOpen with
      | none =>
        rw [regionShowBindNone _ _ _ transformed]
        trivial
      | some transformResult =>
        rw [transformed] at traced
        obtain ⟨reply, afterPrefix⟩ := transformResult
        obtain ⟨calls, recorded, state, trace⟩ := traced
        have events : afterPrefix.events = .print io "CartesianIndices(" (.ok openValue) ::
            regionFieldEvents calls := recorded
        cases reply with
        | error error =>
          rw [regionShowBindError _ _ _ _ _ transformed]
          have auditEq : afterPrefix =
              { world := afterPrefix.world, lastWorld := some afterPrefix.world,
                events := .print io "CartesianIndices(" (.ok openValue) :: regionFieldEvents calls } := by
            cases afterPrefix
            simp_all
          rw [auditEq]
          exact regionSelectedPrefixErrorTerminal ops io ranges.values world _ openValue error n calls depth trace
        | ok fields =>
          rw [regionShowBindOk _ _ _ _ _ transformed]
          let mapAction := regionShowObserve (IO := IO) (Return := Return)
            action (.map (ranges.values.drop n))
          cases mappedRun : action.run afterPrefix.world with
          | none =>
            have stopped : mapAction.run afterPrefix = none :=
              (regionShowObserveRun _ _ _).trans (congrArg (Option.map _) mappedRun)
            rw [regionShowBindNone _ _ _ stopped]
            trivial
          | some mapping =>
            obtain ⟨reply, next⟩ := mapping
            let afterMap : RegionShowAudit World IO R V N Return Error :=
              { world := next, lastWorld := some next,
                events := afterPrefix.events ++ [.map (ranges.values.drop n) reply] }
            have ranMap : mapAction.run afterPrefix = some (reply, afterMap) := by
              unfold mapAction
              rw [regionShowObserveRun, mappedRun]
              rfl
            cases reply with
            | error error =>
              rw [regionShowBindError _ _ _ _ _ ranMap]
              dsimp only [afterMap]
              rw [events]
              exact regionSelectedMapErrorTerminal ops io ranges.values world next openValue
                error n fields calls depth trace
            | ok mapped =>
              rw [regionShowBindOk _ _ _ _ _ ranMap]
              exact regionSelectedAfterMap ops io ranges.values world openValue n fields calls
                mapped afterMap depth positive trace (by simp only [afterMap, events, List.cons_append])

theorem RegionShowRuntime_proven : RegionShowRuntime := by
  intro World IO R V N Return Error ops io ranges world
  cases depth : regionMapSelectedDepth ops ranges.values with
  | none => exact regionShowNoMapTerminal ops io ranges world depth
  | some n =>
    cases n with
    | zero =>
      obtain ⟨_, _, custom, action, selected⟩ := regionShowSelectedSuffix ops ranges.values 0 depth
      simp only [List.drop_zero] at custom selected
      exact regionShowRootSelectedTerminal ops io ranges world action custom selected
    | succ n => exact regionShowPositiveDepth ops io ranges world (n + 1) depth (by omega)

theorem RegionPlainShowRuntime_proven : RegionPlainShowRuntime :=
  regionPlainShowOfShow RegionShowRuntime_proven

end JuliaLean.Proofs.base.multidimensional.Models2Group3
