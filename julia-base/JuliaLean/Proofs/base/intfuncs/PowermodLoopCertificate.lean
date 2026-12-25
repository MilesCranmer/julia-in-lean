import JuliaLean.Proofs.base.intfuncs

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

open JuliaLean JuliaLean.Reasonable JuliaLean.base.intfuncs
open JuliaLean.base.intfuncs.Models2Group16

private theorem batchPowermodBind_assoc {W A B C : Type}
    (first : JuliaLean.base.io.M W A) (second : A → JuliaLean.base.io.M W B)
    (third : B → JuliaLean.base.io.M W C) :
    ((first >>= second) >>= third) = (first >>= fun value => second value >>= third) := by
  funext world
  simp only [io_bind]
  cases first world with
  | none => rfl
  | some result => cases result <;> rfl

private theorem batchPowermodLift_pure {W E A : Type} (value : A) :
    preservePowermodTrace (W := W) (E := E) (pure value) = pure value := rfl

private theorem batchPowermodLift_throw {W E A : Type} (error : JuliaLean.base.io.Error) :
    preservePowermodTrace (W := W) (E := E) (A := A) (throw error) = throw error := rfl

private theorem batchPowermodLift_bind {W E A B : Type}
    (action : JuliaLean.base.io.M W A) (next : A → JuliaLean.base.io.M W B) :
    preservePowermodTrace (E := E) (action >>= next) =
      (preservePowermodTrace action >>= fun value => preservePowermodTrace (next value)) := by
  funext wt
  rcases wt with ⟨world, trace⟩
  simp only [preservePowermodTrace, io_bind]
  cases action world with
  | none => rfl
  | some result =>
      cases result with
      | error pair => rcases pair with ⟨error, nextWorld⟩; rfl
      | ok pair => rcases pair with ⟨value, nextWorld⟩; rfl

private theorem batchPowermodLift_if {W E A : Type} (condition : Prop) [Decidable condition]
    (yes no : JuliaLean.base.io.M W A) :
    preservePowermodTrace (E := E) (if condition then yes else no) =
      if condition then preservePowermodTrace yes else preservePowermodTrace no := by
  split <;> rfl

private theorem batchPowermodLift_assert {W E Other : Type} (value : Bool ⊕ Other) :
    preservePowermodTrace (W := W) (E := E) (gcdxAssertBool value) =
      gcdxAssertBool value := by
  cases value <;> rfl

private theorem batchPowermodAssign_lift {W V Ty Other : Type}
    (ops : PowermodOps W V Ty Other) (T : Ty) (value : V) :
    powermodAssignTyped (observePowermodOps ops) T value =
      preservePowermodTrace (powermodAssignTyped ops T value) := by
  simp only [powermodAssignTyped, observePowermodOps, batchPowermodLift_bind,
    batchPowermodLift_if, batchPowermodLift_pure, batchPowermodLift_throw]
  rfl

private theorem batchPowermodRecursive_lift {W V Ty Other : Type}
    (ops : PowermodOps W V Ty Other) (x p m : V)
    (stack : List (PowermodHalfFrame V Ty)) :
    powermodEnterRecursive (observePowermodOps ops) x p m stack =
      preservePowermodTrace (powermodEnterRecursive ops x p m stack) := by
  unfold powermodEnterRecursive
  simp only [observePowermodOps]
  cases ops.recursiveDispatch x p m <;>
    simp only [batchPowermodLift_bind, batchPowermodLift_pure, batchPowermodLift_throw]

private theorem batchPowermodLegal_lift {W V Ty Other : Type}
    (ops : PowermodOps W V Ty Other) (mm : V) :
    powermodMILegalSelected (observePowermodOps ops).legal mm =
      preservePowermodTrace (powermodMILegalSelected ops.legal mm) := by
  unfold powermodMILegalSelected
  simp only [observePowermodOps]
  cases ops.legal.select mm <;>
    simp only [powermodMILegalUnsigned, batchPowermodLift_bind,
      batchPowermodLift_if, batchPowermodLift_pure, batchPowermodLift_throw,
      batchPowermodLift_assert]

private def BatchPowermodComplete {V Other : Type}
    (events : List (PowermodLoopEvent V Other)) : Prop :=
  ∃ batches : List (PowermodLoopBatch V),
    events = batches.flatMap (powermodBatchEvents (Other := Other))

private def BatchPowermodFailure {V Other : Type} (error : JuliaLean.base.io.Error)
    (events : List (PowermodLoopEvent V Other)) : Prop :=
  ∃ (batches : List (PowermodLoopBatch V)) (tail : List (PowermodLoopEvent V Other)),
    events = batches.flatMap (powermodBatchEvents (Other := Other)) ++ tail ∧
      PowermodLoopFailureTail error tail

private def BatchPowermodStepPost {W V Ty Other : Type} :
    Option (Except (JuliaLean.base.io.Error × (W × List (PowermodLoopEvent V Other)))
      (Sum V (PowermodState V Ty) × (W × List (PowermodLoopEvent V Other)))) → Prop
  | none => True
  | some (.error (error, (_, events))) => BatchPowermodFailure error events
  | some (.ok (_, (_, events))) => BatchPowermodComplete events

private theorem batchPowermodComplete_failure {V Other : Type}
    (error : JuliaLean.base.io.Error) {events : List (PowermodLoopEvent V Other)}
    (h : BatchPowermodComplete events) : BatchPowermodFailure error events := by
  obtain ⟨batches, hevents⟩ := h
  exact ⟨batches, [], by simpa using hevents, Or.inl rfl⟩

private theorem batchPowermodSilent_post {W V Ty Other : Type}
    (action : JuliaLean.base.io.M W (Sum V (PowermodState V Ty)))
    (world : W) (events : List (PowermodLoopEvent V Other))
    (h : BatchPowermodComplete events) :
    BatchPowermodStepPost (preservePowermodTrace action (world, events)) := by
  unfold preservePowermodTrace
  dsimp only
  cases action world with
  | none => trivial
  | some result =>
      cases result with
      | error pair =>
          rcases pair with ⟨error, nextWorld⟩
          exact batchPowermodComplete_failure error h
      | ok pair =>
          rcases pair with ⟨value, nextWorld⟩
          exact h

private def batchPowermodStep {World V Ty Other : Type}
    (ops : PowermodOps World V Ty Other) :
    PowermodState V Ty → JuliaLean.base.io.M World (Sum V (PowermodState V Ty)) :=
  fun (state : PowermodState V Ty) => do
    match state with
    | .call x p m T stack =>
      if ← gcdxAssertBool (← ops.equalLiteral p (JuliaLean.base.int.lit .i64 0)) then
        let one ← ops.one m
        pure (.inr (.returned (← ops.mod one m) stack))
      else if ← gcdxAssertBool (← ops.lessLiteral p (JuliaLean.base.int.lit .i64 0)) then
        let negp ← ops.neg p
        if ← gcdxAssertBool (← ops.equal p negp) then
          let inverse ← ops.invmod x m
          let half ← ops.divLiteral p (JuliaLean.base.int.lit .i64 2)
          let exponent ← ops.neg half
          powermodEnterRecursive ops inverse exponent m
            ({ inverse := inverse, exponent := p, modulus := m, modulusType := T } :: stack)
        else
          let inverse ← ops.invmod x m
          let exponent ← ops.neg p
          powermodEnterRecursive ops inverse exponent m stack
      else
        let unit ← do
          if ← gcdxAssertBool (← ops.equalLiteral m (JuliaLean.base.int.lit .i64 1)) then
            pure true
          else gcdxAssertBool (← ops.equalLiteral m (JuliaLean.base.int.lit .i64 (-1)))
        if unit then
          pure (.inr (.returned (← ops.zero m) stack))
        else
          let mm ← ops.uabs m
          let rr ← ops.one mm
          let initial ← ops.mod x mm
          let bb ← ops.oftype mm initial
          let optimized ← if ← gcdxAssertBool (← powermodMILegalSelected ops.legal mm) then do
              let size ← ops.sizeOf mm
              let threshold ← ops.mulLiteralLeft (JuliaLean.base.int.lit .i64 2) size
              gcdxAssertBool (← ops.greater p threshold)
            else pure false
          if ← gcdxAssertBool (← ops.equalLiteral bb (JuliaLean.base.int.lit .i64 0)) then
            pure (.inr (.finish (← ops.zero mm) m T stack))
          else if optimized then
            let inverse ← ops.multiplicativeinverse mm
            pure (.inr (.loop p mm rr bb m T (some inverse) stack))
          else pure (.inr (.loop p mm rr bb m T none stack))
    | .returned result stack =>
      match stack with
      | [] => pure (.inl result)
      | frame :: rest =>
        let square ← ops.widemul result result
        let residue ← ops.mod square frame.modulus
        let r ← powermodAssignTyped ops frame.modulusType residue
        let r ← if ← gcdxAssertBool (← ops.isodd frame.exponent) then do
            let product ← ops.widemul r frame.inverse
            let residue ← ops.mod product frame.modulus
            powermodAssignTyped ops frame.modulusType residue
          else pure r
        pure (.inr (.returned r rest))
    | .loop p mm rr bb m T inverse stack =>
      let mask ← ops.bitAndLiteral p (JuliaLean.base.int.lit .i64 1)
      let rr ← if ← gcdxAssertBool (← ops.notEqualLiteral mask (JuliaLean.base.int.lit .i64 0)) then
          match inverse with
          | some mis => do
            let product ← ops.mul rr bb
            ops.mod product mis
          | none => do
            let product ← ops.widemul rr bb
            let residue ← ops.mod product mm
            ops.oftype mm residue
        else pure rr
      let p ← ops.shiftRightLiteral p (JuliaLean.base.int.lit .i64 1)
      if ← gcdxAssertBool (← ops.equalLiteral p (JuliaLean.base.int.lit .i64 0)) then
        pure (.inr (.finish rr m T stack))
      else
        let bb ← match inverse with
          | some mis => do
            let product ← ops.mul bb bb
            ops.mod product mis
          | none => do
            let product ← ops.widemul bb bb
            let residue ← ops.mod product mm
            ops.oftype mm residue
        pure (.inr (.loop p mm rr bb m T inverse stack))
    | .finish rr m T stack =>
      let result ← ops.oftype m rr
      let r ← powermodAssignTyped ops T result
      let positive ← do
        if ← gcdxAssertBool (← ops.iszero r) then pure true
        else gcdxAssertBool (← ops.greaterLiteral m (JuliaLean.base.int.lit .i64 0))
      let result ← if positive then pure r else ops.add r m
      pure (.inr (.returned result stack))

private theorem batchPowermodStep_call_lift {W V Ty Other : Type}
    (ops : PowermodOps W V Ty Other) (x p m : V) (T : Ty)
    (stack : List (PowermodHalfFrame V Ty)) :
    batchPowermodStep (observePowermodOps ops) (.call x p m T stack) =
      preservePowermodTrace (batchPowermodStep ops (.call x p m T stack)) := by
  unfold batchPowermodStep
  simp only [batchPowermodRecursive_lift, batchPowermodLegal_lift]
  simp only [observePowermodOps, batchPowermodLift_bind, batchPowermodLift_if,
    batchPowermodLift_pure, batchPowermodLift_assert]

private theorem batchPowermodStep_returned_lift {W V Ty Other : Type}
    (ops : PowermodOps W V Ty Other) (value : V)
    (stack : List (PowermodHalfFrame V Ty)) :
    batchPowermodStep (observePowermodOps ops) (.returned value stack) =
      preservePowermodTrace (batchPowermodStep ops (.returned value stack)) := by
  cases stack with
  | nil => exact (batchPowermodLift_pure _).symm
  | cons =>
    unfold batchPowermodStep
    simp only [batchPowermodAssign_lift]
    simp only [observePowermodOps, batchPowermodLift_bind, batchPowermodLift_if,
      batchPowermodLift_pure, batchPowermodLift_assert]

private theorem batchPowermodStep_finish_lift {W V Ty Other : Type}
    (ops : PowermodOps W V Ty Other) (rr m : V) (T : Ty)
    (stack : List (PowermodHalfFrame V Ty)) :
    batchPowermodStep (observePowermodOps ops) (.finish rr m T stack) =
      preservePowermodTrace (batchPowermodStep ops (.finish rr m T stack)) := by
  unfold batchPowermodStep
  simp only [batchPowermodAssign_lift]
  simp only [observePowermodOps, batchPowermodLift_bind, batchPowermodLift_if,
    batchPowermodLift_assert]
  rfl

private def batchPowermodProduct {W V Ty Other : Type}
    (ops : PowermodOps W V Ty Other) (inverse : Option V) (left right mm : V) :
    JuliaLean.base.io.M W V :=
  match inverse with
  | some mis => do
      let product ← ops.mul left right
      ops.mod product mis
  | none => do
      let product ← ops.widemul left right
      let residue ← ops.mod product mm
      ops.oftype mm residue

private theorem batchPowermodProduct_lift {W V Ty Other : Type}
    (ops : PowermodOps W V Ty Other) (inverse : Option V) (left right mm : V) :
    batchPowermodProduct (observePowermodOps ops) inverse left right mm =
      preservePowermodTrace (batchPowermodProduct ops inverse left right mm) := by
  cases inverse <;>
    simp only [batchPowermodProduct, observePowermodOps, batchPowermodLift_bind]

private def batchPowermodAfterShift {W V Ty Other : Type}
    (ops : PowermodOps W V Ty Other) (p mm rr bb m : V) (T : Ty)
    (inverse : Option V) (stack : List (PowermodHalfFrame V Ty)) :
    JuliaLean.base.io.M W (Sum V (PowermodState V Ty)) := do
  if ← gcdxAssertBool (← ops.equalLiteral p (JuliaLean.base.int.lit .i64 0)) then
    pure (.inr (.finish rr m T stack))
  else
    let bb ← batchPowermodProduct ops inverse bb bb mm
    pure (.inr (.loop p mm rr bb m T inverse stack))

private theorem batchPowermodAfterShift_lift {W V Ty Other : Type}
    (ops : PowermodOps W V Ty Other) (p mm rr bb m : V) (T : Ty)
    (inverse : Option V) (stack : List (PowermodHalfFrame V Ty)) :
    batchPowermodAfterShift (observePowermodOps ops) p mm rr bb m T inverse stack =
      preservePowermodTrace (batchPowermodAfterShift ops p mm rr bb m T inverse stack) := by
  unfold batchPowermodAfterShift
  simp only [batchPowermodProduct_lift]
  simp only [observePowermodOps, batchPowermodLift_bind, batchPowermodLift_if,
    batchPowermodLift_pure, batchPowermodLift_assert]

private theorem batchPowermod_cons_batch {V Other : Type}
    (batches : List (PowermodLoopBatch V)) (p mask : V) (decision : Bool) (next : V) :
    ((batches.flatMap (powermodBatchEvents (Other := Other)) ++
      [.bitAnd p (JuliaLean.base.int.lit .i64 1) (.ok mask)]) ++
      [.notEqual mask (JuliaLean.base.int.lit .i64 0) (.ok (.inl decision))]) ++
      [.shift p (JuliaLean.base.int.lit .i64 1) (.ok next)] =
      (batches ++ [PowermodLoopBatch.mk p mask decision next]).flatMap
        (powermodBatchEvents (Other := Other)) := by
  simp [List.flatMap_append, powermodBatchEvents, List.append_assoc]

private theorem batchPowermod_after_shift {W V Ty Other : Type}
    (ops : PowermodOps W V Ty Other) (p mm rr bb m mask : V) (T : Ty)
    (inverse : Option V) (stack : List (PowermodHalfFrame V Ty))
    (decision : Bool) (world : W) (batches : List (PowermodLoopBatch V)) :
    BatchPowermodStepPost
      (((recordCall (.shift p (JuliaLean.base.int.lit .i64 1))
        (ops.shiftRightLiteral p (JuliaLean.base.int.lit .i64 1))) >>=
          fun next => batchPowermodAfterShift (observePowermodOps ops)
            next mm rr bb m T inverse stack)
        (world,
          (batches.flatMap (powermodBatchEvents (Other := Other)) ++
            [.bitAnd p (JuliaLean.base.int.lit .i64 1) (.ok mask)]) ++
            [.notEqual mask (JuliaLean.base.int.lit .i64 0) (.ok (.inl decision))])) := by
  rw [io_bind, recordCall_apply]
  cases hs : ops.shiftRightLiteral p (JuliaLean.base.int.lit .i64 1) world with
  | none => trivial
  | some result =>
      cases result with
      | error pair =>
          rcases pair with ⟨error, nextWorld⟩
          refine ⟨batches,
            [.bitAnd p (JuliaLean.base.int.lit .i64 1) (.ok mask),
             .notEqual mask (JuliaLean.base.int.lit .i64 0) (.ok (.inl decision)),
             .shift p (JuliaLean.base.int.lit .i64 1) (.error error)], ?_, ?_⟩
          · simp [List.append_assoc]
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, mask, decision, rfl⟩))))
      | ok pair =>
          rcases pair with ⟨next, nextWorld⟩
          dsimp only
          rw [batchPowermodAfterShift_lift, batchPowermod_cons_batch]
          apply batchPowermodSilent_post
          exact ⟨batches ++ [⟨p, mask, decision, next⟩], rfl⟩

private theorem batchPowermod_after_predicate {W V Ty Other : Type}
    (ops : PowermodOps W V Ty Other) (p mm rr bb m mask : V) (T : Ty)
    (inverse : Option V) (stack : List (PowermodHalfFrame V Ty))
    (decision : Bool) (world : W) (batches : List (PowermodLoopBatch V)) :
    BatchPowermodStepPost
      (((if decision then batchPowermodProduct (observePowermodOps ops) inverse rr bb mm
         else pure rr) >>= fun current =>
        (recordCall (.shift p (JuliaLean.base.int.lit .i64 1))
          (ops.shiftRightLiteral p (JuliaLean.base.int.lit .i64 1))) >>=
          fun next => batchPowermodAfterShift (observePowermodOps ops)
            next mm current bb m T inverse stack)
        (world,
          (batches.flatMap (powermodBatchEvents (Other := Other)) ++
            [.bitAnd p (JuliaLean.base.int.lit .i64 1) (.ok mask)]) ++
            [.notEqual mask (JuliaLean.base.int.lit .i64 0) (.ok (.inl decision))])) := by
  cases decision with
  | false =>
      simp only [Bool.false_eq_true, ite_false, io_bind, io_pure]
      simpa only [io_bind] using
        batchPowermod_after_shift ops p mm rr bb m mask T inverse stack false world batches
  | true =>
      simp only [ite_true, batchPowermodProduct_lift, io_bind, preservePowermodTrace]
      cases hp : batchPowermodProduct ops inverse rr bb mm world with
      | none => trivial
      | some result =>
          cases result with
          | error pair =>
              rcases pair with ⟨error, nextWorld⟩
              refine ⟨batches,
                [.bitAnd p (JuliaLean.base.int.lit .i64 1) (.ok mask),
                 .notEqual mask (JuliaLean.base.int.lit .i64 0) (.ok (.inl true))], ?_, ?_⟩
              · simp [List.append_assoc]
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, mask, true, rfl⟩))))
          | ok pair =>
              rcases pair with ⟨current, nextWorld⟩
              simpa only [io_bind] using
                batchPowermod_after_shift ops p mm current bb m mask T inverse stack true nextWorld batches

private theorem batchPowermod_loop_step {W V Ty Other : Type}
    (ops : PowermodOps W V Ty Other) (p mm rr bb m : V) (T : Ty)
    (inverse : Option V) (stack : List (PowermodHalfFrame V Ty))
    (world : W) (batches : List (PowermodLoopBatch V)) :
    BatchPowermodStepPost
      (batchPowermodStep (observePowermodOps ops) (.loop p mm rr bb m T inverse stack)
        (world, batches.flatMap (powermodBatchEvents (Other := Other)))) := by
  unfold batchPowermodStep
  simp only [observePowermodOps]
  rw [io_bind, recordCall_apply]
  cases hb : ops.bitAndLiteral p (JuliaLean.base.int.lit .i64 1) world with
  | none => trivial
  | some result =>
      cases result with
      | error pair =>
          rcases pair with ⟨error, nextWorld⟩
          exact ⟨batches, [.bitAnd p (JuliaLean.base.int.lit .i64 1) (.error error)],
            rfl, Or.inr (Or.inl ⟨p, rfl⟩)⟩
      | ok pair =>
          rcases pair with ⟨mask, nextWorld⟩
          simp only [io_bind, recordCall_apply]
          cases hn : ops.notEqualLiteral mask (JuliaLean.base.int.lit .i64 0) nextWorld with
          | none => trivial
          | some result =>
              cases result with
              | error pair =>
                  rcases pair with ⟨error, finalWorld⟩
                  refine ⟨batches,
                    [.bitAnd p (JuliaLean.base.int.lit .i64 1) (.ok mask),
                     .notEqual mask (JuliaLean.base.int.lit .i64 0) (.error error)], ?_, ?_⟩
                  · simp [List.append_assoc]
                  · exact Or.inr (Or.inr (Or.inl ⟨p, mask, rfl⟩))
              | ok pair =>
                  rcases pair with ⟨decision, finalWorld⟩
                  cases decision with
                  | inr other =>
                      simp only [gcdxAssertBool_apply]
                      refine ⟨batches,
                        [.bitAnd p (JuliaLean.base.int.lit .i64 1) (.ok mask),
                         .notEqual mask (JuliaLean.base.int.lit .i64 0) (.ok (.inr other))], ?_, ?_⟩
                      · simp [List.append_assoc]
                      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, mask, other, rfl, rfl⟩)))
                  | inl decision =>
                      have rest := batchPowermod_after_predicate ops p mm rr bb m mask T
                        inverse stack decision finalWorld batches
                      cases decision <;> cases inverse <;>
                        simp only [batchPowermodProduct, batchPowermodAfterShift,
                          observePowermodOps, ↓reduceIte, Bool.false_eq_true,
                          batchPowermodBind_assoc] at rest
                      all_goals simpa only [gcdxAssertBool_apply, io_bind, io_pure,
                        batchPowermodBind_assoc, ↓reduceIte, Bool.false_eq_true] using rest

theorem PowermodOpenLoopAccounting_proven : PowermodOpenLoopAccounting := by
  intro W V Ty Other ops x p m world
  change match JuliaLean.base.io.whileLoop (batchPowermodStep (observePowermodOps ops))
      (.call x p m (ops.typeOf m) []) (world, []) with
    | none => True
    | some (.ok (_, (_, events))) => BatchPowermodComplete events
    | some (.error (error, (_, events))) => BatchPowermodFailure error events
  cases hrun : JuliaLean.base.io.whileLoop (batchPowermodStep (observePowermodOps ops))
      (.call x p m (ops.typeOf m) []) (world, []) with
  | none => trivial
  | some result =>
      refine ioWhileLoop_of_eq_cases hrun
        (fun _ wt => BatchPowermodComplete wt.2)
        (fun out => match out with
          | .ok (_, (_, events)) => BatchPowermodComplete events
          | .error (error, (_, events)) => BatchPowermodFailure error events)
        ?_ ⟨[], rfl⟩ ?_
      · cases result <;> exact id
      · rintro state ⟨current, events⟩ hcomplete
        have hs : BatchPowermodStepPost
            (batchPowermodStep (observePowermodOps ops) state (current, events)) := by
          cases state with
          | call x p m T stack =>
              rw [batchPowermodStep_call_lift]
              exact batchPowermodSilent_post _ current events hcomplete
          | returned value stack =>
              rw [batchPowermodStep_returned_lift]
              exact batchPowermodSilent_post _ current events hcomplete
          | finish rr m T stack =>
              rw [batchPowermodStep_finish_lift]
              exact batchPowermodSilent_post _ current events hcomplete
          | loop p mm rr bb m T inverse stack =>
              obtain ⟨batches, rfl⟩ := hcomplete
              exact batchPowermod_loop_step ops p mm rr bb m T inverse stack current batches
        cases hstep : batchPowermodStep (observePowermodOps ops) state (current, events) with
        | none => trivial
        | some result =>
            rw [hstep] at hs
            cases result with
            | error pair => exact hs
            | ok pair =>
                rcases pair with ⟨outcome, nextWorld⟩
                cases outcome <;> exact hs

end JuliaLean.Proofs.base.intfuncs.Models2Group16
