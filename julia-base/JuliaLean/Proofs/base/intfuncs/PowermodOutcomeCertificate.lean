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

private theorem batchPowermodBind_ite {W A B : Type} (test : Prop) [Decidable test]
    (yes no : JuliaLean.base.io.M W A) (next : A → JuliaLean.base.io.M W B) :
    ((if test then yes else no) >>= next) =
      (if test then yes >>= next else no >>= next) := by
  by_cases h : test <;> simp only [h, ite_true, ite_false]

private theorem batchPowermodPure_bind {W A B : Type}
    (value : A) (next : A → JuliaLean.base.io.M W B) :
    ((pure value : JuliaLean.base.io.M W A) >>= next) = next value := by
  funext world
  rw [io_bind, io_pure]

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

private def BatchOWorlds {W V : Type} (initial final : W)
    (trace : List (PowermodOutcomeEvent W V)) : Prop :=
  trace.map PowermodOutcomeEvent.before ++ [final] =
    initial :: trace.map PowermodOutcomeEvent.after

private theorem batchOWorlds_append {W V : Type} (initial current next : W)
    (trace : List (PowermodOutcomeEvent W V)) (name : String)
    (outcome : Except JuliaLean.base.io.Error (Option V))
    (h : BatchOWorlds initial current trace) :
    BatchOWorlds initial next (trace ++ [⟨name, current, outcome, next⟩]) := by
  simpa [BatchOWorlds, List.append_assoc] using congrArg (fun xs => xs ++ [next]) h

private theorem batchOWorlds_last {W V : Type} :
    ∀ (initial final : W) (event : PowermodOutcomeEvent W V)
      (rest : List (PowermodOutcomeEvent W V)),
      BatchOWorlds initial final (event :: rest) →
        (event :: rest).getLast?.map PowermodOutcomeEvent.after = some final
  | initial, final, event, [], h => by
      have hv : final = event.after := (List.cons.inj (List.cons.inj h).2).1
      change some event.after = some final
      exact congrArg some hv.symm
  | initial, final, event, next :: rest, h => by
      exact batchOWorlds_last event.after final next rest (List.cons.inj h).2

private theorem batchOWorlds_accounting {W V : Type} (initial final : W)
    (trace : List (PowermodOutcomeEvent W V)) (hne : trace ≠ [])
    (h : BatchOWorlds initial final trace) : PowermodOutcomeWorlds initial final trace := by
  refine ⟨hne, ?_, ?_⟩
  · calc
      trace.map PowermodOutcomeEvent.before =
          (trace.map PowermodOutcomeEvent.before ++ [final]).take
            (trace.map PowermodOutcomeEvent.before).length :=
        (take_length_append_singleton _ _).symm
      _ = (initial :: trace.map PowermodOutcomeEvent.after).take
            (trace.map PowermodOutcomeEvent.before).length :=
        congrArg (List.take (trace.map PowermodOutcomeEvent.before).length) h
      _ = (initial :: trace.map PowermodOutcomeEvent.after).take trace.length := by
        rw [List.length_map]
  · cases trace with
    | nil => exact False.elim (hne rfl)
    | cons event rest => exact batchOWorlds_last initial final event rest h

private theorem batchOErrors_append {W V : Type}
    (left right : List (PowermodOutcomeEvent W V)) :
    powermodOutcomeErrors (left ++ right) =
      powermodOutcomeErrors left ++ powermodOutcomeErrors right := by
  exact List.filterMap_append

private def BatchOStable {W V : Type} (initial current : W)
    (trace : List (PowermodOutcomeEvent W V)) : Prop :=
  BatchOWorlds initial current trace ∧ powermodOutcomeErrors trace = []

private def BatchOLast {W V : Type} (name : String) (value : V)
    (trace : List (PowermodOutcomeEvent W V)) : Prop :=
  (powermodOutcomeValues trace).getLast? = some (name, value)

private def BatchOAllowed {W V : Type} (value : V)
    (trace : List (PowermodOutcomeEvent W V)) : Prop :=
  ∃ name, BatchOLast name value trace ∧
    name ∈ ["mod", "zero", "recursiveOther", "convert", "add"]

private def BatchOLocalError (error : JuliaLean.base.io.Error) : Prop :=
  error = .foreignError "TypeError" "" ∨
  error = .jl (.methodError "powermod") ∨
  error = .jl (.methodError "_powermod_mi_legal")

private def BatchOError {W V : Type} (initial final : W)
    (trace : List (PowermodOutcomeEvent W V)) (error : JuliaLean.base.io.Error) : Prop :=
  PowermodOutcomeWorlds initial final trace ∧
  ((powermodOutcomeErrors trace = [error] ∧
    ∃ last, trace.getLast? = some last ∧ last.outcome = .error error) ∨
   (powermodOutcomeErrors trace = [] ∧ BatchOLocalError error))

private def BatchOResult {W V A : Type} (initial : W)
    (post : A → List (PowermodOutcomeEvent W V) → Prop) :
    Option (Except (JuliaLean.base.io.Error × (W × List (PowermodOutcomeEvent W V)))
      (A × (W × List (PowermodOutcomeEvent W V)))) → Prop
  | none => True
  | some (.error (error, (final, trace))) => BatchOError initial final trace error
  | some (.ok (value, (final, trace))) =>
      BatchOStable initial final trace ∧ trace ≠ [] ∧ post value trace

private theorem batchOResult_bind {W V A B : Type} (initial current : W)
    (trace : List (PowermodOutcomeEvent W V))
    (action : JuliaLean.base.io.M (W × List (PowermodOutcomeEvent W V)) A)
    (next : A → JuliaLean.base.io.M (W × List (PowermodOutcomeEvent W V)) B)
    (middle : A → List (PowermodOutcomeEvent W V) → Prop)
    (post : B → List (PowermodOutcomeEvent W V) → Prop)
    (hfirst : BatchOResult initial middle (action (current, trace)))
    (hnext : ∀ value world events, BatchOStable initial world events → events ≠ [] →
      middle value events → BatchOResult initial post (next value (world, events))) :
    BatchOResult initial post ((action >>= next) (current, trace)) := by
  rw [io_bind]
  cases haction : action (current, trace) with
  | none => trivial
  | some result =>
      rw [haction] at hfirst
      cases result with
      | error pair => exact hfirst
      | ok pair =>
          rcases pair with ⟨value, world, events⟩
          exact hnext value world events hfirst.1 hfirst.2.1 hfirst.2.2

private theorem batchOResult_pure {W V A : Type} (initial current : W)
    (trace : List (PowermodOutcomeEvent W V))
    (post : A → List (PowermodOutcomeEvent W V) → Prop) (value : A)
    (hstable : BatchOStable initial current trace) (hne : trace ≠ []) (hp : post value trace) :
    BatchOResult initial post ((pure value : JuliaLean.base.io.M _ A) (current, trace)) :=
  ⟨hstable, hne, hp⟩

private theorem batchOResult_throw {W V A : Type} (initial current : W)
    (trace : List (PowermodOutcomeEvent W V))
    (post : A → List (PowermodOutcomeEvent W V) → Prop)
    (error : JuliaLean.base.io.Error)
    (hstable : BatchOStable initial current trace) (hne : trace ≠ [])
    (he : BatchOLocalError error) :
    BatchOResult initial post ((throw error : JuliaLean.base.io.M _ A) (current, trace)) :=
  ⟨batchOWorlds_accounting initial current trace hne hstable.1,
    Or.inr ⟨hstable.2, he⟩⟩

private theorem batchOResult_observe {W V A : Type} (initial current : W)
    (trace : List (PowermodOutcomeEvent W V)) (name : String) (view : A → Option V)
    (action : JuliaLean.base.io.M W A)
    (post : A → List (PowermodOutcomeEvent W V) → Prop)
    (hstable : BatchOStable initial current trace)
    (hp : ∀ value next, post value
      (trace ++ [⟨name, current, .ok (view value), next⟩])) :
    BatchOResult initial post
      (observePowermodOutcomeCall name view action (current, trace)) := by
  unfold observePowermodOutcomeCall
  rw [arrayCall_run]
  cases ha : action current with
  | none => trivial
  | some result =>
      cases result with
      | error pair =>
          rcases pair with ⟨error, next⟩
          refine ⟨batchOWorlds_accounting initial next _ (by simp)
            (batchOWorlds_append initial current next trace name (.error error) hstable.1),
            Or.inl ⟨?_, ⟨name, current, .error error, next⟩,
              by rw [List.getLast?_append]; rfl, rfl⟩⟩
          rw [batchOErrors_append, hstable.2]
          rfl
      | ok pair =>
          rcases pair with ⟨value, next⟩
          refine ⟨⟨batchOWorlds_append initial current next trace name (.ok (view value)) hstable.1,
            ?_⟩, by simp, hp value next⟩
          rw [batchOErrors_append, hstable.2]
          rfl

private theorem batchOResult_value {W V : Type} (initial current : W)
    (trace : List (PowermodOutcomeEvent W V)) (name : String)
    (action : JuliaLean.base.io.M W V)
    (hstable : BatchOStable initial current trace) :
    BatchOResult initial (fun value events => BatchOLast name value events)
      (observePowermodOutcomeCall name some action (current, trace)) := by
  apply batchOResult_observe initial current trace name some action _ hstable
  intro value next
  simp [BatchOLast, powermodOutcomeValues, List.filterMap_append]

private theorem batchOResult_predicate {W V A : Type} (initial current : W)
    (trace : List (PowermodOutcomeEvent W V)) (name : String)
    (action : JuliaLean.base.io.M W A)
    (hstable : BatchOStable initial current trace) :
    BatchOResult initial (fun _ events => powermodOutcomeValues events = powermodOutcomeValues trace)
      (observePowermodOutcomeCall name (fun _ => none) action (current, trace)) := by
  apply batchOResult_observe initial current trace name (fun _ => none) action _ hstable
  intro value next
  simp [powermodOutcomeValues, List.filterMap_append]

private theorem batchOResult_assert {W V Other : Type} (initial current : W)
    (trace : List (PowermodOutcomeEvent W V)) (value : Bool ⊕ Other)
    (hstable : BatchOStable initial current trace) (hne : trace ≠ []) :
    BatchOResult initial (fun _ events => powermodOutcomeValues events = powermodOutcomeValues trace)
      (gcdxAssertBool value (current, trace)) := by
  cases value with
  | inr other => exact batchOResult_throw initial current trace _ _ hstable hne (Or.inl rfl)
  | inl flag => exact batchOResult_pure initial current trace _ flag hstable hne rfl

private theorem batchOResult_forget {W V A : Type} (initial : W)
    (post : A → List (PowermodOutcomeEvent W V) → Prop)
    (result : Option (Except (JuliaLean.base.io.Error × (W × List (PowermodOutcomeEvent W V)))
      (A × (W × List (PowermodOutcomeEvent W V)))))
    (h : BatchOResult initial post result) :
    BatchOResult initial (fun _ _ => True) result := by
  cases result with
  | none => trivial
  | some result =>
      cases result with
      | error pair => exact h
      | ok pair => exact ⟨h.1, h.2.1, trivial⟩

private theorem batchOLast_transport {W V : Type} (name : String) (value : V)
    (left right : List (PowermodOutcomeEvent W V))
    (hl : BatchOLast name value left)
    (hv : powermodOutcomeValues right = powermodOutcomeValues left) :
    BatchOLast name value right := by
  unfold BatchOLast
  rw [hv]
  exact hl

private theorem batchOAllowed_nonempty {W V : Type} (value : V)
    (trace : List (PowermodOutcomeEvent W V)) (h : BatchOAllowed value trace) :
    trace ≠ [] := by
  intro he
  rcases h with ⟨name, hl, _⟩
  subst trace
  change none = some (name, value) at hl
  cases hl

private theorem batchOResult_test_bind {W V Other A : Type} (initial current : W)
    (trace : List (PowermodOutcomeEvent W V)) (name : String)
    (action : JuliaLean.base.io.M W (Bool ⊕ Other))
    (next : Bool → JuliaLean.base.io.M (W × List (PowermodOutcomeEvent W V)) A)
    (post : A → List (PowermodOutcomeEvent W V) → Prop)
    (hstable : BatchOStable initial current trace)
    (hnext : ∀ flag world events, BatchOStable initial world events → events ≠ [] →
      powermodOutcomeValues events = powermodOutcomeValues trace →
      BatchOResult initial post (next flag (world, events))) :
    BatchOResult initial post
      ((observePowermodOutcomeCall name (fun _ => none) action >>= fun value =>
        gcdxAssertBool value >>= next) (current, trace)) := by
  refine batchOResult_bind initial current trace _ _ _ _
    (batchOResult_predicate initial current trace name action hstable) ?_
  intro value world events hs hn hv
  refine batchOResult_bind initial world events _ _ _ _
    (batchOResult_assert initial world events value hs hn) ?_
  intro flag final out hs' hn' hv'
  exact hnext flag final out hs' hn' (hv'.trans hv)

private theorem batchOResult_value_bind {W V A : Type} (initial current : W)
    (trace : List (PowermodOutcomeEvent W V)) (name : String) (action : JuliaLean.base.io.M W V)
    (next : V → JuliaLean.base.io.M (W × List (PowermodOutcomeEvent W V)) A)
    (post : A → List (PowermodOutcomeEvent W V) → Prop)
    (stable : BatchOStable initial current trace)
    (advance : ∀ value world events, BatchOStable initial world events → events ≠ [] →
      BatchOLast name value events → BatchOResult initial post (next value (world, events))) :
    BatchOResult initial post ((observePowermodOutcomeCall name some action >>= next) (current, trace)) :=
  batchOResult_bind initial current trace _ _ _ _
    (batchOResult_value initial current trace name action stable) advance

local macro "batch_o_value " stable:ident value:ident world:ident trace:ident
    nextStable:ident nonempty:ident origin:ident : tactic => `(tactic|
  (refine batchOResult_value_bind _ _ _ _ _ _ _ $stable ?_
   intro $value $world $trace $nextStable $nonempty $origin))

local macro "batch_o_test " stable:ident flag:ident world:ident trace:ident
    nextStable:ident nonempty:ident values:ident : tactic => `(tactic|
  (refine batchOResult_test_bind _ _ _ _ _ _ _ $stable ?_
   intro $flag $world $trace $nextStable $nonempty $values))

private def BatchOState {W V Ty : Type} (state : PowermodState V Ty)
    (trace : List (PowermodOutcomeEvent W V)) : Prop :=
  match state with
  | .returned result _ => BatchOAllowed result trace
  | _ => True

private def BatchOStepPost {W V Ty : Type}
    (out : Sum V (PowermodState V Ty)) (trace : List (PowermodOutcomeEvent W V)) : Prop :=
  match out with
  | .inl value => BatchOAllowed value trace
  | .inr state => BatchOState state trace

private theorem batchOAssign {W V Ty Other : Type} (ops : PowermodOps W V Ty Other)
    (initial current : W) (trace : List (PowermodOutcomeEvent W V)) (T : Ty) (value : V)
    (hstable : BatchOStable initial current trace) :
    BatchOResult initial (fun result events => BatchOLast "convert" result events)
      (powermodAssignTyped (observePowermodOutcomeOps ops) T value (current, trace)) := by
  unfold powermodAssignTyped
  batch_o_value hstable converted w1 tr1 hs1 hn1 hv1
  cases hi : ops.isInstance converted T with
  | false =>
      simp only [observePowermodOutcomeOps, hi, Bool.false_eq_true, ite_false]
      exact batchOResult_throw _ _ _ _ _ hs1 hn1 (Or.inl rfl)
  | true =>
      simp only [observePowermodOutcomeOps, hi, ite_true]
      exact batchOResult_pure _ _ _ _ _ hs1 hn1 hv1

private theorem batchORecursive {W V Ty Other : Type} (ops : PowermodOps W V Ty Other)
    (initial current : W) (trace : List (PowermodOutcomeEvent W V))
    (x p m : V) (stack : List (PowermodHalfFrame V Ty))
    (hstable : BatchOStable initial current trace) (hne : trace ≠ []) :
    BatchOResult initial BatchOStepPost
      (powermodEnterRecursive (observePowermodOutcomeOps ops) x p m stack (current, trace)) := by
  unfold powermodEnterRecursive
  cases hd : ops.recursiveDispatch x p m with
  | generic =>
      simp only [observePowermodOutcomeOps, hd]
      exact batchOResult_pure _ _ _ _ _ hstable hne trivial
  | noMethod =>
      simp only [observePowermodOutcomeOps, hd]
      exact batchOResult_throw _ _ _ _ _ hstable hne (Or.inr (Or.inl rfl))
  | custom method =>
      simp only [observePowermodOutcomeOps, hd]
      batch_o_value hstable value w1 tr1 hs1 hn1 hv1
      exact batchOResult_pure _ _ _ _ _ hs1 hn1
        ⟨"recursiveOther", hv1, by simp⟩

private theorem batchOLegal {W V Ty Other : Type} (ops : PowermodOps W V Ty Other)
    (initial current : W) (trace : List (PowermodOutcomeEvent W V)) (mm : V)
    (hstable : BatchOStable initial current trace) (hne : trace ≠ []) :
    BatchOResult initial (fun _ _ => True)
      (powermodMILegalSelected (observePowermodOutcomeOps ops).legal mm (current, trace)) := by
  unfold powermodMILegalSelected
  cases hd : ops.legal.select mm with
  | integer =>
      simp only [observePowermodOutcomeOps, hd]
      exact batchOResult_pure _ _ _ _ _ hstable hne trivial
  | noMethod =>
      simp only [observePowermodOutcomeOps, hd]
      exact batchOResult_throw _ _ _ _ _ hstable hne (Or.inr (Or.inr rfl))
  | custom method =>
      simp only [observePowermodOutcomeOps, hd]
      exact batchOResult_forget _ _ _
        (batchOResult_predicate _ _ _ _ _ hstable)
  | unsigned =>
      simp only [observePowermodOutcomeOps, hd]
      unfold powermodMILegalUnsigned
      batch_o_test hstable hasMaximum w1 tr1 hs1 hn1 hv1
      cases hasMaximum with
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          exact batchOResult_pure _ _ _ _ _ hs1 hn1 trivial
      | true =>
          simp only [ite_true]
          batch_o_value hs1 upper w2 tr2 hs2 hn2 hv2
          batch_o_value hs2 size w3 tr3 hs3 hn3 hv3
          batch_o_value hs3 shift w4 tr4 hs4 hn4 hv4
          batch_o_value hs4 bound w5 tr5 hs5 hn5 hv5
          exact batchOResult_forget _ _ _
            (batchOResult_predicate _ _ _ _ _ hs5)

private theorem batchOProduct {W V Ty Other : Type} (ops : PowermodOps W V Ty Other)
    (initial current : W) (trace : List (PowermodOutcomeEvent W V))
    (left right mm : V) (inverse : Option V)
    (hstable : BatchOStable initial current trace) :
    BatchOResult initial (fun _ _ => True)
      (batchPowermodProduct (observePowermodOutcomeOps ops) inverse left right mm (current, trace)) := by
  unfold batchPowermodProduct
  cases inverse with
  | some mis =>
      batch_o_value hstable product w1 tr1 hs1 hn1 hv1
      exact batchOResult_forget _ _ _ (batchOResult_value _ _ _ _ _ hs1)
  | none =>
      batch_o_value hstable product w1 tr1 hs1 hn1 hv1
      batch_o_value hs1 residue w2 tr2 hs2 hn2 hv2
      exact batchOResult_forget _ _ _ (batchOResult_value _ _ _ _ _ hs2)

private theorem batchOStep {W V Ty Other : Type} (ops : PowermodOps W V Ty Other)
    (initial current : W) (trace : List (PowermodOutcomeEvent W V))
    (state : PowermodState V Ty)
    (hstable : BatchOStable initial current trace) (horigin : BatchOState state trace) :
    BatchOResult initial BatchOStepPost
      (batchPowermodStep (observePowermodOutcomeOps ops) state (current, trace)) := by
  cases state with
  | call x p m T stack =>
      unfold batchPowermodStep
      batch_o_test hstable isZero w1 tr1 hs1 hn1 hv1
      cases isZero with
      | true =>
          simp only [ite_true]
          batch_o_value hs1 one w2 tr2 hs2 hn2 hv2
          batch_o_value hs2 result w3 tr3 hs3 hn3 hv3
          exact batchOResult_pure _ _ _ _ _ hs3 hn3
            ⟨"mod", hv3, by simp⟩
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          batch_o_test hs1 negative w2 tr2 hs2 hn2 hv2
          cases negative with
          | true =>
              simp only [ite_true]
              batch_o_value hs2 negp w3 tr3 hs3 hn3 hv3
              batch_o_test hs3 selfNegative w4 tr4 hs4 hn4 hv4
              cases selfNegative with
              | true =>
                  simp only [ite_true]
                  batch_o_value hs4 inverse w5 tr5 hs5 hn5 hv5
                  batch_o_value hs5 half w6 tr6 hs6 hn6 hv6
                  batch_o_value hs6 exponent w7 tr7 hs7 hn7 hv7
                  exact batchORecursive ops initial w7 tr7 _ _ _ _ hs7 hn7
              | false =>
                  simp only [Bool.false_eq_true, ite_false]
                  batch_o_value hs4 inverse w5 tr5 hs5 hn5 hv5
                  batch_o_value hs5 exponent w6 tr6 hs6 hn6 hv6
                  exact batchORecursive ops initial w6 tr6 _ _ _ _ hs6 hn6
          | false =>
              simp only [Bool.false_eq_true, ite_false]
              batch_o_test hs2 isOne w3 tr3 hs3 hn3 hv3
              cases isOne with
              | true =>
                  simp only [ite_true, batchPowermodPure_bind]
                  batch_o_value hs3 result w4 tr4 hs4 hn4 hv4
                  exact batchOResult_pure _ _ _ _ _ hs4 hn4
                    ⟨"zero", hv4, by simp⟩
              | false =>
                simp only [Bool.false_eq_true, ite_false]
                batch_o_test hs3 unit w3 tr3 hs3 hn3 hv3
                cases unit with
                | true =>
                    simp only [ite_true]
                    batch_o_value hs3 result w4 tr4 hs4 hn4 hv4
                    exact batchOResult_pure _ _ _ _ _ hs4 hn4
                      ⟨"zero", hv4, by simp⟩
                | false =>
                    simp only [Bool.false_eq_true, ite_false]
                    batch_o_value hs3 mm w4 tr4 hs4 hn4 hv4
                    batch_o_value hs4 rr w5 tr5 hs5 hn5 hv5
                    batch_o_value hs5 initialValue w6 tr6 hs6 hn6 hv6
                    batch_o_value hs6 bb w7 tr7 hs7 hn7 hv7
                    refine batchOResult_bind _ _ _ _ _ (fun _ _ => True) _
                      (batchOLegal ops initial w7 tr7 mm hs7 hn7) ?_
                    intro legal w8 tr8 hs8 hn8 hv8
                    refine batchOResult_bind _ _ _ _ _ _ _
                      (batchOResult_assert _ _ _ legal hs8 hn8) ?_
                    intro legalFlag w9 tr9 hs9 hn9 hv9
                    simp only [← batchPowermodBind_assoc, ← batchPowermodBind_ite]
                    refine batchOResult_bind _ _ _ _ _ (fun _ _ => True) _ ?_ ?_
                    · cases legalFlag with
                      | false =>
                          simp only [Bool.false_eq_true, ite_false]
                          exact batchOResult_pure _ _ _ _ _ hs9 hn9 trivial
                      | true =>
                          simp only [ite_true, batchPowermodBind_assoc]
                          batch_o_value hs9 size w10 tr10 hs10 hn10 hv10
                          batch_o_value hs10 threshold w11 tr11 hs11 hn11 hv11
                          refine batchOResult_bind _ _ _ _ _ _ _
                            (batchOResult_predicate _ _ _ _ _ hs11) ?_
                          intro value world events stable nonempty _
                          exact batchOResult_forget _ _ _
                            (batchOResult_assert _ _ _ value stable nonempty)
                    · intro optimized w8 tr8 hs8 hn8 hv8
                      simp only [batchPowermodBind_assoc]
                      batch_o_test hs8 baseZero w9 tr9 hs9 hn9 hv9
                      cases baseZero with
                      | true =>
                          simp only [ite_true]
                          batch_o_value hs9 result w10 tr10 hs10 hn10 hv10
                          exact batchOResult_pure _ _ _ _ _ hs10 hn10 trivial
                      | false =>
                          simp only [Bool.false_eq_true, ite_false]
                          cases optimized with
                          | false =>
                              simp only [Bool.false_eq_true, ite_false]
                              exact batchOResult_pure _ _ _ _ _ hs9 hn9 trivial
                          | true =>
                              simp only [ite_true]
                              batch_o_value hs9 inverse w10 tr10 hs10 hn10 hv10
                              exact batchOResult_pure _ _ _ _ _ hs10 hn10 trivial
  | returned result stack =>
      unfold batchPowermodStep
      cases stack with
      | nil =>
          exact batchOResult_pure _ _ _ _ _ hstable
            (batchOAllowed_nonempty result trace horigin) horigin
      | cons frame rest =>
          batch_o_value hstable square w1 tr1 hs1 hn1 hv1
          batch_o_value hs1 residue w2 tr2 hs2 hn2 hv2
          refine batchOResult_bind _ _ _ _ _ _ _
            (batchOAssign ops initial w2 tr2 frame.modulusType residue hs2) ?_
          intro r w3 tr3 hs3 hn3 hv3
          batch_o_test hs3 odd w4 tr4 hs4 hn4 hv4
          simp only [← batchPowermodBind_assoc, ← batchPowermodBind_ite]
          refine batchOResult_bind _ _ _ _ _
            (fun result events => BatchOLast "convert" result events) _ ?_ ?_
          · cases odd with
            | false =>
                simp only [Bool.false_eq_true, ite_false]
                exact batchOResult_pure _ _ _ _ _ hs4 hn4
                  (batchOLast_transport _ _ _ _ hv3 hv4)
            | true =>
                simp only [ite_true, batchPowermodBind_assoc]
                try simp only [batchPowermodPure_bind]
                batch_o_value hs4 product w5 tr5 hs5 hn5 hv5
                batch_o_value hs5 residue w6 tr6 hs6 hn6 hv6
                exact batchOAssign ops initial w6 tr6 _ residue hs6
          · intro value w4 tr4 hs4 hn4 hv4
            exact batchOResult_pure _ _ _ _ _ hs4 hn4
              ⟨"convert", hv4, by simp⟩
  | loop p mm rr bb m T inverse stack =>
      unfold batchPowermodStep
      batch_o_value hstable mask w1 tr1 hs1 hn1 hv1
      batch_o_test hs1 odd w2 tr2 hs2 hn2 hv2
      cases hInv : inverse <;>
        simp only [← batchPowermodBind_assoc, ← batchPowermodBind_ite]
      all_goals
        refine batchOResult_bind _ _ _ _ _ (fun _ _ => True) _ ?_ ?_
        · cases odd with
          | false =>
              simp only [Bool.false_eq_true, ite_false]
              exact batchOResult_pure _ _ _ _ _ hs2 hn2 trivial
          | true =>
              simp only [ite_true]
              have product := batchOProduct ops initial w2 tr2 rr bb mm inverse hs2
              simpa only [hInv, batchPowermodProduct, ← batchPowermodBind_assoc] using product
        · intro product w2 tr2 hs2 hn2 hv2
          batch_o_value hs2 exponent w3 tr3 hs3 hn3 hv3
          simp only [batchPowermodBind_assoc]
          batch_o_test hs3 isDone w4 tr4 hs4 hn4 hv4
          cases isDone with
          | true =>
              simp only [ite_true]
              exact batchOResult_pure _ _ _ _ _ hs4 hn4 trivial
          | false =>
              simp only [Bool.false_eq_true, ite_false]
              simp only [← batchPowermodBind_assoc]
              have square := batchOProduct ops initial w4 tr4 bb bb mm inverse hs4
              refine batchOResult_bind _ _ _ _ _ (fun _ _ => True) _ ?_ ?_
              · simpa only [hInv, batchPowermodProduct, ← batchPowermodBind_assoc] using square
              · intro square w5 tr5 hs5 hn5 hv5
                exact batchOResult_pure _ _ _ _ _ hs5 hn5 trivial
  | finish rr m T stack =>
      unfold batchPowermodStep
      batch_o_value hstable result w1 tr1 hs1 hn1 hv1
      refine batchOResult_bind _ _ _ _ _ _ _
        (batchOAssign ops initial w1 tr1 T result hs1) ?_
      intro r w2 tr2 hs2 hn2 hv2
      batch_o_test hs2 zero w3 tr3 hs3 hn3 hv3
      cases zero with
      | true =>
          simp only [ite_true, batchPowermodPure_bind]
          exact batchOResult_pure _ _ _ _ _ hs3 hn3
            ⟨"convert", batchOLast_transport _ _ _ _ hv2 hv3, by simp⟩
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          batch_o_test hs3 positive w4 tr4 hs4 hn4 hv4
          cases positive with
          | true =>
              simp only [ite_true, batchPowermodPure_bind]
              exact batchOResult_pure _ _ _ _ _ hs4 hn4
                ⟨"convert", batchOLast_transport _ _ _ _ hv2 (hv4.trans hv3), by simp⟩
          | false =>
              simp only [Bool.false_eq_true, ite_false]
              batch_o_value hs4 value w5 tr5 hs5 hn5 hv5
              exact batchOResult_pure _ _ _ _ _ hs5 hn5
                ⟨"add", hv5, by simp⟩

private theorem batchPowermodWhole_accounting : PowermodWholeOutcomeProvenance := by
  intro W V Ty Other ops x p m world
  let step := batchPowermodStep (observePowermodOutcomeOps ops)
  let Inv : PowermodState V Ty → (W × List (PowermodOutcomeEvent W V)) → Prop :=
    fun state current => BatchOStable world current.1 current.2 ∧ BatchOState state current.2
  let Post : Except
      (JuliaLean.base.io.Error × (W × List (PowermodOutcomeEvent W V)))
      (V × (W × List (PowermodOutcomeEvent W V))) → Prop :=
    fun out => BatchOResult world BatchOAllowed (some out)
  have hstep : ∀ state current, Inv state current →
      match step state current with
      | none => True
      | some (.error ew) => Post (.error ew)
      | some (.ok (.inl value, next)) => Post (.ok (value, next))
      | some (.ok (.inr state, next)) => Inv state next := by
    intro state current hinv
    rcases current with ⟨current, trace⟩
    have hs := batchOStep ops world current trace state hinv.1 hinv.2
    change BatchOResult world BatchOStepPost (step state (current, trace)) at hs
    cases hr : step state (current, trace) with
    | none => trivial
    | some out =>
        simp only [hr, BatchOResult] at hs
        cases out with
        | error pair => exact hs
        | ok pair =>
            rcases pair with ⟨result, next, events⟩
            cases result with
            | inl value => exact hs
            | inr state => exact ⟨hs.1, hs.2.2⟩
  have hstart : Inv (.call x p m (ops.typeOf m) []) (world, []) :=
    ⟨⟨rfl, rfl⟩, trivial⟩
  change match JuliaLean.base.io.whileLoop step
      (.call x p m (ops.typeOf m) []) (world, []) with
    | none => True
    | some (.ok (value, (final, trace))) =>
        PowermodOutcomeWorlds world final trace ∧ powermodOutcomeErrors trace = [] ∧
        ∃ producer, (powermodOutcomeValues trace).getLast? = some (producer, value) ∧
          producer ∈ ["mod", "zero", "recursiveOther", "convert", "add"]
    | some (.error (error, (final, trace))) =>
        PowermodOutcomeWorlds world final trace ∧
        ((powermodOutcomeErrors trace = [error] ∧
          ∃ last, trace.getLast? = some last ∧ last.outcome = .error error) ∨
         (powermodOutcomeErrors trace = [] ∧
          (error = .foreignError "TypeError" "" ∨
           error = .jl (.methodError "powermod") ∨
           error = .jl (.methodError "_powermod_mi_legal"))))
  cases hr : JuliaLean.base.io.whileLoop step
      (.call x p m (ops.typeOf m) []) (world, []) with
  | none => trivial
  | some out =>
      have matched := ioWhileLoop_invariant step Inv Post
      have hp := matched (by
        intro s w hi
        have h := hstep s w hi
        cases he : step s w with
        | none => trivial
        | some r =>
            rw [he] at h
            rcases r with ew | ⟨a, w'⟩
            · exact h
            · cases a <;> exact h)
        (.call x p m (ops.typeOf m) []) (world, []) out hr hstart
      cases out with
      | error pair => exact hp
      | ok pair =>
          rcases pair with ⟨value, final, trace⟩
          exact ⟨batchOWorlds_accounting world final trace hp.2.1 hp.1.1,
            hp.1.2, hp.2.2⟩

theorem PowermodWholeOutcomeProvenance_proven : PowermodWholeOutcomeProvenance :=
  batchPowermodWhole_accounting

end JuliaLean.Proofs.base.intfuncs.Models2Group16
