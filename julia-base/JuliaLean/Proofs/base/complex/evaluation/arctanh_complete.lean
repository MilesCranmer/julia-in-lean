import JuliaLean.Proofs.base.complex.evaluation.arccosh_arctanh
import Lean.Elab.Tactic

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex.Models2Group9

open JuliaLean JuliaLean.base.complex JuliaLean.base.complex.Models2Group9

private theorem atanhWordOfAny {E Ref A Tag V S : Type}
    (outcome : Except (Error E) V) (history : List (ArcTanhReceipt E Ref A Tag V S))
    (found : ArcTanhWords.any (fun word =>
      (history.map (fun receipt => ArcTanhLabel receipt.call)).isPrefixOf word &&
      (match outcome with | .ok _ => history.length == word.length | .error _ => true)) = true) :
    ArcTanhWordAudit outcome history := by
  obtain ⟨word, member, hw⟩ := List.any_eq_true.mp found
  obtain ⟨hprefix, hlength⟩ := Bool.and_eq_true_iff.mp hw
  have hp := List.isPrefixOf_iff_prefix.mp hprefix
  refine ⟨word, member, by simpa only [List.length_map] using hp.length_le,
    by simpa only [List.length_map] using List.prefix_iff_eq_take.mp hp, ?_⟩
  cases outcome with
  | ok value => intro _ _; exact eq_of_beq hlength
  | error error => simp

private theorem atanhPureRun {E Ref V S A : Type}
    (value : A) (heap : FieldHeap Ref V) (state : S) :
    (pure value : FieldM E Ref V S A).run heap state = some ((.ok value, heap), state) := rfl

private theorem atanhConditionBindRun {E Ref A Tag V S B : Type}
    (ops : ArcTanhOps (FieldM E Ref V S) A Tag V) (value : V)
    (next : Bool → FieldM E Ref V (S × List (ArcTanhReceipt E Ref A Tag V S)) B)
    (heap : FieldHeap Ref V) (state : S) (history : List (ArcTanhReceipt E Ref A Tag V S)) :
    (arcTanhCondition (E := E) (ArcTanhObservedOps ops) value >>= next).run heap (state, history) =
      match ops.boolValue value with
      | none => some ((.error (.typeError "if"), heap), (state, history))
      | some false => (next false).run heap (state, history)
      | some true => (next true).run heap (state, history) := by
  rw [nov21ArcTanhConditionBindRun]
  cases ops.boolValue value with
  | none => rfl
  | some truth => cases truth <;> rfl

private theorem atanhSelectedRun {E Ref A Tag V S : Type}
    (ops : ArcTanhOps (FieldM E Ref V S) A Tag V) (call : ArcTanhCall A Tag V)
    (heap : FieldHeap Ref V) (state : S) (history : List (ArcTanhReceipt E Ref A Tag V S)) :
    ((ArcTanhObservedOps ops).selected call).run heap (state, history) =
      match (ops.selected call).run heap state with
      | none => none
      | some ((.error error, afterHeap), afterState) =>
          some ((.error error, afterHeap),
            (afterState, history ++ [⟨call, .error error, heap, afterHeap, state, afterState⟩]))
      | some ((.ok value, afterHeap), afterState) =>
          some ((.ok value, afterHeap),
            (afterState, history ++ [⟨call, .ok value, heap, afterHeap, state, afterState⟩])) := by
  rw [nov21ArcTanhCallRun]
  cases (ops.selected call).run heap state with
  | none => rfl
  | some result =>
      obtain ⟨⟨outcome, afterHeap⟩, afterState⟩ := result
      cases outcome <;> rfl

open Lean Elab Tactic in
elab "atanh_step" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta
  let .app _ observed := target | throwError "Expected an atanh audit"
  let run := observed.consumeMData.headBeta
  let head := run.getAppFn'
  if head.isConstOf ``Option.some || head.isConstOf ``Option.none then
    throwError "The atanh execution is complete"
  unless head.isConstOf ``ExceptT.run do
    return ← evalTactic (← `(tactic| split))
  let .app (.app (.app _ action) _) _ := run | throwError "Expected an atanh action and state"
  let action := action.consumeMData.headBeta
  let step : TSyntax `tactic ← match action.getAppFn' with
    | .const ``Bind.bind _ =>
        let .app (.app _ first) _ := action | throwError "Expected an atanh bind"
        match first.consumeMData.headBeta.getAppFn' with
        | .const ``Bind.bind _ => `(tactic| rewrite [nov21FieldBindAssocRun])
        | .const ``Pure.pure _ => `(tactic| rewrite [nov21FieldPureBindRun])
        | .const ``ArcTanhOps.selected _ => `(tactic|
            (rewrite [nov21ArcTanhCallBindRun]; split <;> (rename_i hcall; clear hcall)))
        | .const ``arcTanhCondition _ => `(tactic|
            (rewrite [atanhConditionBindRun]; split <;>
              try simp only [eq_self, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false]))
        | .const ``getfieldFixed _ => `(tactic| (rewrite [acoshFieldResultBind]; split))
        | .const ``ite _ => `(tactic|
            (rewrite [arcFieldIteBindRun]; split <;> try contradiction))
        | .const ``Functor.map _ => `(tactic| rewrite [map_eq_pure_bind])
        | _ => `(tactic| split)
    | .const ``Pure.pure _ => `(tactic| rewrite [atanhPureRun])
    | .const ``ArcTanhOps.selected _ => `(tactic|
        (rewrite [atanhSelectedRun]; split <;> (rename_i hcall; clear hcall)))
    | .const ``ite _ => `(tactic|
        (rewrite [nov21FieldIteRun]; split <;> try contradiction))
    | .const ``Functor.map _ => `(tactic| rewrite [map_eq_pure_bind])
    | _ => `(tactic| split)
  evalTactic step

local macro "atanh_steps" : tactic => `(tactic|
  (unfold arcTanhComplex
   dsimp only [destructureTwo]
   repeat' atanh_step))

private def atanhWordCheck {E Ref A Tag V S : Type}
    (observed : Option ((Except (Error E) V × FieldHeap Ref V) ×
      (S × List (ArcTanhReceipt E Ref A Tag V S)))) : Prop :=
  match observed with
  | none => True
  | some ((outcome, _), (_, history)) => ArcTanhWordAudit outcome history

local macro "finish_atanh_word" : tactic => `(tactic|
  (dsimp only [atanhWordCheck] <;>
   (refine atanhWordOfAny _ _ ?_
    simp only [List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      List.length_cons, List.length_nil, ArcTanhLabel] <;> rfl)))

private theorem atanhErrorFromLast {E Ref A Tag V S : Type}
    (decode : V → Option Bool) (error : Error E)
    (history : List (ArcTanhReceipt E Ref A Tag V S)) (hne : history ≠ [])
    (hprior : ∀ receipt ∈ history.dropLast, ArcTanhFailure receipt = none)
    (hlast : ArcTanhFailure (history.getLast hne) = some error ∨
      (ArcTanhFailure (history.getLast hne) = none ∧
        ArcTanhLocalError decode error (history.getLast hne))) :
    ∃ earlier last, history = earlier ++ [last] ∧
      (∀ receipt ∈ earlier, ArcTanhFailure receipt = none) ∧
      (ArcTanhFailure last = some error ∨
        (ArcTanhFailure last = none ∧ ArcTanhLocalError decode error last)) :=
  ⟨history.dropLast, history.getLast hne, (List.dropLast_concat_getLast hne).symm, hprior, hlast⟩

private theorem atanhMuladdAudit {E Ref A Tag V S : Type}
    (history : List (ArcTanhReceipt E Ref A Tag V S))
    (h : ∀ (index : Nat) (receipt : ArcTanhReceipt E Ref A Tag V S),
      history[index]? = some receipt → ∀ first second ysq, receipt.call = .muladd first second ysq →
        2 ≤ index ∧ ∃ left right x,
          history[index - 2]? = some left ∧ history[index - 1]? = some right ∧
          left.call = .subtractIntLeft (JInt.lit .i64 1) x ∧
          right.call = .subtractIntLeft (JInt.lit .i64 1) x ∧
          left.outcome = .ok first ∧ right.outcome = .ok second) :
    ∀ (index : Nat) (receipt : ArcTanhReceipt E Ref A Tag V S) first second ysq,
      history[index]? = some receipt → receipt.call = .muladd first second ysq →
        2 ≤ index ∧ ∃ left right x,
          history[index - 2]? = some left ∧ history[index - 1]? = some right ∧
          left.call = .subtractIntLeft (JInt.lit .i64 1) x ∧
          right.call = .subtractIntLeft (JInt.lit .i64 1) x ∧
          left.outcome = .ok first ∧ right.outcome = .ok second :=
  fun i receipt first second ysq hi hc => h i receipt hi first second ysq hc

private def atanhArgumentAudit {E Ref A Tag V S : Type}
    (view : V → FieldDescriptor Ref V) (tag : Tag) (original : Complex A)
    (observed : Option ((Except (Error E) V × FieldHeap Ref V) ×
      (S × List (ArcTanhReceipt E Ref A Tag V S)))) : Prop :=
  match observed with
  | none => True
  | some (_, (_, history)) =>
      ArcTanhOpening tag original history ∧ ArcTanhIterationAudit view history ∧
      ArcTanhCoordinates view history ∧ ArcTanhLiteralAndOldAy history ∧ ArcTanhNormalDataflow history

local macro "atanh_stored" : tactic => `(tactic|
  (repeat' first
    | rfl
    | assumption
    | (apply acoshFieldResultStored; assumption)
    | apply And.intro
    | apply Exists.intro))

local macro "finish_atanh_arguments" : tactic => `(tactic|
  (dsimp only [atanhArgumentAudit] <;> first
   | (simp only [List.nil_append, List.cons_append]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [ArcTanhOpening, ArcTanhCallAt, ArcTanhValueAt]
      · simp [ArcTanhIterationAudit, arcIndexCons, arcIndexNil, ArcTanhLabel] <;> atanh_stored
      · simp [ArcTanhCoordinates, ArcTanhLabel] <;> atanh_stored
      · constructor
        · simp [arcIndexCons, arcIndexNil, ArcTanhValueAt, ArcTanhLabel,
            ArcTanhLiteralAndOldAy]
        · simp [ArcTanhLiteralAndOldAy, ArcTanhValueAt] <;>
            (intro receipt value h; subst receipt; simp)
      · refine ⟨?_, ?_, ?_, ?_⟩
        · simp [ArcTanhValueAt, ArcTanhLabel]
        · simp [ArcTanhValueAt, ArcTanhLabel]
        · apply atanhMuladdAudit
          simp [arcIndexCons, arcIndexNil]
        · simp [ArcTanhValueAt, ArcTanhLabel])))

private def atanhResultAudit {E Ref A Tag V S : Type}
    (decode : V → Option Bool) (heap : FieldHeap Ref V) (state : S)
    (observed : Option ((Except (Error E) V × FieldHeap Ref V) ×
      (S × List (ArcTanhReceipt E Ref A Tag V S)))) : Prop :=
  match observed with
  | none => True
  | some ((outcome, finalHeap), (finalState, history)) =>
      ArcTanhStateChain heap finalHeap state finalState history ∧
      match outcome with
      | .ok value =>
          (∀ receipt ∈ history, ArcTanhFailure receipt = none) ∧
          ∃ last, history.getLast? = some last ∧
            ArcTanhLabel last.call ∈ ["construct", "multiply"] ∧ last.outcome = .ok value
      | .error error =>
          ∃ earlier last, history = earlier ++ [last] ∧
            (∀ receipt ∈ earlier, ArcTanhFailure receipt = none) ∧
            (ArcTanhFailure last = some error ∨
              (ArcTanhFailure last = none ∧ ArcTanhLocalError decode error last))

local macro "finish_atanh_result" : tactic => `(tactic|
  (dsimp only [atanhResultAudit] <;> first
   | (simp only [List.nil_append, List.cons_append]
      constructor
      · simp [ArcTanhStateChain]
      · first
        | (refine And.intro ?_ ?_
           · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
               ArcTanhFailure, eq_self, true_and]
           · exact ⟨_, rfl, by simp [ArcTanhLabel], rfl⟩)
        | (refine atanhErrorFromLast _ _ _ ?_ ?_ ?_
           · exact List.cons_ne_nil _ _
           · simp only [List.dropLast_cons_cons, List.dropLast_singleton, List.forall_mem_cons,
               List.not_mem_nil, false_implies, implies_true, ArcTanhFailure, eq_self, true_and]
           · first
             | exact Or.inl rfl
             | (refine Or.inr ⟨rfl, ?_⟩
                simp [ArcTanhLocalError, ArcTanhLabel, *] <;>
                  exact acoshFieldResultError _ _ _ _ _ (by assumption))))))

private def atanhAudit {E Ref A Tag V S : Type}
    (view : V → FieldDescriptor Ref V) (decode : V → Option Bool)
    (tag : Tag) (original : Complex A) (heap : FieldHeap Ref V) (state : S)
    (observed : Option ((Except (Error E) V × FieldHeap Ref V) ×
      (S × List (ArcTanhReceipt E Ref A Tag V S)))) : Prop :=
  atanhWordCheck observed ∧ atanhArgumentAudit view tag original observed ∧
    atanhResultAudit decode heap state observed

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 20000000 in
private theorem atanhAudit_correct {E Ref A Tag V S : Type}
    (ops : ArcTanhOps (FieldM E Ref V S) A Tag V)
    (view : V → FieldDescriptor Ref V) (tag : Tag) (original : Complex A)
    (heap : FieldHeap Ref V) (state : S) :
    atanhAudit view ops.boolValue tag original heap state
      ((arcTanhComplex (E := E) view (ArcTanhObservedOps ops) tag original).run heap (state, [])) := by
  atanh_steps
  all_goals
    refine ⟨?_, ?_, ?_⟩
    · finish_atanh_word
    · finish_atanh_arguments
    · finish_atanh_result

private theorem atanhConditionTotal {E Ref A Tag V S : Type}
    (ops : ArcTanhOps (FieldM E Ref V S) A Tag V) (value : V) :
    LogTotal (arcTanhCondition (E := E) ops value) := by
  intro heap state
  unfold arcTanhCondition
  cases ops.boolValue value <;> exact ⟨_, rfl⟩

private theorem atanhTotal {E Ref A Tag V State : Type}
    (ops : ArcTanhOps (FieldM E Ref V State) A Tag V)
    (view : V → FieldDescriptor Ref V) (tag : Tag) (original : Complex A)
    (h : ∀ call, LogTotal (ops.selected call)) :
    LogTotal (arcTanhComplex (E := E) view ops tag original) := by
  unfold arcTanhComplex
  dsimp only [destructureTwo]
  repeat' first
  | apply atanhConditionTotal
  | apply acoshNativeTotal
  | apply acoshPureTotal
  | exact h _
  | apply acoshBindTotal
  | split
  | intro

theorem ArcTanhCompleteEffectsReasonable_proven : ArcTanhCompleteEffectsReasonable := by
  intro E Ref A Tag V S ops view tag original heap state
  constructor
  · have ha := atanhAudit_correct ops view tag original heap state
    cases he : (arcTanhComplex (E := E) view (ArcTanhObservedOps ops) tag original).run heap (state, []) with
    | none => exact True.intro
    | some result =>
        obtain ⟨⟨outcome, finalHeap⟩, finalState, history⟩ := result
        rw [he] at ha
        obtain ⟨hw, hargs, hr⟩ := ha
        exact ⟨hr.1, hw, hargs.1, hargs.2.1, hargs.2.2.1, hargs.2.2.2.1, hargs.2.2.2.2, hr.2⟩
  · intro hnone htotal
    have ht (call : ArcTanhCall A Tag V) : LogTotal ((ArcTanhObservedOps ops).selected call) := by
      intro h world
      obtain ⟨state, history⟩ := world
      obtain ⟨⟨⟨outcome, afterHeap⟩, afterState⟩, he⟩ := htotal call h state
      rw [nov21ArcTanhCallRun, he]
      exact ⟨_, rfl⟩
    obtain ⟨result, hrun⟩ := atanhTotal (ArcTanhObservedOps ops) view tag original ht heap (state, [])
    rw [hnone] at hrun
    cases hrun

theorem ArcTanhCompleteEffects_proven : ArcTanhCompleteEffects :=
  ArcTanhCompleteEffectsReasonable_proven

end JuliaLean.Proofs.base.complex.Models2Group9
