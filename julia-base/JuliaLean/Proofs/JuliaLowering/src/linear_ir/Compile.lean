import JuliaLean.Proofs.JuliaLowering.src.linear_ir.Stacks

/-! The induction over `compile` for the statement in `Stacks.lean`. -/

namespace JuliaLean.Proofs.JuliaLowering.src.linear_ir

open JuliaLean.JuliaLowering.linear_ir

/-! ### The whole function -/

def Frame.pushTarget (F : Frame) (l : Lab) (t : JumpTarget) : Frame :=
  { F with targets := (l, t) :: F.targets, labels := l :: F.labels }
def Frame.pushTargetOnly (F : Frame) (l : Lab) (t : JumpTarget) : Frame :=
  { F with targets := (l, t) :: F.targets }

theorem Open.pushTarget {F : Frame} (h : Open F) {l : Lab} {t : JumpTarget}
    (h1 : t.handlerTokenStack = F.handlers) (h2 : t.catchTokenStack = F.catches) :
    Open (F.pushTarget l t) :=
  ⟨fun a ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨h1 ▸ List.prefix_refl _, h2 ▸ List.prefix_refl _⟩
    · exact h.1 a ha, h.2⟩

section
variable {F : Frame}

theorem pushTarget_moves {s₀ : St} (h : frame s₀ = F) (l : Lab) (e : Nat) (r : Option Nat) :
    Moves F (F.pushTarget l ⟨e, F.handlers, F.catches, r⟩)
    (modify fun s => { s with
      breakTargets := (l, ⟨e, s.handlerTokenStack, s.catchTokenStack, r⟩) :: s₀.breakTargets
      breakLabelStack := l :: s.breakLabelStack }) :=
  Moves.modify fun s hs => by
    subst hs
    simp only [frame, Frame.mk.injEq] at h
    simp [frame, Frame.pushTarget, h]

theorem popLabel_moves (l : Lab) (t : JumpTarget) :
    Moves (F.pushTarget l t) (F.pushTargetOnly l t)
    (modify fun s => { s with breakLabelStack := s.breakLabelStack.tail }) :=
  Moves.modify fun s hs => by
    simp only [frame, Frame.pushTarget, Frame.pushTargetOnly, Frame.mk.injEq] at hs ⊢
    simp [hs]

theorem popTarget_moves {s₀ : St} (h : frame s₀ = F) (l : Lab) (t : JumpTarget) :
    Moves (F.pushTargetOnly l t) F (modify fun s => { s with breakTargets := s₀.breakTargets }) :=
  Moves.modify fun s hs => by
    subst h
    simp only [frame, Frame.pushTargetOnly, Frame.mk.injEq] at hs ⊢
    simp [hs]
end

/-- The part of `moves1` without case splits. -/
macro "moves0" : tactic => `(tactic| first
  | take_have
  | with_reducible exact Moves.pure _
  | with_reducible exact Moves.throw (by simp [jumpError])
  | with_reducible exact Moves.bind_throw (by simp [jumpError])
  | with_reducible refine Moves.get_bind fun s hs => ?_
  | with_reducible refine Moves.bind (Moves.pure _) fun _ => ?_)

macro "opened" : tactic => `(tactic| first
  | assumption
  | (refine Open.pushTarget ?_ rfl rfl; assumption))

theorem cond_moves {n : Nat} (ih : ∀ F, Open F → ∀ e v t, Moves F F (compile n e v t)) {F : Frame}
    (hF : Open F) (m : Nat) (e : Ex) (l : Nat) :
    Moves F F (compileConditional (fun v e => compile n e v false) m e l) :=
  compileConditional_moves (fun _ _ => ih _ hF _ _ _) _ _ _

theorem set_same {F : Frame} {s t : St} (hs : frame s = F) (h : frame t = frame s) :
    Moves F F (set t : M PUnit) := Moves.set (h.trans hs)

macro "all_step" ih:ident : tactic => `(tactic| repeat (first
  | intro_all
  | moves0
  | with_reducible exact $ih _ (by opened) _ _ _
  | with_reducible exact emit_moves _ _
  | with_reducible exact emitReturn_moves (by opened) _
  | with_reducible exact compileTry_moves $ih (by opened) _ _ _ _ (by simp) _ _
  | with_reducible refine Moves.bind (Moves.forIn (fun _ _ => ?_) _) fun _ => ?_
  | with_reducible refine Moves.bind (makeLabel_moves _) fun _ => ?_
  | with_reducible refine Moves.bind (emitLabel_moves _) fun _ => ?_
  | with_reducible refine Moves.bind (newLocalBinding_moves _) fun _ => ?_
  | with_reducible refine Moves.bind (Moves.map (newLocalBinding_moves _)) fun _ => ?_
  | with_reducible refine Moves.bind (ssavar_moves _) fun _ => ?_
  | with_reducible refine Moves.bind (emit_moves _ _) fun _ => ?_
  | with_reducible refine Moves.bind (isSsa_moves _ _) fun _ => ?_
  | with_reducible refine Moves.bind (emitAssignment_moves _ _ _) fun _ => ?_
  | with_reducible refine Moves.bind (emitSimpleAssignment_moves _ _ _) fun _ => ?_
  | with_reducible refine Moves.bind (emitAssignTmp_moves _ _) fun _ => ?_
  | with_reducible refine Moves.bind (flattenEx_moves _ _ _ _) fun _ => ?_
  | with_reducible refine Moves.bind (emitReturn_moves (by opened) _) fun _ => ?_
  | with_reducible refine Moves.bind (emitBreak_moves (by opened) (fun _ => $ih _ (by opened) _ _ _) _ _) fun _ => ?_
  | with_reducible refine Moves.bind (compileArgs_moves (fun _ => $ih _ (by opened) _ _ _) _) fun _ => ?_
  | with_reducible refine Moves.bind (compileConditionTerm_moves (fun _ => $ih _ (by opened) _ _ _) _) fun _ => ?_
  | with_reducible refine Moves.bind (cond_moves $ih (by opened) _ _ _) fun _ => ?_
  | with_reducible refine Moves.bind ($ih _ (by opened) _ _ _) (fun _ => ?_)
  | with_reducible refine Moves.bind (pushTarget_moves (by assumption) _ _ _) fun _ => ?_
  | with_reducible refine Moves.bind (popLabel_moves _ _) fun _ => ?_
  | with_reducible refine Moves.bind (popTarget_moves (by assumption) _ _) fun _ => ?_
  | with_reducible refine Moves.bind (Moves.modify (by intro s hs; rw [← hs]; rfl)) fun _ => ?_
  | ((with_reducible refine Moves.bind (set_same ‹frame _ = _› ?_) fun _ => ?_); rfl)
  | split))

set_option maxHeartbeats 4000000 in
theorem symbolicblock_moves {n : Nat} (ih : ∀ F, Open F → ∀ e v t, Moves F F (compile n e v t))
    {F : Frame} (hF : Open F) (l : Lab) (cs : List Ex) (v t : Bool) :
    Moves F F (compile (n + 1) (.mk (.symbolicblock l) cs) v t) := by
  unfold compile
  dsimp only [Ex.head, Ex.children]
  match cs with
  | [body] =>
    cases v <;> cases t <;>
      simp only [Bool.or_true, Bool.or_false, reduceIte, Bool.false_eq_true, pure_bind, bind_map_left]
        <;> all_step ih
  | [] | _ :: _ :: _ => exact Moves.throw (by simp [jumpError])

set_option maxHeartbeats 4000000 in
theorem compile_moves_succ {n : Nat} (ih : ∀ F, Open F → ∀ e v t, Moves F F (compile n e v t))
    {F : Frame} (hF : Open F) (k : K) (cs : List Ex) (v t : Bool) :
    Moves F F (compile (n + 1) (.mk k cs) v t) := by
  cases k
  case symbolicblock => exact symbolicblock_moves ih hF _ _ _ _
  case newvar =>
    rcases cs with _ | ⟨⟨a, _⟩, _ | ⟨_, _⟩⟩ <;> try cases a
    all_goals unfold compile; dsimp only [Ex.head, Ex.children]; all_step ih
  -- The other heads whose case looks at the children.
  case assign | ret | removable | ite | trycatchelse | tryfinally | while_ | doWhile =>
    rcases cs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;>
      unfold compile <;> dsimp only [Ex.head, Ex.children] <;> all_step ih
  all_goals unfold compile; dsimp only [Ex.head, Ex.children]; all_step ih

/-- `compile` puts the handler stack, the catch stack, the `break` targets and the open `finally`
blocks back, and gives neither of the two jump errors. -/
theorem compile_moves : ∀ (n : Nat) (F : Frame), Open F → ∀ e v t, Moves F F (compile n e v t)
  | 0, _, _, e, v, t => by unfold compile; exact Moves.throw (by simp [jumpError])
  | n + 1, _, hF, .mk k cs, v, t => compile_moves_succ (compile_moves n) hF k cs v t

end JuliaLean.Proofs.JuliaLowering.src.linear_ir
