import Lean
import JuliaLean.JuliaLowering.src.linear_ir

/-!
`compile` puts the handler stacks back, and `break`, `continue` and `return` can always leave.

`Moves F G m` says that `m` takes a context with the nesting `F` to one with the nesting `G`, or
fails with an error that is not one of the two jump errors. The proof follows `compile`.
-/

namespace JuliaLean.Proofs.JuliaLowering.src.linear_ir

open JuliaLean.JuliaLowering.linear_ir

/-- The part of the context that describes the open blocks. -/
structure Frame where
  handlers : List Nat
  catches : List Nat
  targets : List (Lab × JumpTarget)
  labels : List Lab
  finals : List JumpTarget
  deriving Repr

def frame (s : St) : Frame :=
  ⟨s.handlerTokenStack, s.catchTokenStack, s.breakTargets, s.breakLabelStack,
    s.finallyHandlers.map (·.target)⟩

/-- `attempt to jump into try block` and `attempt to jump into catch block`. -/
def jumpError (e : LErr) : Prop := e = .jumpIntoTry ∨ e = .jumpIntoCatch

/-- Every target that a `break` or a `finally` can jump to is in a block that is still open. -/
def Open (F : Frame) : Prop :=
  (∀ t ∈ F.targets, t.2.handlerTokenStack <+: F.handlers ∧ t.2.catchTokenStack <+: F.catches) ∧
  (∀ t ∈ F.finals, t.handlerTokenStack <+: F.handlers ∧ t.catchTokenStack <+: F.catches)

def Moves (F G : Frame) {α : Type} (m : M α) : Prop :=
  ∀ s, frame s = F → match m s with
    | .ok (_, s') => frame s' = G
    | .error e => ¬ jumpError e

namespace Moves

variable {F G H : Frame} {α β : Type}

theorem pure (a : α) : Moves F F (Pure.pure a : M α) := fun _ h => h

theorem bind {m : M α} {f : α → M β} (hm : Moves F G m) (hf : ∀ a, Moves G H (f a)) :
    Moves F H (m >>= f) := by
  intro s hs
  have h := hm s hs
  show match (StateT.bind m f) s with | .ok (_, s') => frame s' = H | .error e => ¬ jumpError e
  unfold StateT.bind
  cases hm' : m s with
  | error e => simp only [hm'] at h; simpa [Bind.bind, Except.bind] using h
  | ok r => obtain ⟨a, s'⟩ := r; simp only [hm'] at h; exact hf a s' h

theorem throw {e : LErr} (h : ¬ jumpError e) : Moves F G (MonadExcept.throw e : M α) := fun _ _ => h

theorem get_bind {f : St → M β} (hf : ∀ s, frame s = F → Moves F G (f s)) :
    Moves F G (get >>= f) := fun s hs => hf s hs s hs

theorem set {t : St} (h : frame t = G) : Moves F G (MonadStateOf.set t : M PUnit) := fun _ _ => h

theorem modify {f : St → St} (h : ∀ s, frame s = F → frame (f s) = G) :
    Moves F G (_root_.modify f : M PUnit) := fun s hs => h s hs

theorem map {f : α → β} {m : M α} (hm : Moves F G m) : Moves F G (f <$> m) := by
  have := bind hm (fun a => pure (f a) : ∀ a, Moves G G (Pure.pure (f a)))
  simpa using this

theorem mapM {f : α → M β} (hf : ∀ a, Moves F F (f a)) : ∀ l : List α, Moves F F (l.mapM f)
  | [] => by simpa using pure (F := F) ([] : List β)
  | a :: l => by
    rw [List.mapM_cons]
    exact bind (hf a) fun b => bind (mapM hf l) fun bs => pure _

theorem allM {f : α → M Bool} (hf : ∀ a, Moves F F (f a)) : ∀ l : List α, Moves F F (l.allM f)
  | [] => by simpa [List.allM] using pure (F := F) true
  | a :: l => by
    unfold List.allM
    refine bind (hf a) fun b => ?_
    cases b
    · exact pure _
    · exact allM hf l

theorem forIn {f : α → PUnit → M (ForInStep PUnit)} (hf : ∀ a u, Moves F F (f a u)) :
    ∀ (l : List α), Moves F F (ForIn.forIn l PUnit.unit f)
  | [] => by simpa using pure (F := F) PUnit.unit
  | a :: l => by
    rw [List.forIn_cons]
    refine bind (hf a _) fun r => ?_
    cases r
    · exact pure _
    · exact forIn hf l

/-- A join point: `jp` is the rest of the program after a branch. -/
theorem jp {γ : Type} {body : (γ → M α) → M β} {f : γ → M α}
    (hb : ∀ k : γ → M α, (∀ a, Moves G H (k a)) → Moves F H (body k))
    (hf : ∀ a, Moves G H (f a)) : Moves F H (body f) := hb f hf

theorem ite {c : Prop} [Decidable c] {a b : M α} (ha : c → Moves F G a) (hb : ¬c → Moves F G b) :
    Moves F G (if c then a else b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem bind_throw {e : LErr} {f : α → M β} (h : ¬ jumpError e) :
    Moves F G (MonadExcept.throw e >>= f) := fun _ _ => h

theorem done {a : α} (h : F = G) : Moves F G (Pure.pure a : M α) := h ▸ pure a

end Moves

open Lean Meta Elab Tactic in
def takeHave (frame? : Option Term) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOf ``Moves do throwError "no program"
  let .letE n ty v b _ := t.appArg!.consumeMData | throwError "no have"
  let isJp ← forallTelescope ty fun xs r => do
    return xs.size == 1 && (r.isAppOf ``M || r.isAppOf ``StateT)
  if isJp then
    let lem ← mkConstWithFreshMVarLevels ``Moves.jp
    let (ms, _, concl) ← forallMetaTelescope (← inferType lem)
    -- F G H α β γ body f hb hf
    let e := mkAppN lem ms
    unless ← isDefEq ms[6]! (.lam n ty b .default) do throwError "body"
    unless ← isDefEq ms[7]! v do throwError "value"
    unless ← isDefEq concl.headBeta t do throwError "goal"
    let frame ← match frame? with
      | some f => elabTerm f none
      | none => pure t.getAppArgs[0]!
    unless ← isDefEq ms[1]! frame do throwError "frame"
    g.assign e
    let hb := ms[8]!.mvarId!; let hf := ms[9]!.mvarId!
    let tb ← instantiateMVars (← hb.getType)
    let hb ← hb.change (← Core.betaReduce tb)
    let tf ← instantiateMVars (← hf.getType)
    let hf ← hf.change (← Core.betaReduce tf)
    replaceMainGoal [hb, hf]
  else
    let g ← g.change (mkApp t.appFn! (b.instantiate1 v))
    replaceMainGoal [g]

/-- Take the `have` at the start of the program. A join point becomes a `Moves.jp` step, whose
second goal is the rest of the program. `at G` gives the nesting where the rest starts; without it,
that is the nesting now. Any other value is put in place. -/
elab "take_have" : tactic => takeHave none
elab "take_have" &" at " f:term : tactic => takeHave (some f)

open Lean Meta Elab Tactic in
/-- `intro` for a goal that is written as a `∀`. `Moves` itself is not unfolded. -/
elab "intro_all" : tactic => withMainContext do
  let g ← getMainGoal
  unless (← instantiateMVars (← g.getType)).consumeMData.isForall do throwError "no forall"
  let (_, g) ← g.intro1
  replaceMainGoal [g]

/-- Close goals about `Moves` by following the program. -/
macro "moves1" : tactic => `(tactic| first
  | take_have
  | with_reducible exact Moves.pure _
  | with_reducible exact Moves.throw (by simp [jumpError])
  | with_reducible exact Moves.bind_throw (by simp [jumpError])
  | with_reducible refine Moves.get_bind fun s hs => ?_
  | with_reducible refine Moves.bind (Moves.pure _) fun _ => ?_
  | with_reducible refine Moves.map ?_
  | split)

theorem getBinding_moves (F : Frame) (id : Nat) : Moves F F (getBinding id) := by
  unfold getBinding; repeat moves1

theorem ssavar_moves (F : Frame) : Moves F F ssavar := by
  unfold ssavar
  exact Moves.get_bind fun s hs => Moves.bind (Moves.set (by rw [← hs]; rfl)) fun _ => Moves.pure _

theorem newLocalBinding_moves (F : Frame) : Moves F F newLocalBinding := by
  unfold newLocalBinding
  exact Moves.get_bind fun s hs => Moves.bind (Moves.set (by rw [← hs]; rfl)) fun _ => Moves.pure _

theorem makeLabel_moves (F : Frame) : Moves F F makeLabel := by
  unfold makeLabel
  exact Moves.get_bind fun s hs => Moves.bind (Moves.set (by rw [← hs]; rfl)) fun _ => Moves.pure _

theorem emit_moves (F : Frame) (e : Ex) : Moves F F (emit e) :=
  Moves.modify fun s hs => by rw [← hs]; rfl

macro "moves" : tactic => `(tactic| repeat (first
  | moves1
  | with_reducible exact getBinding_moves _ _
  | with_reducible exact ssavar_moves _
  | with_reducible exact newLocalBinding_moves _
  | with_reducible exact makeLabel_moves _
  | with_reducible exact emit_moves _ _
  | assumption
  | with_reducible refine Moves.bind (getBinding_moves _ _) fun _ => ?_
  | with_reducible refine Moves.bind (ssavar_moves _) fun _ => ?_
  | with_reducible refine Moves.bind (newLocalBinding_moves _) fun _ => ?_
  | with_reducible refine Moves.bind (makeLabel_moves _) fun _ => ?_
  | with_reducible refine Moves.bind (emit_moves _ _) fun _ => ?_
  | with_reducible refine Moves.bind (Moves.map ?_) fun _ => ?_))

theorem isSsa_moves (F : Frame) (e : Ex) : Moves F F (isSsa e) := by unfold isSsa; moves
theorem isSimpleAtom_moves (F : Frame) (e : Ex) : Moves F F (isSimpleAtom e) := by
  unfold isSimpleAtom; split <;> first | exact isSsa_moves _ _ | exact Moves.pure _
theorem isValidIrArgument_moves (F : Frame) (e : Ex) : Moves F F (isValidIrArgument e) := by
  unfold isValidIrArgument
  refine Moves.bind (isSimpleAtom_moves _ _) fun _ => ?_
  moves
theorem isValidBodyIrArgument_moves (F : Frame) (e : Ex) : Moves F F (isValidBodyIrArgument e) := by
  unfold isValidBodyIrArgument
  refine Moves.bind (isValidIrArgument_moves _ _) fun _ => ?_
  moves
theorem isSimpleArg_moves (F : Frame) (e : Ex) : Moves F F (isSimpleArg e) := by
  unfold isSimpleArg
  refine Moves.bind (isSimpleAtom_moves _ _) fun _ => ?_
  moves
theorem isSingleAssignVar_moves (F : Frame) (e : Ex) : Moves F F (isSingleAssignVar e) := by
  unfold isSingleAssignVar; moves
theorem isConstReadArg_moves (F : Frame) (e : Ex) : Moves F F (isConstReadArg e) := by
  unfold isConstReadArg
  split
  · moves
  · moves
  · refine Moves.bind (isSimpleAtom_moves _ _) fun _ => ?_
    split
    · moves
    · exact isSingleAssignVar_moves _ _
theorem isValidIrRvalue_moves (F : Frame) (l : Nat) (e : Ex) : Moves F F (isValidIrRvalue l e) := by
  unfold isValidIrRvalue
  refine Moves.bind (getBinding_moves _ _) fun _ => ?_
  split
  · moves
  · refine Moves.bind (isValidIrArgument_moves _ _) fun _ => ?_
    moves
theorem emitAssignTmp_moves (F : Frame) (e : Ex) : Moves F F (emitAssignTmp e) := by
  unfold emitAssignTmp; moves
theorem emitSimpleAssignment_moves (F : Frame) (l : Nat) (e : Ex) :
    Moves F F (emitSimpleAssignment l e) := by
  unfold emitSimpleAssignment; moves
theorem emitAssignment_moves (F : Frame) (l : Nat) (e : Option Ex) :
    Moves F F (emitAssignment l e) := by
  unfold emitAssignment
  split
  · refine Moves.bind (isValidIrRvalue_moves _ _ _) fun _ => ?_
    split
    · exact emitSimpleAssignment_moves _ _ _
    · exact Moves.bind (emitAssignTmp_moves _ _) fun _ => emitSimpleAssignment_moves _ _ _
  · exact emitSimpleAssignment_moves _ _ _
theorem emitLabel_moves (F : Frame) : Moves F F emitLabel := by unfold emitLabel; moves

mutual
theorem codeTriviallyEffectFree_moves (F : Frame) : ∀ e, Moves F F (codeTriviallyEffectFree e)
  | .mk k cs => by
    unfold codeTriviallyEffectFree
    split
    · exact codesTriviallyEffectFree_moves F cs
    all_goals moves
theorem codesTriviallyEffectFree_moves (F : Frame) : ∀ es, Moves F F (codesTriviallyEffectFree es)
  | [] => by unfold codesTriviallyEffectFree; moves
  | e :: es => by
    unfold codesTriviallyEffectFree
    refine Moves.bind (codeTriviallyEffectFree_moves F e) fun _ => ?_
    split
    · exact codesTriviallyEffectFree_moves F es
    · moves
end

mutual
theorem findAssignedSsavars_moves (F : Frame) : ∀ e m, Moves F F (findAssignedSsavars e m)
  | .mk k cs, m => by
    unfold findAssignedSsavars
    take_have <;> intro k
    rotate_left
    · exact findAssignedSsavarsL_moves F cs k
    intro hk
    split
    · refine Moves.bind (getBinding_moves _ _) fun _ => ?_
      split
      · exact Moves.bind (ssavar_moves _) fun _ => Moves.bind (Moves.pure _) fun _ => hk _
      · exact Moves.bind (Moves.pure _) fun _ => hk _
    · exact Moves.bind (Moves.pure _) fun _ => hk _
theorem findAssignedSsavarsL_moves (F : Frame) : ∀ es m, Moves F F (findAssignedSsavarsL es m)
  | [], m => by unfold findAssignedSsavarsL; moves
  | e :: es, m => by
    unfold findAssignedSsavarsL
    exact Moves.bind (findAssignedSsavars_moves F e m) fun _ => findAssignedSsavarsL_moves F es _
end

theorem renumberAssignedSsavalues_moves (F : Frame) (e : Ex) :
    Moves F F (renumberAssignedSsavalues e) := by
  unfold renumberAssignedSsavalues
  exact Moves.bind (findAssignedSsavars_moves F e []) fun _ => Moves.pure _

theorem flattenEx_moves (F : Frame) (k : K) : ∀ n es, Moves F F (flattenEx k n es)
  | 0, es => by unfold flattenEx; moves
  | n + 1, [] => by unfold flattenEx; moves
  | n + 1, e :: es => by
    unfold flattenEx
    take_have <;> intro j
    rotate_left
    · exact Moves.bind (flattenEx_moves F k n es) fun _ => Moves.pure _
    intro hk
    split
    · exact Moves.bind (flattenEx_moves F _ n _) fun _ => hk _
    · exact Moves.bind (Moves.pure _) fun _ => hk _

section
variable {F : Frame} {c : Ex → M (Option Ex)} (hc : ∀ e, Moves F F (c e))
include hc

theorem compileArgs_moves (args : List Ex) : Moves F F (compileArgs c args) := by
  unfold compileArgs
  refine Moves.bind (Moves.allM (isSimpleArg_moves F) _) fun _ => Moves.mapM (fun a => ?_) _
  refine Moves.bind (hc a) fun r => ?_
  split
  · moves
  · refine Moves.bind (isConstReadArg_moves _ _) fun _ => ?_
    refine Moves.bind (isValidBodyIrArgument_moves _ _) fun _ => ?_
    split
    · moves
    · exact emitAssignTmp_moves _ _

theorem compileConditionTerm_moves (e : Ex) : Moves F F (compileConditionTerm c e) := by
  unfold compileConditionTerm
  refine Moves.bind (hc e) fun r => ?_
  split
  · moves
  · refine Moves.bind (isValidBodyIrArgument_moves _ _) fun _ => ?_
    split
    · moves
    · exact Moves.map (emitAssignTmp_moves _ _)
end

theorem compileConditional_moves {F : Frame} {c : Bool → Ex → M (Option Ex)}
    (hc : ∀ b e, Moves F F (c b e)) : ∀ n e l, Moves F F (compileConditional c n e l)
  | 0, e, l => by unfold compileConditional; moves
  | n + 1, e, l => by
    have ih := compileConditional_moves hc n
    unfold compileConditional
    take_have
    · intro k hk
      split
      · refine Moves.bind (Moves.forIn (fun e _ => ?_) _) fun _ => Moves.bind (Moves.pure _) fun _ => hk _
        exact Moves.bind (hc _ _) fun _ => Moves.pure _
      · exact Moves.bind (Moves.pure _) fun _ => hk _
    · intro test
      split
      · refine Moves.bind (makeLabel_moves _) fun _ => ?_
        take_have
        refine Moves.bind (Moves.forIn (fun e _ => ?_) _) fun _ => ?_
        · refine Moves.bind (makeLabel_moves _) fun _ => Moves.bind (ih _ _) fun _ => ?_
          exact Moves.bind (emit_moves _ _) fun _ => Moves.bind (emit_moves _ _) fun _ => Moves.pure _
        · take_have <;> intro k
          rotate_left
          · exact emit_moves _ _
          intro hk
          split
          · exact Moves.bind (ih _ _) fun _ => hk _
          · exact Moves.bind (emit_moves _ _) fun _ => hk _
      · refine Moves.bind (Moves.forIn (fun e _ => ?_) _) fun _ => Moves.pure _
        exact Moves.bind (ih _ _) fun _ => Moves.pure _
      · refine Moves.bind (compileConditionTerm_moves (hc true) _) fun _ => ?_
        split
        · moves
        · exact emit_moves _ _

/-! ### Jumps -/

theorem jumpOk_of_prefix {src dest : List Nat} (h : dest <+: src) : jumpOk src dest = true := by
  obtain ⟨t, rfl⟩ := h
  unfold jumpOk
  cases dest with
  | nil => simp
  | cons a l =>
    have h : l.length < (a :: l).length := by simp
    have : ((a :: l) ++ t)[l.length]? = (a :: l)[l.length]? := List.getElem?_append_left h
    simp only [List.length_cons, Nat.add_sub_cancel, this]
    simp

theorem compilePopException_moves {F : Frame} {src dest : List Nat} (h : dest <+: src) :
    Moves F F (compilePopException src dest) := by
  unfold compilePopException
  simp only [jumpOk_of_prefix h, ite_true]
  moves

theorem compileLeaveHandler_moves {F : Frame} {src dest : List Nat} (h : dest <+: src) :
    Moves F F (compileLeaveHandler src dest) := by
  unfold compileLeaveHandler
  simp only [jumpOk_of_prefix h, ite_true]
  moves

theorem emitPopException_moves {F : Frame} {dest : List Nat} (h : dest <+: F.catches) :
    Moves F F (emitPopException dest) := by
  unfold emitPopException
  refine Moves.get_bind fun s hs => ?_
  subst hs
  refine Moves.bind (compilePopException_moves h) fun _ => ?_
  moves

theorem emitLeaveHandler_moves {F : Frame} {dest : List Nat} (h : dest <+: F.handlers) :
    Moves F F (emitLeaveHandler dest) := by
  unfold emitLeaveHandler
  refine Moves.get_bind fun s hs => ?_
  subst hs
  refine Moves.bind (compileLeaveHandler_moves h) fun _ => ?_
  moves

theorem enterFinallyBlock_moves {F : Frame} (hF : Open F) (a : ExitAction) :
    Moves F F (enterFinallyBlock a) := by
  unfold enterFinallyBlock
  refine Moves.get_bind fun s hs => ?_
  subst hs
  split
  · moves
  · rename_i h hs' heq
    have hmem : h.target ∈ (frame s).finals := by simp [frame, heq]
    obtain ⟨h1, h2⟩ := hF.2 _ hmem
    take_have
    refine Moves.bind (Moves.set (G := frame s) (by simp [frame, heq])) fun _ => ?_
    refine Moves.bind (emit_moves _ _) fun _ => ?_
    refine Moves.bind (emitPopException_moves h2) fun _ => ?_
    refine Moves.bind (emitLeaveHandler_moves ((List.dropLast_prefix _).trans h1)) fun _ => ?_
    exact emit_moves _ _

theorem actuallyReturn_moves (F : Frame) (e : Ex) : Moves F F (actuallyReturn e) := by
  unfold actuallyReturn
  refine Moves.get_bind fun s hs => ?_
  take_have
  · intro k hk
    split
    · exact Moves.bind (isValidIrArgument_moves _ _) fun _ => hk _
    · exact Moves.bind (isSimpleAtom_moves _ _) fun _ => hk _
  · intro b
    take_have <;> intro k
    rotate_left
    · exact Moves.bind (emitPopException_moves (List.nil_prefix)) fun _ => emit_moves _ _
    intro hk
    split
    · exact Moves.bind (Moves.pure _) fun _ => hk _
    · exact Moves.bind (emitAssignTmp_moves _ _) fun _ => hk _

theorem emitReturn_moves {F : Frame} (hF : Open F) (e : Option Ex) : Moves F F (emitReturn e) := by
  unfold emitReturn
  split
  · moves
  · refine Moves.get_bind fun s hs => ?_
    split
    · exact actuallyReturn_moves _ _
    · refine Moves.bind (isSimpleAtom_moves _ _) fun _ => ?_
      refine Moves.bind (isSsa_moves _ _) fun _ => ?_
      take_have <;> intro k
      · intro hk
        split
        · exact Moves.bind (Moves.pure _) fun _ => hk _
        · split
          · exact Moves.bind (newLocalBinding_moves _) fun _ => Moves.bind (emit_moves _ _) fun _ =>
              Moves.bind (Moves.pure _) fun _ => hk _
          · exact Moves.bind (emitAssignTmp_moves _ _) fun _ => hk _
      · split
        · exact enterFinallyBlock_moves hF _
        · exact Moves.bind (emit_moves _ _) fun _ => actuallyReturn_moves _ _

theorem emitBreak_moves {F : Frame} (hF : Open F) {c : Ex → M (Option Ex)}
    (hc : ∀ e, Moves F F (c e)) (l : Lab) (v : Option Ex) : Moves F F (emitBreak c l v) := by
  unfold emitBreak
  refine Moves.get_bind fun s hs => ?_
  split
  · rename_i target htarget
    have ht : target.handlerTokenStack <+: F.handlers ∧ target.catchTokenStack <+: F.catches := by
      subst hs
      have hmem : (l, target) ∈ s.breakTargets := by
        revert htarget
        generalize s.breakTargets = ts
        induction ts with
        | nil => simp
        | cons a ts ih =>
          obtain ⟨l', t'⟩ := a
          intro h
          rw [List.lookup_cons] at h
          split at h
          · rename_i heq
            simp only [beq_iff_eq] at heq
            simp_all
          · exact List.mem_cons_of_mem _ (ih h)
      exact hF.1 _ hmem
    take_have
    · intro k hk
      split
      · moves
      · exact hk _
    · intro _
      take_have
      · intro k hk
        split
        · moves
        · exact hk _
      · intro _
        take_have
        · intro k hk
          split
          · split
            · refine Moves.bind (hc _) fun _ => Moves.bind (emitAssignment_moves _ _ _) fun _ => hk _
            · moves
          · exact hk _
        · intro _
          refine Moves.get_bind fun s hs => ?_
          take_have
          refine Moves.ite (fun _ => enterFinallyBlock_moves hF _) fun _ => ?_
          · refine Moves.bind (emitPopException_moves ht.2) fun _ => ?_
            refine Moves.bind (emitLeaveHandler_moves ht.1) fun _ => emit_moves _ _
  · refine Moves.throw ?_
    split <;> simp [jumpError]

/-! ### `try` -/

def Frame.pushHandler (F : Frame) (t : Nat) : Frame := { F with handlers := F.handlers ++ [t] }
def Frame.pushCatch (F : Frame) (t : Nat) : Frame := { F with catches := F.catches ++ [t] }
def Frame.pushFinal (F : Frame) (t : JumpTarget) : Frame := { F with finals := t :: F.finals }

theorem Open.pushHandler {F : Frame} (h : Open F) (t : Nat) : Open (F.pushHandler t) :=
  ⟨fun a ha => ⟨(h.1 a ha).1.trans (List.prefix_append _ _), (h.1 a ha).2⟩,
    fun a ha => ⟨(h.2 a ha).1.trans (List.prefix_append _ _), (h.2 a ha).2⟩⟩

theorem Open.pushCatch {F : Frame} (h : Open F) (t : Nat) : Open (F.pushCatch t) :=
  ⟨fun a ha => ⟨(h.1 a ha).1, (h.1 a ha).2.trans (List.prefix_append _ _)⟩,
    fun a ha => ⟨(h.2 a ha).1, (h.2 a ha).2.trans (List.prefix_append _ _)⟩⟩

theorem Open.pushFinal {F : Frame} (h : Open F) {t : JumpTarget}
    (h1 : t.handlerTokenStack = F.handlers) (h2 : t.catchTokenStack = F.catches) :
    Open (F.pushFinal t) :=
  ⟨h.1, fun a ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨h1 ▸ List.prefix_refl _, h2 ▸ List.prefix_refl _⟩
    · exact h.2 a ha⟩

section
variable {F : Frame}

theorem pushHandler_moves (t : Nat) : Moves F (F.pushHandler t)
    (modify fun s => { s with handlerTokenStack := s.handlerTokenStack ++ [t] }) :=
  Moves.modify fun s hs => by rw [← hs]; rfl

theorem popHandler_moves (t : Nat) : Moves (F.pushHandler t) F
    (modify fun s => { s with handlerTokenStack := s.handlerTokenStack.dropLast }) :=
  Moves.modify fun s hs => by
    simp only [frame, Frame.pushHandler, Frame.mk.injEq] at hs ⊢
    simp [hs]

theorem popHandlerFinal_moves (t : Nat) (j : JumpTarget) :
    Moves ((F.pushHandler t).pushFinal j) (F.pushFinal j)
    (modify fun s => { s with handlerTokenStack := s.handlerTokenStack.dropLast }) :=
  Moves.modify fun s hs => by
    simp only [frame, Frame.pushHandler, Frame.pushFinal, Frame.mk.injEq] at hs ⊢
    simp [hs]

theorem pushCatch_moves (t : Nat) : Moves F (F.pushCatch t)
    (modify fun s => { s with catchTokenStack := s.catchTokenStack ++ [t] }) :=
  Moves.modify fun s hs => by rw [← hs]; rfl

theorem popCatch_moves (t : Nat) : Moves (F.pushCatch t) F
    (modify fun s => { s with catchTokenStack := s.catchTokenStack.dropLast }) :=
  Moves.modify fun s hs => by
    simp only [frame, Frame.pushCatch, Frame.mk.injEq] at hs ⊢
    simp [hs]

theorem pushFinal_moves (tag : Nat) (l : Nat) : Moves F
    (F.pushFinal ⟨l, F.handlers, F.catches, none⟩)
    (modify fun s => { s with finallyHandlers :=
      ⟨tag, ⟨l, s.handlerTokenStack, s.catchTokenStack, none⟩, []⟩ :: s.finallyHandlers }) :=
  Moves.modify fun s hs => by rw [← hs]; rfl
end

/-- Close goals about code that contains other blocks. The context must have `hF : Open F` and the
fact `hc` about the function that compiles the parts. -/
macro "step" hF:term:max hc:term:max : tactic => `(tactic| repeat (first
  | intro_all
  | moves1
  | with_reducible exact $hc _ $hF _ _ _
  | with_reducible exact emitReturn_moves $hF _
  | with_reducible exact emitBreak_moves $hF (fun e => $hc _ $hF e _ _) _ _
  | with_reducible exact emitAssignment_moves _ _ _
  | with_reducible exact emitSimpleAssignment_moves _ _ _
  | with_reducible exact ssavar_moves _
  | with_reducible exact newLocalBinding_moves _
  | with_reducible exact makeLabel_moves _
  | with_reducible exact emitLabel_moves _
  | with_reducible exact emit_moves _ _
  | with_reducible exact emitAssignTmp_moves _ _
  | with_reducible exact getBinding_moves _ _
  | with_reducible exact isSsa_moves _ _
  | with_reducible exact renumberAssignedSsavalues_moves _ _
  | with_reducible apply_assumption
  | with_reducible refine Moves.bind (F := _) (G := by assumption) ?_ ?_))

theorem exits_moves {F : Frame} (hF : Open F) {c : Ex → Bool → Bool → M (Option Ex)}
    (hc : ∀ e v t, Moves F F (c e v t)) (tp : Bool) (h : FinallyHandler) :
    ∀ l, Moves F F (compileTry.exits c tp h l)
  | [] => by unfold compileTry.exits; moves
  | a :: rest => by
    have ih := exits_moves hF hc tp h rest
    have hc' : ∀ G, Open G → ∀ e v t, G = F → Moves G G (c e v t) := fun _ _ e v t h => h ▸ hc e v t
    unfold compileTry.exits
    cases a <;> step hF (fun _ _ e v t => hc e v t)

theorem popFinal {F : Frame} {j : JumpTarget} {s : St} {h : FinallyHandler}
    {outer : List FinallyHandler} (hs : frame s = F.pushFinal j)
    (heq : s.finallyHandlers = h :: outer) : frame { s with finallyHandlers := outer } = F := by
  simp only [frame, Frame.pushFinal, Frame.mk.injEq, heq, List.map_cons, List.cons.injEq] at hs ⊢
  simp [hs]

macro "opens" : tactic => `(tactic| repeat (first
  | assumption
  | with_reducible apply Open.pushHandler
  | with_reducible apply Open.pushCatch
  | with_reducible refine Open.pushFinal ?_ rfl rfl))

macro "try_step" hc:ident : tactic => `(tactic| repeat (first
  | intro_all
  | moves1
  | with_reducible exact $hc _ (by opens) _ _ _
  | with_reducible exact popCatch_moves _
  | with_reducible exact emit_moves _ _
  | with_reducible refine Moves.bind (makeLabel_moves _) fun _ => ?_
  | with_reducible refine Moves.bind (newLocalBinding_moves _) fun _ => ?_
  | with_reducible refine Moves.bind (ssavar_moves _) fun _ => ?_
  | with_reducible refine Moves.bind (emit_moves _ _) fun _ => ?_
  | with_reducible refine Moves.bind (emitAssignment_moves _ _ _) fun _ => ?_
  | with_reducible refine Moves.bind (renumberAssignedSsavalues_moves _ _) fun _ => ?_
  | with_reducible refine Moves.bind (emitReturn_moves (by opens) _) fun _ => ?_
  | with_reducible refine Moves.bind ($hc _ (by opens) _ _ _) fun _ => ?_
  | with_reducible refine Moves.bind (pushHandler_moves _) fun _ => ?_
  | with_reducible refine Moves.bind (popHandler_moves _) fun _ => ?_
  | with_reducible refine Moves.bind (popHandlerFinal_moves _ _) fun _ => ?_
  | with_reducible refine Moves.bind (pushCatch_moves _) fun _ => ?_
  | with_reducible refine Moves.bind (popCatch_moves _) fun _ => ?_
  | with_reducible refine Moves.bind (pushFinal_moves _ _) fun _ => ?_
  | with_reducible refine Moves.bind (Moves.set (popFinal ‹_› ‹_›)) fun _ => ?_
  | with_reducible refine Moves.bind (exits_moves (by opens) ($hc _ (by opens)) _ _ _) fun _ => ?_))

macro "try_reduce" : tactic => `(tactic| simp only [Bool.not_true, Bool.not_false, Bool.true_and,
  Bool.and_true, Bool.and_false, Bool.false_and, Bool.false_or, Bool.true_or, Bool.or_true,
  Option.isSome_none, Option.isSome_some, reduceIte, Bool.false_eq_true, pure_bind, bind_map_left])

set_option maxHeartbeats 1600000 in
theorem compileTry_moves {c : Ex → Bool → Bool → M (Option Ex)}
    (hc : ∀ F, Open F → ∀ e v t, Moves F F (c e v t)) {F : Frame} (hF : Open F) (t : Ex)
    (cb eb fb : Option Ex) (hb : eb = none ∨ fb = none) (nv tp : Bool) :
    Moves F F (compileTry c t cb eb fb nv tp) := by
  unfold compileTry
  refine Moves.bind (makeLabel_moves _) fun _ => ?_
  cases eb with
  | some eb =>
    obtain rfl : fb = none := by simpa using hb
    cases tp <;> cases nv <;> try_reduce <;> try_step hc
  | none =>
    cases fb with
    | none => cases tp <;> cases nv <;> try_reduce <;> try_step hc
    | some fb =>
      simp only [pure_bind]
      refine Moves.bind (codeTriviallyEffectFree_moves _ _) fun b => ?_
      cases b <;> cases tp <;> cases nv <;> try_reduce <;> try_step hc

end JuliaLean.Proofs.JuliaLowering.src.linear_ir
