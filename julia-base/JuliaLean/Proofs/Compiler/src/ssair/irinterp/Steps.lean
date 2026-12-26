import JuliaLean.Proofs.Compiler.src.inferencestate.TryCatchBasic
import JuliaLean.Proofs.Compiler.src.ssair.irinterp.Input

/-!
Everything semi-concrete evaluation does to the IR is a sequence of small steps (`Step`): one edit
of one statement, the end of a block, or a change of the edges. `run_steps` proves it for the whole
function. The other files prove their properties by induction on the steps.
-/

namespace JuliaLean.Proofs.Compiler.src.ssair.irinterp

open JuliaLean.Compiler.Optimize hiding Stmt
open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR JuliaLean.Compiler.ssair.irinterp
open JuliaLean.Compiler.inferencestate JuliaLean.Proofs.Compiler.src.inferencestate

theorem bok {α β : Type} {x : JM α} {f : α → JM β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem pok {α : Type} {a b : α} : (pure a : JM α) = .ok b ↔ a = b := by simp [pure, Except.pure]

theorem mok {α β : Type} {x : JM α} {f : α → β} {b : β} :
    (f <$> x) = .ok b ↔ ∃ a, x = .ok a ∧ f a = b := by
  cases x <;> simp [Functor.map, Except.map]

theorem nok {α : Type} {e : String} {b : α} : ¬ (throw e : JM α) = .ok b := by
  simp [throw, throwThe, MonadExceptOf.throw]

theorem aget_iff {α : Type} {a : Array α} {i : Int} {x : α} : aget a i = .ok x ↔ at? a i = some x := by
  refine ⟨fun h => ?_, aget_some⟩
  cases h1 : at? a i with
  | none => rw [aget_none h1] at h; cases h
  | some y => rw [aget_some h1] at h; cases h; rfl

/-- The statement `idx` of an IR without pending nodes. -/
abbrev instAt (ir : IRCode) (idx : Int) : Option Inst := at? ir.stmts idx

/-- `ir'` is `ir` with `new` as statement `idx`. -/
structure SetInst (ir ir' : IRCode) (idx : Int) (new : Inst) : Prop where
  stmts : ∀ j, instAt ir' j = if j = idx then some new else instAt ir j
  size : ir'.stmts.size = ir.stmts.size
  cfg : ir'.cfg = ir.cfg
  argtypes : ir'.argtypes = ir.argtypes
  pending : ir'.newNodes = #[]

section
variable {I : Interp} {M : Int → Prop} {ir ir' : IRCode}

theorem get_ok (hp : ir.newNodes = #[]) {idx : Int} {inst : Inst} (h : ir.get idx = .ok inst) :
    instAt ir idx = some inst := by
  unfold IRCode.get at h
  by_cases h1 : idx ≥ 1
  · by_cases h2 : idx ≤ ir.stmts.size
    · simp only [h1, h2, ite_true, bind, Except.bind, pure, Except.pure] at h
      exact aget_iff.mp h
    · have h3 : ¬ idx - ir.stmts.size ≤ ((#[] : Array NewInst).size : Int) := by simp; omega
      simp only [h1, h2, hp, h3, ite_true, ite_false, bind, Except.bind, pure, Except.pure, throw,
        throwThe, MonadExceptOf.throw] at h
      cases h
  · simp [h1, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

theorem get_of (_ : ir.newNodes = #[]) {idx : Int} {inst : Inst} (h : instAt ir idx = some inst) :
    ir.get idx = .ok inst := by
  have hr := at?_range h
  simp only [IRCode.get, hr, ite_true]
  exact aget_some h

theorem modify_ok (hp : ir.newNodes = #[]) {idx : Int} {f : Inst → Inst}
    (h : ir.modify idx f = .ok ir') : ∃ old, instAt ir idx = some old ∧ SetInst ir ir' idx (f old) := by
  unfold IRCode.modify at h
  split at h
  · simp only [bok, pok, aget_iff] at h
    obtain ⟨old, h1, b, h2, rfl⟩ := h
    obtain ⟨b', h3, h4, h5, -⟩ := aset_some (f old) h1
    rw [h3] at h2; obtain rfl := Except.ok.inj h2
    exact ⟨old, h1, h5, h4, rfl, rfl, hp⟩
  · simp only [bok, aget_iff, hp] at h
    obtain ⟨n, h1, -⟩ := h
    have := at?_range h1
    simp at this; omega

end

/-- One edit of statement `idx` of `ir`. `M idx` says that `idx` is not the last statement of a
block. -/
inductive Edit (I : Interp) (M : Int → Prop) (ir : IRCode) (idx : Int) (old : Inst) : Inst → Prop
  /-- The flags of the effects of a call. -/
  | effects {f args tys rt flags} : old.stmt = .expr f args → args.mapM ir.argextype = .ok tys →
      I.call f tys = .ok (rt, flags) → Edit I M ir idx old (Inst.addFlag old flags)
  /-- `sub_flag!(inst, IR_FLAG_REFINED)`. -/
  | visited : Edit I M ir idx old (Inst.subFlag old IR_FLAG_REFINED)
  /-- The type that the operands give, if it is a constant or not wider than the old one. -/
  | type {rt} : evalStmt I ir old.stmt = .ok (some rt) → ((∃ v, rt = .const v) ∨ I.le old.ty rt = false) →
      Edit I M ir idx old { old with ty := rt }
  /-- `:throw_undef_if_not` of `false`. -/
  | undef {c} : old.stmt = .throwUndefIfNot c → Edit I M ir idx old { old with ty := .bottom }
  /-- The statement becomes its constant value. -/
  | const {v} : old.stmt.isTerminator = false → old.stmt.isNothing = false → old.ty = .const v →
      hasFlag old.flag IR_FLAGS_REMOVABLE = true → Edit I M ir idx old { old with stmt := .val (.lit v) }
  /-- The statement is dropped. -/
  | drop : old.stmt.isTerminator = false ∨ M idx → Edit I M ir idx old { old with stmt := .nothing }
  /-- A branch on a constant does not throw. -/
  | branch {c d b} : old.stmt = .gotoifnot c d → ir.argextype c = .ok (.const (.bool b)) →
      Edit I M ir idx old (Inst.addFlag old IR_FLAG_NOTHROW)
  | branchTrue {c d} : old.stmt = .gotoifnot c d → ir.argextype c = .ok (.const (.bool true)) →
      Edit I M ir idx old { old with stmt := .nothing }
  | branchFalse {c d} : old.stmt = .gotoifnot c d → ir.argextype c = .ok (.const (.bool false)) →
      Edit I M ir idx old { old with stmt := .goto d }
  /-- The end of a block whose rest is not reached. -/
  | stop : Edit I M ir idx old { old with stmt := .ret none }
  /-- A φ-node loses one edge and the value of that edge. -/
  | edge {es vs k} : old.stmt = .phi es vs →
      Edit I M ir idx old { old with stmt := .phi (es.eraseIdx k) (vs.eraseIdx k) }

inductive Step (I : Interp) (M : Int → Prop) (ir ir' : IRCode) : Prop
  | edit {idx old new} : instAt ir idx = some old → Edit I M ir idx old new → SetInst ir ir' idx new →
      Step I M ir ir'
  | kill {bb b} : at? ir.cfg.blocks bb = some b → b.first ≤ b.last → killBlock ir bb = .ok ir' →
      Step I M ir ir'
  | cfg {blocks} : ir' = { ir with cfg := withBlocks ir.cfg blocks } → Step I M ir ir'

inductive Steps (I : Interp) (M : Int → Prop) (ir : IRCode) : IRCode → Prop
  | refl : Steps I M ir ir
  | tail {b c} : Steps I M ir b → Step I M b c → Steps I M ir c

section
variable {I : Interp} {M : Int → Prop} {a b c ir ir' : IRCode}

theorem Steps.trans (h : Steps I M a b) (h' : Steps I M b c) : Steps I M a c := by
  induction h' with
  | refl => exact h
  | tail _ s ih => exact ih.tail s

theorem Step.one (h : Step I M a b) : Steps I M a b := .tail .refl h

/-! ## `kill_block!` -/

theorem killLoop_ok : ∀ (l : List Int) (ir ir' : IRCode), ir.newNodes = #[] →
    l.foldlM (fun (ir : IRCode) i => ir.modify i fun inst =>
      { inst with stmt := .nothing, ty := .bottom, flag := IR_FLAGS_REMOVABLE }) ir = .ok ir' →
    ir'.newNodes = #[] ∧ ir'.cfg = ir.cfg ∧ ir'.argtypes = ir.argtypes ∧
    ir'.stmts.size = ir.stmts.size ∧ ∀ j, instAt ir' j = if j ∈ l then (instAt ir j).map fun old =>
        { old with stmt := .nothing, ty := .bottom, flag := IR_FLAGS_REMOVABLE } else instAt ir j
  | [], ir, ir', hp, h => by
    simp only [List.foldlM_nil, pok] at h; subst h; simp [hp]
  | i :: l, ir, ir', hp, h => by
    simp only [List.foldlM_cons, bok] at h
    obtain ⟨m, h1, h2⟩ := h
    obtain ⟨old, h3, S⟩ := modify_ok hp h1
    obtain ⟨e1, e2, e3, e4, e5⟩ := killLoop_ok l m ir' S.pending h2
    refine ⟨e1, e2.trans S.cfg, e3.trans S.argtypes, e4.trans S.size, fun j => ?_⟩
    rw [e5, S.stmts]
    by_cases hj : j = i
    · subst hj; simp [h3]
    · simp [hj]

/-- What `kill_block!` leaves of statement `idx` of a block that ends in `last`. -/
def killed (last idx : Int) (old : Inst) : Inst :=
  { old with stmt := if idx = last then .ret none else .nothing, ty := .bottom, flag := IR_FLAGS_REMOVABLE }

theorem mem_irange {a b x : Int} : x ∈ irange a b ↔ a ≤ x ∧ x ≤ b := by
  simp only [irange, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, h, rfl⟩; omega
  · intro h; exact ⟨(x - a).toNat, by omega, by omega⟩

theorem killBlock_ok (hp : ir.newNodes = #[]) {bb : Int} (h : killBlock ir bb = .ok ir') :
    ∃ b, at? ir.cfg.blocks bb = some b ∧
      (b.first ≤ b.last → ir'.newNodes = #[] ∧ ir'.cfg = ir.cfg ∧
        ir'.argtypes = ir.argtypes ∧ ir'.stmts.size = ir.stmts.size ∧
        ∀ j, instAt ir' j = if b.first ≤ j ∧ j ≤ b.last then (instAt ir j).map (killed b.last j)
          else instAt ir j) ∧
      (b.last < b.first → ∃ old, instAt ir b.last = some old ∧
        SetInst ir ir' b.last { old with stmt := .ret none }) := by
  simp only [killBlock, bok, aget_iff] at h
  obtain ⟨b, hb, m, h1, h2⟩ := h
  obtain ⟨e1, e2, e3, e4, e5⟩ := killLoop_ok _ _ _ hp h1
  obtain ⟨old, h3, S⟩ := modify_ok e1 h2
  refine ⟨b, hb, fun hr => ⟨S.pending, S.cfg.trans e2, S.argtypes.trans e3, S.size.trans e4, fun j => ?_⟩,
    fun hr => ?_⟩
  · rw [e5] at h3
    simp only [mem_irange, hr, Int.le_refl, and_self, ite_true, Option.map_eq_some_iff] at h3
    obtain ⟨o, h4, rfl⟩ := h3
    rw [S.stmts, e5]
    by_cases hj : j = b.last
    · subst hj; simp [h4, hr, killed]
    · have : (fun old : Inst => { old with stmt := .nothing, ty := .bottom, flag := IR_FLAGS_REMOVABLE }) =
          killed b.last j := by funext old; simp [killed, hj]
      simp only [hj, ite_false, mem_irange, ← this]
  · have e6 : ∀ j, instAt m j = instAt ir j := fun j => by
      rw [e5, ite_eq_right]; rw [mem_irange]; omega
    refine ⟨old, by rw [← e6]; exact h3, fun j => ?_, S.size.trans e4, S.cfg.trans e2,
      S.argtypes.trans e3, S.pending⟩
    rw [S.stmts, e6]

theorem Step.pending (hp : ir.newNodes = #[]) (h : Step I M ir ir') : ir'.newNodes = #[] := by
  cases h with
  | edit _ _ S => exact S.pending
  | kill hb hr h =>
    obtain ⟨b, hb', h1, -⟩ := killBlock_ok hp h
    rw [hb] at hb'; cases hb'; exact (h1 hr).1
  | cfg h => rw [h]; exact hp

theorem Steps.pending (hp : a.newNodes = #[]) (h : Steps I M a b) : b.newNodes = #[] := by
  induction h with
  | refl => exact hp
  | tail _ s ih => exact s.pending ih

theorem killBlock_steps (hp : ir.newNodes = #[]) {bb : Int} (h : killBlock ir bb = .ok ir') :
    Steps I M ir ir' := by
  obtain ⟨b, hb, -, h2⟩ := killBlock_ok hp h
  by_cases hr : b.first ≤ b.last
  · exact (Step.kill hb hr h).one
  · obtain ⟨old, h3, S⟩ := h2 (by omega)
    exact (Step.edit h3 .stop S).one

/-! ## Types of operands -/

/-- The two IRs give operands the same types. -/
theorem argextype_congr (hp : ir.newNodes = #[]) (hp' : ir'.newNodes = #[])
    (hs : ir'.stmts.size = ir.stmts.size) (ha : ir'.argtypes = ir.argtypes)
    (ht : ∀ j, (instAt ir' j).map (·.ty) = (instAt ir j).map (·.ty)) : ir'.argextype = ir.argextype := by
  funext v
  cases v with
  | ssa id =>
    simp only [IRCode.argextype, IRCode.get, hs, hp, hp']
    split
    · split
      · have := ht id
        cases h1 : instAt ir id with
        | none =>
          rw [h1] at this
          have h2 : instAt ir' id = none := by simpa using this
          rw [aget_none h1, aget_none h2]
        | some x =>
          rw [h1] at this
          obtain ⟨y, h2, h3⟩ := Option.map_eq_some_iff.mp this
          rw [aget_some h1, aget_some h2]
          simp only [bind, Except.bind, pure, Except.pure, h3]
      · rfl
    · rfl
  | arg n => simp only [IRCode.argextype, ha]
  | lit v => rfl
  | old id => rfl
  | new id => rfl

theorem evalPhi_congr (h : ir'.argextype = ir.argextype) : ∀ vs rt,
    evalPhi I ir' rt vs = evalPhi I ir rt vs
  | [], _ => rfl
  | none :: vs, rt => evalPhi_congr h vs rt
  | some v :: vs, rt => by simp only [evalPhi, h, evalPhi_congr h vs]

theorem evalStmt_congr (h : ir'.argextype = ir.argextype) (st : Stmt) :
    evalStmt I ir' st = evalStmt I ir st := by
  unfold evalStmt
  split <;> simp only [h, evalPhi_congr h]

theorem SetInst.argextype {idx : Int} {old new : Inst} (hp : ir.newNodes = #[]) (S : SetInst ir ir' idx new)
    (ho : instAt ir idx = some old) (ht : new.ty = old.ty) : ir'.argextype = ir.argextype :=
  argextype_congr hp S.pending S.size S.argtypes fun j => by
    rw [S.stmts]; split
    · rename_i h; subst h; simp [ho, ht]
    · rfl

/-! ## `kill_edge!` -/

theorem updatePhis_steps (frm : Int) : ∀ (l : List Int) (s s' : IRSV), s.ir.newNodes = #[] →
    updatePhis frm l s = .ok s' → Steps I M s.ir s'.ir
  | [], s, s', _, h => by simp only [updatePhis, pok] at h; subst h; exact .refl
  | i :: l, s, s', hp, h => by
    simp only [updatePhis, bok] at h
    obtain ⟨inst, h1, h2⟩ := h
    split at h2
    · simp only [pok] at h2; subst h2; exact .refl
    · split at h2
      · rename_i edges values he
        split at h2
        · simp only [bok] at h2
          obtain ⟨m, h3, h4⟩ := h2
          obtain ⟨old, h5, S⟩ := modify_ok hp h3
          rw [get_ok hp h1] at h5; cases h5
          exact (Step.edit (get_ok hp h1) (.edge he) S).one.trans (updatePhis_steps frm l _ _ S.pending h4)
        · exact updatePhis_steps frm l _ _ hp h2
      · exact updatePhis_steps frm l _ _ hp h2

theorem updatePhi_steps {s s' : IRSV} {np : Bool} {frm to : Int} (hp : s.ir.newNodes = #[])
    (h : updatePhi s np frm to = .ok s') : Steps I M s.ir s'.ir := by
  unfold updatePhi at h
  split at h
  · simp only [bok, mok] at h
    obtain ⟨m, ⟨ir, h3, rfl⟩, b, -, h2⟩ := h
    have := killBlock_steps (I := I) (M := M) hp h3
    exact this.trans (updatePhis_steps frm _ _ _ (this.pending hp) h2)
  · simp only [bok, pok] at h
    obtain ⟨m, rfl, b, -, h2⟩ := h
    exact updatePhis_steps frm _ _ _ hp h2

theorem runKillLog_steps (preds : Blocks) (frm to : Int) : ∀ (l : List KillEvent) (dead : List Int)
    (s s' : IRSV), s.ir.newNodes = #[] → runKillLog preds frm to l dead s = .ok s' → Steps I M s.ir s'.ir
  | [], _, s, s', _, h => by simp only [runKillLog, pok] at h; subst h; exact .refl
  | .block b :: l, dead, s, s', hp, h => by
    simp only [runKillLog, bok] at h
    obtain ⟨ir, h1, h2⟩ := h
    have := killBlock_steps (I := I) (M := M) hp h1
    exact this.trans (runKillLog_steps preds frm to l _ _ _ (this.pending hp) h2)
  | .edge f t :: l, dead, s, s', hp, h => by
    simp only [runKillLog, bok] at h
    obtain ⟨_, -, m, h1, h2⟩ := h
    have := updatePhi_steps (I := I) (M := M) hp h1
    exact this.trans (runKillLog_steps preds frm to l _ _ _ (this.pending hp) h2)

theorem killEdge_steps {s s' : IRSV} {frm to : Int} (hp : s.ir.newNodes = #[])
    (h : s.killEdge frm to = .ok s') : Steps I M s.ir s'.ir := by
  simp only [IRSV.killEdge, bok] at h
  obtain ⟨_, -, k, -, h2⟩ := h
  have := runKillLog_steps (I := I) (M := M) _ _ _ _ _ _ _ (by exact hp) h2
  exact (Step.cfg rfl).one.trans this

theorem killTerminatorEdges_steps {s s' : IRSV} {idx bb : Int} (hp : s.ir.newNodes = #[])
    (h : s.killTerminatorEdges idx bb = .ok s') : Steps I M s.ir s'.ir := by
  simp only [IRSV.killTerminatorEdges, bok] at h
  obtain ⟨inst, -, h⟩ := h
  split at h
  · simp only [bok] at h
    obtain ⟨m, h1, h2⟩ := h
    have := killEdge_steps (I := I) (M := M) hp h1
    exact this.trans (killEdge_steps (this.pending hp) h2)
  · exact killEdge_steps hp h
  · simp only [pok] at h; subst h; exact .refl
  · exact (nok h).elim
  · exact killEdge_steps hp h

/-! ## `reprocess_instruction!` -/

theorem IRSV_modify_ok {s s' : IRSV} {idx : Int} {f : Inst → Inst} (h : s.modify idx f = .ok s') :
    ∃ ir, s.ir.modify idx f = .ok ir ∧ s' = { s with ir } := by
  simp only [IRSV.modify, bok, pok] at h
  obtain ⟨ir, h1, h2⟩ := h; exact ⟨ir, h1, h2.symm⟩

/-- One `modify` whose edit is known. -/
theorem modify_steps {s s' : IRSV} {idx : Int} {f : Inst → Inst} {old : Inst} (hp : s.ir.newNodes = #[])
    (ho : instAt s.ir idx = some old) (he : Edit I M s.ir idx old (f old)) (h : s.modify idx f = .ok s') :
    Steps I M s.ir s'.ir ∧ SetInst s.ir s'.ir idx (f old) ∧ instAt s'.ir idx = some (f old) := by
  obtain ⟨ir, h1, rfl⟩ := IRSV_modify_ok h
  obtain ⟨o, h2, S⟩ := modify_ok hp h1
  rw [ho] at h2; cases h2
  exact ⟨(Step.edit ho he S).one, S, by show instAt ir idx = _; rw [S.stmts]; simp⟩

theorem refineType_steps {s s' : IRSV} {idx : Int} {rt : Ty} {inst : Inst} {b : Bool}
    (hp : s.ir.newNodes = #[]) (ho : instAt s.ir idx = some inst) (ht : inst.stmt.isTerminator = false)
    (he : evalStmt I s.ir inst.stmt = .ok (some rt) ∨ (∃ c, inst.stmt = .throwUndefIfNot c) ∧ rt = .bottom)
    (h : s.refineType I idx rt = .ok (b, s')) : Steps I M s.ir s'.ir := by
  simp only [IRSV.refineType, bok] at h
  obtain ⟨inst', h1, h⟩ := h
  have := get_ok hp h1
  rw [ho] at this; cases this
  split at h
  · split at h
    · simp only [bok, pok] at h
      obtain ⟨m, h2, h3⟩ := h
      cases h3
      exact (modify_steps hp ho (.drop (.inl ht)) h2).1
    · simp only [pok] at h; cases h; exact .refl
  · split at h
    · rename_i v
      have he : evalStmt I s.ir inst.stmt = .ok (some (.const v)) := by
        rcases he with he | ⟨-, he⟩
        · exact he
        · cases he
      have hn : inst.stmt.isNothing = false := by
        cases hn : inst.stmt.isNothing with
        | false => rfl
        | true => rw [show inst.stmt = Stmt.nothing by simpa [Stmt.isNothing] using hn] at he; cases he
      simp only [bok] at h
      obtain ⟨m, h2, h3⟩ := h
      obtain ⟨S1, S, h4⟩ := modify_steps hp ho (.type he (.inl ⟨v, rfl⟩)) h2
      split at h3
      · rename_i hf
        simp only [bok, pok] at h3
        obtain ⟨m', h5, h6⟩ := h3
        cases h6
        simp only [Bool.and_eq_true] at hf
        exact S1.trans (modify_steps (S1.pending hp) h4 (.const (old := { inst with ty := .const v }) ht hn rfl hf.2) h5).1
      · simp only [pok] at h3; cases h3; exact S1
    · split at h
      · rename_i hle
        simp only [bok, pok] at h
        obtain ⟨m, h2, h3⟩ := h
        cases h3
        rcases he with he | ⟨⟨c, hc⟩, rfl⟩
        · exact (modify_steps hp ho (.type he (.inr (by simpa using hle))) h2).1
        · exact (modify_steps hp ho (.undef hc) h2).1
      · simp only [pok] at h; cases h; exact .refl

theorem constBool_some {t : Ty} {b : Bool} (h : constBool t = some b) : t = .const (.bool b) := by
  unfold constBool at h
  split at h <;> simp_all

theorem branch_steps {s s' : IRSV} {idx bb d : Int} {cv b : Bool} {c : Opnd} {inst : Inst}
    (hp : s.ir.newNodes = #[]) (ho : instAt s.ir idx = some inst) (hst : inst.stmt = .gotoifnot c d)
    (h2 : s.ir.argextype c = .ok (.const (.bool cv)))
    (h : ∃ s2, s.modify idx (Inst.addFlag · IR_FLAG_NOTHROW) = .ok s2 ∧ (do
      let s := s2
      if cv then
        let s ← s.modify idx fun inst => { inst with stmt := .nothing }
        return (true, ← s.killEdge bb d)
      else
        let s ← s.modify idx fun inst => { inst with stmt := .goto d }
        return (true, ← s.killEdge bb (bb + 1))) = .ok (b, s')) : Steps I M s.ir s'.ir := by
  obtain ⟨s2, h4, h⟩ := h
  dsimp only at h
  obtain ⟨S1, S, h5⟩ := modify_steps (I := I) (M := M) hp ho (.branch hst h2) h4
  have h6 := S.argextype hp ho rfl
  split at h <;> rename_i hb
  · subst hb
    simp only [bok, pok] at h
    obtain ⟨s3, h7, s4, h8, h9⟩ := h
    cases h9
    have S2 := (modify_steps (I := I) (M := M) (S1.pending hp) h5 (.branchTrue (old := Inst.addFlag inst _) hst (h6 ▸ h2)) h7).1
    exact (S1.trans S2).trans (killEdge_steps ((S1.trans S2).pending hp) h8)
  · have hb : cv = false := by simpa using hb
    subst hb
    simp only [bok, pok] at h
    obtain ⟨s3, h7, s4, h8, h9⟩ := h
    cases h9
    have S2 := (modify_steps (I := I) (M := M) (S1.pending hp) h5 (.branchFalse (old := Inst.addFlag inst _) hst (h6 ▸ h2)) h7).1
    exact (S1.trans S2).trans (killEdge_steps ((S1.trans S2).pending hp) h8)

theorem reprocess_steps {s s' : IRSV} {idx : Int} {bb : Option Int} {b : Bool}
    (hp : s.ir.newNodes = #[]) (h : s.reprocess I idx bb = .ok (b, s')) : Steps I M s.ir s'.ir := by
  simp only [IRSV.reprocess, bok] at h
  obtain ⟨inst, h1, h⟩ := h
  have ho := get_ok hp h1
  split at h
  · -- `GotoIfNot`
    rename_i c d hst
    simp only [bok] at h
    obtain ⟨t, h2, h⟩ := h
    split at h
    · rename_i cv hcv
      have ht := constBool_some hcv
      subst ht
      split at h
      · simp only [bok, mok] at h
        obtain ⟨s1, ⟨t, -, rfl⟩, h⟩ := h
        split at h
        · exact branch_steps (s := { s with tpdum := t }) hp ho hst h2 (bok.mp h)
        · obtain ⟨bb', -, h⟩ := bok.mp h
          exact branch_steps (s := { s with tpdum := t }) hp ho hst h2 (bok.mp h)
      · simp only [bok, pok] at h
        obtain ⟨s1, rfl, h⟩ := h
        split at h
        · exact branch_steps hp ho hst h2 (bok.mp h)
        · obtain ⟨bb', -, h⟩ := bok.mp h
          exact branch_steps hp ho hst h2 (bok.mp h)
    · simp only [pok] at h; cases h; exact .refl
  · -- `Expr`
    rename_i f args hst
    simp only [bok] at h
    obtain ⟨tys, h2, ⟨rt, flags⟩, h3, s1, h4, h5⟩ := h
    obtain ⟨S1, S, h6⟩ := modify_steps (I := I) (M := M) hp ho (.effects hst h2 h3) h4
    refine S1.trans (refineType_steps (S1.pending hp) h6 (by simp [Inst.addFlag, hst, Stmt.isTerminator]) (.inl ?_) h5)
    rw [evalStmt_congr (S.argextype hp ho rfl)]
    simp only [Inst.addFlag, hst, evalStmt, h2, h3, bind, Except.bind, pure, Except.pure]
  · -- `:throw_undef_if_not`
    rename_i c hst
    simp only [bok] at h
    obtain ⟨t, h2, h⟩ := h
    split at h
    · simp only [pok] at h; cases h; exact .refl
    · simp only [bok, pok] at h
      obtain ⟨m, h3, h4⟩ := h
      cases h4
      exact (modify_steps hp ho (.drop (.inl (by simp [hst, Stmt.isTerminator]))) h3).1
    · exact refineType_steps hp ho (by simp [hst, Stmt.isTerminator]) (.inr ⟨⟨c, hst⟩, rfl⟩) h
  · simp only [pok] at h; cases h; exact .refl
  · rename_i hst
    simp only [bok] at h
    obtain ⟨rt, h2, h3⟩ := h
    exact refineType_steps hp ho (by simp [hst, Stmt.isTerminator]) (.inl (by simp [hst, evalStmt, h2, Functor.map, Except.map])) h3
  · rename_i hst
    simp only [bok] at h
    obtain ⟨rt, h2, h3⟩ := h
    exact refineType_steps hp ho (by simp [hst, Stmt.isTerminator]) (.inl (by simp [hst, evalStmt, h2, Functor.map, Except.map])) h3
  · exact (nok h).elim
  · simp only [pok] at h; cases h; exact .refl
  · simp only [pok] at h; cases h; exact .refl
  · simp only [pok] at h; cases h; exact .refl
  · rename_i hst
    simp only [bok] at h
    obtain ⟨rt, h2, h3⟩ := h
    exact refineType_steps hp ho (by simp [hst, Stmt.isTerminator])
      (.inl (by simp [hst, evalStmt, h2, bind, Except.bind, pure, Except.pure])) h3
  · rename_i v hst
    split at h
    · simp only [pok] at h; cases h; exact .refl
    · rename_i hn
      simp only [bok] at h
      obtain ⟨rt, h2, h3⟩ := h
      rw [hst] at hn
      exact refineType_steps hp ho (by simp [hst, Stmt.isTerminator])
        (.inl (by simp only [hst, evalStmt, hn, h2, Functor.map, Except.map]; rfl)) h3
  · exact (nok h).elim

/-! ## The scans -/

theorem fastEnter_steps {s s' : IRSV} {idx : Int} {inst : Inst} {b : Bool} (hp : s.ir.newNodes = #[])
    (ho : instAt s.ir idx = some inst) (h : fastEnter I idx inst s = .ok (b, s')) :
    Steps I M s.ir s'.ir := by
  have key : ∀ (s1 : IRSV) (t : TPDUM × Bool), (if (inst.stmt.isPhi && s1.ssaRefined.contains idx) = true then
      pure (true, { s1 with tpdum := t.1, ssaRefined := s1.ssaRefined.erase idx })
      else pure (t.2, { s1 with tpdum := t.1 }) : JM (Bool × IRSV)) = .ok (b, s') → s'.ir = s1.ir := by
    intro s1 t h
    split at h <;> (simp only [pok] at h; cases h; rfl)
  unfold fastEnter at h
  split at h
  · simp only [bok, pok] at h
    obtain ⟨m, h1, _, rfl, t, -, h⟩ := h
    rw [key _ _ h]
    exact (modify_steps hp ho .visited h1).1
  · simp only [bok, pok] at h
    obtain ⟨m, -, _, rfl, t, -, h⟩ := h
    rw [key _ _ h]
    exact .refl

theorem dropLoop_steps : ∀ (l : List Int) (s s' : IRSV), s.ir.newNodes = #[] → (∀ j ∈ l, M j) →
    l.foldlM (fun (s : IRSV) idx2 => s.modify idx2 fun inst => { inst with stmt := .nothing }) s = .ok s' →
    Steps I M s.ir s'.ir
  | [], s, s', _, _, h => by simp only [List.foldlM_nil, pok] at h; subst h; exact .refl
  | j :: l, s, s', hp, hM, h => by
    simp only [List.foldlM_cons, bok] at h
    obtain ⟨m, h1, h2⟩ := h
    obtain ⟨ir, h3, -⟩ := IRSV_modify_ok h1
    obtain ⟨old, h4, -⟩ := modify_ok hp h3
    have := (modify_steps (I := I) (M := M) hp h4 (.drop (.inr (hM j (by simp)))) h1).1
    exact this.trans (dropLoop_steps l _ _ (this.pending hp) (fun j hj => hM j (by simp [hj])) h2)

theorem stopBlock_steps {s s' : IRSV} {idx lstmt bb : Int} (hp : s.ir.newNodes = #[])
    (hM : ∀ j, idx < j → j < lstmt → M j) (h : s.stopBlock idx lstmt bb = .ok s') :
    Steps I M s.ir s'.ir := by
  simp only [IRSV.stopBlock, bok] at h
  obtain ⟨s1, h1, h⟩ := h
  have S1 := killTerminatorEdges_steps (I := I) (M := M) hp h1
  split at h
  · simp only [pok] at h; subst h; exact S1
  · simp only [bok] at h
    obtain ⟨s2, h2, h3⟩ := h
    have S2 := S1.trans (dropLoop_steps (I := I) (M := M) _ _ _ (S1.pending hp)
      (fun j hj => by rw [mem_irange] at hj; exact hM j (by omega) (by omega)) h2)
    obtain ⟨ir, h4, -⟩ := IRSV_modify_ok h3
    obtain ⟨old, h5, -⟩ := modify_ok (S2.pending hp) h4
    exact S2.trans (modify_steps (S2.pending hp) h5 .stop h3).1

theorem fastLeave_steps {ext : Option (List Int)} {idx lstmt bb : Int} {inst : Inst} {r go : Bool}
    {s s' : IRSV} (hp : s.ir.newNodes = #[]) (hM : ∀ j, idx < j → j < lstmt → M j)
    (h : fastLeave ext idx lstmt bb inst r s = .ok (go, s')) : Steps I M s.ir s'.ir := by
  have tail : ∀ (s1 : IRSV), s1.ir = s.ir → ∀ {c : Bool}, (if c = true then
      (do pure (false, ← s1.stopBlock idx lstmt bb)) else pure (true, s1) : JM (Bool × IRSV)) = .ok (go, s') →
      Steps I M s.ir s'.ir := by
    intro s1 e c h
    rw [← e] at hp ⊢
    split at h
    · simp only [bok, pok] at h
      obtain ⟨m, h3, h4⟩ := h
      cases h4
      exact stopBlock_steps hp hM h3
    · simp only [pok] at h; cases h; exact .refl
  unfold fastLeave at h
  split at h <;> simp only [bok, pok] at h
  · obtain ⟨_, -, _, rfl, h⟩ := h
    revert h; exact tail { s with ssaRefined := bitsetInsert idx s.ssaRefined } rfl
  · obtain ⟨_, rfl, h⟩ := h
    revert h; exact tail s rfl

theorem fastStep_steps {ext : Option (List Int)} {idx lstmt bb : Int} {st st' : ScanState}
    {r : Option Bool} (hp : st.sv.ir.newNodes = #[]) (hM : ∀ j, idx < j → j < lstmt → M j)
    (h : fastStep I ext idx lstmt bb st = .ok (r, st')) : Steps I M st.sv.ir st'.sv.ir ∧ r ≠ none := by
  simp only [fastStep, bok] at h
  obtain ⟨inst, h1, ⟨any, s1⟩, h2, h⟩ := h
  have S1 := fastEnter_steps (I := I) (M := M) hp (get_ok hp h1) h2
  split at h
  · simp only [pok] at h; cases h; exact ⟨S1, by simp⟩
  · split at h
    · simp only [bok, pok] at h
      obtain ⟨⟨x, s2⟩, h3, ⟨go, s3⟩, h4, h⟩ := h
      cases h
      have S2 := S1.trans (reprocess_steps (I := I) (M := M) (S1.pending hp) h3)
      exact ⟨S2.trans (fastLeave_steps (S2.pending hp) hM h4), by simp⟩
    · simp only [bok, pok] at h
      obtain ⟨_, rfl, ⟨go, s3⟩, h4, h⟩ := h
      cases h
      exact ⟨S1.trans (fastLeave_steps (S1.pending hp) hM h4), by simp⟩

theorem slowStep_steps {idx lstmt bb : Int} {st st' : ScanState} {r : Option Bool}
    (hp : st.sv.ir.newNodes = #[]) (h : slowStep idx lstmt bb st = .ok (r, st')) :
    Steps I M st.sv.ir st'.sv.ir ∧ r = some true := by
  simp only [slowStep, bok] at h
  obtain ⟨inst, h1, h⟩ := h
  split at h
  · simp only [bok, pok] at h
    obtain ⟨m, h2, _, rfl, t, -, h⟩ := h
    cases h
    exact ⟨(modify_steps hp (get_ok hp h1) .visited h2).1, rfl⟩
  · simp only [bok, pok] at h
    obtain ⟨_, rfl, t, -, h⟩ := h
    cases h
    exact ⟨.refl, rfl⟩

theorem populateStep_steps {idx lstmt bb : Int} {s s' : IRSV} {r : Option Bool}
    (h : populateStep idx lstmt bb s = .ok (r, s')) : s'.ir = s.ir ∧ r = some true := by
  obtain ⟨inst, -, h⟩ := bok.mp h
  obtain ⟨t, -, h⟩ := bok.mp h
  cases pok.mp h
  exact ⟨rfl, rfl⟩

/-! ## The whole function -/

theorem scanStmts_steps {σ : Type} {irOf : σ → IRCode} {cb : (idx lstmt bb : Int) → σ → JM (Option Bool × σ)}
    {fwd : Bool} (hcb : ∀ idx l bb s r s', (irOf s).newNodes = #[] → cb idx l bb s = .ok (r, s') →
      Steps I M (irOf s) (irOf s')) {bb l : Int} : ∀ {L : List Int} {sc sc' : BBScanner} {s s' : σ} {e : ScanEnd},
      (irOf s).newNodes = #[] → scanStmts irOf cb fwd bb l L sc s = .ok (e, sc', s') →
      Steps I M (irOf s) (irOf s')
  | [], sc, sc', s, s', e, _, h => by simp only [scanStmts] at h; cases pok.mp h; exact .refl
  | i :: L, sc, sc', s, s', e, hp, h => by
    simp only [scanStmts] at h
    obtain ⟨⟨r, s1⟩, h1, h⟩ := bok.mp h
    have S1 := hcb _ _ _ _ _ _ hp h1
    match r with
    | none | some false => cases pok.mp h; exact S1
    | some true =>
      dsimp only at h
      split at h
      · obtain ⟨inst, -, h⟩ := bok.mp h
        split at h
        · cases pok.mp h; exact S1
        · exact S1.trans (scanStmts_steps hcb (S1.pending hp) h)
      · exact S1.trans (scanStmts_steps hcb (S1.pending hp) h)

theorem scan_steps {σ : Type} {irOf : σ → IRCode} {cb : (idx lstmt bb : Int) → σ → JM (Option Bool × σ)}
    {fwd : Bool} (hcb : ∀ idx l bb s r s', (irOf s).newNodes = #[] → cb idx l bb s = .ok (r, s') →
      Steps I M (irOf s) (irOf s')) : ∀ {fuel : Nat} {sc sc' : BBScanner} {s s' : σ} {b : Bool},
      (irOf s).newNodes = #[] → scan irOf cb fwd fuel sc s = .ok (b, sc', s') → Steps I M (irOf s) (irOf s')
  | 0, _, _, _, _, _, _, h => by simp [scan, outOfBudget, throw, throwThe, MonadExceptOf.throw] at h
  | fuel + 1, sc, sc', s, s', b, hp, h => by
    simp only [scan] at h
    obtain ⟨⟨r, q1⟩, -, h⟩ := bok.mp h
    split at h
    · cases pok.mp h; exact .refl
    · obtain ⟨⟨m, q2⟩, -, h⟩ := bok.mp h
      obtain ⟨blk, -, h⟩ := bok.mp h
      obtain ⟨⟨e, sc1, s1⟩, h4, h⟩ := bok.mp h
      have S1 := scanStmts_steps hcb hp h4
      cases e with
      | next => exact S1.trans (scan_steps hcb (S1.pending hp) h)
      | ret x => cases pok.mp h; exact S1

theorem convergeStep_steps {ip ip' : BSBMP} {s s' : IRSV} (hp : s.ir.newNodes = #[])
    (h : convergeStep I ip s = .ok (some (ip', s'))) : Steps I M s.ir s'.ir := by
  simp only [convergeStep] at h
  obtain ⟨⟨e, ip1⟩, -, h⟩ := bok.mp h
  split at h
  · cases pok.mp h
  · obtain ⟨⟨idx, ip2⟩, -, h⟩ := bok.mp h
    obtain ⟨⟨again, s1⟩, h1, h⟩ := bok.mp h
    have S := reprocess_steps (I := I) (M := M) hp h1
    split at h
    · obtain ⟨_, -, h⟩ := bok.mp h
      cases pok.mp h; exact S
    · cases pok.mp h; exact S

theorem converge_steps : ∀ {fuel : Nat} {ip : BSBMP} {s s' : IRSV}, s.ir.newNodes = #[] →
    converge I fuel ip s = .ok s' → Steps I M s.ir s'.ir
  | 0, ip, s, s', _, h => by
    simp only [converge] at h
    obtain ⟨_, -, h⟩ := bok.mp h
    split at h
    · cases pok.mp h; exact .refl
    · exact (nok h).elim
  | fuel + 1, ip, s, s', hp, h => by
    simp only [converge] at h
    obtain ⟨r, h1, h⟩ := bok.mp h
    match r with
    | none => cases pok.mp h; exact .refl
    | some (ip1, s1) =>
      have S := convergeStep_steps (M := M) hp h1
      exact S.trans (converge_steps (S.pending hp) h)

/-- With no claim about the last statements of blocks. -/
abbrev Any (_ : Int) : Prop := True

theorem slowPath_steps {fuel : Nat} {sc : BBScanner} {st st' : ScanState} (hp : st.sv.ir.newNodes = #[])
    (h : slowPath I fuel sc st = .ok st') : Steps I Any st.sv.ir st'.sv.ir := by
  simp only [slowPath] at h
  obtain ⟨⟨_, sc1, st1⟩, h1, h⟩ := bok.mp h
  have S1 : Steps I Any st.sv.ir st1.sv.ir :=
    scan_steps (irOf := (·.sv.ir)) (fun _ _ _ _ _ _ hp h => (slowStep_steps hp h).1) (by exact hp) h1
  obtain ⟨t, -, h⟩ := bok.mp h
  obtain ⟨s2, h2, h⟩ := bok.mp h
  have e2 : Steps I Any st1.sv.ir s2.ir := by
    obtain ⟨⟨_, _, s3⟩, h3, h4⟩ := bok.mp h2
    cases pok.mp h4
    have hcb : ∀ idx l bb s r s', (IRSV.ir s).newNodes = #[] → populateStep idx l bb s = .ok (r, s') →
        Steps I Any s.ir s'.ir := fun _ _ _ _ _ _ _ h => by rw [(populateStep_steps h).1]; exact .refl
    exact scan_steps hcb (s := { st1.sv with tpdum := t }) (S1.pending hp) h3
  obtain ⟨ip, -, h⟩ := bok.mp h
  obtain ⟨s4, h4, h⟩ := bok.mp h
  cases pok.mp h
  exact (S1.trans e2).trans (converge_steps ((S1.trans e2).pending hp) h4)

/-- All that semi-concrete evaluation does to the IR is a sequence of steps. -/
theorem run_steps {fuel : Nat} {ir : IRCode} {given : Array Ty} {r : Result}
    (h : run I fuel ir given = .ok r) :
    ir.newNodes = #[] ∧ Steps I Any { ir with argtypes := given } r.sv.ir ∧
      r.nothrow = allFlags r.sv.ir IR_FLAG_NOTHROW ∧ r.noub = allFlags r.sv.ir IR_FLAG_NOUB := by
  simp only [run] at h
  obtain ⟨sv, h1, h⟩ := bok.mp h
  have hsv : sv.ir = { ir with argtypes := given } := by
    simp only [IRSV.new] at h1
    obtain ⟨_, -, h1⟩ := bok.mp h1
    cases pok.mp h1; rfl
  simp only [irAbstractConstantPropagation] at h
  split at h
  · obtain ⟨_, h, -⟩ := bok.mp h; exact (nok h).elim
  · rename_i hn
    have hp : sv.ir.newNodes = #[] := by simpa using hn
    refine ⟨by rw [hsv] at hp; exact hp, ?_⟩
    rw [← hsv]
    obtain ⟨⟨c, sc, st⟩, h2, h⟩ := bok.mp h
    have S1 : Steps I Any sv.ir st.sv.ir := scan_steps (irOf := (·.sv.ir))
      (fun _ _ _ _ _ _ hp h => (fastStep_steps hp (fun _ _ _ => trivial) h).1) (by exact hp) h2
    split at h
    · obtain ⟨_, h3, h⟩ := bok.mp h
      cases pok.mp h3
      obtain ⟨_, -, h⟩ := bok.mp h
      cases pok.mp h
      exact ⟨S1, rfl, rfl⟩
    · obtain ⟨st2, h3, h⟩ := bok.mp h
      obtain ⟨_, -, h⟩ := bok.mp h
      cases pok.mp h
      exact ⟨S1.trans (slowPath_steps (S1.pending hp) h3), rfl, rfl⟩
end

end JuliaLean.Proofs.Compiler.src.ssair.irinterp
