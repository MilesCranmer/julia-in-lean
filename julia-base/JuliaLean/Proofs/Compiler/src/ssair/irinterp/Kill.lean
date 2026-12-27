import JuliaLean.Proofs.Compiler.src.ssair.irinterp.Scan
import JuliaLean.Proofs.Compiler.src.ssair.tarjan.Reducible

/-! `kill_edge!(irsv, from, to)`: the φ-nodes it changes and the blocks it kills. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.irinterp

open JuliaLean.Compiler.Optimize hiding Stmt
open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR JuliaLean.Compiler.ssair.irinterp
open JuliaLean.Compiler.inferencestate JuliaLean.Proofs.Compiler.src.inferencestate
open JuliaLean.Proofs.Compiler.src.ssair.tarjan

/-! ## Statements -/

/-- Statement `idx` is in the part of block `b` that can hold φ-nodes. -/
def InPhiBlock (ir : IRCode) (b : SBlock) (idx : Int) : Prop :=
  b.first ≤ idx ∧ idx ≤ b.last ∧
    ∀ j inst, b.first ≤ j → j < idx → at? ir.stmts j = some inst → inst.stmt.isValidPhiblock = true

/-- `update_phi!` for an edge that is gone, to a block that still has a predecessor: every φ-node of
the block that had the edge loses it with its value, and keeps all others. Edges and values still
match. This holds although some φ-nodes at the start of the block may already have become constants.
No other statement changes. -/
def UpdatePhiSpec : Prop :=
  ∀ (s s' : IRSV) (frm to : Int) (b : SBlock), s.ir.newNodes = #[] → at? s.ir.cfg.blocks to = some b →
    updatePhi s false frm to = .ok s' →
    ∀ idx old, at? s.ir.stmts idx = some old → ∃ new, at? s'.ir.stmts idx = some new ∧
      (∀ es vs, old.stmt = .phi es vs → InPhiBlock s.ir b idx → es.Nodup → es.length = vs.length →
        ∃ es' vs', new = { old with stmt := .phi es' vs' } ∧ es'.length = vs'.length ∧
          es'.zip vs' = (es.zip vs).filter (·.1 != frm)) ∧
      ((∀ es vs, old.stmt ≠ .phi es vs) ∨ ¬ InPhiBlock s.ir b idx → new = old)

/-- `kill_edge!` on IR with a reducible CFG, after any other calls: a statement stays as it is,
apart from the edges of φ-nodes, or it is in a block that no path from block 1 reaches over the
edges that are left. The assumptions on the CFG are those of `KillEdgesReducible`. -/
def KillsOnlyUnreachable : Prop :=
  ∀ (blocks blocks' : Blocks) (reach reach' : CFGReachability) (ks : List (Int × Int)) (frm to : Int)
    (s s' : IRSV),
    CFGOk blocks → StateOK blocks reach → DomtreeOK (Edge blocks) reach.domtree → Reducible (Edge blocks) →
    (∀ x y, Edge blocks x y → Path (Edge blocks) y → Path (Edge blocks) x) →
    ((frm, to) :: ks).Nodup → (∀ k ∈ (frm, to) :: ks, Edge blocks k.1 k.2) →
    killAll blocks reach ks = .ok (blocks', reach') →
    s.reach = some reach' → s.ir.cfg.domBlocks = blocks' → 0 ∈ predsAt blocks' 1 →
    s.ir.newNodes = #[] → (∀ bb b, at? s.ir.cfg.blocks bb = some b → b.first ≤ b.last) →
    s.killEdge frm to = .ok s' →
    ∀ idx old, at? s.ir.stmts idx = some old → ∃ new, at? s'.ir.stmts idx = some new ∧
      (new = old ∨ (old.stmt.isPhi = true ∧ ∃ es vs, new = { old with stmt := .phi es vs }) ∨
        ∃ bb b, at? s.ir.cfg.blocks bb = some b ∧ b.first ≤ idx ∧ idx ≤ b.last ∧
          ¬ Path (fun x y => Edge blocks x y ∧ (x, y) ∉ (frm, to) :: ks) bb)

/-! ## `update_phi!` -/

/-- What `update_phi!` does to a statement it reaches. -/
def dropEdge (frm : Int) (inst : Inst) : Inst :=
  match inst.stmt with
  | .phi es vs =>
    match es.findIdx? (· == frm) with
    | some k => { inst with stmt := .phi (es.eraseIdx k) (vs.eraseIdx k) }
    | none => inst
  | _ => inst

theorem dropEdge_spec (frm : Int) (inst : Inst) : dropEdge frm inst = inst ∨
    (inst.stmt.isPhi = true ∧ ∃ es vs, dropEdge frm inst = { inst with stmt := .phi es vs }) := by
  unfold dropEdge
  split
  · rename_i h
    split
    · exact .inr ⟨by rw [h]; rfl, _, _, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

theorem erase_zip (frm : Int) : ∀ (es : List Int) (vs : List (Option Opnd)), es.Nodup → es.length = vs.length →
    match es.findIdx? (· == frm) with
    | some k => (es.eraseIdx k).length = (vs.eraseIdx k).length ∧
        (es.eraseIdx k).zip (vs.eraseIdx k) = (es.zip vs).filter (·.1 != frm)
    | none => es.zip vs = (es.zip vs).filter (·.1 != frm)
  | [], vs, _, _ => by simp
  | e :: es, [], _, hl => by simp at hl
  | e :: es, v :: vs, hn, hl => by
    simp only [List.nodup_cons] at hn
    have ih := erase_zip frm es vs hn.2 (by simpa using hl)
    rw [List.findIdx?_cons]
    by_cases he : e = frm
    · subst he
      simp only [beq_self_eq_true, ite_true, List.eraseIdx_cons_zero, List.zip_cons_cons]
      refine ⟨by simpa using hl, ?_⟩
      rw [List.filter_cons_of_neg (by simp)]
      symm; rw [List.filter_eq_self]
      rintro ⟨x, y⟩ hx
      have := (List.of_mem_zip hx).1
      simp only [bne_iff_ne, ne_eq]; rintro rfl; exact hn.1 this
    · have hb : (e == frm) = false := by simpa using he
      simp only [hb, Bool.false_eq_true, ite_false]
      cases h : es.findIdx? (· == frm) with
      | none =>
        rw [h] at ih
        simp only [Option.map_none, List.zip_cons_cons]
        rw [List.filter_cons_of_pos (by simpa using he)]
        exact congrArg _ ih
      | some k =>
        rw [h] at ih
        simp only [Option.map_some, List.eraseIdx_cons_succ, List.length_cons, List.zip_cons_cons]
        rw [List.filter_cons_of_pos (by simpa using he)]
        exact ⟨congrArg _ ih.1, congrArg _ ih.2⟩

theorem dropEdge_zip {frm : Int} {inst : Inst} {es : List Int} {vs : List (Option Opnd)}
    (hst : inst.stmt = .phi es vs) (hn : es.Nodup) (hl : es.length = vs.length) :
    ∃ es' vs', dropEdge frm inst = { inst with stmt := .phi es' vs' } ∧ es'.length = vs'.length ∧
      es'.zip vs' = (es.zip vs).filter (·.1 != frm) := by
  have h := erase_zip frm es vs hn hl
  cases hk : es.findIdx? (· == frm) with
  | some k =>
    rw [hk] at h
    exact ⟨_, _, by unfold dropEdge; rw [hst]; simp only [hk], h⟩
  | none =>
    rw [hk] at h
    exact ⟨es, vs, by unfold dropEdge; rw [hst]; simp only [hk]; rw [← hst], hl, h⟩

/-- The loop of `update_phi!` over the statements `l`. -/
theorem updatePhis_spec (frm : Int) : ∀ (l : List Int) (s s' : IRSV), l.Nodup → s.ir.newNodes = #[] →
    updatePhis frm l s = .ok s' → s'.ir.newNodes = #[] ∧ s'.ir.cfg = s.ir.cfg ∧
    ∀ idx old, instAt s.ir idx = some old → ∃ new, instAt s'.ir idx = some new ∧
      ((∃ pre post, l = pre ++ idx :: post ∧
        ∀ j ∈ pre, ∀ inst, instAt s.ir j = some inst → inst.stmt.isValidPhiblock = true) → new = dropEdge frm old) ∧
      (¬ (∃ pre post, l = pre ++ idx :: post ∧
        ∀ j ∈ pre, ∀ inst, instAt s.ir j = some inst → inst.stmt.isValidPhiblock = true) → new = old)
  | [], s, s', _, hp, h => by
    simp only [updatePhis] at h; cases pok.mp h
    exact ⟨hp, rfl, fun idx old ho => ⟨old, ho, by rintro ⟨pre, post, h, -⟩; simp at h, fun _ => rfl⟩⟩
  | i :: l, s, s', hn, hp, h => by
    simp only [List.nodup_cons] at hn
    simp only [updatePhis] at h
    obtain ⟨inst, h1, h⟩ := bok.mp h
    have hi := get_ok hp h1
    split at h
    · -- the first statement that no φ-node can follow
      rename_i hv
      cases pok.mp h
      refine ⟨hp, rfl, fun idx old ho => ⟨old, ho, ?_, fun _ => rfl⟩⟩
      rintro ⟨pre, post, he, hall⟩
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, -⟩ := he
        rw [ho] at hi; cases hi
        unfold dropEdge; split
        · rename_i e; simp [e, Stmt.isValidPhiblock] at hv
        · rfl
      | cons j pre =>
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, -⟩ := he
        have := hall i (by simp) inst hi
        simp [this] at hv
    · rename_i hv
      have hv : inst.stmt.isValidPhiblock = true := by simpa using hv
      -- the rest, from a state that differs from `s` in statement `i` only
      have key : ∀ (s1 : IRSV), s1.ir.newNodes = #[] → s1.ir.cfg = s.ir.cfg →
          (∀ j, instAt s1.ir j = if j = i then some (dropEdge frm inst) else instAt s.ir j) →
          (dropEdge frm inst).stmt.isValidPhiblock = true → updatePhis frm l s1 = .ok s' →
          s'.ir.newNodes = #[] ∧ s'.ir.cfg = s.ir.cfg ∧
          ∀ idx old, instAt s.ir idx = some old → ∃ new, instAt s'.ir idx = some new ∧
            ((∃ pre post, i :: l = pre ++ idx :: post ∧
              ∀ j ∈ pre, ∀ inst, instAt s.ir j = some inst → inst.stmt.isValidPhiblock = true) → new = dropEdge frm old) ∧
            (¬ (∃ pre post, i :: l = pre ++ idx :: post ∧
              ∀ j ∈ pre, ∀ inst, instAt s.ir j = some inst → inst.stmt.isValidPhiblock = true) → new = old) := by
        intro s1 hp1 hc1 hs1 hv1 h
        obtain ⟨g1, g2, g3⟩ := updatePhis_spec frm l s1 s' hn.2 hp1 h
        refine ⟨g1, g2.trans hc1, fun idx old ho => ?_⟩
        by_cases hx : idx = i
        · subst hx
          rw [hi] at ho; cases ho
          obtain ⟨new, h2, -, h3⟩ := g3 idx (dropEdge frm inst) (by rw [hs1]; simp)
          have h4 := h3 (by rintro ⟨pre, post, he, -⟩; exact hn.1 (by rw [he]; simp))
          exact ⟨new, h2, fun _ => h4, fun h => (h ⟨[], l, rfl, by simp⟩).elim⟩
        · obtain ⟨new, h2, h3, h4⟩ := g3 idx old (by rw [hs1, ite_eq_right hx]; exact ho)
          have iff : (∃ pre post, i :: l = pre ++ idx :: post ∧
                ∀ j ∈ pre, ∀ inst, instAt s.ir j = some inst → inst.stmt.isValidPhiblock = true) ↔
              ∃ pre post, l = pre ++ idx :: post ∧
                ∀ j ∈ pre, ∀ inst, instAt s1.ir j = some inst → inst.stmt.isValidPhiblock = true := by
            constructor
            · rintro ⟨pre, post, he, hall⟩
              cases pre with
              | nil => simp only [List.nil_append, List.cons.injEq] at he; exact (hx he.1.symm).elim
              | cons j pre =>
                simp only [List.cons_append, List.cons.injEq] at he
                refine ⟨pre, post, he.2, fun k hk inst' hk' => ?_⟩
                have : k ≠ i := by rintro rfl; exact hn.1 (by rw [he.2]; simp [hk])
                rw [hs1, ite_eq_right this] at hk'
                exact hall k (by simp [hk]) inst' hk'
            · rintro ⟨pre, post, he, hall⟩
              refine ⟨i :: pre, post, by rw [he]; rfl, fun k hk inst' hk' => ?_⟩
              rcases List.mem_cons.mp hk with rfl | hk
              · rw [hi] at hk'; cases hk'; exact hv
              · have : k ≠ i := fun e => hn.1 (by rw [he, ← e]; exact List.mem_append_left _ hk)
                exact hall k hk inst' (by rw [hs1, ite_eq_right this]; exact hk')
          exact ⟨new, h2, fun h => h3 (iff.mp h), fun h => h4 fun h' => h (iff.mpr h')⟩
      have same : dropEdge frm inst = inst → ∀ j, instAt s.ir j =
          if j = i then some (dropEdge frm inst) else instAt s.ir j := by
        intro e j; split
        · rename_i hj; subst hj; rw [e]; exact hi
        · rfl
      split at h
      · rename_i es vs hst
        split at h
        · rename_i k hk
          obtain ⟨ir, h2, h⟩ := bok.mp h
          obtain ⟨old, h3, S⟩ := modify_ok hp h2
          rw [hi] at h3; cases h3
          have e : dropEdge frm inst = { inst with stmt := .phi (es.eraseIdx k) (vs.eraseIdx k) } := by
            unfold dropEdge; rw [hst]; simp only [hk]
          exact key _ (by exact S.pending) (by exact S.cfg) (by rw [e]; exact S.stmts) (by rw [e]; rfl) h
        · rename_i hk
          have e : dropEdge frm inst = inst := by unfold dropEdge; rw [hst]; simp only [hk]
          exact key s hp rfl (same e) (by rw [e]; exact hv) h
      · rename_i hst
        have e : dropEdge frm inst = inst := by
          unfold dropEdge; split
          · rename_i es vs h'; exact (hst es vs h').elim
          · rfl
        exact key s hp rfl (same e) (by rw [e]; exact hv) h

theorem nodup_irange (a b : Int) : (irange a b).Nodup := by
  unfold irange
  refine List.Pairwise.map _ (fun x y h => ?_) List.nodup_range
  intro h'; exact h (by omega)

theorem irange_split {a b idx : Int} {pre post : List Int} (h : irange a b = pre ++ idx :: post) :
    ∀ j, j ∈ pre ↔ a ≤ j ∧ j < idx := by
  have hs : (irange a b).Pairwise (· < ·) := by
    unfold irange
    exact List.Pairwise.map _ (fun x y h => by omega) List.pairwise_lt_range
  rw [h, List.pairwise_append] at hs
  obtain ⟨-, h2, h3⟩ := hs
  rw [List.pairwise_cons] at h2
  intro j
  constructor
  · intro hj
    have : j ∈ irange a b := by rw [h]; simp [hj]
    exact ⟨(mem_irange.mp this).1, h3 j hj idx (by simp)⟩
  · rintro ⟨h4, h5⟩
    have : idx ∈ irange a b := by rw [h]; simp
    have : j ∈ irange a b := by rw [mem_irange] at this ⊢; omega
    rw [h] at this
    rcases List.mem_append.mp this with h6 | h6
    · exact h6
    · rcases List.mem_cons.mp h6 with h6 | h6
      · omega
      · have := h2.1 j h6; omega

theorem inPhiBlock_iff {ir : IRCode} {b : SBlock} {idx : Int} : InPhiBlock ir b idx ↔
    ∃ pre post, irange b.first b.last = pre ++ idx :: post ∧
      ∀ j ∈ pre, ∀ inst, instAt ir j = some inst → inst.stmt.isValidPhiblock = true := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨pre, post, h⟩ := List.append_of_mem (mem_irange.mpr ⟨h1, h2⟩)
    exact ⟨pre, post, h, fun j hj inst hi => by
      have := (irange_split h j).mp hj
      exact h3 j inst this.1 this.2 hi⟩
  · rintro ⟨pre, post, h, h3⟩
    have : idx ∈ irange b.first b.last := by rw [h]; simp
    rw [mem_irange] at this
    exact ⟨this.1, this.2, fun j inst h4 h5 h6 => h3 j ((irange_split h j).mpr ⟨h4, h5⟩) inst h6⟩

theorem updatePhiSpec : UpdatePhiSpec := by
  intro s s' frm to b hp hb h idx old ho
  simp only [updatePhi] at h
  obtain ⟨_, h1, h⟩ := bok.mp h
  cases pok.mp h1
  obtain ⟨b', h2, h⟩ := bok.mp h
  rw [aget_some hb] at h2; cases h2
  obtain ⟨-, -, h3⟩ := updatePhis_spec frm _ s s' (nodup_irange _ _) hp h
  obtain ⟨new, h4, h5, h6⟩ := h3 idx old ho
  refine ⟨new, h4, fun es vs hst hin hn hl => ?_, fun hor => ?_⟩
  · rw [h5 (inPhiBlock_iff.mp hin)]
    exact dropEdge_zip hst hn hl
  · by_cases hin : InPhiBlock s.ir b idx
    · rw [h5 (inPhiBlock_iff.mp hin)]
      unfold dropEdge; split
      · rename_i es vs hst; exact (hor.resolve_right (fun h => h hin) es vs hst).elim
      · rfl
    · exact h6 fun h => hin (inPhiBlock_iff.mpr h)

/-! ## The blocks that `kill_edge!` kills -/

/-- `old` became `new`, or it is in a block that is not reached. -/
def Kept (dead : Int → Prop) (idx : Int) (old new : Inst) : Prop :=
  new = old ∨ (old.stmt.isPhi = true ∧ ∃ es vs, new = { old with stmt := .phi es vs }) ∨ dead idx

theorem Kept.trans {dead : Int → Prop} {idx : Int} {a b c : Inst} (h : Kept dead idx a b)
    (h' : Kept dead idx b c) : Kept dead idx a c := by
  rcases h with rfl | ⟨h1, es, vs, rfl⟩ | h
  · exact h'
  · rcases h' with rfl | ⟨-, es', vs', rfl⟩ | h'
    · exact .inr (.inl ⟨h1, es, vs, rfl⟩)
    · exact .inr (.inl ⟨h1, es', vs', rfl⟩)
    · exact .inr (.inr h')
  · exact .inr (.inr h)

/-- Two IRs with the same blocks, whose statements are kept or not reached. -/
structure KeptIR (dead : Int → Prop) (ir ir' : IRCode) : Prop where
  pending : ir'.newNodes = #[]
  cfg : ir'.cfg = ir.cfg
  insts : ∀ idx old, instAt ir idx = some old → ∃ new, instAt ir' idx = some new ∧ Kept dead idx old new

theorem KeptIR.refl {dead : Int → Prop} {ir : IRCode} (hp : ir.newNodes = #[]) : KeptIR dead ir ir :=
  ⟨hp, rfl, fun _ old h => ⟨old, h, .inl rfl⟩⟩

theorem KeptIR.trans {dead : Int → Prop} {a b c : IRCode} (h : KeptIR dead a b) (h' : KeptIR dead b c) :
    KeptIR dead a c :=
  ⟨h'.pending, h'.cfg.trans h.cfg, fun idx old ho => by
    obtain ⟨mid, h1, h2⟩ := h.insts idx old ho
    obtain ⟨new, h3, h4⟩ := h'.insts idx mid h1
    exact ⟨new, h3, h2.trans h4⟩⟩

section
variable {U : Int → Prop} {blocks : Array SBlock}

/-- Statement `idx` is in a block of `U`. -/
def InDead (U : Int → Prop) (blocks : Array SBlock) (idx : Int) : Prop :=
  ∃ bb b, at? blocks bb = some b ∧ b.first ≤ idx ∧ idx ≤ b.last ∧ U bb

theorem killBlock_kept {ir ir' : IRCode} {bb : Int} (hp : ir.newNodes = #[]) (hc : ir.cfg.blocks = blocks)
    (hne : ∀ bb b, at? blocks bb = some b → b.first ≤ b.last) (hU : U bb) (h : killBlock ir bb = .ok ir') :
    KeptIR (InDead U blocks) ir ir' ∧ 1 ≤ bb := by
  obtain ⟨b, hb, h1, -⟩ := killBlock_ok hp h
  rw [hc] at hb
  obtain ⟨g1, g2, -, -, g5⟩ := h1 (hne bb b hb)
  refine ⟨⟨g1, g2, fun idx old ho => ?_⟩, (at?_range hb).1⟩
  rw [g5, ho]
  split
  · rename_i hr
    exact ⟨_, rfl, .inr (.inr ⟨bb, b, hb, hr.1, hr.2, hU⟩)⟩
  · exact ⟨old, rfl, .inl rfl⟩

theorem updatePhi_kept {s s' : IRSV} {np : Bool} {frm to : Int} (hp : s.ir.newNodes = #[])
    (hc : s.ir.cfg.blocks = blocks) (hne : ∀ bb b, at? blocks bb = some b → b.first ≤ b.last)
    (hU : np = true → U to) (h : updatePhi s np frm to = .ok s') : KeptIR (InDead U blocks) s.ir s'.ir := by
  have phis : ∀ (l : List Int) (s s' : IRSV), l.Nodup → s.ir.newNodes = #[] → updatePhis frm l s = .ok s' →
      KeptIR (InDead U blocks) s.ir s'.ir := by
    intro l s s' hn hp h
    obtain ⟨g1, g2, g3⟩ := updatePhis_spec frm l s s' hn hp h
    refine ⟨g1, g2, fun idx old ho => ?_⟩
    obtain ⟨new, h1, h2, h3⟩ := g3 idx old ho
    refine ⟨new, h1, ?_⟩
    by_cases hr : (∃ pre post, l = pre ++ idx :: post ∧
        ∀ j ∈ pre, ∀ inst, instAt s.ir j = some inst → inst.stmt.isValidPhiblock = true)
    · rw [h2 hr]
      rcases dropEdge_spec frm old with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · exact .inl (h3 hr)
  unfold updatePhi at h
  split at h
  · rename_i hnp
    simp only [bok, mok] at h
    obtain ⟨m, ⟨ir, h3, rfl⟩, b, -, h2⟩ := h
    have K := (killBlock_kept hp hc hne (hU hnp) h3).1
    exact K.trans (phis _ _ _ (nodup_irange _ _) K.pending h2)
  · simp only [bok, pok] at h
    obtain ⟨m, rfl, b, -, h2⟩ := h
    exact phis _ _ _ (nodup_irange _ _) hp h2

theorem runKillLog_kept {preds : Blocks} {frm to : Int} (hne : ∀ bb b, at? blocks bb = some b → b.first ≤ b.last)
    (hpred : ∀ (t : Int) (b : BasicBlock) (dead : List Int), at? preds t = some b → (∀ x ∈ dead, 1 ≤ x ∧ U x) →
      (b.preds.all fun p => dead.contains p || (p == frm && t == to)) = true → U t) :
    ∀ (l : List KillEvent) (dead : List Int) (s s' : IRSV), s.ir.newNodes = #[] → s.ir.cfg.blocks = blocks →
      (∀ x ∈ dead, 1 ≤ x ∧ U x) → (∀ b, .block b ∈ l → U b) → runKillLog preds frm to l dead s = .ok s' →
      KeptIR (InDead U blocks) s.ir s'.ir
  | [], _, s, s', hp, _, _, _, h => by
    simp only [runKillLog] at h; cases pok.mp h; exact .refl hp
  | .block b :: l, dead, s, s', hp, hc, hd, hl, h => by
    simp only [runKillLog] at h
    obtain ⟨ir, h1, h⟩ := bok.mp h
    obtain ⟨K, hb⟩ := killBlock_kept hp hc hne (hl b (by simp)) h1
    refine K.trans (runKillLog_kept hne hpred l _ _ s' K.pending (by show ir.cfg.blocks = _; rw [K.cfg]; exact hc) ?_
      (fun b hb => hl b (by simp [hb])) h)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hb, hl x (by simp)⟩
    · exact hd x hx
  | .edge f t :: l, dead, s, s', hp, hc, hd, hl, h => by
    simp only [runKillLog] at h
    obtain ⟨tb, h1, h⟩ := bok.mp h
    obtain ⟨m, h2, h⟩ := bok.mp h
    have K := updatePhi_kept hp hc hne (fun hnp => hpred t tb dead (aget_iff.mp h1) hd hnp) h2
    exact K.trans (runKillLog_kept hne hpred l dead m s' K.pending (by rw [K.cfg]; exact hc) hd
      (fun b hb => hl b (by simp [hb])) h)
end

theorem killsOnlyUnreachable : KillsOnlyUnreachable := by
  intro blocks blocks' reach reach' ks frm to s s' ok st hdt hr nd hnd hks hall hsr hsb h0 hp hne h
  have B : Between (Edge blocks) (Edge blocks) reach.domtree blocks.size blocks reach :=
    ⟨ok, st, rfl, rfl, fun _ _ e => e, fun _ _ e _ => e, fun _ _ _ e => e, fun x y e => by
      obtain ⟨_, h⟩ := at?_of_mem_succs ((ok.match_ x y e.1).mpr e.2); exact at?_range h, nd⟩
  simp only [List.nodup_cons] at hnd
  obtain ⟨b1, r1, h1, B1⟩ := killAll_spec hdt hr ks _ _ _ B hnd.2 (fun k hk => hks k (List.mem_cons_of_mem _ hk))
  rw [hall] at h1; cases h1
  have hft : Edge blocks frm to ∧ (frm, to) ∉ ks := ⟨hks (frm, to) (by simp), hnd.1⟩
  obtain ⟨k, h2, -, hlog⟩ := killEdge_step hdt hr B1 hft
  have hE : (fun x y => Edge blocks x y ∧ (x, y) ∉ (frm, to) :: ks) =
      fun x y => (Edge blocks x y ∧ (x, y) ∉ ks) ∧ ¬ (x = frm ∧ y = to) := by
    funext x y; simp only [List.mem_cons, Prod.mk.injEq, not_or, and_assoc, eq_iff_iff]
    exact ⟨fun h => ⟨h.1, h.2.2, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1⟩⟩
  rw [hE]
  simp only [IRSV.killEdge, IRSV.getReach, hsr, hsb] at h
  obtain ⟨_, h3, h⟩ := bok.mp h
  cases pok.mp h3
  obtain ⟨k', h4, h⟩ := bok.mp h
  rw [h2] at h4; cases h4
  have hne' : ∀ bb b, at? (withBlocks s.ir.cfg k.blocks).blocks bb = some b → b.first ≤ b.last := by
    intro bb b hb
    obtain ⟨b0, h5, h6, h7⟩ := withBlocks_at hb
    rw [← h6, ← h7]; exact hne bb b0 h5
  have K := runKillLog_kept (U := fun bb => ¬ Path (fun x y => (Edge blocks x y ∧ (x, y) ∉ ks) ∧ ¬ (x = frm ∧ y = to)) bb)
    (blocks := (withBlocks s.ir.cfg k.blocks).blocks) hne' (by
      intro t b dead hb hd hall p
      have hmem : ∀ x ∈ predsAt blocks' t, x ∈ dead ∨ (x = frm ∧ t = to) := by
        intro x hx
        rw [predsAt_of hb] at hx
        rw [Array.all_eq_true_iff_forall_mem] at hall
        simpa using hall x (by simpa using hx)
      by_cases ht : t = 1
      · subst ht
        rcases hmem 0 h0 with h | ⟨h, -⟩
        · have := (hd 0 h).1; omega
        · exact hft.1.1 h.symm
      · obtain ⟨x, hx, he⟩ := p.last ht
        have hx := hx.mono fun _ _ e => e.1
        have hx' : Path (Edge blocks') x :=
          (path_iff B1.sub B1.keep x).mpr (hx.mono fun _ _ e => e.1)
        rcases hmem x (B1.keep x t hx' he.1).2 with h | h
        · exact (hd x h).2 hx
        · exact he.2 h)
    k.log.toList [] _ s' (by exact hp) rfl (by simp) (fun b hb => hlog b (by simpa using hb)) h
  intro idx old ho
  obtain ⟨new, h5, h6⟩ := K.insts idx old ho
  refine ⟨new, h5, ?_⟩
  rcases h6 with h6 | h6 | ⟨bb, b, hb, h7, h8, h9⟩
  · exact .inl h6
  · exact .inr (.inl h6)
  · obtain ⟨b0, g1, g2, g3⟩ := withBlocks_at hb
    exact .inr (.inr ⟨bb, b0, g1, by omega, by omega, h9⟩)

end JuliaLean.Proofs.Compiler.src.ssair.irinterp
