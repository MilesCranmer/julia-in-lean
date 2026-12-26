import JuliaLean.Proofs.Compiler.src.inferencestate.Worklist
import JuliaLean.Proofs.Compiler.src.ssair.irinterp.Steps

/-!
The order in which `scan!` visits the blocks. No edge is missed: a scan that stops at a backedge has
put every other successor on the worklist, and the second scan goes on from there. This holds
although the worklist can lose its greatest element (`compiler-inferencestate-bsbmp-max-lost`):
`process_terminator!` never pushes in the order that does it.
-/

namespace JuliaLean.Proofs.Compiler.src.ssair.irinterp

open JuliaLean.Compiler.Optimize hiding Stmt
open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR JuliaLean.Compiler.ssair.irinterp
open JuliaLean.Compiler.inferencestate JuliaLean.Proofs.Compiler.src.inferencestate

/-! ## Statements -/

/-- A list of visits: the block, and the successors of its last statement at the time that
`process_terminator!` saw it. There is an entry for every call of the callback. -/
abbrev Log := List (Int × List Int)

/-- The callback `cb` with a log of the visits. -/
def logged {σ : Type} (irOf : σ → IRCode) (cb : (idx lstmt bb : Int) → σ → JM (Option Bool × σ))
    (idx lstmt bb : Int) (s : σ × Log) : JM (Option Bool × (σ × Log)) := do
  let (r, s') ← cb idx lstmt bb s.1
  let succs ← if r == some true && idx == lstmt then
      do pure (termSuccs (← (irOf s').get idx).stmt bb)
    else pure []
  return (r, (s', s.2 ++ [(bb, succs)]))

/-- The blocks of the log. -/
def Log.blocks (log : Log) : List Int := log.map (·.1)

/-- Every successor of a visited block is visited later. So the visited blocks form no cycle. -/
def Log.Ordered (log : Log) : Prop :=
  ∀ pre bb succs post, log = pre ++ (bb, succs) :: post → ∀ t ∈ succs, t ∈ Log.blocks post

/-- Block 1 is visited, and so is every successor of a visited block. -/
def Log.Closed (log : Log) : Prop :=
  1 ∈ log.blocks ∧ ∀ bb succs, (bb, succs) ∈ log → ∀ t ∈ succs, t ∈ log.blocks

/-- There are no pending nodes and no empty blocks, no block ends inside another one, and control
only goes to blocks that exist. -/
structure ScanOk (ir : IRCode) : Prop where
  pending : ir.newNodes = #[]
  nonempty : ∀ bb b, at? ir.cfg.blocks bb = some b → b.first ≤ b.last
  apart : ∀ bb b bb' b', at? ir.cfg.blocks bb = some b → at? ir.cfg.blocks bb' = some b' →
    ¬ (b.first ≤ b'.last ∧ b'.last < b.last)
  succs : ∀ bb b inst, at? ir.cfg.blocks bb = some b → at? ir.stmts b.last = some inst →
    ∀ t ∈ termSuccs inst.stmt bb, 1 ≤ t ∧ t ≤ ir.cfg.blocks.size

/-- The first scan and, when it stops at a backedge, the second one, with a log of the two. The other
log is that of `populate_def_use_map!`. The calls are those of `irAbstractConstantPropagation` and
`slowPath`. -/
def loggedScans (I : Interp) (ext : Option (List Int)) (sv : IRSV) : JM (Bool × Log × Log) := do
  let irOf : ScanState → IRCode := (·.sv.ir)
  let (completed, sc, st, log) ← scan (fun s => irOf s.1) (logged irOf (fastStep I ext)) true
    (scanFuel sv.ir) (BBScanner.new sv.ir.cfg.blocks.size) (⟨sv, BSBMP.new 0, []⟩, [])
  if completed then return (true, log, [])
  let st := { st with stmtIp := BSBMP.new st.sv.ir.stmts.size }
  let (_, sc, st, log) ← scan (fun s => irOf s.1) (logged irOf slowStep) false (scanFuel st.sv.ir) sc (st, log)
  let s := { st.sv with tpdum := ← st.sv.tpdum.complete! }
  let (_, _, _, uses) ← scan (fun s => IRSV.ir s.1) (logged IRSV.ir populateStep) false (scanFuel s.ir)
    sc.restart (s, [])
  return (false, log, uses)

/-- The two scans of `ir_abstract_constant_propagation` together visit block 1 and every successor
of a block they visit, so they miss no edge. When the first scan runs to its end, it also visited
every successor after the block, so it met no backedge. When it does not, `populate_def_use_map!`
too visits block 1 and every successor of a block it visits. -/
def ScansCoverEdges : Prop :=
  ∀ (I : Interp) (ext : Option (List Int)) (sv : IRSV) (completed : Bool) (log uses : Log),
    ScanOk sv.ir → sv.ir.cfg.blocks.size ≠ 0 → loggedScans I ext sv = .ok (completed, log, uses) →
    log.Closed ∧ (completed = true → log.Ordered) ∧ (completed = false → uses.Closed)

section
variable {σ : Type} {irOf : σ → IRCode} {cb : (idx lstmt bb : Int) → σ → JM (Option Bool × σ)} {fwd : Bool}

theorem scanStmts_logged {bb l : Int} : ∀ {L : List Int} {sc sc' : BBScanner} {s s' : σ} {e : ScanEnd}
    (log : Log), scanStmts irOf cb fwd bb l L sc s = .ok (e, sc', s') →
    ∃ log', scanStmts (fun s => irOf s.1) (logged irOf cb) fwd bb l L sc (s, log) = .ok (e, sc', (s', log'))
  | [], sc, sc', s, s', e, log, h => by
    simp only [scanStmts] at h; cases pok.mp h; exact ⟨log, rfl⟩
  | i :: L, sc, sc', s, s', e, log, h => by
    simp only [scanStmts] at h
    obtain ⟨⟨r, s1⟩, h1, h⟩ := bok.mp h
    match r with
    | none | some false =>
      cases pok.mp h
      exact ⟨log ++ [(bb, [])], by simp only [scanStmts, logged, h1, bind, Except.bind]; rfl⟩
    | some true =>
      dsimp only at h
      split at h
      · rename_i hi
        obtain ⟨inst, h2, h⟩ := bok.mp h
        split at h
        · rename_i hb
          cases pok.mp h
          exact ⟨log ++ [(bb, termSuccs inst.stmt bb)], by
            simp only [scanStmts, logged, h1, h2, hi, bind, Except.bind, pure, Except.pure, hb, ite_true,
              beq_self_eq_true, Bool.and_self]⟩
        · rename_i hb
          obtain ⟨log', h3⟩ := scanStmts_logged (log ++ [(bb, termSuccs inst.stmt bb)]) h
          exact ⟨log', by
            rw [← h3]
            simp only [scanStmts, logged, h1, h2, hi, bind, Except.bind, pure, Except.pure, hb, ite_true,
              beq_self_eq_true, Bool.and_self, ite_false, Bool.false_eq_true]⟩
      · rename_i hi
        obtain ⟨log', h3⟩ := scanStmts_logged (log ++ [(bb, [])]) h
        exact ⟨log', by
          rw [← h3]
          simp only [scanStmts, logged, h1, hi, bind, Except.bind, pure, Except.pure, Bool.and_false,
            ite_false, Bool.false_eq_true]⟩

/-- The log changes nothing: a scan gives the same result with it. -/
theorem scan_logged : ∀ {fuel : Nat} {sc sc' : BBScanner} {s s' : σ} {b : Bool} (log : Log),
    scan irOf cb fwd fuel sc s = .ok (b, sc', s') →
    ∃ log', scan (fun s => irOf s.1) (logged irOf cb) fwd fuel sc (s, log) = .ok (b, sc', (s', log'))
  | 0, _, _, _, _, _, _, h => by simp [scan, outOfBudget, throw, throwThe, MonadExceptOf.throw] at h
  | fuel + 1, sc, sc', s, s', b, log, h => by
    simp only [scan] at h
    obtain ⟨⟨r, q1⟩, h1, h⟩ := bok.mp h
    split at h
    · rename_i hr
      dsimp only at hr
      cases pok.mp h
      exact ⟨log, by simp only [scan, h1, bind, Except.bind, hr, ite_true]; rfl⟩
    · rename_i hr
      dsimp only at hr
      obtain ⟨⟨m, q2⟩, h2, h⟩ := bok.mp h
      obtain ⟨blk, h3, h⟩ := bok.mp h
      obtain ⟨⟨e, sc1, s1⟩, h4, h⟩ := bok.mp h
      obtain ⟨log1, h5⟩ := scanStmts_logged log h4
      cases e with
      | next =>
        obtain ⟨log2, h6⟩ := scan_logged log1 h
        exact ⟨log2, by simp only [scan, h1, h2, h3, h5, bind, Except.bind, hr]; exact h6⟩
      | ret x =>
        cases pok.mp h
        exact ⟨log1, by simp only [scan, h1, h2, h3, h5, bind, Except.bind, hr]; rfl⟩
end

/-! ## The worklist -/

/-- `push!` onto a worklist keeps everything, unless its minimum is exact and larger. -/
theorem holds_push {s : BSBMP} {x y : Int} (h : s.minExact = false ∨ s.min ≤ x) (hy : Holds s y) :
    Holds (s.push x) y := by
  simp only [BSBMP.push]
  by_cases hx : x ≤ s.min
  · rw [ite_eq_left hx]
    have hc : (s.minExact && s.min < s.max && x != s.min) = false := by
      rcases h with h | h
      · simp [h]
      · have : x = s.min := by omega
        simp [this]
    simp only [hc, Bool.false_eq_true, ite_false]
    rcases hy with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · rcases h with h | h
      · rw [h] at h1; cases h1
      · exact .inl ⟨rfl, by show x ≤ s.max; omega, by show y = x; omega⟩
    · exact .inr ⟨h1, by show x ≤ y; omega⟩
  · rw [ite_eq_right hx]
    rcases hy with h1 | ⟨h1, h2⟩
    · exact .inl h1
    · exact .inr ⟨(mem_bitsetInsert _ _ _).mpr (.inr h1), h2⟩

theorem push_max (s : BSBMP) (x : Int) : (s.push x).max = s.max := by
  simp only [BSBMP.push]; repeat' split <;> rfl

/-- After a push, a push of `n` keeps everything, if `n` is where the search for the minimum
starts. -/
theorem push_min {s : BSBMP} {x n : Int} (h1 : s.minExact = false) (h2 : s.min = n) :
    (s.push x).minExact = false ∨ (s.push x).min ≤ n := by
  simp only [BSBMP.push]
  by_cases hx : x ≤ s.min
  · right; rw [ite_eq_left hx]; split <;> (show x ≤ n; omega)
  · left; rw [ite_eq_right hx]; exact h1

theorem popfirst_shape {s s' : BSBMP} {m : Int} (h : s.popfirst = .ok (m, s')) :
    s'.minExact = false ∧ s'.min = m + 1 := by
  unfold BSBMP.popfirst at h
  split at h <;>
  · obtain ⟨t, -, h⟩ := bok.mp h
    dsimp only at h
    split at h
    · obtain ⟨_, h, -⟩ := bok.mp h
      exact (nok h).elim
    · cases pok.mp h; exact ⟨rfl, rfl⟩

/-- `process_terminator!`, for the block that was just popped. -/
theorem processTerminator_spec {N bb : Int} {sc : BBScanner} {stmt : Stmt} (g : Good N sc.bbIp)
    (h1 : sc.bbIp.minExact = false) (h2 : sc.bbIp.min = bb + 1)
    (hr : ∀ t ∈ termSuccs stmt bb, 1 ≤ t ∧ t ≤ N) :
    Good N (sc.processTerminator stmt bb).2.bbIp ∧ (sc.processTerminator stmt bb).2.scanned = sc.scanned ∧
    (∀ y, Holds sc.bbIp y → Holds (sc.processTerminator stmt bb).2.bbIp y) ∧
    ∀ t ∈ termSuccs stmt bb, Holds (sc.processTerminator stmt bb).2.bbIp t ∨
      (t ∈ sc.scanned ∧ (sc.processTerminator stmt bb).1 = true) := by
  have one : ∀ (sc : BBScanner) (t : Int), Good N sc.bbIp → 1 ≤ t → t ≤ N →
      (sc.bbIp.minExact = false ∨ sc.bbIp.min ≤ t) →
      Good N (sc.scannedOrEnqueue t).2.bbIp ∧ (sc.scannedOrEnqueue t).2.scanned = sc.scanned ∧
      (∀ y, Holds sc.bbIp y → Holds (sc.scannedOrEnqueue t).2.bbIp y) ∧
      (Holds (sc.scannedOrEnqueue t).2.bbIp t ∨ (t ∈ sc.scanned ∧ (sc.scannedOrEnqueue t).1 = true)) := by
    intro sc t g h1 h2 h
    unfold BBScanner.scannedOrEnqueue
    split
    · rename_i hc
      exact ⟨g, rfl, fun _ h => h, .inr ⟨by simpa using hc, rfl⟩⟩
    · exact ⟨(g.push h1 h2).1, rfl, fun y hy => holds_push h hy, .inl (g.push h1 h2).2.1⟩
  have shape : termSuccs stmt bb = [] ∨ (∃ x, termSuccs stmt bb = [x]) ∨ ∃ x, termSuccs stmt bb = [x, bb + 1] := by
    unfold termSuccs; split
    · exact .inl rfl
    · exact .inr (.inl ⟨_, rfl⟩)
    · exact .inr (.inr ⟨_, rfl⟩)
    · split
      · exact .inr (.inr ⟨_, rfl⟩)
      · exact .inr (.inl ⟨_, rfl⟩)
    · exact .inr (.inl ⟨_, rfl⟩)
  unfold BBScanner.processTerminator
  rcases shape with e | ⟨x, e⟩ | ⟨x, e⟩ <;> rw [e] at hr ⊢
  · exact ⟨g, rfl, fun _ h => h, by simp⟩
  · have hx := hr x (by simp)
    obtain ⟨a1, a2, a3, a4⟩ := one sc x g hx.1 hx.2 (.inl h1)
    simp only [BBScanner.enqueueAll, List.mem_singleton, forall_eq, Bool.or_false]
    exact ⟨a1, a2, a3, a4⟩
  · have hx := hr x (by simp)
    have hb := hr (bb + 1) (by simp)
    obtain ⟨a1, a2, a3, a4⟩ := one sc x g hx.1 hx.2 (.inl h1)
    have hm : (sc.scannedOrEnqueue x).2.bbIp.minExact = false ∨
        (sc.scannedOrEnqueue x).2.bbIp.min ≤ bb + 1 := by
      unfold BBScanner.scannedOrEnqueue; split
      · exact .inl h1
      · exact push_min h1 h2
    obtain ⟨b1, b2, b3, b4⟩ := one (sc.scannedOrEnqueue x).2 (bb + 1) a1 hb.1 hb.2 hm
    simp only [BBScanner.enqueueAll, List.mem_cons, List.not_mem_nil, or_false, Bool.or_eq_true,
      Bool.false_eq_true]
    refine ⟨b1, b2.trans a2, fun y h => b3 y (a3 y h), ?_⟩
    rintro t (rfl | rfl)
    · rcases a4 with h | h
      · exact .inl (b3 _ h)
      · exact .inr ⟨h.1, .inl h.2⟩
    · rcases b4 with h | h
      · exact .inl h
      · exact .inr ⟨a2 ▸ h.1, .inr h.2⟩

/-! ## What the steps keep -/

/-- `ScanOk` for the ranges `R` of the blocks at the start. Blocks keep their ranges. -/
structure Keep (N : Int) (R : Int → Option (Int × Int)) (ir : IRCode) : Prop where
  pending : ir.newNodes = #[]
  ranges : ∀ bb b, at? ir.cfg.blocks bb = some b → R bb = some (b.first, b.last)
  succs : ∀ bb f l inst, R bb = some (f, l) → instAt ir l = some inst →
    ∀ t ∈ termSuccs inst.stmt bb, 1 ≤ t ∧ t ≤ N

structure RangesOk (R : Int → Option (Int × Int)) : Prop where
  nonempty : ∀ bb f l, R bb = some (f, l) → f ≤ l
  apart : ∀ bb f l bb' f' l', R bb = some (f, l) → R bb' = some (f', l') → ¬ (f ≤ l' ∧ l' < l)

/-- Statement `idx` is not the last one of a block. -/
def Inner (R : Int → Option (Int × Int)) (idx : Int) : Prop := ∀ bb f l, R bb = some (f, l) → idx ≠ l

theorem termSuccs_of_not {st : Stmt} (h : st.isTerminator = false) (bb : Int) : termSuccs st bb = [bb + 1] := by
  cases st <;> simp_all [Stmt.isTerminator, termSuccs]

theorem Edit.succs {I : Interp} {M : Int → Prop} {ir : IRCode} {idx : Int} {old new : Inst}
    (e : Edit I M ir idx old new) (bb : Int) :
    (∀ t ∈ termSuccs new.stmt bb, t ∈ termSuccs old.stmt bb) ∨ M idx := by
  cases e with
  | effects | visited | type | undef | branch => exact .inl fun _ h => h
  | const h _ => left; intro t ht; rw [termSuccs_of_not h]; exact ht
  | drop h =>
    rcases h with h | h
    · left; intro t ht; rw [termSuccs_of_not h]; exact ht
    · exact .inr h
  | branchTrue h => left; intro t ht; rw [h]; simp [termSuccs] at ht ⊢; exact .inr ht
  | branchFalse h => left; intro t ht; rw [h]; simp [termSuccs] at ht ⊢; exact .inl ht
  | stop => left; intro t ht; cases ht
  | edge h => left; intro t ht; rw [h]; exact ht

theorem withBlocks_at {cfg : SCFG} {blocks : Blocks} {i : Int} {b : SBlock}
    (h : at? (withBlocks cfg blocks).blocks i = some b) :
    ∃ b0, at? cfg.blocks i = some b0 ∧ b0.first = b.first ∧ b0.last = b.last := by
  unfold at? at h ⊢
  split at h
  · simp only [withBlocks, Array.getElem?_map, Option.map_eq_some_iff, Array.getElem?_zip_eq_some] at h
    obtain ⟨⟨b0, b1⟩, ⟨h1, -⟩, rfl⟩ := h
    exact ⟨b0, by rw [ite_eq_left ‹_›]; exact h1, rfl, rfl⟩
  · cases h

theorem Step.keep {I : Interp} {N : Int} {R : Int → Option (Int × Int)} (hR : RangesOk R) {ir ir' : IRCode}
    (s : Step I (Inner R) ir ir') (K : Keep N R ir) : Keep N R ir' := by
  refine ⟨s.pending K.pending, ?_, ?_⟩
  · cases s with
    | edit _ _ S => rw [S.cfg]; exact K.ranges
    | kill hb hr h =>
      obtain ⟨b, hb', h1, -⟩ := killBlock_ok K.pending h
      rw [hb] at hb'; cases hb'
      rw [(h1 hr).2.1]; exact K.ranges
    | cfg h =>
      intro bb b hb
      rw [h] at hb
      obtain ⟨b0, h1, h2, h3⟩ := withBlocks_at hb
      rw [← h2, ← h3]; exact K.ranges bb b0 h1
  · intro bb f l inst hbb hi
    cases s with
    | edit ho e S =>
      rw [S.stmts] at hi
      split at hi
      · rename_i hl
        cases hi; subst hl
        rcases e.succs bb with h | h
        · intro t ht; exact K.succs bb f l _ hbb ho t (h t ht)
        · exact (h bb f l hbb rfl).elim
      · exact K.succs bb f l inst hbb hi
    | @kill k b hb hr h =>
      obtain ⟨b', hb', h1, -⟩ := killBlock_ok K.pending h
      rw [hb] at hb'; cases hb'
      rw [(h1 hr).2.2.2.2] at hi
      split at hi
      · rename_i hl
        obtain ⟨old, -, rfl⟩ := Option.map_eq_some_iff.mp hi
        have : l = b.last := by
          have := hR.apart k _ _ bb f l (K.ranges k b hb) hbb
          omega
        intro t ht; simp [killed, this, termSuccs] at ht
      · exact K.succs bb f l inst hbb hi
    | cfg h => rw [h] at hi; exact K.succs bb f l inst hbb hi

theorem Steps.keep {I : Interp} {N : Int} {R : Int → Option (Int × Int)} (hR : RangesOk R) {ir ir' : IRCode}
    (s : Steps I (Inner R) ir ir') (K : Keep N R ir) : Keep N R ir' := by
  induction s with
  | refl => exact K
  | tail _ s ih => exact s.keep hR ih

/-! ## One block -/

/-- A callback that keeps the ranges and the successors, and never ends the scan with `nothing`. -/
def CbOk {σ : Type} (irOf : σ → IRCode) (cb : (idx lstmt bb : Int) → σ → JM (Option Bool × σ))
    (N : Int) (R : Int → Option (Int × Int)) : Prop :=
  ∀ idx bb f l s r s', Keep N R (irOf s) → R bb = some (f, l) → f ≤ idx → idx ≤ l →
    cb idx l bb s = .ok (r, s') → Keep N R (irOf s') ∧ r ≠ none

section
variable {σ : Type} {irOf : σ → IRCode} {cb : (idx lstmt bb : Int) → σ → JM (Option Bool × σ)}
  {N : Int} {R : Int → Option (Int × Int)} {fwd : Bool}

theorem scanStmts_spec (hcb : CbOk irOf cb N R) {bb f l : Int} (hbb : R bb = some (f, l)) :
    ∀ (init : List Int) (sc : BBScanner) (s : σ) (log : Log) (e : ScanEnd) (sc' : BBScanner) (s' : σ)
      (log' : Log), (∀ i ∈ init, f ≤ i ∧ i < l) → f ≤ l → Keep N R (irOf s) → Good N sc.bbIp →
      sc.bbIp.minExact = false → sc.bbIp.min = bb + 1 →
      scanStmts (fun s => irOf s.1) (logged irOf cb) fwd bb l (init ++ [l]) sc (s, log) =
        .ok (e, sc', (s', log')) →
      Keep N R (irOf s') ∧ Good N sc'.bbIp ∧ sc'.scanned = sc.scanned ∧
      (∀ y, Holds sc.bbIp y → Holds sc'.bbIp y) ∧ e ≠ .ret true ∧ (e = .ret false → fwd = true) ∧
      ∃ ext : Log, log' = log ++ ext ∧ ext ≠ [] ∧ (∀ p ∈ ext, p.1 = bb) ∧
        ∀ p ∈ ext, ∀ t ∈ p.2, Holds sc'.bbIp t ∨ (t ∈ sc.scanned ∧ (e = .next → fwd = false)) := by
  intro init
  induction init with
  | nil =>
    intro sc s log e sc' s' log' _ hfl K g h1 h2 h
    simp only [List.nil_append, scanStmts, logged] at h
    obtain ⟨⟨r, s1, log1⟩, h3, h⟩ := bok.mp h
    obtain ⟨⟨r', s2⟩, h4, h3⟩ := bok.mp h3
    obtain ⟨K', hr⟩ := hcb l bb f l s r' s2 K hbb hfl (Int.le_refl _) h4
    match r', hr with
    | some false, _ =>
      simp only [bok, pok, beq_self_eq_true, Bool.and_true, show ((some false : Option Bool) == some true) = false from rfl,
        Bool.false_eq_true, ite_false] at h3
      obtain ⟨_, rfl, h3⟩ := h3
      cases h3
      cases pok.mp h
      exact ⟨K', g, rfl, fun _ h => h, by simp, by simp, [(bb, [])], rfl, by simp, by simp, by simp⟩
    | some true, _ =>
      simp only [bok, pok, beq_self_eq_true, Bool.and_true, ite_true] at h3
      obtain ⟨inst, h5, _, rfl, h3⟩ := h3
      cases h3
      simp only [beq_self_eq_true, ite_true, h5, bok, Except.ok.injEq, exists_eq_left'] at h
      have hr := K'.succs bb f l inst hbb (get_ok K'.pending h5)
      obtain ⟨a1, a2, a3, a4⟩ := processTerminator_spec g h1 h2 hr
      split at h
      · rename_i hb
        cases pok.mp h
        simp only [Bool.and_eq_true] at hb
        refine ⟨K', a1, a2, a3, by simp, fun _ => hb.2, [(bb, _)], rfl, by simp, by simp, ?_⟩
        intro p hp t ht
        simp only [List.mem_singleton] at hp; subst hp
        rcases a4 t ht with h | h
        · exact .inl h
        · exact .inr ⟨h.1, by simp⟩
      · rename_i hb
        cases pok.mp h
        refine ⟨K', a1, a2, a3, by simp, by simp, [(bb, _)], rfl, by simp, by simp, ?_⟩
        intro p hp t ht
        simp only [List.mem_singleton] at hp; subst hp
        rcases a4 t ht with h | h
        · exact .inl h
        · exact .inr ⟨h.1, fun _ => by simpa [h.2] using hb⟩
  | cons i init ih =>
    intro sc s log e sc' s' log' hi hfl K g h1 h2 h
    have hil := hi i (by simp)
    have hne : (i == l) = false := by simp; omega
    simp only [List.cons_append, scanStmts, logged] at h
    obtain ⟨⟨r, s1, log1⟩, h3, h⟩ := bok.mp h
    obtain ⟨⟨r', s2⟩, h4, h3⟩ := bok.mp h3
    obtain ⟨K', hr⟩ := hcb i bb f l s r' s2 K hbb hil.1 (by omega) h4
    simp only [hne, Bool.and_false, Bool.false_eq_true, ite_false, bok, pok] at h3
    obtain ⟨_, rfl, h3⟩ := h3
    cases h3
    match r, hr with
    | some false, _ =>
      cases pok.mp h
      exact ⟨K', g, rfl, fun _ h => h, by simp, by simp, [(bb, [])], rfl, by simp, by simp, by simp⟩
    | some true, _ =>
      simp only [hne, Bool.false_eq_true, ite_false] at h
      obtain ⟨b1, b2, b3, b4, b5, b6, ext, rfl, b7, b8, b9⟩ :=
        ih sc _ _ e sc' s' log' (fun j hj => hi j (by simp [hj])) hfl K' g h1 h2 h
      refine ⟨b1, b2, b3, b4, b5, b6, (bb, []) :: ext, by simp, by simp, ?_, ?_⟩
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
        · rfl
        · exact b8 p hp
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
        · simp
        · exact b9 p hp

/-! ## The whole scan -/

/-- Every successor in the log waits on the worklist or was visited: later in the log if `ord`, and
anywhere in the log if not. -/
structure ScanInv (irOf : σ → IRCode) (N : Int) (R : Int → Option (Int × Int)) (ord : Bool)
    (sc : BBScanner) (s : σ) (log : Log) : Prop where
  keep : Keep N R (irOf s)
  good : Good N sc.bbIp
  scanned : ∀ x ∈ sc.scanned, x ∈ log.blocks
  first : Holds sc.bbIp 1 ∨ 1 ∈ log.blocks
  succs : ∀ pre bb ss post, log = pre ++ (bb, ss) :: post → ∀ t ∈ ss,
    Holds sc.bbIp t ∨ t ∈ Log.blocks post ∨ (ord = false ∧ t ∈ log.blocks)

theorem ScanInv.weaken {ord : Bool} {sc : BBScanner} {s : σ} {log : Log}
    (J : ScanInv irOf N R ord sc s log) : ScanInv irOf N R false sc s log :=
  ⟨J.keep, J.good, J.scanned, J.first, fun pre bb ss post h t ht => by
    rcases J.succs pre bb ss post h t ht with h1 | h1 | h1
    · exact .inl h1
    · refine .inr (.inr ⟨rfl, ?_⟩)
      rw [h]; simp only [Log.blocks, List.map_append, List.map_cons, List.mem_append, List.mem_cons]
      exact .inr (.inr h1)
    · exact .inr (.inr ⟨rfl, h1.2⟩)⟩

theorem blocks_append (a b : Log) : Log.blocks (a ++ b) = a.blocks ++ b.blocks := List.map_append ..

theorem scan_spec (hR : RangesOk R) (hN : 0 ≤ N) (hcb : CbOk irOf cb N R) {ord : Bool}
    (ho : ord = true → fwd = true) :
    ∀ (fuel : Nat) (sc : BBScanner) (s : σ) (log : Log) (b : Bool) (sc' : BBScanner) (s' : σ) (log' : Log),
      ScanInv irOf N R ord sc s log →
      scan (fun s => irOf s.1) (logged irOf cb) fwd fuel sc (s, log) = .ok (b, sc', (s', log')) →
      ScanInv irOf N R false sc' s' log' ∧
      (b = true → ScanInv irOf N R ord sc' s' log' ∧ ∀ x, ¬ Holds sc'.bbIp x) ∧ (b = false → fwd = true)
  | 0, _, _, _, _, _, _, _, _, h => by simp [scan, outOfBudget, throw, throwThe, MonadExceptOf.throw] at h
  | fuel + 1, sc, s, log, b, sc', s', log', J, h => by
    simp only [scan] at h
    obtain ⟨r, q1, e1, g1, h1, h2⟩ := J.good.isempty hN
    rw [e1] at h
    simp only [bok, Except.ok.injEq, exists_eq_left'] at h
    split at h
    · rename_i hr
      cases pok.mp h
      have J' : ScanInv irOf N R ord { sc with bbIp := q1 } s log :=
        ⟨J.keep, g1, J.scanned, J.first.imp (h2 _).mpr id, fun pre bb ss post e t ht =>
          (J.succs pre bb ss post e t ht).imp (h2 _).mpr id⟩
      exact ⟨J'.weaken, fun _ => ⟨J', fun x hx => h1.mp hr x ((h2 x).mp hx)⟩, by simp⟩
    · obtain ⟨⟨m, q2⟩, h3, h⟩ := bok.mp h
      obtain ⟨blk, h4, h⟩ := bok.mp h
      obtain ⟨⟨e, sc1, s1, log1⟩, h5, h⟩ := bok.mp h
      obtain ⟨p1, p2⟩ := popfirst_shape h3
      have hpop : Good N q2 ∧ ∀ x, Holds q2 x ↔ Holds q1 x ∧ x ≠ m := by
        rcases g1.popfirst hN with ⟨-, h6⟩ | ⟨m', s2, h6, h7, -, -, h8⟩
        · rw [h6] at h3; cases h3
        · rw [h6] at h3; cases h3; exact ⟨h7, h8⟩
      have hbb := J.keep.ranges m blk (aget_iff.mp h4)
      have hfl := hR.nonempty _ _ _ hbb
      have hir : irange blk.first blk.last = irange blk.first (blk.last - 1) ++ [blk.last] := by
        have hk : (blk.last - blk.first + 1).toNat = (blk.last - 1 - blk.first + 1).toNat + 1 := by omega
        simp only [irange, hk, List.range_succ, List.map_append, List.map_cons, List.map_nil,
          List.append_cancel_left_eq, List.cons.injEq, and_true]
        omega
      dsimp only at h5
      rw [hir] at h5
      obtain ⟨b1, b2, b3, b4, b5, b6, ext, rfl, b7, b8, b9⟩ := scanStmts_spec hcb hbb _ _ _ _ _ _ _ _
        (fun i hi => by rw [mem_irange] at hi; omega) hfl J.keep hpop.1 p1 p2 h5
      -- the invariant after the block
      have hmem : m ∈ Log.blocks ext := by
        obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ b7
        exact List.mem_map.mpr ⟨p, hp, b8 p hp⟩
      have hold : ∀ t, Holds sc.bbIp t → Holds sc1.bbIp t ∨ t ∈ Log.blocks ext := by
        intro t ht
        by_cases hm : t = m
        · exact .inr (hm ▸ hmem)
        · exact .inl (b4 t ((hpop.2 t).mpr ⟨(h2 t).mpr ht, hm⟩))
      have hsc : ∀ x ∈ sc1.scanned, x ∈ Log.blocks (log ++ ext) := by
        intro x hx
        rw [b3] at hx
        rw [blocks_append, List.mem_append]
        rcases (mem_bitsetInsert _ _ _).mp hx with rfl | hx
        · exact .inr hmem
        · exact .inl (J.scanned x hx)
      have hsuccs : ∀ o : Bool, (o = true → ord = true) → (e = .next ∨ o = false) →
          ScanInv irOf N R o sc1 s1 (log ++ ext) := by
        intro o ho1 ho2
        refine ⟨b1, b2, hsc, ?_, ?_⟩
        · rw [blocks_append, List.mem_append]
          rcases J.first with h6 | h6
          · exact (hold 1 h6).imp id .inr
          · exact .inr (.inl h6)
        · intro pre bb ss post heq t ht
          have new : (bb, ss) ∈ ext → Holds sc1.bbIp t ∨ t ∈ Log.blocks post ∨
              (o = false ∧ t ∈ Log.blocks (log ++ ext)) := by
            intro hin
            rcases b9 _ hin t ht with h6 | ⟨h6, h7⟩
            · exact .inl h6
            · refine .inr (.inr ⟨?_, hsc t (b3 ▸ h6)⟩)
              rcases ho2 with h8 | h8
              · cases o with
                | false => rfl
                | true => rw [ho (ho1 rfl)] at h7; cases h7 h8
              · exact h8
          rcases List.append_eq_append_iff.mp heq with ⟨a', h6, h7⟩ | ⟨c', h6, h7⟩
          · exact new (h7 ▸ by simp)
          · cases c' with
            | nil => exact new (by rw [List.nil_append] at h7; rw [← h7]; simp)
            | cons c0 c' =>
              simp only [List.cons_append, List.cons.injEq] at h7
              obtain ⟨rfl, rfl⟩ := h7
              rcases J.succs pre bb ss c' h6 t ht with h8 | h8 | ⟨h8, h9⟩
              · rcases hold t h8 with h9 | h9
                · exact .inl h9
                · exact .inr (.inl (by rw [blocks_append, List.mem_append]; exact .inr h9))
              · exact .inr (.inl (by rw [blocks_append, List.mem_append]; exact .inl h8))
              · refine .inr (.inr ⟨?_, by rw [blocks_append, List.mem_append]; exact .inl h9⟩)
                cases o with
                | false => rfl
                | true => rw [ho1 rfl] at h8; cases h8
      cases e with
      | next => exact scan_spec hR hN hcb ho fuel sc1 s1 _ b sc' s' log' (hsuccs ord id (.inl rfl)) h
      | ret x =>
        cases x with
        | true => exact (b5 rfl).elim
        | false =>
          cases pok.mp h
          exact ⟨hsuccs false (by simp) (.inr rfl), by simp, fun _ => b6 rfl⟩
end

theorem ScanInv.closed {σ : Type} {irOf : σ → IRCode} {N : Int} {R : Int → Option (Int × Int)} {ord : Bool}
    {sc : BBScanner} {s : σ} {log : Log} (J : ScanInv irOf N R ord sc s log)
    (h : ∀ x, ¬ Holds sc.bbIp x) : log.Closed ∧ (ord = true → log.Ordered) := by
  refine ⟨⟨J.first.resolve_left (h 1), fun bb ss hm t ht => ?_⟩, fun ho pre bb ss post he t ht => ?_⟩
  · obtain ⟨pre, post, he⟩ := List.append_of_mem hm
    rcases J.weaken.succs pre bb ss post he t ht with h1 | h1 | h1
    · exact (h t h1).elim
    · rw [he, blocks_append, List.mem_append]
      exact .inr (List.mem_cons_of_mem _ h1)
    · exact h1.2
  · rcases J.succs pre bb ss post he t ht with h1 | h1 | h1
    · exact (h t h1).elim
    · exact h1
    · rw [ho] at h1; cases h1.1

/-- The ranges of the blocks of `ir`. -/
def rangesOf (ir : IRCode) (bb : Int) : Option (Int × Int) :=
  (at? ir.cfg.blocks bb).map fun b => (b.first, b.last)

theorem ScanOk.ranges {ir : IRCode} (h : ScanOk ir) : RangesOk (rangesOf ir) := by
  constructor
  · intro bb f l e
    obtain ⟨b, h1, h2⟩ := Option.map_eq_some_iff.mp e
    cases h2; exact h.nonempty bb b h1
  · intro bb f l bb' f' l' e e'
    obtain ⟨b, h1, h2⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨b', h3, h4⟩ := Option.map_eq_some_iff.mp e'
    cases h2; cases h4; exact h.apart bb b bb' b' h1 h3

theorem ScanOk.keep {ir : IRCode} (h : ScanOk ir) : Keep ir.cfg.blocks.size (rangesOf ir) ir := by
  refine ⟨h.pending, fun bb b e => by simp [rangesOf, e], fun bb f l inst e hi => ?_⟩
  obtain ⟨b, h1, h2⟩ := Option.map_eq_some_iff.mp e
  cases h2; exact h.succs bb b inst h1 hi

theorem scanner_new {n : Nat} (h : n ≠ 0) :
    Good n (BBScanner.new n).bbIp ∧ Holds (BBScanner.new n).bbIp 1 := by
  have g : Good n (BSBMP.new n) := Built.good (by omega) .new
  exact ⟨(g.push (by omega) (by omega)).1, (g.push (by omega) (by omega)).2.1⟩

theorem fastStep_cbOk {I : Interp} {ext : Option (List Int)} {N : Int} {R : Int → Option (Int × Int)}
    (hR : RangesOk R) : CbOk (·.sv.ir) (fastStep I ext) N R := by
  intro idx bb f l s r s' K hbb h1 h2 h
  obtain ⟨S, hr⟩ := fastStep_steps (M := Inner R) K.pending (fun j hj hl bb' f' l' hbb' e => by
    have := hR.apart bb f l bb' f' l' hbb hbb'
    omega) h
  exact ⟨S.keep hR K, hr⟩

theorem slowStep_cbOk {N : Int} {R : Int → Option (Int × Int)} (hR : RangesOk R) :
    CbOk (·.sv.ir) slowStep N R := by
  intro idx bb f l s r s' K hbb h1 h2 h
  obtain ⟨S, hr⟩ := slowStep_steps (I := smallInterp) (M := Inner R) K.pending h
  exact ⟨S.keep hR K, by simp [hr]⟩

theorem populateStep_cbOk {N : Int} {R : Int → Option (Int × Int)} : CbOk IRSV.ir populateStep N R := by
  intro idx bb f l s r s' K _ _ _ h
  obtain ⟨h1, h2⟩ := populateStep_steps h
  rw [h1]; exact ⟨K, by simp [h2]⟩

theorem scansCoverEdges : ScansCoverEdges := by
  intro I ext sv completed log uses hok hn h
  have hR := hok.ranges
  obtain ⟨g, h1⟩ := scanner_new hn
  have J0 : ScanInv (fun s : ScanState => s.sv.ir) sv.ir.cfg.blocks.size (rangesOf sv.ir) true
      (BBScanner.new sv.ir.cfg.blocks.size) ⟨sv, BSBMP.new 0, []⟩ [] :=
    ⟨hok.keep, g, by simp [BBScanner.new], .inl h1, by simp⟩
  have full : ∀ {b : Bool}, (b = false → false = true) → b = true := by
    intro b h; cases b with
    | true => rfl
    | false => cases h rfl
  simp only [loggedScans] at h
  obtain ⟨⟨c, sc, st1, log1⟩, h2, h⟩ := bok.mp h
  obtain ⟨J1, h3, -⟩ := scan_spec hR (by omega) (fastStep_cbOk hR) (fun _ => rfl) _ _ _ _ _ _ _ _ J0 h2
  split at h
  · rename_i hc
    cases pok.mp h
    obtain ⟨J2, h4⟩ := h3 hc
    have := J2.closed h4
    exact ⟨this.1, fun _ => this.2 rfl, by simp⟩
  · obtain ⟨⟨c2, sc2, st2, log2⟩, h5, h⟩ := bok.mp h
    obtain ⟨t, -, h⟩ := bok.mp h
    obtain ⟨⟨c3, sc3, s3, log3⟩, h9, h⟩ := bok.mp h
    cases pok.mp h
    have J2 : ScanInv (fun s : ScanState => s.sv.ir) sv.ir.cfg.blocks.size (rangesOf sv.ir) false sc
        { st1 with stmtIp := BSBMP.new st1.sv.ir.stmts.size } log1 := ⟨J1.keep, J1.good, J1.scanned, J1.first, J1.succs⟩
    obtain ⟨-, h6, h7⟩ := scan_spec hR (by omega) (slowStep_cbOk hR) (by simp) _ _ _ _ _ _ _ _ J2 h5
    obtain ⟨J3, h8⟩ := h6 (full h7)
    have gr := J3.good.push (x := 1) (by omega) (by omega)
    have J4 : ScanInv IRSV.ir sv.ir.cfg.blocks.size (rangesOf sv.ir) false sc2.restart
        { st2.sv with tpdum := t } [] :=
      ⟨J3.keep, gr.1, by simp [BBScanner.restart], .inl gr.2.1, by simp⟩
    obtain ⟨-, h10, h11⟩ := scan_spec hR (by omega) populateStep_cbOk (by simp) _ _ _ _ _ _ _ _ J4 h9
    obtain ⟨J5, h12⟩ := h10 (full h11)
    exact ⟨(J3.closed h8).1, by simp, fun _ => (J5.closed h12).1⟩

end JuliaLean.Proofs.Compiler.src.ssair.irinterp
