import JuliaLean.Compiler.src.ssair.passes.Mutable
import JuliaLean.Proofs.Compiler.src.ssair.passes.Merge
import JuliaLean.Proofs.Compiler.src.ssair.passes.Refuted

/-!
The properties of SROA for mutable objects: which value a load gets, and how often an inlined
finalizer runs.
-/

namespace JuliaLean.Proofs.Compiler.src.ssair.passes.Mutable

open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR JuliaLean.Compiler.ssair.passes
open JuliaLean.Compiler.ssair.passes.Mutable JuliaLean.Compiler.Optimize

/-! ### Paths -/

/-- `path` is a list of blocks, the last one first, that starts at block 1 and follows edges. -/
def Path (blocks : Array SBlock) : List Int → Prop
  | [] => False
  | [b] => b = 1
  | b :: a :: path => (∃ ab, aget blocks a = .ok ab ∧ b ∈ ab.succs) ∧ Path blocks (a :: path)

/-- The path ends in a block that returns. -/
def Returns (ir : IRCode) (path : List Int) : Prop :=
  ∃ b bb w v, path.head? = some b ∧ aget ir.cfg.blocks b = .ok bb ∧ ir.get bb.last = .ok w ∧
    w.stmt = .ret (some v)

/-- How often `path` runs statement `i`. -/
def runs (blocks : Array SBlock) (path : List Int) (i : Int) : Nat :=
  path.countP fun b => match aget blocks b with
    | .ok bb => decide (bb.first ≤ i ∧ i ≤ bb.last)
    | .error _ => false

def UseKind.code : UseKind → Int
  | .getfield => fGetfield
  | .isdefined => fIsdefined
  | .finalizer => fFinalizer
  | .preserve | .liveness => 0

/-- Valid IR where `alloc` is an allocation and `du` has exactly the statements that use it, in
order. The allocation dominates them, and no edge comes from an unreachable block. -/
structure InputOK (ir : IRCode) (alloc : Int) (du : DefUse) : Prop where
  valid : IROK ir
  isNew : ∃ w args, ir.get alloc = .ok w ∧ w.stmt = .expr fNew args
  uses : ∀ i, (i ∈ du.defs ∨ i ∈ du.uses.map (·.2)) ↔
    ∃ w, ir.get i = .ok w ∧ .ssa alloc ∈ w.stmt.ops
  sorted : (du.uses.map (·.2)).Pairwise (· < ·)
  kinds : ∀ k i, (k, i) ∈ du.uses →
    ∃ w args, ir.get i = .ok w ∧ w.stmt = .expr (UseKind.code k) args ∧ args.count (.ssa alloc) = 1
  defs : ∀ i ∈ du.defs, ∃ w f v, ir.get i = .ok w ∧
    w.stmt = .expr fSetfield [.ssa alloc, .lit (.int f), v] ∧ v ≠ .ssa alloc
  dominated : ∀ path b bb i, Path ir.cfg.blocks (b :: path) → aget ir.cfg.blocks b = .ok bb →
    bb.first ≤ i → i ≤ bb.last → (i ∈ du.defs ∨ i ∈ du.uses.map (·.2)) →
    (bb.first ≤ alloc ∧ alloc < i) ∨ 0 < runs ir.cfg.blocks path alloc
  reachable : ∀ b path bb, Path ir.cfg.blocks (b :: path) → aget ir.cfg.blocks b = .ok bb →
    ∀ p ∈ bb.preds, p = 0 ∨ ∃ path, Path ir.cfg.blocks (p :: path)

/-! ### Finalizers -/

/-- On a path that returns, an inlined finalizer runs as often as it was registered. -/
def FinalizerRunsOnce : Prop :=
  ∀ ir alloc fin du loc after, InputOK ir alloc du → (.finalizer, fin) ∈ du.uses →
    finalizerPlace ir alloc fin du = .ok (some (loc, after)) →
    ∀ path, Path ir.cfg.blocks path → Returns ir path →
      runs ir.cfg.blocks path loc = runs ir.cfg.blocks path fin

/-- Block 1 allocates and registers the finalizer. Block 2 reads the field, and can repeat. -/
def loopIR : IRCode :=
  { stmts := #[⟨.expr fNew [.lit (.int 1)], .any, IR_FLAG_NOTHROW, 0⟩,
      ⟨.expr fFinalizer [.arg 2, .ssa 1], .any, IR_FLAG_NOTHROW, 0⟩,
      ⟨.expr fGetfield [.ssa 1, .lit (.int 1)], .any, IR_FLAG_NOTHROW, 0⟩,
      ⟨.gotoifnot (.arg 3) 2, .any, IR_FLAG_NOTHROW, 0⟩,
      ⟨.ret (some (.ssa 3)), .any, IR_FLAG_NOTHROW, 0⟩],
    argtypes := #[.any, .any, .any],
    cfg := ⟨#[⟨1, 2, #[0], #[2]⟩, ⟨3, 4, #[1, 2], #[2, 3]⟩, ⟨5, 5, #[2], #[]⟩], #[3, 5]⟩ }

def loopUses : DefUse := ⟨[(.finalizer, 2), (.getfield, 3)], []⟩

def isPlace (p : Int × Bool) : JM (Option (Int × Bool)) → Bool
  | .ok (some q) => p == q
  | _ => false

theorem loop_place : finalizerPlace loopIR 1 2 loopUses = .ok (some (3, true)) := by
  have h : isPlace (3, true) (finalizerPlace loopIR 1 2 loopUses) = true := by decide +kernel
  unfold isPlace at h
  split at h
  · rename_i h1; rw [h1]; rw [beq_iff_eq] at h; rw [← h]
  · cases h

theorem runs_pos {blocks : Array SBlock} {b i : Int} {bb : SBlock} (hb : aget blocks b = .ok bb)
    (h : bb.first ≤ i ∧ i ≤ bb.last) : ∀ {path : List Int}, b ∈ path → 0 < runs blocks path i := by
  intro path hm
  exact List.countP_pos_iff.2 ⟨b, hm, by simp [hb, h]⟩

theorem path_start {blocks : Array SBlock} : ∀ {path : List Int}, Path blocks path → 1 ∈ path
  | [], h => h.elim
  | [b], h => by have : b = 1 := h; simp [this]
  | b :: a :: path, h => List.mem_cons_of_mem _ (path_start h.2)

theorem loop_b1 : aget loopIR.cfg.blocks 1 = .ok ⟨1, 2, #[0], #[2]⟩ := rfl
theorem loop_b2 : aget loopIR.cfg.blocks 2 = .ok ⟨3, 4, #[1, 2], #[2, 3]⟩ := rfl
theorem loop_b3 : aget loopIR.cfg.blocks 3 = .ok ⟨5, 5, #[2], #[]⟩ := rfl

theorem loop_ok : InputOK loopIR 1 loopUses where
  valid := by unfold IROK; decide +kernel
  isNew := ⟨_, _, rfl, rfl⟩
  uses i := by
    constructor
    · intro h
      have : i = 2 ∨ i = 3 := by simpa [loopUses] using h
      rcases this with rfl | rfl <;> exact ⟨_, rfl, by decide⟩
    · rintro ⟨w, h, h1⟩
      obtain ⟨h2, ⟨h3, h4⟩ | ⟨-, n, h4, -⟩⟩ := get_iff.1 h
      · have h3 : i ≤ 5 := h3
        have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl
        · cases h; exact absurd h1 (by decide)
        · simp [loopUses]
        · simp [loopUses]
        · cases h; exact absurd h1 (by decide)
        · cases h; exact absurd h1 (by decide)
      · have := aget_exists.1 ⟨_, h4⟩
        have h5 : (loopIR.newNodes.size : Int) = 0 := rfl
        omega
  sorted := by decide
  kinds k i h := by
    have : (k = .finalizer ∧ i = 2) ∨ (k = .getfield ∧ i = 3) := by simpa [loopUses] using h
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, _, rfl, rfl, by decide⟩
  defs i h := by simp [loopUses] at h
  dominated path b bb i hp hb h1 h2 hu := by
    have : i = 2 ∨ i = 3 := by simpa [loopUses] using hu
    by_cases hb1 : b = 1
    · subst hb1
      obtain rfl := aget_inj loop_b1 hb
      exact .inl ⟨by decide, by omega⟩
    · right
      refine runs_pos (b := 1) (bb := ⟨1, 2, #[0], #[2]⟩) rfl (by decide) ?_
      have := path_start hp
      rcases List.mem_cons.1 this with h | h
      · exact absurd h.symm hb1
      · exact h
  reachable b path bb hp hb p hm := by
    have hb' := aget_exists.1 ⟨_, hb⟩
    have h3 : (loopIR.cfg.blocks.size : Int) = 3 := rfl
    have e12 : ∃ ab, aget loopIR.cfg.blocks 1 = .ok ab ∧ (2 : Int) ∈ ab.succs :=
      ⟨⟨1, 2, #[0], #[2]⟩, rfl, by simp⟩
    have : b = 1 ∨ b = 2 ∨ b = 3 := by omega
    rcases this with rfl | rfl | rfl
    · obtain rfl := aget_inj loop_b1 hb
      left; simpa using hm
    · obtain rfl := aget_inj loop_b2 hb
      have : p = 1 ∨ p = 2 := by simpa using hm
      rcases this with rfl | rfl
      · exact .inr ⟨[], rfl⟩
      · exact .inr ⟨[1], e12, rfl⟩
    · obtain rfl := aget_inj loop_b3 hb
      obtain rfl : p = 2 := by simpa using hm
      exact .inr ⟨[1], e12, rfl⟩

theorem finalizerRunsOnce_refuted : ¬ FinalizerRunsOnce := by
  intro h
  have := h loopIR 1 2 loopUses 3 true loop_ok (by simp [loopUses]) loop_place [3, 2, 2, 1]
    ⟨⟨⟨3, 4, #[1, 2], #[2, 3]⟩, rfl, by simp⟩, ⟨⟨3, 4, #[1, 2], #[2, 3]⟩, rfl, by simp⟩,
      ⟨⟨1, 2, #[0], #[2]⟩, rfl, by simp⟩, rfl⟩
    ⟨3, _, _, _, rfl, rfl, rfl, rfl⟩
  exact absurd this (by decide +kernel)

/-! ### Loads -/

/-- The last statement of `stores` before statement `i` in block `b`, or else in the blocks of
`path`. -/
def lastStore (blocks : Array SBlock) (stores : List Int) : List Int → Int → Option Int
  | [], _ => none
  | b :: path, i =>
    match aget blocks b with
    | .error _ => none
    | .ok bb =>
      match (stores.filter fun d => bb.first ≤ d && d ≤ bb.last && d < i).max? with
      | some d => some d
      | none =>
        match path with
        | [] => none
        | a :: path => match aget blocks a with
          | .ok ab => lastStore blocks stores (a :: path) (ab.last + 1)
          | .error _ => none

/-- The value of `v` at the end of `path`: φ nodes that the pass inserted are read with the block
before them on the path. -/
def resolve (ir' : IRCode) : List Int → Opnd → Option Opnd
  | [], v => some v
  | b :: path, .ssa id =>
    if id ≤ ir'.stmts.size then some (.ssa id)
    else
      match aget ir'.newNodes (id - ir'.stmts.size), aget ir'.cfg.blocks b with
      | .ok n, .ok bb =>
        if n.info.pos == bb.first then
          match n.inst.stmt, path with
          | .phi edges values, p :: _ =>
            match (edges.zip values).lookup p with
            | some (some v) => resolve ir' path v
            | _ => none
          | _, _ => none
        else resolve ir' path (.ssa id)
      | _, _ => none
  | _ :: _, v => some v

/-- A load that is replaced by a value gets the value of the last store to its field on every path.
The allocation counts as a store to each field. -/
def LoadReadsLastStore : Prop :=
  ∀ ir nfields alloc du ir', InputOK ir alloc du → (∀ u ∈ du.uses, u.1 = .getfield ∨ u.1 = .isdefined) →
    sroaMutables ir nfields alloc du = .ok ir' →
    ∀ path b bb i, Path ir.cfg.blocks (b :: path) → aget ir.cfg.blocks b = .ok bb →
      bb.first ≤ i → i ≤ bb.last → (.getfield, i) ∈ du.uses →
      ∀ v w obj f, ir'.get i = .ok w → w.stmt = .val v →
        (∃ w0, ir.get i = .ok w0 ∧ w0.stmt = .expr fGetfield [obj, .lit (.int f)]) →
        ∀ d, lastStore ir.cfg.blocks (alloc :: du.defs.filter fun d => match ir.get d with
            | .ok { stmt := .expr _ [_, .lit (.int g), _], .. } => g == f
            | _ => false) (b :: path) i = some d →
          ∃ r, valForDefExpr ir d f = .ok r ∧ resolve ir' (b :: path) v = some r

/-- `find_def_for_use` gives the last store before the use, when the block of the use has one. -/
def SameBlockStore : Prop :=
  ∀ ir dt allblocks defs use r ub cb d, findDefForUse ir dt allblocks defs use = .ok (r, ub, cb) →
    ub ∈ allblocks → d ∈ defs → 1 ≤ d → d < use → blockForInst ir.cfg d = .ok ub →
    r ∈ defs ∧ blockForInst ir.cfg r = .ok ub ∧ r < use ∧
      ∀ x ∈ defs, blockForInst ir.cfg x = .ok ub → x < use → x ≤ r

theorem findCurblock_self {dt : GenericDomTree} {allblocks : List Int} {b : Int} (h : b ∈ allblocks) :
    findCurblock dt allblocks b = .ok b := by
  have h : allblocks.contains b = true := by simpa using h
  unfold findCurblock findCurblockLoop
  simp only [h, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
  rfl

theorem fold_store {ir : IRCode} {ub use : Int} : ∀ (defs : List Int) (s r : Int),
    defs.foldlM (fun (d : Int) idx => do
      if (← blockForInst ir.cfg idx) != ub then return d
      if ub != ub then return max d idx
      if false then return max d (if idx ≤ use then idx else 0)
      return max d (if idx < use then idx else 0) : Int → Int → JM Int) s = .ok r →
    s ≤ r ∧ (r = s ∨ r = 0 ∨ r ∈ defs ∧ blockForInst ir.cfg r = .ok ub ∧ r < use) ∧
      ∀ x ∈ defs, blockForInst ir.cfg x = .ok ub → x < use → x ≤ r
  | [], s, r, h => by
    simp only [List.foldlM_nil, pure_ok] at h; subst h
    exact ⟨Int.le_refl _, .inl rfl, by simp⟩
  | y :: defs, s, r, h => by
    rw [List.foldlM_cons, bind_ok] at h
    obtain ⟨s1, h1, h2⟩ := h
    obtain ⟨h3, h4, h5⟩ := fold_store defs s1 r h2
    obtain ⟨b, hb, h1⟩ := bind_ok.1 h1
    have key : s ≤ s1 ∧ (s1 = s ∨ s1 = 0 ∨ s1 = y ∧ b = ub ∧ y < use) ∧ (b = ub → y < use → y ≤ s1) := by
      by_cases hbu : b = ub
      · subst hbu
        simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, pure_ok] at h1
        subst h1
        split <;> omega
      · simp only [bne_iff_ne, ne_eq, hbu, not_false_eq_true, ite_true, pure_ok] at h1
        subst h1
        exact ⟨Int.le_refl _, .inl rfl, fun h => absurd h hbu⟩
    obtain ⟨k1, k2, k3⟩ := key
    refine ⟨by omega, ?_, ?_⟩
    · rcases h4 with rfl | h4 | ⟨h4, h6⟩
      · rcases k2 with k2 | k2 | ⟨rfl, rfl, k2⟩
        · exact .inl k2
        · exact .inr (.inl k2)
        · exact .inr (.inr ⟨List.mem_cons_self, hb, k2⟩)
      · exact .inr (.inl h4)
      · exact .inr (.inr ⟨List.mem_cons_of_mem _ h4, h6⟩)
    · intro x hx hxb hxu
      rcases List.mem_cons.1 hx with rfl | hx
      · have := k3 (by rw [hb] at hxb; exact Except.ok.inj hxb) hxu; omega
      · exact h5 x hx hxb hxu

theorem sameBlockStore : SameBlockStore := by
  intro ir dt allblocks defs use r ub cb d h hub hd h1 h2 hb
  unfold findDefForUse at h
  obtain ⟨ub', hu, h⟩ := bind_ok.1 h
  obtain ⟨cb', hc, h⟩ := bind_ok.1 h
  obtain ⟨r', hr, h⟩ := bind_ok.1 h
  simp only [pure_ok, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rw [findCurblock_self hub] at hc
  cases hc
  obtain ⟨-, h4, h5⟩ := fold_store defs 0 r' hr
  have h6 := h5 d hd hb h2
  rcases h4 with h4 | h4 | ⟨h4, h7, h8⟩
  · omega
  · omega
  · exact ⟨h4, h7, h8, h5⟩

end JuliaLean.Proofs.Compiler.src.ssair.passes.Mutable
