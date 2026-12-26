import JuliaLean.Proofs.Compiler.src.ssair.passes.Props
import JuliaLean.Proofs.Compiler.src.ssair.domtree.General

/-!
The first loop of the fixed `cfg_simplify!`: following the successors of the dropped blocks always
leads to a block that is not dropped.
-/

namespace JuliaLean.Proofs.Compiler.src.ssair.passes

open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR JuliaLean.Compiler.ssair.passes

/-! ### Exceptions and arrays -/

theorem bind_ok {α β : Type} {x : JM α} {f : α → JM β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem pure_ok {α : Type} {a b : α} : (pure a : JM α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

theorem throw_ok {α : Type} {e : String} {b : α} : (throw e : JM α) = .ok b ↔ False := by
  simp [throw, throwThe, MonadExceptOf.throw]

theorem aget_iff {α : Type} {a : Array α} {i : Int} {v : α} :
    aget a i = .ok v ↔ 1 ≤ i ∧ a[(i - 1).toNat]? = some v := by
  unfold aget
  split
  · rename_i h
    rw [pure_ok, Array.getElem?_eq_getElem h.2]; simp [h.1]
  · rename_i h
    rw [throw_ok]
    constructor
    · exact False.elim
    · rintro ⟨h1, h2⟩
      exact h ⟨h1, (Array.getElem?_eq_some_iff.1 h2).1⟩

theorem aset_iff {α : Type} {a a' : Array α} {i : Int} {v : α} :
    aset a i v = .ok a' ↔ 1 ≤ i ∧ (i - 1).toNat < a.size ∧ a' = a.set! (i - 1).toNat v := by
  unfold aset
  split
  · rename_i h; rw [pure_ok]
    exact ⟨fun e => ⟨h.1, h.2, e.symm⟩, fun e => e.2.2.symm⟩
  · rename_i h; rw [throw_ok]; constructor
    · exact False.elim
    · rintro ⟨h1, h2, -⟩; exact h ⟨h1, h2⟩

theorem aget_aset {α : Type} {a a' : Array α} {i j : Int} {v w : α} (h : aset a i v = .ok a') :
    aget a' j = .ok w ↔ (j = i ∧ w = v) ∨ (j ≠ i ∧ aget a j = .ok w) := by
  obtain ⟨h1, h2, rfl⟩ := aset_iff.1 h
  rw [aget_iff, aget_iff, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases hj : j = i
  · subst hj
    simp only [ite_true, h2, h1, true_and, ne_eq, not_true_eq_false, false_and, or_false,
      Option.some.injEq]
    exact eq_comm
  · simp only [hj, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    constructor
    · rintro ⟨h3, h4⟩
      rw [ite_eq_right (by omega)] at h4; exact ⟨h3, h4⟩
    · rintro ⟨h3, h4⟩
      rw [ite_eq_right (by omega)]; exact ⟨h3, h4⟩

theorem size_aset {α : Type} {a a' : Array α} {i : Int} {v : α} (h : aset a i v = .ok a') :
    a'.size = a.size := by
  obtain ⟨-, -, rfl⟩ := aset_iff.1 h; simp [Array.set!_eq_setIfInBounds]

theorem aget_exists {α : Type} {a : Array α} {i : Int} :
    (∃ v, aget a i = .ok v) ↔ 1 ≤ i ∧ i ≤ a.size := by
  constructor
  · rintro ⟨v, h⟩
    obtain ⟨h1, h2⟩ := aget_iff.1 h
    have := (Array.getElem?_eq_some_iff.1 h2).1
    omega
  · rintro ⟨h1, h2⟩
    have : (i - 1).toNat < a.size := by omega
    exact ⟨_, aget_iff.2 ⟨h1, Array.getElem?_eq_getElem this⟩⟩

theorem aget_inj {α : Type} {a : Array α} {i : Int} {v w : α} (h : aget a i = .ok v)
    (h' : aget a i = .ok w) : v = w := by
  rw [h] at h'; exact Except.ok.inj h'

theorem irange_cons {a b : Int} (h : a ≤ b) : irange a b = a :: irange (a + 1) b := by
  unfold irange
  have : (b - a + 1).toNat = (b - (a + 1) + 1).toNat + 1 := by omega
  rw [this, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, List.cons.injEq]
  refine ⟨by simp, List.map_congr_left fun x _ => ?_⟩
  simp only [Function.comp]; omega

theorem irange_nil {a b : Int} (h : b < a) : irange a b = [] := by
  unfold irange
  rw [show (b - a + 1).toNat = 0 by omega]; rfl

theorem mem_irange {a b x : Int} : x ∈ irange a b ↔ a ≤ x ∧ x ≤ b := by
  unfold irange
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨n, h, rfl⟩; omega
  · intro h; exact ⟨(x - a).toNat, by omega, by omega⟩

/-- A loop `for i in a:b` keeps an invariant. -/
theorem foldlM_irange {σ : Type} {f : σ → Int → JM σ} {P : Int → σ → Prop}
    (step : ∀ k s s', f s k = .ok s' → P k s → P (k + 1) s') (b : Int) :
    ∀ (len : Nat) (a : Int), b + 1 - a = len → ∀ s s', (irange a b).foldlM f s = .ok s' →
      P a s → P (b + 1) s'
  | 0, a, h, s, s', hf, hp => by
    rw [irange_nil (by omega)] at hf
    simp only [List.foldlM_nil, pure_ok] at hf
    subst hf; rwa [show b + 1 = a by omega]
  | len + 1, a, h, s, s', hf, hp => by
    rw [irange_cons (by omega), List.foldlM_cons, bind_ok] at hf
    obtain ⟨s1, h1, h2⟩ := hf
    exact foldlM_irange step b len (a + 1) (by omega) s1 s' h2 (step _ _ _ h1 hp)

/-! ### Reading and changing the IR -/

theorem get_iff {ir : IRCode} {j : Int} {w : Inst} : ir.get j = .ok w ↔
    1 ≤ j ∧ ((j ≤ ir.stmts.size ∧ aget ir.stmts j = .ok w) ∨
      (ir.stmts.size < j ∧ ∃ n, aget ir.newNodes (j - ir.stmts.size) = .ok n ∧ n.inst = w)) := by
  unfold IRCode.get
  by_cases h1 : 1 ≤ j
  · by_cases h2 : j ≤ ir.stmts.size
    · have h3 : ¬ (ir.stmts.size : Int) < j := by omega
      simp [h1, h2, h3]
    · have h3 : (ir.stmts.size : Int) < j := by omega
      by_cases h4 : j - ir.stmts.size ≤ ir.newNodes.size
      · simp only [ge_iff_le, h1, ite_true, h2, ite_false, h4, h3, bind_ok, pure_ok, true_and,
          false_and, false_or]
      · simp only [ge_iff_le, h1, ite_true, h2, ite_false, h4, h3, bind_ok, throw_ok, true_and,
          false_and, false_or, and_false, exists_false, exists_const, false_iff, not_exists, not_and]
        intro n h5
        have := aget_exists.1 ⟨_, h5⟩
        omega
  · simp only [ge_iff_le, h1, ite_false, false_and, bind_ok, throw_ok, exists_false]

theorem get_modify {ir ir' : IRCode} {id j : Int} {f : Inst → Inst} {w : Inst}
    (h : ir.modify id f = .ok ir') (hw : ir'.get j = .ok w) :
    (j = id ∧ ∃ w0, ir.get j = .ok w0 ∧ w = f w0) ∨ (j ≠ id ∧ ir.get j = .ok w) := by
  rw [get_iff] at hw
  obtain ⟨h1, hw⟩ := hw
  unfold IRCode.modify at h
  split at h
  · rename_i hid
    simp only [bind_ok, pure_ok] at h
    obtain ⟨i0, h0, stmts, h2, rfl⟩ := h
    simp only [size_aset h2] at hw
    rcases hw with ⟨h3, h4⟩ | h3
    · rcases (aget_aset h2).1 h4 with ⟨rfl, rfl⟩ | ⟨h5, h6⟩
      · exact .inl ⟨rfl, _, get_iff.2 ⟨h1, .inl ⟨h3, h0⟩⟩, rfl⟩
      · exact .inr ⟨h5, get_iff.2 ⟨h1, .inl ⟨h3, h6⟩⟩⟩
    · exact .inr ⟨by omega, get_iff.2 ⟨h1, .inr h3⟩⟩
  · rename_i hid
    simp only [bind_ok, pure_ok] at h
    obtain ⟨n0, h0, nn, h2, rfl⟩ := h
    dsimp only at hw
    rcases hw with h3 | ⟨h3, n, h4, rfl⟩
    · exact .inr ⟨by omega, get_iff.2 ⟨h1, .inl h3⟩⟩
    · rcases (aget_aset h2).1 h4 with ⟨h5, rfl⟩ | ⟨h5, h6⟩
      · exact .inl ⟨by omega, _, get_iff.2 ⟨h1, .inr ⟨h3, _, h5 ▸ h0, rfl⟩⟩, rfl⟩
      · exact .inr ⟨by omega, get_iff.2 ⟨h1, .inr ⟨h3, _, h6, rfl⟩⟩⟩

theorem cfg_modify {ir ir' : IRCode} {id : Int} {f : Inst → Inst}
    (h : ir.modify id f = .ok ir') : ir'.cfg = ir.cfg := by
  unfold IRCode.modify at h
  split at h <;>
  · simp only [bind_ok, pure_ok] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    rfl

theorem mem_eraseIdx {xs : Array Int} {i : Nat} {q v : Int} (hi : xs.findIdx? (· == v) = some i)
    (hq : q ∈ xs) (h : q ≠ v) : q ∈ xs.eraseIdxIfInBounds i := by
  have := domtree.erase_of_findIdx xs v i hi
  rw [← Array.mem_toList_iff, this]
  exact (List.mem_erase_of_ne h).2 (Array.mem_toList_iff.2 hq)

theorem findfirst_ok {xs : Array Int} {v : Int} {i : Nat} (h : findfirstInt xs v = .ok i) :
    xs.findIdx? (· == v) = some i := by
  unfold findfirstInt at h
  split at h
  · rename_i j hj; rw [pure_ok] at h; subst h; exact hj
  · exact (throw_ok.1 h).elim

/-- What `kill_edge!(bbs, frm, to)` does when `to` keeps a predecessor. -/
theorem killEdgeIR_spec {ir ir' : IRCode} {frm to : Int} (h : killEdgeIR ir frm to = .ok ir')
    {tb : SBlock} (ht : aget ir.cfg.blocks to = .ok tb) {p : Int} (hp : p ∈ tb.preds) (hpf : p ≠ frm) :
    ir'.stmts = ir.stmts ∧ ir'.newNodes = ir.newNodes ∧
    ir'.cfg.blocks.size = ir.cfg.blocks.size ∧
    ∀ i b', aget ir'.cfg.blocks i = .ok b' → ∃ b, aget ir.cfg.blocks i = .ok b ∧
      b'.first = b.first ∧ b'.last = b.last ∧ (i ≠ frm → b'.succs = b.succs) ∧
      ∀ q, q ≠ frm → q ∈ b.preds → q ∈ b'.preds := by
  unfold killEdgeIR at h
  simp only [bind_ok, pure_ok] at h
  obtain ⟨⟨bbs, u⟩, hk, rfl⟩ := h
  refine ⟨rfl, rfl, ?_⟩
  suffices h : bbs.size = ir.cfg.blocks.size ∧ _ from ⟨by simp [h.1], h.2⟩
  simp only [killEdge, bind_ok, pure_ok, Prod.mk.injEq] at hk
  obtain ⟨t1, h1, f1, h2, i1, h3, t2, h4, bbs1, h5, i2, h6, f2, h7, bbs2, h8, h9⟩ := hk
  have hdom : ∀ {i b}, aget ir.cfg.domBlocks i = .ok b → ∃ b0, aget ir.cfg.blocks i = .ok b0 ∧
      b = ⟨b0.preds, b0.succs⟩ := by
    intro i b hb
    obtain ⟨hi, hb⟩ := aget_iff.1 hb
    simp only [SCFG.domBlocks, Array.getElem?_map, Option.map_eq_some_iff] at hb
    obtain ⟨b0, hb0, rfl⟩ := hb
    exact ⟨b0, aget_iff.2 ⟨hi, hb0⟩, rfl⟩
  obtain ⟨tb', ht', rfl⟩ := hdom h1
  obtain rfl := aget_inj ht ht'
  obtain ⟨fb, hf, rfl⟩ := hdom h2
  obtain rfl := aget_inj h1 h4
  have hne : (tb.preds.eraseIdxIfInBounds i1).size ≠ 0 := by
    have := mem_eraseIdx (findfirst_ok h3) hp hpf
    intro h0
    rw [Array.size_eq_zero_iff.1 h0] at this
    simp at this
  simp only [beq_iff_eq, hne, ite_false, pure_bind, pure_ok, Prod.mk.injEq] at h9
  obtain ⟨rfl, -⟩ := h9
  refine ⟨by rw [size_aset h8, size_aset h5]; simp [SCFG.domBlocks], ?_⟩
  intro i b' hb'
  obtain ⟨hi, hb'⟩ := aget_iff.1 hb'
  simp only [Array.getElem?_map, Option.map_eq_some_iff, Array.getElem?_zip_eq_some] at hb'
  obtain ⟨⟨b, e⟩, ⟨hb, he⟩, rfl⟩ := hb'
  have hb := aget_iff.2 ⟨hi, hb⟩
  have he := aget_iff.2 ⟨hi, he⟩
  refine ⟨b, hb, rfl, rfl, ?_⟩
  have base : aget ir.cfg.domBlocks i = .ok ⟨b.preds, b.succs⟩ := by
    refine aget_iff.2 ⟨hi, ?_⟩
    simp only [SCFG.domBlocks, Array.getElem?_map, (aget_iff.1 hb).2, Option.map_some]
  have mid : ∀ e1, aget bbs1 i = .ok e1 → e1.succs = b.succs ∧
      ∀ q, q ≠ frm → q ∈ b.preds → q ∈ e1.preds := by
    intro e1 h10
    rcases (aget_aset h5).1 h10 with ⟨rfl, rfl⟩ | ⟨-, h11⟩
    · obtain rfl := aget_inj ht hb
      exact ⟨rfl, fun q hq hm => mem_eraseIdx (findfirst_ok h3) hm hq⟩
    · obtain rfl := aget_inj h11 base
      exact ⟨rfl, fun q _ hm => hm⟩
  rcases (aget_aset h8).1 he with ⟨rfl, rfl⟩ | ⟨hif, h11⟩
  · exact ⟨fun h => absurd rfl h, (mid _ h7).2⟩
  · exact ⟨fun _ => (mid _ h11).1, (mid _ h11).2⟩

/-! ### `legalize_bb_drop_pred!` -/

/-- `nothing` or a `GotoNode`. -/
def quiet : Stmt → Bool
  | .val (.lit .nothing) | .goto _ => true
  | _ => false

theorem lastFallthrough_le {blocks : Array SBlock} : ∀ {ds : List Int} {last r : Int},
    lastFallthrough blocks ds last = .ok r → r ≤ last
  | [], last, r, h => by simp only [lastFallthrough, pure_ok] at h; omega
  | d :: ds, last, r, h => by
    simp only [lastFallthrough, bind_ok] at h
    obtain ⟨_, _, h⟩ := h
    split at h
    · have := lastFallthrough_le h; omega
    · rw [pure_ok] at h; omega

/-- What `legalize_bb_drop_pred!` changes, for the empty block `k` that is `bb`: at most the end and
one successor of the block `last` before it, and one terminator. -/
structure Legalized (ir ir' : IRCode) (k : Int) (bb : SBlock) (last : Int) : Prop where
  lt : last < k
  size : ir'.cfg.blocks.size = ir.cfg.blocks.size
  get : ∀ j w', ir'.get j = .ok w' → ∃ w, ir.get j = .ok w ∧
    (w' = w ∨ quiet w'.stmt = true ∧ ∃ lb, aget ir.cfg.blocks last = .ok lb ∧ j = lb.last)
  block : ∀ i b', aget ir'.cfg.blocks i = .ok b' → ∃ b, aget ir.cfg.blocks i = .ok b ∧
    b'.first = b.first ∧ (b'.last = b.last ∨ i = last ∧ b'.last = bb.last) ∧
    (∀ q, q ≠ last → q ∈ b.preds → q ∈ b'.preds) ∧
    (b'.succs = b.succs ∨ i = last ∧ ∃ w, ir.get b.last = .ok w ∧ quiet w.stmt = false)

theorem Legalized.refl (ir : IRCode) (k : Int) (bb : SBlock) : Legalized ir ir k bb (k - 1) :=
  ⟨by omega, rfl, fun _ _ h => ⟨_, h, .inl rfl⟩,
    fun _ b h => ⟨b, h, rfl, .inl rfl, fun _ _ h => h, .inl rfl⟩⟩

theorem legalize_spec {ir ir' : IRCode} {k : Int} {bb : SBlock} {dropped : Array Int} {legal : Bool}
    {t : Int} {w0 : Inst}
    (hk : aget ir.cfg.blocks k = .ok bb) (hw : ir.get bb.last = .ok w0) (hq : quiet w0.stmt = true)
    (hgoto : ∀ l, w0.stmt = .goto l → t = l)
    (hnot : w0.stmt = .nothing → t = k + 1)
    (hback : ∃ sb, aget ir.cfg.blocks t = .ok sb ∧ k ∈ sb.preds)
    (hcond : ∀ i b w c d, aget ir.cfg.blocks i = .ok b → ir.get b.last = .ok w →
      w.stmt = .gotoifnot c d → d ≠ i + 1)
    (h : legalizeBBDropPred ir bb k dropped = .ok (legal, ir')) :
    ∃ last, Legalized ir ir' k bb last := by
  unfold legalizeBBDropPred at h
  by_cases hp : ¬ bb.preds.contains (k - 1) = true
  · simp only [hp, pure_ok, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨_, .refl _ _ _⟩
  rw [Classical.not_not] at hp
  simp only [hp, ite_true, bind_ok] at h
  obtain ⟨last, hl, lb, hlb, w, hwl, h⟩ := h
  have hle := lastFallthrough_le hl
  split at h
  · rename_i c dest hstmt
    have hdest := hcond _ _ _ _ _ hlb hwl hstmt
    -- either the block falls through to nothing else, or `dest` keeps `k` or `k - 1`
    have key : ∀ {irx}, ((ir.modify lb.last ({ · with stmt := .nothing })) >>= fun ir1 =>
        killEdgeIR ir1 last dest >>= fun ir2 => aget ir2.cfg.blocks last >>= fun l =>
        aset ir2.cfg.blocks last { l with last := bb.last } >>= fun blocks =>
        pure (true, { ir2 with cfg := { ir2.cfg with blocks := blocks } })) = .ok (legal, irx) →
        (dest = k ∨ dest = t) → ∃ last, Legalized ir irx k bb last := by
      intro irx h hdk
      simp only [bind_ok, pure_ok, Prod.mk.injEq] at h
      obtain ⟨ir1, h1, ir2, h2, l, h3, blocks, h4, -, rfl⟩ := h
      have hc := cfg_modify h1
      have hkeep : ∃ tb p, aget ir1.cfg.blocks dest = .ok tb ∧ p ∈ tb.preds ∧ p ≠ last := by
        rw [hc]
        rcases hdk with rfl | rfl
        · exact ⟨bb, dest - 1, hk, by simpa using hp, by omega⟩
        · obtain ⟨sb, h5, h6⟩ := hback
          exact ⟨sb, k, h5, h6, by omega⟩
      obtain ⟨tb, p, htb, hp1, hp2⟩ := hkeep
      obtain ⟨hs, hn, hz, hb⟩ := killEdgeIR_spec h2 htb hp1 hp2
      refine ⟨last, by omega, by rw [← hc, ← hz]; exact size_aset h4, ?_, ?_⟩
      · intro j w' hj
        have hj1 : ir1.get j = .ok w' := by
          rw [get_iff] at hj ⊢; simpa only [hs, hn] using hj
        rcases get_modify h1 hj1 with ⟨rfl, w0, h5, rfl⟩ | ⟨h5, h6⟩
        · exact ⟨w0, h5, .inr ⟨rfl, lb, hlb, rfl⟩⟩
        · exact ⟨_, h6, .inl rfl⟩
      · intro i b' hi
        rcases (aget_aset h4).1 hi with ⟨rfl, rfl⟩ | ⟨h5, h6⟩
        · obtain ⟨b, h7, h8, h9, -, h11⟩ := hb _ _ h3
          rw [hc] at h7
          obtain rfl := aget_inj hlb h7
          exact ⟨_, h7, h8, .inr ⟨rfl, rfl⟩, h11, .inr ⟨rfl, _, hwl, by rw [hstmt]; rfl⟩⟩
        · obtain ⟨b, h7, h8, h9, h10, h11⟩ := hb _ _ h6
          rw [hc] at h7
          exact ⟨_, h7, h8, .inl h9, h11, .inl (h10 h5)⟩
    by_cases hdk : dest = k
    · subst hdk
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at h
      exact key h (.inl rfl)
    · simp only [bne_iff_ne, ne_eq, hdk, not_false_eq_true, ite_true, hw, bind_ok, Except.ok.injEq,
        exists_eq_left'] at h
      split at h
      · rename_i l hl
        obtain rfl := hgoto _ hl
        simp only [pure_bind] at h
        by_cases hdt : dest = t
        · simp only [hdt, not_true_eq_false, ite_false] at h key
          exact key h (.inr trivial)
        · simp only [hdt, not_false_eq_true, ite_true, pure_ok, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact ⟨_, .refl _ _ _⟩
      · rename_i hng
        have hn : w0.stmt = .nothing := by
          unfold quiet at hq
          split at hq
          · assumption
          · rename_i l hl; exact absurd hl (hng l)
          · cases hq
        obtain rfl := hnot hn
        simp only [pure_bind] at h
        by_cases hdt : dest = k + 1
        · simp only [hdt, not_true_eq_false, ite_false] at h key
          exact key h (.inr trivial)
        · simp only [hdt, not_false_eq_true, ite_true, pure_ok, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact ⟨_, .refl _ _ _⟩
  · simp only [pure_ok, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨_, .refl _ _ _⟩
  · split at h
    · simp only [pure_ok, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨_, .refl _ _ _⟩
    · simp only [bind_ok, pure_ok, Prod.mk.injEq] at h
      obtain ⟨l, h3, blocks, h4, -, rfl⟩ := h
      refine ⟨last, by omega, size_aset h4, fun j w' hj => ⟨_, hj, .inl rfl⟩, ?_⟩
      intro i b' hi
      rcases (aget_aset h4).1 hi with ⟨rfl, rfl⟩ | ⟨h5, h6⟩
      · exact ⟨_, h3, rfl, .inr ⟨rfl, rfl⟩, fun _ _ h => h, .inl rfl⟩
      · exact ⟨_, h6, rfl, .inl rfl, fun _ _ h => h, .inl rfl⟩

/-! ### The invariant -/

/-- Following the first successors from `x` through the dropped blocks ends. -/
inductive Ends (blocks : Array SBlock) (dropped : Array Int) : Int → Prop
  | out {x} : dropped.contains x = false → Ends blocks dropped x
  | step {x} : (∀ b t, aget blocks x = .ok b → aget b.succs 1 = .ok t → Ends blocks dropped t) →
      Ends blocks dropped x

/-- What the first loop keeps, before it looks at block `k`. -/
structure Inv (k : Int) (ir : IRCode) (dropped : Array Int) : Prop where
  ends : ∀ x, Ends ir.cfg.blocks dropped x
  before : ∀ d, dropped.contains d = true → d < k ∧
    ∀ b w, aget ir.cfg.blocks d = .ok b → ir.get b.last = .ok w → quiet w.stmt = true
  cond : ∀ i b w c d, aget ir.cfg.blocks i = .ok b → ir.get b.last = .ok w →
    w.stmt = .gotoifnot c d → d ≠ i + 1
  -- the blocks that were not visited yet are as in the input
  range : ∀ i b, k ≤ i → aget ir.cfg.blocks i = .ok b → b.first ≤ b.last ∧
    ∀ j c, j < i → aget ir.cfg.blocks j = .ok c → c.last < b.first
  back : ∀ i b, k ≤ i → aget ir.cfg.blocks i = .ok b → ∀ t ∈ b.succs,
    ∃ sb, aget ir.cfg.blocks t = .ok sb ∧ i ∈ sb.preds
  term : ∀ i b w, k ≤ i → aget ir.cfg.blocks i = .ok b → ir.get b.last = .ok w →
    (∀ l, w.stmt = .goto l → ∀ t ∈ b.succs, t = l) ∧ (w.stmt = .nothing → ∀ t ∈ b.succs, t = i + 1)

theorem Inv.next {k : Int} {ir : IRCode} {dropped : Array Int} (h : Inv k ir dropped) :
    Inv (k + 1) ir dropped where
  ends := h.ends
  before d hd := ⟨by have := (h.before d hd).1; omega, (h.before d hd).2⟩
  cond := h.cond
  range i b hi := h.range i b (by omega)
  back i b hi := h.back i b (by omega)
  term i b w hi := h.term i b w (by omega)

/-- The unvisited part of the invariant after `legalize_bb_drop_pred!`. -/
theorem Inv.legalized {k last : Int} {ir ir' : IRCode} {dropped : Array Int} {bb : SBlock} {w0 : Inst}
    (h : Inv k ir dropped) (hk : aget ir.cfg.blocks k = .ok bb) (hw : ir.get bb.last = .ok w0)
    (hq : quiet w0.stmt = true) (L : Legalized ir ir' k bb last) (dropped' : Array Int)
    (hd : ∀ d, dropped'.contains d = true → dropped.contains d = true ∨ d = k)
    (he : ∀ x, Ends ir'.cfg.blocks dropped' x) : Inv (k + 1) ir' dropped' := by
  have quietLast : ∀ w', ir'.get bb.last = .ok w' → quiet w'.stmt = true := by
    intro w' hw'
    obtain ⟨w, h1, rfl | h2⟩ := L.get _ _ hw'
    · rw [hw] at h1; cases h1; exact hq
    · exact h2.1
  refine ⟨he, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd1
    refine ⟨?_, ?_⟩
    · rcases hd d hd1 with h1 | rfl
      · have := (h.before d h1).1; omega
      · omega
    · intro b' w' hb' hw'
      obtain ⟨b, hb, -, h2, -⟩ := L.block _ _ hb'
      rcases h2 with h2 | ⟨-, h2⟩
      · rw [h2] at hw'
        obtain ⟨w, h3, rfl | h4⟩ := L.get _ _ hw'
        · rcases hd d hd1 with h1 | rfl
          · exact (h.before d h1).2 _ _ hb h3
          · obtain rfl := aget_inj hk hb
            rw [hw] at h3; cases h3; exact hq
        · exact h4.1
      · rw [h2] at hw'; exact quietLast _ hw'
  · intro i b' w' c d hb' hw' hs
    obtain ⟨b, hb, -, h2, -⟩ := L.block _ _ hb'
    rcases h2 with h2 | ⟨-, h2⟩
    · rw [h2] at hw'
      obtain ⟨w, h3, rfl | h4⟩ := L.get _ _ hw'
      · exact h.cond _ _ _ _ _ hb h3 hs
      · rw [hs] at h4; cases h4.1
    · rw [h2] at hw'; have := quietLast _ hw'; rw [hs] at this; cases this
  · intro i b' hi hb'
    obtain ⟨b, hb, h1, h2, -⟩ := L.block _ _ hb'
    have hl := L.lt
    have h2 : b'.last = b.last := h2.resolve_right (by omega)
    obtain ⟨h3, h4⟩ := h.range i b (by omega) hb
    refine ⟨by omega, fun j c' hj hc' => ?_⟩
    obtain ⟨c, hc, -, h5, -⟩ := L.block _ _ hc'
    rcases h5 with h5 | ⟨-, h5⟩
    · have := h4 j c hj hc; omega
    · have := h4 k bb (by omega) hk; omega
  · intro i b' hi hb' t ht
    have hl := L.lt
    obtain ⟨b, hb, -, -, -, h2⟩ := L.block _ _ hb'
    have h2 : b'.succs = b.succs := h2.resolve_right (by omega)
    rw [h2] at ht
    obtain ⟨sb, h3, h4⟩ := h.back i b (by omega) hb t ht
    obtain ⟨sb', h5⟩ : ∃ sb', aget ir'.cfg.blocks t = .ok sb' := by
      have := aget_exists.1 ⟨_, h3⟩
      exact aget_exists.2 (by rw [L.size]; exact this)
    obtain ⟨sb1, h6, -, -, h7, -⟩ := L.block _ _ h5
    obtain rfl := aget_inj h3 h6
    exact ⟨sb', h5, h7 _ (by omega) h4⟩
  · intro i b' w' hi hb' hw'
    have hl := L.lt
    obtain ⟨b, hb, h1, h2, -, h3⟩ := L.block _ _ hb'
    have h2 : b'.last = b.last := h2.resolve_right (by omega)
    have h3 : b'.succs = b.succs := h3.resolve_right (by omega)
    rw [h2] at hw'; rw [h3]
    obtain ⟨w, h4, rfl | ⟨-, lb, h5, h6⟩⟩ := L.get _ _ hw'
    · exact h.term i b _ (by omega) hb h4
    · obtain ⟨h7, h8⟩ := h.range i b (by omega) hb
      have := h8 last lb (by omega) h5
      omega

/-! ### One turn, and the whole loop -/

theorem isBBEmpty_spec {ir : IRCode} {bb : SBlock} (hr : bb.first ≤ bb.last)
    (h : isBBEmpty ir bb = .ok true) : ∃ w, ir.get bb.last = .ok w ∧ quiet w.stmt = true := by
  unfold isBBEmpty SBlock.len at h
  have h0 : (bb.last - bb.first + 1).toNat ≠ 0 := by omega
  simp only [beq_iff_eq, h0, ite_false] at h
  split at h
  · rename_i h1
    rw [show bb.first = bb.last by omega] at h
    simp only [bind_ok] at h
    obtain ⟨w, hw, h⟩ := h
    refine ⟨w, hw, ?_⟩
    unfold quiet
    split at h
    · simp_all
    · simp_all
    · simp [pure, Except.pure] at h
  · simp [pure, Except.pure] at h

/-- `dropTarget` walks to a block that stays, so the walk still ends after `idx` is dropped. -/
theorem dropTarget_ends {ir ir' : IRCode} {dropped : Array Int} {k last : Int} {bb : SBlock} {t : Int}
    (L : Legalized ir ir' k bb last)
    (hq : ∀ d, dropped.contains d = true → ∀ b w, aget ir.cfg.blocks d = .ok b →
      ir.get b.last = .ok w → quiet w.stmt = true) (htk : t ≠ k) :
    ∀ {fuel x}, dropTarget ir.cfg.blocks dropped k fuel x = .ok t →
      Ends ir'.cfg.blocks (dropped.push k) x
  | 0, x, h => by simp [dropTarget, outOfBudget, throw_ok] at h
  | fuel + 1, x, h => by
    unfold dropTarget at h
    split at h
    · rename_i hx
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hx
      simp only [bind_ok] at h
      obtain ⟨b, hb, t1, ht1, h⟩ := h
      refine .step fun b' t2 hb' ht2 => ?_
      obtain ⟨b0, hb0, -, -, -, hs⟩ := L.block _ _ hb'
      obtain rfl := aget_inj hb hb0
      have : b'.succs = b.succs := by
        rcases hs with hs | ⟨-, w, hw, hw'⟩
        · exact hs
        · rw [hq x hx.2 _ _ hb hw] at hw'; cases hw'
      rw [this] at ht2
      obtain rfl := aget_inj ht1 ht2
      exact dropTarget_ends L hq htk h
    · rename_i hx
      rw [pure_ok] at h; subst h
      refine .out ?_
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, htk, not_false_eq_true, true_and,
        Bool.not_eq_true] at hx
      simpa [htk] using hx

theorem Inv.step {k : Int} {s s' : MergeState} (h : mergeStep .fixed s k = .ok s')
    (I : Inv k s.ir s.dropped) : Inv (k + 1) s'.ir s'.dropped := by
  unfold mergeStep at h
  simp only [bind_ok] at h
  obtain ⟨bb, hk, h⟩ := h
  split at h
  · rw [pure_ok] at h; subst h; exact I.next
  rename_i hsz
  simp only [bind_ok] at h
  obtain ⟨succ, hsucc, sb, hsb, h⟩ := h
  split at h
  · -- merge `succ` into `k`: only the maps change
    simp only [bind_ok] at h
    obtain ⟨w, -, h⟩ := h
    split at h <;>
    · split at h
      · rw [pure_ok] at h; subst h; exact I.next
      · simp only [bind_ok] at h
        obtain ⟨e, -, h⟩ := h
        split at h
        · simp only [bind_ok, pure_ok] at h
          obtain ⟨_, -, _, -, rfl⟩ := h
          exact I.next
        · rw [pure_ok] at h; subst h; exact I.next
  · simp only [bind_ok] at h
    obtain ⟨mi, -, e, he, h⟩ := h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain rfl : e = true := hc.1.2
      obtain ⟨hr, -⟩ := I.range k bb (Int.le_refl _) hk
      obtain ⟨w0, hw, hq⟩ := isBBEmpty_spec hr he
      have hts : bb.succs = #[succ] := by
        have h1 : bb.succs.size = 1 := by simpa using hsz
        obtain ⟨x, hx⟩ := Array.size_eq_one_iff.1 h1
        rw [hx, aget_iff] at hsucc
        rw [hx]; simpa using hsucc
      have hmem : succ ∈ bb.succs := by simp [hts]
      obtain ⟨hgoto, hnot⟩ := I.term k bb w0 (Int.le_refl _) hk hw
      simp only [bind_ok] at h
      obtain ⟨t, ht, h⟩ := h
      split at h
      · rw [pure_ok] at h; subst h; exact I.next
      rename_i htk
      simp only [bind_ok] at h
      obtain ⟨_, -, _, -, inter, -, h⟩ := h
      split at h
      · rw [pure_ok] at h; subst h; exact I.next
      simp only [bind_ok] at h
      obtain ⟨⟨legal, ir'⟩, hl, h⟩ := h
      obtain ⟨last, L⟩ := legalize_spec hk hw hq (fun l hl => hgoto l hl succ hmem)
        (fun hn => hnot hn succ hmem) (I.back k bb (Int.le_refl _) hk succ hmem) I.cond hl
      have hq' : ∀ d, s.dropped.contains d = true → ∀ b w, aget s.ir.cfg.blocks d = .ok b →
          s.ir.get b.last = .ok w → quiet w.stmt = true := fun d hd => (I.before d hd).2
      have htk : t ≠ k := by simpa using htk
      -- the successors of a dropped block stay
      have hsame : ∀ d, s.dropped.contains d = true ∨ d = k → ∀ b', aget ir'.cfg.blocks d = .ok b' →
          ∃ b, aget s.ir.cfg.blocks d = .ok b ∧ b'.succs = b.succs := by
        intro d hd b' hb'
        obtain ⟨b, hb, -, -, -, hs | ⟨h1, w, h2, h3⟩⟩ := L.block _ _ hb'
        · exact ⟨b, hb, hs⟩
        · rcases hd with hd | hd
          · rw [hq' d hd _ _ hb h2] at h3; cases h3
          · have := L.lt; omega
      dsimp only at h
      split at h
      · rw [pure_ok] at h; subst h
        refine I.legalized hk hw hq L _ (fun d hd => .inl hd) fun x => ?_
        induction I.ends x with
        | out hx => exact .out hx
        | @step x _ ih =>
          cases hx : s.dropped.contains x with
          | false => exact .out hx
          | true =>
            refine .step fun b' t2 hb' ht2 => ?_
            obtain ⟨b, hb, hs⟩ := hsame x (.inl hx) _ hb'
            rw [hs] at ht2
            exact ih _ _ hb ht2
      · rw [pure_ok] at h; subst h
        refine I.legalized hk hw hq L _ (fun d hd => by simpa [or_comm] using hd) fun x => ?_
        have hkE : Ends ir'.cfg.blocks (s.dropped.push k) k := by
          refine .step fun b' t2 hb' ht2 => ?_
          obtain ⟨b, hb, hs⟩ := hsame k (.inr rfl) _ hb'
          obtain rfl := aget_inj hk hb
          rw [hs] at ht2
          obtain rfl := aget_inj hsucc ht2
          exact dropTarget_ends L hq' htk ht
        induction I.ends x with
        | @out x hx =>
          by_cases hxk : x = k
          · subst hxk; exact hkE
          · exact .out (by simpa [hxk] using hx)
        | @step x _ ih =>
          by_cases hxk : x = k
          · subst hxk; exact hkE
          cases hx : s.dropped.contains x with
          | false => exact .out (by simpa [hxk] using hx)
          | true =>
            refine .step fun b' t2 hb' ht2 => ?_
            obtain ⟨b, hb, hs⟩ := hsame x (.inl hx) _ hb'
            rw [hs] at ht2
            exact ih _ _ hb ht2
    · rw [pure_ok] at h; subst h; exact I.next

/-- After the first loop of the fixed `cfg_simplify!`, the dropped blocks lead to blocks that
stay, for all blocks the invariant holds for at the start. -/
theorem mergeBlocks_inv {ir : IRCode} {m : MergeState} (h : mergeBlocks .fixed ir = .ok m)
    (I : Inv 1 ir #[]) : Inv (ir.cfg.blocks.size + 1) m.ir m.dropped :=
  foldlM_irange (P := fun k s => Inv k s.ir s.dropped) (fun _ _ _ h I => I.step h) _
    ir.cfg.blocks.size 1 (by omega) _ _ h I

end JuliaLean.Proofs.Compiler.src.ssair.passes
