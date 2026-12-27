import JuliaLean.Proofs.Compiler.src.ssair.passes.Merge

/-!
Walks that follow one link from each block. When every walk ends, there is a rank that every link
lowers, and the rank is at most the number of blocks.
-/

namespace JuliaLean.Proofs.Compiler.src.ssair.passes

open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR JuliaLean.Compiler.ssair.passes

/-- The walk from `x` along `nxt` ends in fewer than `n` steps. -/
def Term (nxt : Int → Option Int) : Nat → Int → Prop
  | 0, _ => False
  | n + 1, x => ∀ t, nxt x = some t → Term nxt n t

theorem Term.mono {nxt : Int → Option Int} : ∀ {n k x}, n ≤ k → Term nxt n x → Term nxt k x
  | 0, _, _, _, h => h.elim
  | n + 1, k + 1, _, hk, h => fun t ht => (h t ht).mono (by omega)

theorem least {P : Nat → Prop} : ∀ {n}, P n → ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro h
    by_cases h' : ∃ k, k < n ∧ P k
    · obtain ⟨k, hk, hp⟩ := h'; exact ih k hk hp
    · exact ⟨n, h, fun k hk hp => h' ⟨k, hk, hp⟩⟩

theorem length_irange (n : Nat) : (irange 1 n).length = n := by
  unfold irange; simp

theorem exists_rank {nxt : Int → Option Int} {n : Nat} (h : ∀ x, ∃ F, Term nxt F x)
    (hdom : ∀ x t, nxt x = some t → 1 ≤ x ∧ x ≤ n) :
    ∃ r : Int → Nat, (∀ x t, nxt x = some t → r t < r x) ∧ ∀ x, r x ≤ n := by
  have h' : ∀ x, ∃ F, Term nxt (F + 1) x ∧ ∀ G, G < F → ¬ Term nxt (G + 1) x := by
    intro x
    obtain ⟨F, hF⟩ := h x
    exact least (P := fun F => Term nxt (F + 1) x) (hF.mono (Nat.le_succ F))
  let r : Int → Nat := fun x => Classical.choose (h' x)
  have hr : ∀ x, Term nxt (r x + 1) x ∧ ∀ G, G < r x → ¬ Term nxt (G + 1) x :=
    fun x => Classical.choose_spec (h' x)
  have hlt : ∀ x t, nxt x = some t → r t < r x := by
    intro x t ht
    have h1 := (hr x).1 t ht
    cases hx : r x with
    | zero => rw [hx] at h1; exact h1.elim
    | succ G =>
      rw [hx] at h1
      exact Classical.byContradiction fun h2 => (hr t).2 G (by omega) h1
  have hge : ∀ x t, nxt x = some t → r x ≤ r t + 1 := by
    intro x t ht
    refine Classical.byContradiction fun h2 => (hr x).2 (r t + 1) (by omega) fun t' ht' => ?_
    rw [ht] at ht'; cases ht'; exact (hr t).1
  have path : ∀ N x, r x = N → ∃ l : List Int, l.Nodup ∧ l.length = N ∧
      ∀ y ∈ l, y ∈ irange 1 n ∧ r y ≤ N := by
    intro N
    induction N with
    | zero => exact fun x _ => ⟨[], by simp, rfl, by simp⟩
    | succ N ih =>
      intro x hx
      cases ht : nxt x with
      | none =>
        exact absurd (show Term nxt (0 + 1) x from fun t h => by rw [ht] at h; cases h)
          ((hr x).2 0 (by omega))
      | some t =>
        have h1 := hlt x t ht
        have h2 := hge x t ht
        obtain ⟨l, h3, h4, h5⟩ := ih t (by omega)
        refine ⟨x :: l, List.nodup_cons.2 ⟨fun hm => ?_, h3⟩, by simp [h4], ?_⟩
        · have := (h5 x hm).2; omega
        · intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact ⟨mem_irange.2 (hdom _ _ ht), by omega⟩
          · exact ⟨(h5 y hy).1, by have := (h5 y hy).2; omega⟩
  refine ⟨r, hlt, fun x => ?_⟩
  obtain ⟨l, h1, h2, h3⟩ := path _ x rfl
  rw [← h2, ← length_irange n]
  exact h1.length_le_of_subset fun y hy => (h3 y hy).1

/-! ### The links -/

/-- From a dropped block to its successor. -/
def nxtD (blocks : Array SBlock) (dropped : Array Int) (x : Int) : Option Int :=
  if dropped.contains x then
    match aget blocks x with
    | .ok b => match aget b.succs 1 with | .ok t => some t | .error _ => none
    | .error _ => none
  else none

theorem nxtD_eq {blocks : Array SBlock} {dropped : Array Int} {x t : Int} :
    nxtD blocks dropped x = some t ↔ dropped.contains x = true ∧
      ∃ b, aget blocks x = .ok b ∧ aget b.succs 1 = .ok t := by
  unfold nxtD
  cases dropped.contains x
  · simp
  · cases h1 : aget blocks x with
    | error e => simp
    | ok b => cases h2 : aget b.succs 1 <;> simp [h2]

theorem Ends.term {blocks : Array SBlock} {dropped : Array Int} {x : Int}
    (h : Ends blocks dropped x) : ∃ F, Term (nxtD blocks dropped) F x := by
  induction h with
  | @out x hx => exact ⟨1, fun t ht => by rw [(nxtD_eq.1 ht).1] at hx; cases hx⟩
  | @step x _ ih =>
    cases hn : nxtD blocks dropped x with
    | none => exact ⟨1, fun t ht => by rw [hn] at ht; cases ht⟩
    | some t =>
      obtain ⟨-, b, hb, ht⟩ := nxtD_eq.1 hn
      obtain ⟨F, hF⟩ := ih b t hb ht
      exact ⟨F + 1, fun t' ht' => by rw [hn] at ht'; cases ht'; exact hF⟩

/-- From a block to the block that is merged into it. -/
def nxtM (ms : Array Int) (x : Int) : Option Int :=
  match aget ms x with
  | .ok t => if t = 0 then none else some t
  | .error _ => none

theorem nxtM_eq {ms : Array Int} {x t : Int} : nxtM ms x = some t ↔ aget ms x = .ok t ∧ t ≠ 0 := by
  unfold nxtM
  cases h : aget ms x with
  | error e => simp
  | ok t' =>
    by_cases h0 : t' = 0
    · simp only [h0, ite_true, reduceCtorEq, Except.ok.injEq, false_iff, not_and, Classical.not_not]
      exact fun h => h.symm
    · simp only [h0, ite_false, Option.some.injEq, Except.ok.injEq, ne_eq]
      constructor
      · rintro rfl; exact ⟨rfl, h0⟩
      · exact fun h => h.1

/-- `follow_map` ends exactly where the walk ends, so a link from `k` to `succ` makes no cycle when
`follow_map(merged_succ, succ) != k`. -/
theorem followMap_term {ms ms' : Array Int} {k s : Int} (h0 : aget ms k = .ok 0)
    (hs : aset ms k s = .ok ms') : ∀ {fuel y e}, followMapLoop ms fuel y = .ok e → e ≠ k →
      ∃ F, Term (nxtM ms') F y
  | 0, y, e, h, _ => by simp [followMapLoop, outOfBudget, throw_ok] at h
  | fuel + 1, y, e, h, he => by
    simp only [followMapLoop, bind_ok] at h
    obtain ⟨t, ht, h⟩ := h
    have hy : y ≠ k := by
      rintro rfl
      obtain rfl := aget_inj h0 ht
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, pure_ok] at h
      exact he h.symm
    split at h
    · obtain ⟨F, hF⟩ := followMap_term h0 hs h he
      refine ⟨F + 1, fun t' ht' => ?_⟩
      obtain ⟨h1, -⟩ := nxtM_eq.1 ht'
      rcases (aget_aset hs).1 h1 with ⟨h2, -⟩ | ⟨-, h2⟩
      · exact absurd h2 hy
      · obtain rfl := aget_inj ht h2; exact hF
    · rename_i h2
      refine ⟨1, fun t' ht' => ?_⟩
      obtain ⟨h1, h3⟩ := nxtM_eq.1 ht'
      rcases (aget_aset hs).1 h1 with ⟨h2, -⟩ | ⟨-, h4⟩
      · exact absurd h2 hy
      · obtain rfl := aget_inj ht h4; exact absurd h3 (by simpa using h2)

theorem term_aset {ms ms' : Array Int} {k s : Int} (hs : aset ms k s = .ok ms')
    (hk : ∃ F, Term (nxtM ms') F s) : ∀ {F y}, Term (nxtM ms) F y → ∃ F, Term (nxtM ms') F y
  | 0, _, h => h.elim
  | F + 1, y, h => by
    cases hn : nxtM ms' y with
    | none => exact ⟨1, fun t ht => by rw [hn] at ht; cases ht⟩
    | some t =>
      suffices ∃ F, Term (nxtM ms') F t by
        obtain ⟨F, hF⟩ := this
        exact ⟨F + 1, fun t' ht' => by rw [hn] at ht'; cases ht'; exact hF⟩
      obtain ⟨h1, h2⟩ := nxtM_eq.1 hn
      rcases (aget_aset hs).1 h1 with ⟨-, rfl⟩ | ⟨-, h3⟩
      · exact hk
      · exact term_aset hs hk (h t (nxtM_eq.2 ⟨h3, h2⟩))

/-! ### The merge maps -/

/-- What the first loop keeps of `merge_into`, `merged_succ` and `dropped_bbs`, before block `k`. -/
structure MapInv (n : Nat) (k : Int) (s : MergeState) : Prop where
  blocks : s.ir.cfg.blocks.size = n
  size : s.mergedSucc.size = n
  todo : ∀ i, k ≤ i → ∀ t, aget s.mergedSucc i = .ok t → t = 0
  drop : ∀ d, s.dropped.contains d = true → d < k ∧ ∀ t, aget s.mergedSucc d = .ok t → t = 0
  succ : ∀ d t, nxtD s.ir.cfg.blocks s.dropped d = some t → 1 ≤ t ∧ t ≤ n
  inv : ∀ y z, aget s.mergeInto y = .ok z → z ≠ 0 → aget s.mergedSucc z = .ok y
  term : ∀ x, ∃ F, Term (nxtM s.mergedSucc) F x

/-- `mergeStep` as cases: the maps stay, `k` is dropped, or a block is merged into `k`. -/
theorem mergeStep_cases {k : Int} {s s' : MergeState} (h : mergeStep .fixed s k = .ok s')
    (I : Inv k s.ir s.dropped) : s'.ir.cfg.blocks.size = s.ir.cfg.blocks.size ∧
    (∀ d t, nxtD s'.ir.cfg.blocks s'.dropped d = some t →
      nxtD s.ir.cfg.blocks s.dropped d = some t ∨ 1 ≤ t ∧ t ≤ s.ir.cfg.blocks.size) ∧
    ((s'.mergeInto = s.mergeInto ∧ s'.mergedSucc = s.mergedSucc ∧
      (s'.dropped = s.dropped ∨ s'.dropped = s.dropped.push k)) ∨
     (s'.dropped = s.dropped ∧ ∃ succ e, followMap s.mergedSucc succ = .ok e ∧ e ≠ k ∧
        aset s.mergeInto succ k = .ok s'.mergeInto ∧ aset s.mergedSucc k succ = .ok s'.mergedSucc)) := by
  unfold mergeStep at h
  simp only [bind_ok] at h
  obtain ⟨bb, hk, h⟩ := h
  have same : ∀ {s'}, s = s' → _ := fun {s'} (e : s = s') =>
    show s'.ir.cfg.blocks.size = s.ir.cfg.blocks.size ∧
      (∀ d t, nxtD s'.ir.cfg.blocks s'.dropped d = some t →
        nxtD s.ir.cfg.blocks s.dropped d = some t ∨ 1 ≤ t ∧ t ≤ s.ir.cfg.blocks.size) ∧
      ((s'.mergeInto = s.mergeInto ∧ s'.mergedSucc = s.mergedSucc ∧
        (s'.dropped = s.dropped ∨ s'.dropped = s.dropped.push k)) ∨
       (s'.dropped = s.dropped ∧ ∃ succ e, followMap s.mergedSucc succ = .ok e ∧ e ≠ k ∧
        aset s.mergeInto succ k = .ok s'.mergeInto ∧ aset s.mergedSucc k succ = .ok s'.mergedSucc))
    from e ▸ ⟨rfl, fun _ _ h => .inl h, .inl ⟨rfl, rfl, .inl rfl⟩⟩
  split at h
  · rw [pure_ok] at h; exact same h
  rename_i hsz
  simp only [bind_ok] at h
  obtain ⟨succ, hsucc, sb, hsb, h⟩ := h
  split at h
  · simp only [bind_ok] at h
    obtain ⟨w, -, h⟩ := h
    split at h <;>
    · split at h
      · rw [pure_ok] at h; exact same h
      · simp only [bind_ok] at h
        obtain ⟨e, he, h⟩ := h
        split at h
        · rename_i hne
          simp only [bind_ok, pure_ok] at h
          obtain ⟨_, h1, _, h2, rfl⟩ := h
          exact ⟨rfl, fun _ _ h => .inl h, .inr ⟨rfl, succ, e, he, by simpa using hne, h1, h2⟩⟩
        · rw [pure_ok] at h; exact same h
  · simp only [bind_ok] at h
    obtain ⟨mi, -, e, he, h⟩ := h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain rfl : e = true := hc.1.2
      obtain ⟨hr, -⟩ := I.range k bb (Int.le_refl _) hk
      obtain ⟨w0, hw, hq⟩ := isBBEmpty_spec hr he
      have hmem : succ ∈ bb.succs := by
        obtain ⟨-, h1⟩ := aget_iff.1 hsucc
        exact Array.mem_of_getElem? h1
      obtain ⟨hgoto, hnot⟩ := I.term k bb w0 (Int.le_refl _) hk hw
      simp only [bind_ok] at h
      obtain ⟨t, ht, h⟩ := h
      split at h
      · rw [pure_ok] at h; exact same h
      simp only [bind_ok] at h
      obtain ⟨_, -, _, -, inter, -, h⟩ := h
      split at h
      · rw [pure_ok] at h; exact same h
      simp only [bind_ok] at h
      obtain ⟨⟨legal, ir'⟩, hl, h⟩ := h
      obtain ⟨last, L⟩ := legalize_spec hk hw hq (fun l hl => hgoto l hl succ hmem)
        (fun hn => hnot hn succ hmem) (I.back k bb (Int.le_refl _) hk succ hmem) I.cond hl
      have key : ∀ d t, aget ir'.cfg.blocks d = .ok t → (s.dropped.contains d = true ∨ d = k) →
          ∃ b, aget s.ir.cfg.blocks d = .ok b ∧ t.succs = b.succs := by
        intro d b' hb' hd
        obtain ⟨b, hb, -, -, -, hs | ⟨h1, w, h2, h3⟩⟩ := L.block _ _ hb'
        · exact ⟨b, hb, hs⟩
        · rcases hd with hd | hd
          · rw [(I.before d hd).2 _ _ hb h2] at h3; cases h3
          · have := L.lt; omega
      have hs1 := aget_exists.1 ⟨_, hsb⟩
      dsimp only at h
      split at h
      · rw [pure_ok] at h; subst h
        refine ⟨L.size, fun d t hd => ?_, .inl ⟨rfl, rfl, .inl rfl⟩⟩
        obtain ⟨h1, b, h2, h3⟩ := nxtD_eq.1 hd
        obtain ⟨b0, h4, h5⟩ := key _ _ h2 (.inl h1)
        exact .inl (nxtD_eq.2 ⟨h1, b0, h4, h5 ▸ h3⟩)
      · rw [pure_ok] at h; subst h
        refine ⟨L.size, fun d t hd => ?_, .inl ⟨rfl, rfl, .inr rfl⟩⟩
        obtain ⟨h1, b, h2, h3⟩ := nxtD_eq.1 hd
        have h1 : s.dropped.contains d = true ∨ d = k := by simpa using h1
        obtain ⟨b0, h4, h5⟩ := key _ _ h2 h1
        rcases h1 with h1 | rfl
        · exact .inl (nxtD_eq.2 ⟨h1, b0, h4, h5 ▸ h3⟩)
        · obtain rfl := aget_inj hk h4
          rw [h5] at h3
          obtain rfl := aget_inj hsucc h3
          exact .inr hs1
    · rw [pure_ok] at h; exact same h

theorem MapInv.step {n : Nat} {k : Int} {s s' : MergeState} (h : mergeStep .fixed s k = .ok s')
    (I : Inv k s.ir s.dropped) (M : MapInv n k s) : MapInv n (k + 1) s' := by
  obtain ⟨hz, hd, h⟩ := mergeStep_cases h I
  have hsucc : ∀ d t, nxtD s'.ir.cfg.blocks s'.dropped d = some t → 1 ≤ t ∧ t ≤ n := by
    intro d t h1
    rcases hd d t h1 with h1 | h1
    · exact M.succ d t h1
    · rwa [M.blocks] at h1
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, succ, e, h2, h3, h4, h5⟩
  · refine ⟨hz.trans M.blocks, by rw [h2]; exact M.size, ?_, ?_, hsucc, by rw [h1, h2]; exact M.inv,
      by rw [h2]; exact M.term⟩
    · intro i hi; rw [h2]; exact M.todo i (by omega)
    · intro d hd; rw [h2]
      rcases h3 with h3 | h3 <;> rw [h3] at hd
      · exact ⟨by have := (M.drop d hd).1; omega, (M.drop d hd).2⟩
      · have hd : s.dropped.contains d = true ∨ d = k := by simpa using hd
        rcases hd with hd | rfl
        · exact ⟨by have := (M.drop d hd).1; omega, (M.drop d hd).2⟩
        · exact ⟨by omega, M.todo d (Int.le_refl _)⟩
  · have h0 : aget s.mergedSucc k = .ok 0 := by
      obtain ⟨h6, h7, -⟩ := aset_iff.1 h5
      obtain ⟨t, ht⟩ := aget_exists.2 (show 1 ≤ k ∧ k ≤ s.mergedSucc.size by omega)
      rwa [M.todo k (Int.le_refl _) t ht] at ht
    refine ⟨hz.trans M.blocks, (size_aset h5).trans M.size, ?_, ?_, hsucc, ?_, ?_⟩
    · intro i hi t ht
      rcases (aget_aset h5).1 ht with ⟨h6, -⟩ | ⟨-, h6⟩
      · omega
      · exact M.todo i (by omega) t h6
    · intro d hd; rw [h1] at hd
      obtain ⟨h6, h7⟩ := M.drop d hd
      refine ⟨by omega, fun t ht => ?_⟩
      rcases (aget_aset h5).1 ht with ⟨h8, -⟩ | ⟨-, h8⟩
      · omega
      · exact h7 t h8
    · intro y z hy hz0
      rcases (aget_aset h4).1 hy with ⟨rfl, rfl⟩ | ⟨h6, h7⟩
      · exact (aget_aset h5).2 (.inl ⟨rfl, rfl⟩)
      · have h8 := M.inv y z h7 hz0
        refine (aget_aset h5).2 (.inr ⟨?_, h8⟩)
        rintro rfl
        have := aget_inj h0 h8
        have := (aget_iff.1 h7).1
        omega
    · intro x
      obtain ⟨F, hF⟩ := M.term x
      exact term_aset h5 (followMap_term h0 h5 h2 h3) hF

theorem aget_replicate {n : Nat} {i v w : Int} (h : aget (Array.replicate n v) i = .ok w) : w = v := by
  obtain ⟨-, h⟩ := aget_iff.1 h
  rw [Array.getElem?_replicate] at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

theorem mergeBlocks_maps {ir : IRCode} {m : MergeState} (h : mergeBlocks .fixed ir = .ok m)
    (I : Inv 1 ir #[]) :
    Inv (ir.cfg.blocks.size + 1) m.ir m.dropped ∧
      MapInv ir.cfg.blocks.size (ir.cfg.blocks.size + 1) m := by
  refine foldlM_irange (P := fun k s => Inv k s.ir s.dropped ∧ MapInv ir.cfg.blocks.size k s)
    (fun _ _ _ h ⟨I, M⟩ => ⟨I.step h, M.step h I⟩) _ ir.cfg.blocks.size 1 (by omega) _ _ h ⟨I, ?_⟩
  refine ⟨rfl, by simp, fun i _ t => aget_replicate, fun d hd => by simp at hd,
    fun d t hd => ?_, fun y z hy hz => absurd (aget_replicate hy) hz, fun x => ⟨1, fun t ht => ?_⟩⟩
  · have := (nxtD_eq.1 hd).1; simp at this
  · obtain ⟨h1, h2⟩ := nxtM_eq.1 ht; exact absurd (aget_replicate h1) h2

end JuliaLean.Proofs.Compiler.src.ssair.passes
