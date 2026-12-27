import JuliaLean.Proofs.src.module_c.Worlds

/-!
Resolution and lookup keep the chains sorted, and a lookup gives a partition that contains the world.
-/

namespace JuliaLean.Proofs.src.module_c

open JuliaLean.C.Module

theorem cAssert_spec {N : Nat} {s : St} {c : Bool} {m : String} {Q : PUnit → St → Prop}
    {E : St → Prop} (hi : Inv N s) (h : ∀ s', Inv N s' → s'.world = s.world →
      (∀ b, s'.find? b = s.find? b) → Q ⟨⟩ s') : Spec s (cAssert c m) Q E := by
  refine modify_spec ?_
  split
  · exact h _ hi rfl fun _ => rfl
  · exact h _ (hi.other rfl rfl) rfl fun _ => rfl

theorem freshId_spec {N : Nat} {s : St} {Q : Nat → St → Prop} {E : St → Prop} (hi : Inv N s)
    (h : ∀ i s', Inv N s' → s'.world = s.world → (∀ b, s'.find? b = s.find? b) → Q i s') :
    Spec s freshId Q E := by
  exact h _ _ (hi.other rfl rfl) rfl fun _ => rfl

/-- Replace the chain of `b` and give back one of its partitions. -/
theorem setChain_spec {N w : Nat} {s s₀ : St} {b : BId} {v : Binding} {l : List Part} {p : Part}
    {f : Binding → Binding} (hi : Inv N s) (hv : s.find? b = some v)
    (he : ∀ b', s.find? b' = s₀.find? b') (hf : (f v).parts = l) (hg : Good N l) (hp : p ∈ l)
    (h1 : p.minW ≤ w) (h2 : w ≤ p.maxW) :
    Spec s (do modifyBinding b f; pure (some p)) (fun q s' => Inv N s' ∧
      (∀ b', b' ≠ b → s'.find? b' = s₀.find? b') ∧
      ∃ p, q = some p ∧ p.minW ≤ w ∧ w ≤ p.maxW ∧ ∃ v', s'.find? b = some v' ∧ p ∈ v'.parts)
      (Inv N) := by
  refine Spec.bind (fun _ s' => Inv N s' ∧ (∀ b', b' ≠ b → s'.find? b' = s₀.find? b') ∧
    s'.find? b = some (f v)) (modifyBinding_spec hi fun u hu => ?_) ?_
  · rw [hv] at hu; cases hu
    exact ⟨hf ▸ hg, fun s' a _ c d => ⟨a, fun b' hb => (d b' hb).trans (he b'), c⟩⟩
  · rintro _ s' ⟨a, c, d⟩
    exact ⟨a, c, p, rfl, h1, h2, _, d, hf ▸ hp⟩

theorem take_drop_append (pre post : List Part) (k d : Nat) (h : k = pre.length) :
    (pre ++ post).take k = pre ∧ (pre ++ post).drop (k + d) = post.drop d := by
  subst h; simp

theorem extendAt_append (pre post : List Part) (q : Part) (m d : Nat) :
    extendAt (pre ++ q :: post) pre.length m d = pre ++ { q with minW := m } :: post.drop d := by
  have : pre.length + 1 + d - pre.length = d + 1 := by omega
  have h' : pre.drop (pre.length + 1 + d) = [] := List.drop_eq_nil_of_le (by omega)
  simp [extendAt, List.drop_append, this, h']

theorem good_append {N : Nat} {pre post : List Part} : Good N (pre ++ post) ↔
    (Below (typemaxWorld + 1) pre ∧ ∀ p ∈ pre, p.minW ≤ N) ∧
      Below (lastMin (typemaxWorld + 1) pre) post ∧ ∀ p ∈ post, p.minW ≤ N := by
  simp only [Good, below_append, List.mem_append, or_imp, forall_and]
  constructor <;> rintro ⟨⟨a, b⟩, c, d⟩ <;> exact ⟨⟨a, c⟩, b, d⟩

/-- Below the first world of a gap there is `post`, or `post` without its first partition if the new
partition takes that one over. -/
theorem below_tail {hi m k d : Nat} {post : List Part} (h : Below hi post) (hk : gapMin post ≤ k)
    (hd : (m = k ∧ d = 0) ∨ ∃ n t, post = n :: t ∧ m = n.minW ∧ d = 1) :
    Below m (post.drop d) ∧ m ≤ k := by
  rcases hd with ⟨rfl, rfl⟩ | ⟨n, t, rfl, rfl, rfl⟩
  · exact ⟨below_mono hk (below_gapMin h), Nat.le_refl _⟩
  · exact ⟨h.2.2, by have := h.2.1; simp [gapMin] at hk; omega⟩

theorem insert_spec {N w : Nat} {s s₀ : St} {b : BId} {v : Binding} {g : Gap} {k K m d : Nat}
    {f : Nat → Binding → Binding} {P : Nat → Part} (hi : Inv N s) (hv : s.find? b = some v)
    (he : ∀ b', s.find? b' = s₀.find? b') (hg : GapFor v.parts g w) (hw : w ≤ N)
    (hk : g.minW ≤ k ∧ k ≤ w) (hK : K ≤ g.maxW ∧ w ≤ K)
    (hd : (m = k ∧ d = 0) ∨ ∃ n t, g.replace = some n ∧ v.parts.drop g.pos = n :: t ∧ m = n.minW ∧ d = 1)
    (hP : ∀ i, (P i).minW = m ∧ (P i).maxW = K)
    (hf : ∀ i, (f i v).parts = v.parts.take g.pos ++ P i :: v.parts.drop (g.pos + d)) {c : Prop}
    [Decidable c] (hc : ¬c) :
    Spec s (do
        let id ← freshId
        if c then pure none else do
          modifyBinding b (f id)
          pure (some (P id))) (fun q s' => Inv N s' ∧
      (∀ b', b' ≠ b → s'.find? b' = s₀.find? b') ∧
      ∃ p, q = some p ∧ p.minW ≤ w ∧ w ≤ p.maxW ∧ ∃ v', s'.find? b = some v' ∧ p ∈ v'.parts)
      (Inv N) := by
  refine Spec.bind (fun _ s' => Inv N s' ∧ ∀ b, s'.find? b = s.find? b)
    (freshId_spec hi fun i s' a _ c => ⟨a, c⟩) ?_
  rintro i s' ⟨a, c⟩
  refine Spec.ite (fun h => absurd h hc) fun _ => ?_
  obtain ⟨pre, post, e, h1, h2, h3, h4, h5, h6⟩ := hg
  have hgood := hi.2 _ _ hv
  have ht := take_drop_append pre post g.pos d h1
  have ht0 := (take_drop_append pre post g.pos 0 h1).2
  simp only [Nat.add_zero, List.drop_zero] at ht0
  rw [e] at hd hgood
  rw [ht0] at hd
  obtain ⟨hpre, hpost, hpN⟩ := good_append.1 hgood
  obtain ⟨hb1, hb2⟩ := below_tail (m := m) (d := d) hpost (h4 ▸ hk.1)
    (hd.imp id fun ⟨n, t, _, x, y, z⟩ => ⟨n, t, x, y, z⟩)
  have hq := hP i
  refine setChain_spec (l := pre ++ P i :: post.drop d) a ((c b).trans hv)
    (fun b' => (c b').trans (he b')) ?_ (good_append.2 ⟨hpre, ⟨?_, ?_, ?_⟩, ?_⟩) (by simp) ?_ ?_
  · rw [hf i, e, ht.1, ht.2]
  · rw [hq.2, ← h2]; omega
  · rw [hq.1, hq.2]; omega
  · rw [hq.1]; exact hb1
  · intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [hq.1]; omega
    · exact hpN p (List.mem_of_mem_drop hp)
  · rw [hq.1]; omega
  · rw [hq.2]; exact hK.2

theorem implicitImportResolved_spec {N w : Nat} {s : St} {b : BId} {v : Binding} {g : Gap}
    {r : Resolution} (hi : Inv N s) (hv : s.find? b = some v) (hg : GapFor v.parts g w)
    (hw : w ≤ N) (h1 : r.minW ≤ w) (h2 : w ≤ r.maxW) :
    Spec s (implicitImportResolved b g r) (fun q s' => Inv N s' ∧
      (∀ b', b' ≠ b → s'.find? b' = s.find? b') ∧
      ∃ p, q = some p ∧ p.minW ≤ w ∧ w ≤ p.maxW ∧ ∃ v', s'.find? b = some v' ∧ p ∈ v'.parts)
      (Inv N) := by
  unfold implicitImportResolved
  dsimp only
  refine Spec.bind (fun u s' => s' = s ∧ s.find? b = some u) (getBinding_spec (fun v e => ⟨rfl, e⟩) hi) ?_
  rintro u s' ⟨rfl, hu⟩
  rw [hv] at hu; cases hu
  have hrep : ∀ (c : Part → Prop) [DecidablePred c],
      let x := (match g.replace with
        | some n => if c n then (n.minW, 1) else (max g.minW r.minW, 0)
        | none => (max g.minW r.minW, 0) : Nat × Nat)
      (x.1 = max g.minW r.minW ∧ x.2 = 0) ∨
        ∃ n t, g.replace = some n ∧ v.parts.drop g.pos = n :: t ∧ x.1 = n.minW ∧ x.2 = 1 := by
    intro c _
    obtain ⟨pre, post, e, h1, h2, h3, h4, h5, h6⟩ := hg
    cases post with
    | nil => simp [h3]
    | cons n t =>
      simp only [h3, List.head?_cons]
      by_cases hc : c n
      · refine .inr ⟨n, t, rfl, by simp [e, h1], by simp [hc], by simp [hc]⟩
      · simp [hc]
  have hcas : ¬(v.parts[g.pos]?.map (·.id) ≠ g.replace.map (·.id)) := by
    obtain ⟨pre, post, e, h1, h2, h3, h4, h5, h6⟩ := hg
    rw [e, h1, h3]; cases post <;> simp
  have hbounds : (g.minW ≤ max g.minW r.minW ∧ max g.minW r.minW ≤ w) ∧
      (min g.maxW r.maxW ≤ g.maxW ∧ w ≤ min g.maxW r.maxW) := by
    obtain ⟨pre, post, e, h1, h2, h3, h4, h5, h6⟩ := hg; omega
  cases hp : (if g.pos = 0 then none else v.parts[g.pos - 1]?) with
  | none =>
    dsimp only
    exact insert_spec hi hv (fun _ => rfl) hg hw hbounds.1 hbounds.2 (hrep _) (fun _ => ⟨rfl, rfl⟩)
      (fun _ => rfl) hcas
  | some prev =>
    dsimp only
    obtain ⟨pre, post, e, g1, g2, g3, g4, g5, g6⟩ := id hg
    obtain ⟨pre', rfl, hlen⟩ : ∃ pre', pre = pre' ++ [prev] ∧ g.pos - 1 = pre'.length := by
      rcases List.eq_nil_or_concat pre with rfl | ⟨pre', q, rfl⟩
      · simp [g1] at hp
      · refine ⟨pre', ?_, by simp [g1]⟩
        simp [g1, e, List.append_assoc] at hp
        simp [hp]
    rw [lastMin_concat] at g2
    have hgood := hi.2 _ _ hv
    rw [List.append_assoc] at e
    rw [e] at hgood
    obtain ⟨hpre, hpost, hpN⟩ := good_append.1 hgood
    obtain ⟨q1, q2, q3⟩ := hpost
    have hset : ∀ {s₁ : St}, Inv N s₁ → (∀ b, s₁.find? b = s'.find? b) → ∀ (m d : Nat),
        ((m = max g.minW r.minW ∧ d = 0) ∨ ∃ n t, post = n :: t ∧ m = n.minW ∧ d = 1) → _ :=
      fun {s₁} a c m d hd => by
        obtain ⟨x1, x2⟩ := below_tail q3 (g4 ▸ hbounds.1.1) hd
        exact setChain_spec (s := s₁) (s₀ := s') (b := b) (w := w)
          (p := { prev with minW := m }) (l := pre' ++ { prev with minW := m } :: post.drop d)
          (f := fun v => { v with parts := extendAt v.parts (g.pos - 1) m d })
          a ((c b).trans hv) c
          (by show extendAt v.parts _ m d = _; rw [e, hlen]; exact extendAt_append pre' post prev m d)
          (good_append.2 ⟨hpre, ⟨q1, by show m ≤ prev.maxW + 1; omega, x1⟩, by
            intro p hp
            rcases List.mem_cons.1 hp with rfl | hp
            · show m ≤ N; omega
            · exact hpN p (by simp [List.mem_of_mem_drop hp])⟩)
          (by simp) (by show m ≤ w; omega) (by show w ≤ prev.maxW; omega)
    refine Spec.bind (fun _ s₁ => Inv N s₁ ∧ ∀ b, s₁.find? b = s'.find? b)
      (cAssert_spec hi fun s₁ a _ c => ⟨a, c⟩) ?_
    rintro _ s₁ ⟨a, c⟩
    refine Spec.ite (fun _ => Spec.ite (fun _ => Spec.ite (fun hbad => ?_) fun _ => ?_) fun _ => ?_)
      fun _ => ?_
    · omega
    · split
      · next n hn =>
        refine Spec.ite (fun _ => ?_) fun _ => hset a c _ _ (.inl ⟨rfl, rfl⟩)
        refine hset a c _ _ (.inr ?_)
        cases post with
        | nil => rw [g3] at hn; cases hn
        | cons n' t => rw [g3] at hn; cases hn; exact ⟨_, _, rfl, rfl, rfl⟩
      · exact hset a c _ _ (.inl ⟨rfl, rfl⟩)
    · exact insert_spec a ((c b).trans hv) c hg hw hbounds.1 hbounds.2 (hrep _) (fun _ => ⟨rfl, rfl⟩)
        (fun _ => rfl) hcas
    · exact insert_spec a ((c b).trans hv) c hg hw hbounds.1 hbounds.2 (hrep _) (fun _ => ⟨rfl, rfl⟩)
        (fun _ => rfl) hcas
/-! ### Resolution -/

/-- The worlds of a resolution contain `w`. -/
def Resolution.Has (r : Resolution) (w : Nat) : Prop := r.minW ≤ w ∧ w ≤ r.maxW

theorem updateResolution_has {t r : Resolution} {w : Nat} (h : Resolution.Has t w)
    (h' : Resolution.Has r w) : Resolution.Has (updateResolution t r) w := by
  have h2 : max t.minW r.minW ≤ w ∧ w ≤ min t.maxW r.maxW := by
    unfold Resolution.Has at *; omega
  unfold updateResolution
  dsimp only
  repeat' split
  all_goals exact h2

def LoopSt.Has (ls : LoopSt) (w : Nat) : Prop :=
  Resolution.Has ls.imp w ∧ Resolution.Has ls.dep w ∧ ls.minW ≤ w ∧ w ≤ ls.maxW

theorem finish_has {ls : LoopSt} {w : Nat} (h : LoopSt.Has ls w) : Resolution.Has ls.finish w := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩ := h
  unfold LoopSt.finish Resolution.Has
  dsimp only
  split <;> omega

theorem resolutionOfPartition_has {p : Part} {b : BId} {f : Flags} {lo hi w : Nat} (h : lo ≤ w)
    (h' : w ≤ hi) : Resolution.Has (resolutionOfPartition p b f lo hi) w := by
  unfold resolutionOfPartition
  dsimp only
  split <;> exact ⟨h, h'⟩

/-- `chase` only reads, and it ends at a binding whose chain was searched. -/
theorem chase_spec {N w : Nat} {top : List BId} (hw : w ≤ typemaxWorld) :
    ∀ (fuel : Nat) (s : St) (b : BId) (part : Option Part) (g : Gap) (lo hi : Nat), Inv N s →
    (∃ v, s.find? b = some v ∧ getPartitionIfPresent v.parts w = (part, g)) → lo ≤ w → w ≤ hi →
    Spec s (chase top w fuel b part g lo hi) (fun c s' => s' = s ∧ c.minW ≤ w ∧ w ≤ c.maxW ∧
      ∃ v, s.find? c.b = some v ∧ getPartitionIfPresent v.parts w = (c.part, c.gap)) (Inv N) := by
  intro fuel
  induction fuel with
  | zero => intro s b part g lo hi h _ _ _; exact h
  | succ fuel ih =>
    intro s b part g lo hi h hv h1 h2
    unfold chase
    have hret : ∀ d, Spec s (pure { isDeleted := d, b, part, gap := g, minW := lo, maxW := hi } : M Chase)
        (fun c s' => s' = s ∧ c.minW ≤ w ∧ w ≤ c.maxW ∧
          ∃ v, s.find? c.b = some v ∧ getPartitionIfPresent v.parts w = (c.part, c.gap)) (Inv N) :=
      fun d => ⟨rfl, h1, h2, hv⟩
    split
    · exact hret _
    · next p =>
      refine Spec.ite (fun _ => hret _) fun _ => Spec.ite (fun _ => hret _) fun _ =>
        Spec.ite (fun _ => hret _) fun _ => ?_
      split
      · refine Spec.bind (fun u s' => s' = s ∧ s.find? _ = some u)
          (getBinding_spec (fun v e => ⟨rfl, e⟩) h) ?_
        rintro u s' ⟨rfl, hu⟩
        obtain ⟨v, hv, e⟩ := hv
        have hb := (ifPresent_bounds (h.2 _ _ hv) hw).2.2 p (by rw [e])
        exact ih s' _ _ _ _ _ h ⟨u, hu, rfl⟩ (by omega) (by omega)
      · exact h

/-- What the proofs need from `jl_resolve_implicit_import` for the stack `st`. -/
def Resolves (N w : Nat) (rec : BId → List BId → M Resolution) : Prop :=
  ∀ b st s, Inv N s → Spec s (rec b st) (fun r s' => Inv N s' ∧ Keep (b :: st) s s' ∧
    Resolution.Has r w ∧ (b ∈ st → r.sawCycle = true)) (Inv N)

/-- `c.b` was searched, and there was nothing for the world `w`. -/
def Fresh (w : Nat) (c : Chase) (s : St) : Prop :=
  ∃ v, s.find? c.b = some v ∧ GapFor v.parts c.gap w

theorem sourceResolution_spec {N w : Nat} {rec : BId → List BId → M Resolution}
    (hr : Resolves N w rec) (top : List BId) (flags : Flags) (valid? : Option Part) (c : Chase)
    (lo hi : Nat) (s : St) (hs : Inv N s) (h1 : lo ≤ w) (h2 : w ≤ hi)
    (hc : c.part = none → valid? = none ∧ Fresh w c s) :
    Spec s (sourceResolution rec top flags valid? c lo hi) (fun r? s' => Inv N s' ∧ Keep top s s' ∧
      ∀ r, r? = some r → Resolution.Has r w ∧
        (c.part = none → r.sawCycle = false → Fresh w c s' ∧ c.b ∉ top)) (Inv N) := by
  unfold sourceResolution
  split
  · refine Spec.bind _ (hr c.b top s hs) ?_
    rintro r s' ⟨a, b, d, e⟩
    have b' := b.sub (bs' := top) (by simp +contextual)
    refine Spec.ite (fun _ => ⟨a, b', by simp⟩) fun _ => ⟨a, b', ?_⟩
    rintro r' h
    cases h
    refine ⟨d, fun hn hy => ⟨?_, fun hm => ?_⟩⟩
    · obtain ⟨v, x, y⟩ := (hc hn).2
      obtain ⟨v', x', y'⟩ := b c.b (by simp) v x
      exact ⟨v', x', y' ▸ y⟩
    · have := e hm; simp [this] at hy
  · next p =>
    refine ⟨hs, Keep.refl _ _, fun r h => ?_⟩
    cases h
    exact ⟨resolutionOfPartition_has h1 h2, fun hn => by cases (hc hn).1⟩

theorem addSource_spec {N w : Nat} (hwN : w ≤ N) (useDep : Bool) (top : List BId) (c : Chase)
    (r : Resolution) (ls : LoopSt) (s : St) (hs : Inv N s) (hls : LoopSt.Has ls w)
    (hr : Resolution.Has r w) (hc : c.part = none → r.sawCycle = false → Fresh w c s ∧ c.b ∉ top) :
    Spec s (addSource useDep c r ls) (fun ls s' => Inv N s' ∧ Keep top s s' ∧ LoopSt.Has ls w)
      (Inv N) := by
  have hls' : LoopSt.Has (if useDep then { ls with dep := updateResolution ls.dep r }
      else { ls with imp := updateResolution ls.imp r }) w := by
    obtain ⟨a, b, c⟩ := hls
    split
    · exact ⟨a, updateResolution_has b hr, c⟩
    · exact ⟨updateResolution_has a hr, b, c⟩
  unfold addSource
  dsimp only
  refine Spec.ite (fun h => ?_) fun _ => ⟨hs, Keep.refl _ _, hls'⟩
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
  obtain ⟨⟨v, h1, h2⟩, h3⟩ := hc h.1 h.2
  refine Spec.bind _ (implicitImportResolved_spec hs h1 h2 hwN hr.1 hr.2) ?_
  rintro _ s' ⟨a, b, _⟩
  exact ⟨a, fun b' hb v hv => ⟨v, by rw [b b' (fun h => h3 (h ▸ hb))]; exact hv, rfl⟩, hls'⟩

theorem resolveSource_spec {N w : Nat} {rec : BId → List BId → M Resolution} (hr : Resolves N w rec)
    (hw : w ≤ typemaxWorld) (hwN : w ≤ N) (top : List BId) (trust re : Bool) (flags : Flags) (u : Bool)
    (c : Chase) (ls : LoopSt) (s : St) (hi : Inv N s) (hls : LoopSt.Has ls w)
    (hc : ∃ v, s.find? c.b = some v ∧ getPartitionIfPresent v.parts w = (c.part, c.gap)) :
    Spec s (resolveSource rec top trust re flags u c ls)
      (fun ls s' => Inv N s' ∧ Keep top s s' ∧ LoopSt.Has ls w) (Inv N) := by
  obtain ⟨v, h1, h2⟩ := hc
  obtain ⟨g1, g2, g3⟩ := ifPresent_bounds (hi.2 _ _ h1) hw
  rw [h2] at g1 g2 g3
  unfold resolveSource
  dsimp only
  dsimp only at g1 g2 g3
  have hv1 : ∀ p, usablePartition trust c.part = some p → c.part = some p := by
    intro p h
    unfold usablePartition at h
    split at h
    · split at h
      · next h1 _ => rw [h1, h]
      · cases h
    · cases h
  have hv2 : c.part = none → usablePartition trust c.part = none := fun h => by rw [h]; rfl
  have hx : w ≤ lastWorld (usablePartition trust c.part) c.gap := by
    unfold lastWorld
    split
    · next p h => exact (g3 p (hv1 p h)).2.1
    · exact g2
  have hn : firstWorld c.part c.gap ≤ w := by
    unfold firstWorld
    split
    · next p hp => have := (g3 p hp).1; omega
    · exact g1
  generalize usablePartition trust c.part = valid? at *
  generalize lastWorld valid? c.gap = mx at *
  generalize firstWorld c.part c.gap = mn at *
  obtain ⟨l1, l2, l3, l4⟩ := hls
  have hls' : LoopSt.Has { ls with minW := max ls.minW mn, maxW := min ls.maxW mx } w :=
    ⟨l1, l2, by show max _ _ ≤ w; omega, by show w ≤ min _ _; omega⟩
  have hret := And.intro hi (And.intro (Keep.refl top s) hls')
  refine Spec.ite (fun _ => hret) fun _ => Spec.ite (fun _ => hret) fun _ =>
    Spec.ite (fun _ => hret) fun _ => ?_
  refine Spec.bind _ (sourceResolution_spec hr top flags valid? c _ _ s hi hls'.2.2.1 hls'.2.2.2
    fun h => ⟨hv2 h, v, h1, ifPresent_none (hi.2 _ _ h1) hw (by rw [h2, h])⟩) ?_
  rintro r? s' ⟨a, b, d⟩
  split
  · exact ⟨a, b, hls'⟩
  · next r =>
    obtain ⟨d1, d2⟩ := d r rfl
    refine Spec.mono (addSource_spec hwN _ top c _ _ s' a hls' ?_ ?_)
      (fun _ _ ⟨x, y, z⟩ => ⟨x, b.trans y, z⟩) fun _ h => h
    · split <;> exact d1
    · split <;> exact d2

theorem resolveUsing_spec {N w : Nat} {rec : BId → List BId → M Resolution} (hr : Resolves N w rec)
    (hw : w ≤ typemaxWorld) (hwN : w ≤ N) (fuel name : Nat) (top : List BId) (trust : Bool) (u : Using)
    (ls : LoopSt) (s : St) (hi : Inv N s) (hls : LoopSt.Has ls w) :
    Spec s (resolveUsing rec fuel name top w trust u ls)
      (fun ls s' => Inv N s' ∧ Keep top s s' ∧ LoopSt.Has ls w) (Inv N) := by
  obtain ⟨l1, l2, l3, l4⟩ := hls
  unfold resolveUsing
  dsimp only
  refine Spec.ite (fun _ => ⟨hi, Keep.refl _ _, l1, l2, l3, by show w ≤ min _ _; omega⟩) fun _ =>
    Spec.ite (fun _ => ⟨hi, Keep.refl _ _, l1, l2, by show max _ _ ≤ w; omega, l4⟩) fun _ => ?_
  have m1 : max ls.minW u.minW ≤ w := by omega
  have m2 : w ≤ min ls.maxW u.maxW := by omega
  refine Spec.bind (fun _ s' => s' = s) (getMod_spec (fun _ => rfl) hi) ?_
  rintro m s' rfl
  have hmain : ∀ s, Inv N s → Keep top s' s → Spec s (getBinding ⟨u.mod, name⟩ >>= fun x =>
      chase top w fuel ⟨u.mod, name⟩ (getPartitionIfPresent x.parts w).fst
        (getPartitionIfPresent x.parts w).snd (max ls.minW u.minW) (min ls.maxW u.maxW) >>= fun c =>
      if c.isDeleted = true then
        pure ({ imp := { ls.imp with sawCycle := true }, dep := { ls.dep with sawCycle := true },
                minW := c.minW, maxW := c.maxW } : LoopSt)
      else resolveSource rec top trust m.hasReexports
        (flagsAt (getPartitionIfPresent x.parts w).fst (getPartitionIfPresent x.parts w).snd)
        u.reexport c { ls with minW := c.minW, maxW := c.maxW })
      (fun (ls : LoopSt) s'' => Inv N s'' ∧ Keep top s' s'' ∧ LoopSt.Has ls w) (Inv N) := by
    intro s hs hk
    refine Spec.bind (fun v s₁ => s₁ = s ∧ s.find? _ = some v) (getBinding_spec (fun v e => ⟨rfl, e⟩) hs) ?_
    rintro v s₁ ⟨rfl, e⟩
    refine Spec.bind _ (chase_spec hw fuel s₁ _ _ _ _ _ hs ⟨v, e, rfl⟩ m1 m2) ?_
    rintro c s₂ ⟨rfl, c1, c2, c3⟩
    refine Spec.ite (fun _ => ⟨hs, hk, l1, l2, c1, c2⟩) fun _ => ?_
    exact Spec.mono (resolveSource_spec hr hw hwN top trust _ _ _ c _ s₂ hs ⟨l1, l2, c1, c2⟩ c3)
      (fun _ _ ⟨x, y, z⟩ => ⟨x, hk.trans y, z⟩) fun _ h => h
  refine Spec.bind (fun _ s => s = s') rfl ?_
  rintro h s rfl
  refine Spec.ite (fun _ => Spec.ite (fun _ => ⟨hi, Keep.refl _ _, l1, l2, m1, m2⟩) fun _ => ?_) fun _ =>
    hmain _ hi (Keep.refl _ _)
  exact Spec.bind (fun _ s₁ => Inv N s₁ ∧ Keep top s s₁)
    (allocBinding_spec hi fun s₁ a _ b _ => ⟨a, b top⟩) fun _ s₁ ⟨a, b⟩ => hmain s₁ a b

theorem resolveUsings_spec {N w : Nat} {rec : BId → List BId → M Resolution} (hr : Resolves N w rec)
    (hw : w ≤ typemaxWorld) (hwN : w ≤ N) (fuel name : Nat) (top : List BId) (trust : Bool) :
    ∀ (us : List Using) (ls : LoopSt) (s : St), Inv N s → LoopSt.Has ls w →
    Spec s (resolveUsings rec fuel name top w trust us ls)
      (fun ls s' => Inv N s' ∧ Keep top s s' ∧ LoopSt.Has ls w) (Inv N)
  | [], ls, s, hi, hls => ⟨hi, Keep.refl _ _, hls⟩
  | u :: us, ls, s, hi, hls => by
    unfold resolveUsings
    refine Spec.ite (fun _ => ⟨hi, Keep.refl _ _, hls⟩) fun _ => ?_
    refine Spec.bind _ (resolveUsing_spec hr hw hwN fuel name top trust u ls s hi hls) ?_
    rintro ls' s' ⟨a, b, c⟩
    exact Spec.mono (resolveUsings_spec hr hw hwN fuel name top trust us ls' s' a c)
      (fun _ _ ⟨x, y, z⟩ => ⟨x, b.trans y, z⟩) fun _ h => h

theorem resolveImplicit_resolves {N w : Nat} (hw : w ≤ typemaxWorld) (hwN : w ≤ N) (trust : Bool) :
    ∀ fuel, Resolves N w fun b st => resolveImplicit fuel b st w trust
  | 0 => fun _ _ _ hi => hi
  | fuel + 1 => fun b st s hi => by
    unfold resolveImplicit
    refine Spec.ite (fun _ => ⟨hi, Keep.refl _ _, ⟨Nat.zero_le _, hw⟩, fun _ => rfl⟩) fun h => ?_
    refine Spec.bind (fun _ s' => s' = s) (getMod_spec (fun _ => rfl) hi) ?_
    rintro m s' rfl
    refine Spec.bind _ (resolveUsings_spec (resolveImplicit_resolves hw hwN trust fuel) hw hwN _ _ _ _
      _ _ s' hi ⟨⟨Nat.zero_le _, hw⟩, ⟨Nat.zero_le _, hw⟩, Nat.zero_le _, hw⟩) ?_
    rintro ls s ⟨a, b, c⟩
    exact ⟨a, b, finish_has c, fun hb => absurd (by simpa using hb) h⟩

/-! ### Lookup -/

/-- `p` is a partition of `b` that contains the world `w`. -/
def Got (N w : Nat) (b : BId) (p : Part) (s : St) : Prop :=
  Inv N s ∧ p.minW ≤ w ∧ w ≤ p.maxW ∧ ∃ v, s.find? b = some v ∧ p ∈ v.parts

theorem lastMin_append (hi : Nat) (a b : List Part) :
    lastMin hi (a ++ b) = lastMin (lastMin hi a) b := by
  induction a generalizing hi with
  | nil => rfl
  | cons p a ih => exact ih _

theorem getPartitionFrom_spec {N w : Nat} (hw : w ≤ typemaxWorld) (hwN : w ≤ N) (b : BId)
    (pre post : List Part) (maxW : Nat) (hm : maxW + 1 = lastMin (typemaxWorld + 1) pre) (h : w ≤ maxW)
    (v : Binding) (e : v.parts = pre ++ post) (s : St) (hi : Inv N s) (hv : s.find? b = some v)
    (fuel : Nat) : Spec s (getPartitionFrom b pre.length w maxW fuel) (Got N w b) (Inv N) := by
  cases fuel with
  | zero => exact hi
  | succ fuel =>
    unfold getPartitionFrom
    refine Spec.bind (fun u s' => s' = s ∧ s.find? b = some u) (getBinding_spec (fun v e => ⟨rfl, e⟩) hi) ?_
    rintro u s' ⟨rfl, hu⟩
    rw [hv] at hu; cases hu
    have hgood := hi.2 _ _ hv
    rw [e] at hgood
    have hd : v.parts.drop pre.length = post := by simp [e]
    rw [hd]
    obtain ⟨pre', post', h1, h2, h3, h4, h5, h6⟩ := aux_spec w post _
      { pos := pre.length, replace := none, minW := 0, maxW, inherited := {} }
      (good_append.1 hgood).2.1 hm h (Nat.zero_le _)
    generalize getPartitionAux w post _ = r at *
    obtain ⟨part, g⟩ := r
    dsimp only at *
    split
    · next p =>
      obtain ⟨h6, h7, h8⟩ := h6
      refine ⟨hi, h7, h8, v, hv, ?_⟩
      cases post' with
      | nil => cases h6
      | cons q t => cases h6; simp [e, h1]
    · refine Spec.bind _ (resolveImplicit_resolves hw hwN true (fuel + 1) b [] s' hi) ?_
      rintro r s ⟨a, b', c, _⟩
      obtain ⟨v', x, y⟩ := b' b (by simp) v hv
      have hg : GapFor v'.parts g w :=
        ⟨pre ++ pre', post', by simp [y, e, h1], by simp [h2], by rw [lastMin_append]; exact h3,
          h6.1, h6.2, h5, h4⟩
      refine Spec.bind _ (implicitImportResolved_spec a x hg hwN c.1 c.2) ?_
      rintro q s ⟨a, _, p, rfl, b1, b2, b3⟩
      exact ⟨a, b1, b2, b3⟩

theorem getPartition_spec {N w : Nat} (hw : w ≤ typemaxWorld) (hwN : w ≤ N) (b : BId) (fuel : Nat)
    (s : St) (hi : Inv N s) : Spec s (getPartition fuel b w) (Got N w b) (Inv N) := by
  cases hv : s.find? b with
  | some v => exact getPartitionFrom_spec hw hwN b [] v.parts typemaxWorld rfl hw v rfl s hi hv fuel
  | none =>
    cases fuel with
    | zero => exact hi
    | succ fuel =>
      unfold getPartition getPartitionFrom
      exact Spec.bind (fun _ _ => False) (getBinding_spec (fun v e => by rw [hv] at e; cases e) hi)
        fun _ _ h => h.elim

theorem live_spec {N : Nat} {s : St} (hi : Inv N s) (b : BId) (p : Part) :
    Spec s (live b p) (fun q s' => s' = s ∧ ∃ v, s.find? b = some v ∧
      q = (v.parts.find? (·.id = p.id)).getD p) (Inv N) := by
  unfold live
  refine Spec.bind (fun u s' => s' = s ∧ s.find? b = some u) (getBinding_spec (fun v e => ⟨rfl, e⟩) hi) ?_
  rintro u s' ⟨rfl, hu⟩
  exact ⟨rfl, u, hu, rfl⟩

/-- `jl_get_binding_partition_with_hint` for a partition that was just read, and a world before it. -/
theorem getPartitionWithHint_spec {N w : Nat} (hw : w ≤ typemaxWorld) (hwN : w ≤ N) (b : BId)
    (fuel : Nat) (s : St) (hi : Inv N s) (p₀ p : Part) (v : Binding) (hv : s.find? b = some v)
    (hp : p = (v.parts.find? (·.id = p₀.id)).getD p₀) (hlt : w < p.minW) :
    Spec s (getPartitionWithHint fuel b p w) (Got N w b) (Inv N) := by
  unfold getPartitionWithHint
  refine Spec.bind (fun u s' => s' = s ∧ s.find? b = some u) (getBinding_spec (fun v e => ⟨rfl, e⟩) hi) ?_
  rintro u s' ⟨rfl, hu⟩
  rw [hv] at hu; cases hu
  dsimp only
  split
  · next q hq =>
    have hlen := (List.getElem?_eq_some_iff.1 hq).1
    have hid : p.id = p₀.id := by
      cases hf : v.parts.find? (·.id = p₀.id) with
      | none => rw [hp, hf]; rfl
      | some x => rw [hp, hf]; simpa using List.find?_some hf
    have hqp : q = p := by
      have h1 : v.parts.find? (·.id = p₀.id) = some q := by
        rw [← hid, List.find?_eq_getElem?_findIdx]; exact hq
      rw [hp, h1]; rfl
    subst hqp
    have e : v.parts = (v.parts.take (v.parts.findIdx (·.id = q.id)) ++ [q]) ++
        v.parts.drop (v.parts.findIdx (·.id = q.id) + 1) := by
      generalize v.parts.findIdx (·.id = q.id) = i at *
      obtain ⟨_, h⟩ := List.getElem?_eq_some_iff.1 hq
      rw [List.append_assoc, List.singleton_append, ← h, List.getElem_cons_drop, List.take_append_drop]
    have := getPartitionFrom_spec hw hwN b _ _ (q.minW - 1) (by rw [lastMin_concat]; omega) (by omega)
      v e s' hi hv fuel
    simpa [Nat.min_eq_left (Nat.le_of_lt hlen)] using this
  · exact hi

/-! ### Steps that keep the invariant -/

/-- `m` keeps the invariant, whether it succeeds or fails. -/
def Safe {α : Type} (N : Nat) (m : M α) : Prop :=
  ∀ s, Inv N s → Spec s m (fun _ => Inv N) (Inv N)

theorem Safe.bind {α β : Type} {N : Nat} {m : M α} {f : α → M β} (h : Safe N m)
    (h' : ∀ a, Safe N (f a)) : Safe N (m >>= f) :=
  fun s hs => Spec.bind _ (h s hs) fun a s' hs' => h' a s' hs'

theorem Safe.pure {α : Type} {N : Nat} (a : α) : Safe N (Pure.pure a : M α) := fun _ h => h
theorem Safe.throw {α : Type} {N : Nat} (e : Err) : Safe N (MonadExcept.throw e : M α) := fun _ h => h

theorem Safe.map {α β : Type} {N : Nat} {f : α → β} {m : M α} (h : Safe N m) : Safe N (f <$> m) := by
  show Safe N (EStateM.map f m)
  intro s hs
  have := h s hs
  unfold Spec EStateM.map at *
  split at this <;> simp_all

theorem Safe.ite {α : Type} {N : Nat} {c : Prop} [Decidable c] {m m' : M α} (h : c → Safe N m)
    (h' : ¬c → Safe N m') : Safe N (if c then m else m') := by
  split <;> simp_all

/-- In the state that `get` gives, the world is the one before `N`. -/
theorem Safe.get {α : Type} {N : Nat} {f : St → M α} (h : ∀ s, s.world + 1 = N → Safe N (f s)) :
    Safe N (get >>= f) := fun s hs => h s hs.1 s hs

theorem Safe.modify {N : Nat} {f : St → St}
    (h : ∀ s, (f s).bindings = s.bindings ∧ (f s).world = s.world) : Safe N (modify f) :=
  fun s hs => hs.other (h s).1 (h s).2

theorem safe_getBinding {N : Nat} (b : BId) : Safe N (getBinding b) :=
  fun _ h => getBinding_spec (fun _ _ => h) h
theorem safe_getMod {N : Nat} (m : Nat) : Safe N (getMod m) := fun _ h => getMod_spec (fun _ => h) h
theorem safe_hasBinding {N : Nat} (b : BId) : Safe N (hasBinding b) := fun _ h => h
theorem safe_freshId {N : Nat} : Safe N freshId := fun _ h => freshId_spec h fun _ _ a _ _ => a
theorem safe_cAssert {N : Nat} (c : Bool) (m : String) : Safe N (cAssert c m) :=
  fun _ h => cAssert_spec h fun _ a _ _ => a
theorem safe_jlAssert {N : Nat} (c : Bool) (m : String) : Safe N (jlAssert c m) :=
  Safe.ite (fun _ => Safe.pure _) fun _ => Safe.throw _

theorem Spec.jlAssert {α : Type} {N : Nat} {s : St} {c : Bool} {msg : String} {m : M α}
    {Q : α → St → Prop} (hs : Inv N s) (h : Spec s m Q (Inv N)) :
    Spec s (jlAssert c msg >>= fun _ => m) Q (Inv N) :=
  Spec.bind (fun _ s' => s' = s) (Spec.ite (fun _ => rfl) fun _ => hs) fun _ _ e => e ▸ h

theorem safe_modifyMod {N : Nat} (m : Nat) (f : Mod → Mod) : Safe N (modifyMod m f) :=
  Safe.modify fun _ => ⟨rfl, rfl⟩
theorem safe_allocBinding {N : Nat} (b : BId) : Safe N (allocBinding b) :=
  fun _ h => allocBinding_spec h fun _ a _ _ _ => a
theorem safe_live {N : Nat} (b : BId) (p : Part) : Safe N (live b p) :=
  fun _ h => (live_spec h b p).mono (fun _ _ ⟨a, _⟩ => a ▸ h) fun _ h => h

theorem safe_modifyBinding {N : Nat} {b : BId} {f : Binding → Binding}
    (h : ∀ v, Good N v.parts → Good N (f v).parts) : Safe N (modifyBinding b f) :=
  fun _ hs => modifyBinding_spec hs fun v hv => ⟨h v (hs.2 _ _ hv), fun _ a _ _ _ => a⟩

theorem safe_getPartition {N w : Nat} (hw : w ≤ typemaxWorld) (hwN : w ≤ N) (fuel : Nat) (b : BId) :
    Safe N (getPartition fuel b w) :=
  fun s h => (getPartition_spec hw hwN b fuel s h).mono (fun _ _ a => a.1) fun _ h => h

theorem safe_resolveImplicit {N w : Nat} (hw : w ≤ typemaxWorld) (hwN : w ≤ N) (fuel : Nat) (b : BId)
    (st : List BId) (trust : Bool) : Safe N (resolveImplicit fuel b st w trust) :=
  fun s h => (resolveImplicit_resolves hw hwN trust fuel b st s h).mono (fun _ _ a => a.1) fun _ h => h

/-- One step of a proof of `Safe`. Only reducible definitions are unfolded, so that it fails fast. -/
macro "safe_step" : tactic => `(tactic| with_reducible first
  | exact Safe.pure _
  | exact Safe.throw _
  | exact safe_getBinding _
  | exact safe_getMod _
  | exact safe_hasBinding _
  | exact safe_freshId
  | exact safe_cAssert _ _
  | exact safe_modifyMod _ _
  | exact safe_jlAssert _ _
  | exact safe_allocBinding _
  | exact safe_live _ _
  | exact safe_getPartition (by omega) (by omega) _ _
  | exact safe_resolveImplicit (by omega) (by omega) _ _ _ _
  | refine Safe.get fun _ _ => ?_
  | refine Safe.bind ?_ fun _ => ?_
  | refine Safe.ite (fun _ => ?_) fun _ => ?_
  | split
  | (dsimp only; split))

theorem maybeReresolve_safe {N M : Nat} (hM : M + 1 = N) (hN : N ≤ typemaxWorld) (b : BId) :
    ∀ fuel, Safe N (maybeReresolve b M fuel)
  | 0 => Safe.throw _
  | fuel + 1 => fun s hi => by
    subst hM
    unfold maybeReresolve
    refine Spec.bind (fun u s' => s' = s ∧ s.find? b = some u) (getBinding_spec (fun v e => ⟨rfl, e⟩) hi) ?_
    rintro v s' ⟨rfl, hv⟩
    have hgood := hi.2 _ _ hv
    obtain ⟨b1, b2, b3⟩ := ifPresent_bounds hgood hN
    generalize getPartitionIfPresent v.parts (M + 1) = r at *
    obtain ⟨part, g⟩ := r
    dsimp only at *
    split
    · next p =>
      obtain ⟨c1, c2, pre, post, e, c3, c4⟩ := b3 p rfl
      refine Spec.bind (fun _ s₁ => Inv (M + 1) s₁ ∧ ∀ b, s₁.find? b = s'.find? b)
        (cAssert_spec hi fun s₁ a _ c => ⟨a, c⟩) ?_
      rintro _ s₁ ⟨a, c⟩
      refine Spec.bind _ (resolveImplicit_resolves hN (Nat.le_refl _) false (fuel + 1) b [] s₁ a) ?_
      rintro r s₂ ⟨a, b', d, _⟩
      obtain ⟨v', x, y⟩ := b' b (by simp) v ((c b).trans hv)
      have rest : ∀ s, Inv (M + 1) s → Spec s (maybeReresolve b M fuel) (fun _ => Inv (M + 1)) (Inv (M + 1)) :=
        maybeReresolve_safe rfl hN b fuel
      refine Spec.ite (fun _ => a) fun _ => ?_
      refine Spec.bind (fun _ s₃ => Inv (M + 1) s₃ ∧ ∀ b, s₃.find? b = s₂.find? b)
        (cAssert_spec a fun s₁ a _ c => ⟨a, c⟩) ?_
      rintro _ s₃ ⟨a, c'⟩
      refine Spec.ite (fun _ => ?_) fun _ => rest _ a
      have e' : v'.parts.set g.pos { p with maxW := M } = pre ++ { p with maxW := M } :: post := by
        rw [y, e, c3]; simp
      rw [e] at hgood
      obtain ⟨h1, ⟨q1, q2, q3⟩, h2⟩ := good_append.1 hgood
      have hg' : Good (M + 1) (pre ++ { p with maxW := M } :: post) :=
        good_append.2 ⟨h1, ⟨by show M < _; omega, c1, q3⟩, by simpa using h2⟩
      refine Spec.bind (fun _ s₄ => Inv (M + 1) s₄ ∧ ∃ u, s₄.find? b = some u ∧
        u.parts = pre ++ { p with maxW := M } :: post) (modifyBinding_spec a fun u hu => ?_) ?_
      · rw [(c' b).trans x] at hu; cases hu
        exact ⟨by rw [show ({ v' with parts := v'.parts.set g.pos { p with maxW := M } } : Binding).parts
          = _ from e']; exact hg', fun s a _ b _ => ⟨a, _, b, e'⟩⟩
      · rintro _ s₄ ⟨a, u, h3, h4⟩
        refine Spec.bind _ (implicitImportResolved_spec a h3 (w := M + 1) (g := { g with
            replace := some { p with maxW := M }, minW := M + 1, inherited := p.flags })
          ⟨pre, _, h4, c3, c4, rfl, rfl, Nat.le_refl _, b2⟩ (Nat.le_refl _) d.1 d.2) ?_
        rintro q s₅ ⟨a, _⟩
        split
        · exact a
        · exact rest _ a
    · exact hi

theorem walk_safe {N w : Nat} (hN : N ≤ typemaxWorld) (hwN : w ≤ N) :
    ∀ (fuel : Nat) (b : BId) (p : Part), Safe N (walk b p w fuel) := by
  intro fuel
  induction fuel with
  | zero => intros; exact Safe.throw _
  | succ fuel ih =>
    intro b p
    unfold walk
    repeat' first | with_reducible exact ih _ _ | safe_step

theorem isImportedFrom_safe {N w : Nat} (hN : N ≤ typemaxWorld) (hwN : w ≤ N) (t : BId) :
    ∀ (fuel : Nat) (b : BId) (p : Part), Safe N (isImportedFrom b p t w fuel) := by
  intro fuel
  induction fuel with
  | zero => intros; exact Safe.throw _
  | succ fuel ih =>
    intro b p
    unfold isImportedFrom
    repeat' first | with_reducible exact ih _ _ | safe_step

theorem importSource_safe {N w : Nat} (hN : N ≤ typemaxWorld) (hwN : w ≤ N) :
    ∀ (fuel : Nat) (b : BId) (p : Part), Safe N (importSource b p w fuel) := by
  intro fuel
  induction fuel with
  | zero => intros; exact Safe.throw _
  | succ fuel ih =>
    intro b p
    unfold importSource
    repeat' first | with_reducible exact ih _ _ | safe_step

/-- The walk keeps the invariant, and the worlds that it gives start at `w` or earlier. -/
theorem walkLoop_spec {N w : Nat} (hN : N ≤ typemaxWorld) (hwN : w ≤ N) :
    ∀ (fuel : Nat) (b : BId) (p : Part) (lo hi : Nat) (e d : Bool) (s : St), Inv N s → lo ≤ w →
    Spec s (walkBindingPartitionLoop b p w lo hi e d fuel) (fun r s' => Inv N s' ∧ r.1.1 ≤ w) (Inv N) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ s hi _; exact hi
  | succ fuel ih =>
    intro b p lo hi e d s hs hlo
    unfold walkBindingPartitionLoop
    refine Spec.ite (fun _ => ⟨hs, hlo⟩) fun _ => ?_
    split
    · refine Spec.bind _ (getPartition_spec (Nat.le_trans hwN hN) hwN _ _ s hs) ?_
      rintro p' s' ⟨a, c, _⟩
      refine Spec.jlAssert a ?_
      exact ih _ _ _ _ _ _ s' a (by omega)
    · exact hs

theorem walkBindingPartition_spec {N w : Nat} (hN : N ≤ typemaxWorld) (hwN : w ≤ N) (fuel : Nat)
    (b : BId) (p : Part) (write : Bool) (s : St) (hs : Inv N s) (h : p.minW ≤ w) :
    Spec s (walkBindingPartition fuel b p w write) (fun r s' => Inv N s' ∧ r.1.1 ≤ w) (Inv N) :=
  Spec.ite (fun _ => ⟨hs, h⟩) fun _ => walkLoop_spec hN hwN _ _ _ _ _ _ _ s hs h

theorem walkLoop_safe {N w : Nat} (hN : N ≤ typemaxWorld) (hwN : w ≤ N) :
    ∀ (fuel : Nat) (b : BId) (p : Part) (lo hi : Nat) (e d : Bool),
    Safe N (walkBindingPartitionLoop b p w lo hi e d fuel) := by
  intro fuel
  induction fuel with
  | zero => intros; exact Safe.throw _
  | succ fuel ih =>
    intro b p lo hi e d
    unfold walkBindingPartitionLoop
    repeat' first | with_reducible exact ih _ _ _ _ _ _ | safe_step

theorem walkBindingPartition_safe {N w : Nat} (hN : N ≤ typemaxWorld) (hwN : w ≤ N) (fuel : Nat)
    (b : BId) (p : Part) (write : Bool) : Safe N (walkBindingPartition fuel b p w write) :=
  Safe.ite (fun _ => Safe.pure _) fun _ => walkLoop_safe hN hwN _ _ _ _ _ _ _

theorem rangeLoop_safe {N : Nat} (hN : N ≤ typemaxWorld) (b : BId) (wmin this : Nat) (write : Bool) :
    ∀ (fuel : Nat) (r : RangeSt), r.minW ≤ N → Safe N (bindingAccessRangeLoop b wmin this write fuel r) := by
  intro fuel
  induction fuel with
  | zero => intros; exact Safe.throw _
  | succ fuel ih =>
    intro r hr s hs
    unfold bindingAccessRangeLoop
    refine Spec.ite (fun _ => hs) fun hlt => ?_
    dsimp only
    have tail : ∀ (p : Part) s, Inv N s → p.minW ≤ r.minW - 1 → Spec s
        (walkBindingPartition (fuel + 1) b p (r.minW - 1) write >>= fun x =>
          jlAssert (x.1.1 ≤ r.minW - 1 ∧ r.minW - 1 ≤ x.1.2) "lookup_world in this_partition_validity" >>=
          fun _ => if bindingAccessKey x.2 = bindingAccessKey r.leaf then
            bindingAccessRangeLoop b wmin this write fuel
              { r with minW := min r.minW x.1.1, maxW := max r.maxW x.1.2, part := p }
          else if r.minW ≤ this then pure { r with part := p }
          else bindingAccessRangeLoop b wmin this write fuel
            { minW := x.1.1, maxW := x.1.2, leaf := x.2, part := p })
        (fun _ => Inv N) (Inv N) := by
      intro p s a c
      refine Spec.bind _ (walkBindingPartition_spec hN (by omega) _ b p write s a c) ?_
      rintro ⟨⟨lo, hi⟩, leaf⟩ s ⟨a, d⟩
      dsimp only at d ⊢
      refine Spec.jlAssert a ?_
      exact Spec.ite (fun _ => ih _ (by show min _ _ ≤ N; omega) s a) fun _ =>
        Spec.ite (fun _ => a) fun _ => ih _ (by show lo ≤ N; omega) s a
    refine Spec.bind _ (live_spec hs b r.part) ?_
    rintro p s' ⟨rfl, v, hv, hp⟩
    refine Spec.ite (fun h => ?_) fun h => ?_
    · exact Spec.bind _ (getPartitionWithHint_spec (by omega) (by omega) b _ s' hs _ p v hv hp h)
        fun p s a => tail p s a.1 a.2.1
    · exact tail p s' hs (by omega)

theorem bindingAccessRange_safe {N w : Nat} (hN : N ≤ typemaxWorld) (hwN : w ≤ N) (fuel : Nat)
    (b : BId) (this wmin : Nat) (write : Bool) :
    Safe N (bindingAccessRange fuel b this wmin w write) := fun s hs => by
  unfold bindingAccessRange
  refine Spec.bind _ (getPartition_spec (by omega) hwN b fuel s hs) ?_
  rintro p s ⟨a, c, _⟩
  refine Spec.bind _ (walkBindingPartition_spec hN hwN _ b p write s a c) ?_
  rintro ⟨⟨lo, hi⟩, leaf⟩ s ⟨a, d⟩
  dsimp only at d ⊢
  refine Spec.jlAssert a ?_
  exact Spec.ite (fun _ => a) fun _ => Safe.bind (rangeLoop_safe hN b wmin this write _ _
    (by show lo ≤ N; omega)) (fun _ => Safe.pure _) s a

end JuliaLean.Proofs.src.module_c
