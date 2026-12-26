import JuliaLean.Proofs.Compiler.src.ssair.passes.Rank

/-!
The numbering of the fixed `cfg_simplify!` ends. A turn of `while !isempty(worklist)` gives a block
its number, or takes a block off the worklist, or replaces a dropped block by its successor. A pass
of `while !resolved_all` moves a value of `bb_rename_succ` along the dropped and the merged blocks.
-/

namespace JuliaLean.Proofs.Compiler.src.ssair.passes

open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR JuliaLean.Compiler.ssair.passes
open JuliaLean.Compiler.inferencestate

/-! ### Valid IR gives the invariant of the first loop -/

theorem blockAt_iff {blocks : Array SBlock} {i : Int} {b : SBlock} :
    blockAt blocks i = some b ↔ aget blocks i = .ok b := by
  rw [aget_iff]; unfold blockAt; split <;> simp [*]

theorem stmtAt_iff {stmts : Array Inst} {i : Int} {b : Inst} :
    stmtAt stmts i = some b ↔ aget stmts i = .ok b := by
  rw [aget_iff]; unfold stmtAt; split <;> simp [*]

theorem IROK.inv {ir : IRCode} (h : IROK ir) : Inv 1 ir #[] := by
  obtain ⟨h, hn⟩ := h
  simp only [cfgOK, Bool.and_eq_true, List.all_eq_true] at h
  have ok : ∀ i b, aget ir.cfg.blocks i = .ok b → blockOK ir.stmts ir.cfg.blocks i b = true := by
    intro i b hb
    have := h.2 i (mem_irange.2 (aget_exists.1 ⟨_, hb⟩))
    rwa [blockAt_iff.2 hb] at this
  have get : ∀ {j w}, ir.get j = .ok w → aget ir.stmts j = .ok w := by
    intro j w hw
    rcases (get_iff.1 hw).2 with h1 | ⟨-, n, h1, -⟩
    · exact h1.2
    · rw [hn] at h1; have := aget_exists.1 ⟨_, h1⟩; simp at this; omega
  have term : ∀ i b w, aget ir.cfg.blocks i = .ok b → ir.get b.last = .ok w →
      termOK i w b.succs = true := by
    intro i b w hb hw
    have := ok i b hb
    simp only [blockOK, Bool.and_eq_true] at this
    have := this.1.2
    rwa [stmtAt_iff.2 (get hw)] at this
  have first : ∀ i b, aget ir.cfg.blocks i = .ok b → b.first ≤ b.last ∧
      ∀ p, aget ir.cfg.blocks (i - 1) = .ok p → b.first = p.last + 1 := by
    intro i b hb
    have := ok i b hb
    simp only [blockOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    refine ⟨this.1.1.1.1.1.1.2, fun p hp => ?_⟩
    have h1 := this.1.1.1.1.1.1.1
    rwa [blockAt_iff.2 hp] at h1
  have order : ∀ (len : Nat) (i j : Int) b c, i = j + 1 + len → aget ir.cfg.blocks i = .ok b →
      aget ir.cfg.blocks j = .ok c → c.last < b.first := by
    intro len
    induction len with
    | zero =>
      intro i j b c hi hb hc
      have := (first i b hb).2 c (by rwa [show i - 1 = j by omega]); omega
    | succ len ih =>
      intro i j b c hi hb hc
      have h1 := aget_exists.1 ⟨_, hb⟩
      have h2 := aget_exists.1 ⟨_, hc⟩
      obtain ⟨p, hp⟩ := aget_exists.2 (show 1 ≤ i - 1 ∧ i - 1 ≤ ir.cfg.blocks.size by omega)
      have h3 := ih (i - 1) j p c (by omega) hp hc
      have h4 := (first i b hb).2 p hp
      have h5 := (first _ p hp).1
      omega
  refine ⟨fun x => .out (by simp), fun d hd => by simp at hd, ?_, ?_, ?_, ?_⟩
  · intro i b w c d hb hw hs
    have := term i b w hb hw
    simp only [termOK, hs, Bool.and_eq_true, bne_iff_ne] at this
    exact this.1
  · exact fun i b _ hb => ⟨(first i b hb).1, fun j c hj hc => order (i - j - 1).toNat i j b c (by omega) hb hc⟩
  · intro i b _ hb t ht
    have := ok i b hb
    simp only [blockOK, Bool.and_eq_true, Array.all_eq_true'] at this
    have h1 := this.1.1.2 t ht
    split at h1
    · rename_i sb hsb
      exact ⟨sb, blockAt_iff.1 hsb, by simpa using h1⟩
    · cases h1
  · intro i b w _ hb hw
    have h1 := term i b w hb hw
    refine ⟨fun l hl t ht => ?_, fun hl t ht => ?_⟩
    · simp only [termOK, hl, beq_iff_eq] at h1
      rw [h1] at ht; simpa using ht
    · simp only [termOK, hl, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h1
      rcases h1 with h1 | ⟨h1, -⟩
      · rw [h1] at ht; simpa using ht
      · rw [Array.isEmpty_iff.1 h1] at ht; simp at ht

/-! ### Fuel -/

/-- The model did not run out of fuel. -/
def NB {α : Type} (x : JM α) : Prop := x ≠ .error "outOfBudget"

theorem nb_pure {α : Type} (a : α) : NB (pure a : JM α) := fun h => by cases h

theorem nb_bind {α β : Type} {x : JM α} {f : α → JM β} (h : NB x) (h' : ∀ a, x = .ok a → NB (f a)) :
    NB (x >>= f) := by
  cases x with
  | error e => exact fun h1 => h (by simpa [bind, Except.bind] using h1)
  | ok a => exact h' a rfl

theorem nb_throw {α : Type} {e : String} (h : e ≠ "outOfBudget") : NB (throw e : JM α) := by
  intro h1; simp only [throw, throwThe, MonadExceptOf.throw, Except.error.injEq] at h1; exact h h1

theorem nb_aget {α : Type} (a : Array α) (i : Int) : NB (aget a i) := by
  unfold aget; split
  · exact nb_pure _
  · exact nb_throw (by decide)

theorem nb_aset {α : Type} (a : Array α) (i : Int) (v : α) : NB (aset a i v) := by
  unfold aset; split
  · exact nb_pure _
  · exact nb_throw (by decide)

/-- The model did not run out of fuel, and a result has the property `P`. -/
def Post {α : Type} (x : JM α) (P : α → Prop) : Prop := NB x ∧ ∀ a, x = .ok a → P a

variable {α β : Type}

theorem post_pure {a : α} {P : α → Prop} (h : P a) : Post (pure a) P :=
  ⟨nb_pure _, fun b hb => by rw [pure_ok] at hb; exact hb ▸ h⟩

theorem post_bind {x : JM α} {f : α → JM β} {Q : α → Prop} {P : β → Prop} (h : Post x Q)
    (h' : ∀ a, x = .ok a → Q a → Post (f a) P) : Post (x >>= f) P := by
  refine ⟨nb_bind h.1 fun a ha => (h' a ha (h.2 a ha)).1, fun b hb => ?_⟩
  obtain ⟨a, ha, hb⟩ := bind_ok.1 hb
  exact (h' a ha (h.2 a ha)).2 b hb

theorem post_nb {x : JM α} (h : NB x) : Post x fun _ => True := ⟨h, fun _ _ => trivial⟩

theorem post_ite {c : Prop} [Decidable c] {x y : JM α} {P : α → Prop} (hx : c → Post x P)
    (hy : ¬ c → Post y P) : Post (if c then x else y) P := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem post_throw {α : Type} {e : String} {P : α → Prop} (h : e ≠ "outOfBudget") : Post (throw e : JM α) P :=
  ⟨nb_throw h, fun _ h => (throw_ok.1 h).elim⟩

theorem post_throw_bind {γ δ : Type} {e : String} {f : γ → JM δ} {P : δ → Prop}
    (h : e ≠ "outOfBudget") : Post ((throw e : JM γ) >>= f) P :=
  post_bind (Q := fun _ => False) (post_throw h) fun _ _ h => h.elim

theorem post_mono {x : JM α} {P Q : α → Prop} (h : Post x P) (h' : ∀ a, P a → Q a) : Post x Q :=
  ⟨h.1, fun a ha => h' a (h.2 a ha)⟩

theorem post_aget (a : Array α) (i : Int) : Post (aget a i) fun _ => True := post_nb (nb_aget a i)
theorem post_aset (a : Array α) (i : Int) (v : α) : Post (aset a i v) fun _ => True :=
  post_nb (nb_aset a i v)

theorem post_jassert (b : Bool) : Post (jassert b) fun _ => b = true := by
  unfold jassert
  exact post_ite (fun h => post_pure h) fun _ => post_throw (by decide)

theorem post_get (ir : IRCode) (i : Int) : Post (ir.get i) fun _ => True := by
  unfold IRCode.get
  have key : Post (if i ≤ ir.stmts.size then aget ir.stmts i else (do
      unless i - ir.stmts.size ≤ ir.newNodes.size do throw "julia:InvalidIRError"
      return (← aget ir.newNodes (i - ir.stmts.size)).inst)) fun _ => True := by
    refine post_ite (fun _ => post_aget _ _) fun _ => post_ite (fun _ => ?_) fun _ => ?_
    · exact post_bind (post_aget _ _) fun _ _ _ => post_pure trivial
    · exact post_throw_bind (by decide)
  exact post_ite (fun _ => key) fun _ =>
    post_throw_bind (by decide)

/-! ### Sums over an array -/

def total (f : Int → Nat) (r : Array Int) : Nat := (r.toList.map f).sum

theorem sum_set (f : Int → Nat) : ∀ (l : List Int) (i : Nat) (v w : Int), l[i]? = some w →
    ((l.set i v).map f).sum + f w = (l.map f).sum + f v
  | [], i, v, w, h => by simp at h
  | x :: l, 0, v, w, h => by simp at h; subst h; simp; omega
  | x :: l, i + 1, v, w, h => by
    have := sum_set f l i v w (by simpa using h)
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons]; omega

theorem total_aset (f : Int → Nat) {r r' : Array Int} {i v w : Int} (h : aset r i v = .ok r')
    (hw : aget r i = .ok w) : total f r' + f w = total f r + f v := by
  obtain ⟨-, -, rfl⟩ := aset_iff.1 h
  have := (aget_iff.1 hw).2
  unfold total
  rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
  exact sum_set f _ _ _ _ (by simpa using this)

theorem aset_aget {r r' : Array Int} {i v : Int} (h : aset r i v = .ok r') : ∃ w, aget r i = .ok w := by
  obtain ⟨h1, h2, -⟩ := aset_iff.1 h
  exact aget_exists.2 (by omega)

def isZero (v : Int) : Nat := if v = 0 then 1 else 0

theorem zeros_le (r : Array Int) : total isZero r ≤ r.size := by
  unfold total
  rw [← Array.length_toList]
  generalize r.toList = l
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, isZero]; split <;> omega

/-! ### The measure -/

/-- What the loops need of the merge maps: ranks for both kinds of links. -/
structure Ranks (m : MergeState) where
  rD : Int → Nat
  rM : Int → Nat
  hD : ∀ x t, nxtD m.ir.cfg.blocks m.dropped x = some t → rD t < rD x
  hM : ∀ x t, nxtM m.mergedSucc x = some t → rM t < rM x
  hMn : ∀ x, rM x ≤ m.mergedSucc.size
  size : m.mergedSucc.size = m.ir.cfg.blocks.size
  drop : ∀ d, m.dropped.contains d = true → ∀ t, aget m.mergedSucc d = .ok t → t = 0
  succ : ∀ d t, nxtD m.ir.cfg.blocks m.dropped d = some t → 1 ≤ t
  inv : ∀ y z, aget m.mergeInto y = .ok z → z ≠ 0 → aget m.mergedSucc z = .ok y

variable {m : MergeState}

/-- How far the fixup can go from block `y`. -/
def Ranks.far (R : Ranks m) (y : Int) : Nat :=
  if m.dropped.contains y then m.mergedSucc.size + 1 + R.rD y else m.mergedSucc.size - R.rM y

/-- How far the fixup can go from the value `v` of `bb_rename_succ`. -/
def Ranks.val (R : Ranks m) (v : Int) : Nat :=
  if v < 0 ∧ v ≠ typeminInt then R.far (-v) + 1 else 0

theorem Ranks.val_nonneg (R : Ranks m) {v : Int} (h : 0 ≤ v) : R.val v = 0 := by
  unfold Ranks.val; rw [ite_eq_right (by omega)]

theorem Ranks.val_typemin (R : Ranks m) : R.val typeminInt = 0 := by
  unfold Ranks.val; rw [ite_eq_right (by simp)]

theorem Ranks.val_le (R : Ranks m) {t : Int} : R.val (-t) ≤ R.far t + 1 := by
  unfold Ranks.val; split
  · rw [Int.neg_neg]; exact Nat.le_refl _
  · omega

theorem Ranks.val_drop (R : Ranks m) {d t : Int} (h : nxtD m.ir.cfg.blocks m.dropped d = some t) :
    R.val (-t) ≤ R.far d := by
  refine Nat.le_trans R.val_le ?_
  have h1 := R.hD d t h
  unfold Ranks.far
  rw [ite_eq_left (nxtD_eq.1 h).1]
  split <;> omega

/-- `bb_rename_succ` has the right length, and its values lead on, never back. -/
structure Ranks.Ok (R : Ranks m) (r : Array Int) : Prop where
  size : r.size = m.mergedSucc.size
  val : ∀ y v, aget r y = .ok v → R.val v ≤ R.far y

theorem Ranks.Ok.set {R : Ranks m} {r r' : Array Int} {i v : Int} (h : R.Ok r)
    (hr : aset r i v = .ok r') (hv : R.val v ≤ R.far i) : R.Ok r' := by
  refine ⟨(size_aset hr).trans h.size, fun y w hy => ?_⟩
  rcases (aget_aset hr).1 hy with ⟨rfl, rfl⟩ | ⟨-, h1⟩
  · exact hv
  · exact h.val y w h1

theorem zeros_aset {r r' : Array Int} {i v : Int} (hr : aset r i v = .ok r') (hv : v ≠ 0) :
    total isZero r' ≤ total isZero r ∧ (aget r i = .ok 0 → total isZero r' < total isZero r) := by
  obtain ⟨w, hw⟩ := aset_aget hr
  have h1 := total_aset isZero hr hw
  have h2 : isZero v = 0 := by simp [isZero, hv]
  refine ⟨by omega, fun h0 => ?_⟩
  obtain rfl := aget_inj h0 hw
  have : isZero 0 = 1 := rfl
  omega

/-! ### Numbering one chain -/

theorem walkMerged_ends (R : Ranks m) : ∀ {fuel r c}, R.rM c < fuel → R.Ok r →
    Post (walkMerged m.mergedSucc fuel r c) fun (r', _) => R.Ok r' ∧ total isZero r' ≤ total isZero r
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, r, c, h, ok => by
    unfold walkMerged
    refine post_bind (post_aget _ _) fun t ht _ => post_ite (fun h0 => ?_)
      fun _ => post_pure ⟨ok, Nat.le_refl _⟩
    have hr := R.hM c t (nxtM_eq.2 ⟨ht, by simpa using h0⟩)
    refine post_bind (post_aget _ _) fun v _ _ => post_ite (fun _ => ?_) fun _ => ?_
    · refine post_bind (post_aset _ _ _) fun r1 h1 _ => ?_
      refine post_mono (walkMerged_ends R (by omega) (ok.set h1 (by rw [R.val_typemin]; omega)))
        fun _ h2 => ⟨h2.1, Nat.le_trans h2.2 (zeros_aset h1 (by decide)).1⟩
    · exact post_bind (post_pure (P := fun a => a = r) rfl) fun r1 _ h1 => by
        subst h1; exact walkMerged_ends R (by omega) ok

theorem nodup_irange (a b : Int) : (irange a b).Nodup := by
  unfold irange
  refine List.Pairwise.map _ (fun x y h => ?_) List.nodup_range
  intro h1
  exact h (by omega)

theorem passDropped_ends (R : Ranks m) (a : Int) : ∀ {fuel : Nat} {r c}, a ≤ c →
    (∀ x, a ≤ x → x < c → m.dropped.contains x = true) → m.dropped.size + 1 ≤ fuel + (c - a) →
    R.Ok r → Post (passDropped m fuel r c) fun (r', _) =>
      R.Ok r' ∧ total isZero r' ≤ total isZero r
  | 0, r, c, h1, h2, h3, ok => by
    have h4 := (nodup_irange a (c - 1)).length_le_of_subset (l₂ := m.dropped.toList) fun x hx => by
      have := mem_irange.1 hx
      simpa using h2 x (by omega) (by omega)
    have h5 : (irange a (c - 1)).length = (c - a).toNat := by unfold irange; simp; omega
    rw [h5, Array.length_toList] at h4
    omega
  | fuel + 1, r, c, h1, h2, h3, ok => by
    unfold passDropped
    refine post_ite (fun hc => ?_) fun _ => post_pure ⟨ok, Nat.le_refl _⟩
    refine post_bind (post_aget _ _) fun b h4 _ => post_bind (post_aget _ _) fun t h5 _ =>
      post_bind (post_aset _ _ _) fun r1 h6 _ => ?_
    have hn := nxtD_eq.2 ⟨hc, b, h4, h5⟩
    have := R.succ c t hn
    refine post_mono (passDropped_ends R a (by omega) (fun x hx hx' => ?_) (by omega)
      (ok.set h6 (R.val_drop hn))) fun _ h7 =>
        ⟨h7.1, Nat.le_trans h7.2 (zeros_aset h6 (by omega)).1⟩
    by_cases hxc : x = c
    · subst hxc; exact hc
    · exact h2 x hx (by omega)

theorem schedule_ends (s : RenameState) (x : Int) :
    Post (schedule s x) fun s' => s'.rename = s.rename ∧ s'.maxBB = s.maxBB :=
  post_bind (post_aget _ _) fun _ _ _ => post_ite (fun _ => post_pure ⟨rfl, rfl⟩)
    fun _ => post_pure ⟨rfl, rfl⟩

theorem schedules_ends : ∀ (l : List Int) (s : RenameState),
    Post (l.foldlM schedule s) fun s' => s'.rename = s.rename ∧ s'.maxBB = s.maxBB
  | [], s => post_pure ⟨rfl, rfl⟩
  | x :: l, s => by
    rw [List.foldlM_cons]
    exact post_bind (schedule_ends s x) fun s1 _ h1 =>
      post_mono (schedules_ends l s1) fun s' h2 => ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- The state of the numbering loop. -/
def Ranks.St (R : Ranks m) (s : RenameState) : Prop := R.Ok s.rename ∧ 1 ≤ s.maxBB

theorem post_map {x : JM α} {f : α → β} (P : β → Prop) (h : Post x fun a => P (f a)) :
    Post (f <$> x) P := by
  cases x with
  | error e => exact ⟨fun h1 => h.1 (by simpa [Functor.map, Except.map] using h1),
      fun _ h1 => by simp [Functor.map, Except.map] at h1⟩
  | ok a => exact ⟨fun h => (by cases h), fun b hb => by
      simp only [Functor.map, Except.map, Except.ok.injEq] at hb; exact hb ▸ h.2 a rfl⟩

/-- What `schedule` leaves alone. -/
def Q (maxBB : Int) (rename : Array Int) (o : Option RenameState) : Prop :=
  ∀ s', o = some s' → s'.rename = rename ∧ s'.maxBB = maxBB + 1

theorem numberChain_ends (R : Ranks m) : ∀ {fuel s c}, total isZero s.rename < fuel → R.St s →
    Post (numberChain m fuel s c) fun (s', _) =>
      R.St s' ∧ total isZero s'.rename < total isZero s.rename
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, s, c, h, ok => by
    unfold numberChain
    refine post_bind (post_aget _ _) fun v h1 _ => post_bind (post_jassert _) fun _ _ h2 =>
      post_bind (post_aset _ _ _) fun r1 h3 _ => ?_
    obtain rfl : v = 0 := by simpa using h2
    have hm := ok.2
    have k1 : R.Ok r1 := ok.1.set h3 (by rw [R.val_nonneg (by omega)]; omega)
    have k2 := (zeros_aset h3 (by omega)).2 h1
    refine post_bind (walkMerged_ends R (by have := R.hMn c; omega) k1) fun ⟨r2, curr⟩ _ ⟨k3, k4⟩ => ?_
    refine post_bind (post_bind (post_aget _ _) fun _ _ _ => post_get _ _) fun last _ _ => ?_
    have key : ∀ o : Option RenameState,
        (∀ s', o = some s' → s'.rename = r2 ∧ s'.maxBB = s.maxBB + 1) →
        Post (match o with
          | none => pure (⟨s.worklist, r2, s.maxBB + 1⟩, curr)
          | some s => do
            let (rename, ncurr) ← passDropped m (m.dropped.size + 1) s.rename (curr + 1)
            numberChain m fuel { s with rename } ncurr : JM (RenameState × Int)) fun (s', _) =>
          R.St s' ∧ total isZero s'.rename < total isZero s.rename := by
      intro o h5
      cases o with
      | none => exact post_pure ⟨⟨k3, by dsimp only; omega⟩, by dsimp only at k4 ⊢; omega⟩
      | some s2 =>
        obtain ⟨k5, k6⟩ := h5 s2 rfl
        dsimp only at k4 k5 k6 ⊢
        rw [k5]
        refine post_bind (passDropped_ends R (curr + 1) (Int.le_refl _) (fun y _ _ => by omega)
          (by omega) k3) fun ⟨r3, nc⟩ _ ⟨k7, k8⟩ => ?_
        dsimp only at k8 ⊢
        exact post_mono (numberChain_ends R (by dsimp only; omega) ⟨k7, by dsimp only; omega⟩)
          fun _ h => ⟨h.1, by have := h.2; dsimp only at this; omega⟩
    split
    · exact post_bind (post_map (Q s.maxBB r2) (post_mono (schedule_ends _ _)
        fun a h s' h' => by cases h'; exact h)) fun o _ h => key o h
    · refine post_bind (post_map (Q s.maxBB r2) (post_ite (fun _ => ?_) fun _ =>
        post_pure fun s' h' => by cases h'; exact ⟨rfl, rfl⟩)) fun o _ h => key o h
      exact post_mono (schedule_ends _ _) fun a h s' h' => by cases h'; exact h
    · exact post_bind (post_pure (P := Q s.maxBB r2) fun s' h' => by cases h') fun o _ h => key o h
    · exact post_bind (post_pure (P := Q s.maxBB r2) fun s' h' => by cases h') fun o _ h => key o h
    · refine post_bind (post_pure (P := Q s.maxBB r2) fun s' h' => ?_) fun o _ h => key o h
      split at h'
      · cases h'
      · cases h'; exact ⟨rfl, rfl⟩

/-! ### The worklist -/

/-- The sum of `c` over all entries of the queue, those that wait below `min` too. -/
def weight (c : Int → Nat) (s : BSBMP) : Nat :=
  (s.elems.map c).sum + if s.minExact = true ∧ s.min ≤ s.max then c s.min else 0

theorem sum_insert (c : Int → Nat) (x : Int) : ∀ l, ((bitsetInsert x l).map c).sum ≤ (l.map c).sum + c x
  | [] => by simp [bitsetInsert]
  | y :: l => by
    simp only [bitsetInsert]
    split
    · simp; omega
    · split
      · simp
      · have := sum_insert c x l; simp; omega

theorem sum_erase (c : Int → Nat) {x : Int} : ∀ {l : List Int}, x ∈ l →
    ((l.erase x).map c).sum + c x = (l.map c).sum
  | y :: l, h => by
    rw [List.erase_cons]
    split
    · rename_i h1; obtain rfl : y = x := by simpa using h1
      simp; omega
    · rename_i h1
      have h2 : x ∈ l := by
        rcases List.mem_cons.1 h with rfl | h
        · simp at h1
        · exact h
      have := sum_erase c h2
      simp; omega

theorem sum_erase_le (c : Int → Nat) (x : Int) (l : List Int) :
    ((l.erase x).map c).sum ≤ (l.map c).sum := by
  by_cases h : x ∈ l
  · have := sum_erase c h; omega
  · rw [List.erase_of_not_mem h]; exact Nat.le_refl _

theorem weight_push (c : Int → Nat) (s : BSBMP) (x : Int) : weight c (s.push x) ≤ weight c s + c x := by
  unfold BSBMP.push
  split
  · split
    · rename_i h1
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h1
      have h2 := sum_insert c s.min s.elems
      have h3 : s.min ≤ s.max := by omega
      simp only [weight, h1.1.1, h3, and_self, ite_true]
      split <;> omega
    · simp only [weight]; split <;> split <;> omega
  · have := sum_insert c x s.elems
    simp only [weight]; omega

theorem advance_ends (c : Int → Nat) (s : BSBMP) :
    Post s.advance fun s' => s'.minExact = true ∧ weight c s' ≤ weight c s := by
  unfold BSBMP.advance
  refine post_ite (fun _ => post_throw_bind (by decide)) fun h => post_pure ⟨rfl, ?_⟩
  simp only [weight, h, Bool.false_eq_true, false_and, ite_false, true_and]
  cases hf : s.elems.find? (s.min ≤ ·) with
  | none =>
    simp only [Option.getD_none]
    rw [ite_eq_left (show (-1 : Int) < 0 by decide), ite_eq_right (show ¬ s.max + 1 ≤ s.max by omega)]
    exact sum_erase_le _ _ _
  | some y =>
    simp only [Option.getD_some]
    split
    · rw [ite_eq_right (show ¬ s.max + 1 ≤ s.max by omega)]
      exact sum_erase_le _ _ _
    · have := sum_erase c (List.mem_of_find?_eq_some hf)
      split <;> omega

theorem isempty_ends (c : Int → Nat) (s : BSBMP) :
    Post s.isempty fun (_, s') => weight c s' ≤ weight c s := by
  unfold BSBMP.isempty
  exact post_ite (fun _ => post_pure (Nat.le_refl _)) fun _ => post_ite
    (fun _ => post_pure (Nat.le_refl _)) fun _ =>
    post_bind (advance_ends c s) fun _ _ h => post_pure h.2

theorem popfirst_ends (c : Int → Nat) (s : BSBMP) :
    Post s.popfirst fun (i, s') => weight c s' + c i ≤ weight c s := by
  have key : ∀ s1 : BSBMP, s1.minExact = true → weight c s1 ≤ weight c s →
      Post (do
        if s1.min > s1.max then throw "julia:ArgumentError"
        return (s1.min, { s1 with min := s1.min + 1, minExact := false }) : JM (Int × BSBMP))
      fun (i, s') => weight c s' + c i ≤ weight c s := by
    intro s1 h1 h2
    refine post_ite (fun _ => post_throw_bind (by decide)) fun h => post_pure ?_
    simp only [weight, h1, Bool.false_eq_true, false_and, ite_false, true_and] at h2 ⊢
    rw [ite_eq_left (by omega)] at h2; omega
  unfold BSBMP.popfirst
  refine post_ite (fun h => ?_) fun _ => ?_
  · exact post_bind (post_pure (P := fun a => a = s) rfl) fun s1 _ h1 => by
      subst h1; exact key _ h (Nat.le_refl _)
  · exact post_bind (advance_ends c s) fun s1 _ h => key s1 h.1 h.2

/-! ### The numbering loop -/

/-- One turn of the loop. The result says whether it was the last one. -/
def renameTurn (m : MergeState) (s : RenameState) : JM (Bool × RenameState) := do
  let (empty, worklist) ← s.worklist.isempty
  if empty then return (true, { s with worklist })
  let (i, worklist) ← worklist.popfirst
  let s := { s with worklist }
  let s ← if (← aget m.mergeInto i) != 0 then
      pure { s with rename := ← aset s.rename i typeminInt }
    else pure s
  let s ← if m.dropped.contains i then do
      let succ ← aget (← aget m.ir.cfg.blocks i).succs 1
      pure { s with worklist := s.worklist.push succ, rename := ← aset s.rename i (-succ) }
    else pure s
  let s ← if (← aget s.rename i) == 0 then do
      let (s, curr) ← numberChain m (m.ir.cfg.blocks.size + 1) s i
      (← aget m.ir.cfg.blocks curr).succs.toList.foldlM schedule s
    else pure s
  return (false, s)

theorem ite_bind {c : Prop} [Decidable c] (x y : JM α) (f : α → JM β) :
    (if c then x else y) >>= f = if c then x >>= f else y >>= f := by split <;> rfl

theorem bind_congr' {x : JM α} {f g : α → JM β} (h : ∀ a, f a = g a) : x >>= f = x >>= g := by
  rw [show f = g from funext h]

theorem renameLoop_succ (m : MergeState) (fuel : Nat) (s : RenameState) :
    passes.renameLoop m (fuel + 1) s = renameTurn m s >>= fun (last, s) =>
      if last then pure s else passes.renameLoop m fuel s := by
  rw [passes.renameLoop, renameTurn, bind_assoc]
  refine bind_congr' fun (e, w) => ?_
  cases e
  · simp only [Bool.false_eq_true, ite_false, bind_assoc]
    refine bind_congr' fun (i, w) => ?_
    simp only [bind_assoc, ite_bind, pure_bind, Bool.false_eq_true, ite_false]
  · rfl

theorem renameTurn_ends (R : Ranks m) (s : RenameState) (ok : R.St s) :
    Post (renameTurn m s) fun (last, s') => R.St s' ∧ (last = true ∨
      total isZero s'.rename < total isZero s.rename ∨
        total isZero s'.rename ≤ total isZero s.rename ∧
        weight (R.rD · + 1) s'.worklist < weight (R.rD · + 1) s.worklist) := by
  unfold renameTurn
  refine post_bind (isempty_ends (R.rD · + 1) _) fun ⟨e, w1⟩ _ h1 =>
    post_ite (fun _ => post_pure ⟨ok, .inl rfl⟩) fun _ => ?_
  refine post_bind (popfirst_ends (R.rD · + 1) _) fun ⟨i, w2⟩ _ h2 => ?_
  dsimp only at h1 h2 ⊢
  have hm := ok.2
  -- the end: number the block, if it has no number
  have last : ∀ s1 : RenameState, R.St s1 → total isZero s1.rename ≤ total isZero s.rename →
      (total isZero s1.rename < total isZero s.rename ∨
        weight (R.rD · + 1) s1.worklist < weight (R.rD · + 1) s.worklist) →
      Post (do
        let s ← if (← aget s1.rename i) == 0 then do
            let (s, curr) ← numberChain m (m.ir.cfg.blocks.size + 1) s1 i
            (← aget m.ir.cfg.blocks curr).succs.toList.foldlM schedule s
          else pure s1
        return (false, s) : JM (Bool × RenameState)) fun (last, s') => R.St s' ∧ (last = true ∨
          total isZero s'.rename < total isZero s.rename ∨
            total isZero s'.rename ≤ total isZero s.rename ∧
            weight (R.rD · + 1) s'.worklist < weight (R.rD · + 1) s.worklist) := by
    intro s1 h3 h4 h5
    refine post_bind (post_aget _ _) fun v _ _ => post_ite (fun _ => ?_) fun _ => ?_
    · refine post_bind (numberChain_ends R ?_ h3) fun ⟨s2, curr⟩ _ h6 => ?_
      · have := zeros_le s1.rename
        have := h3.1.size
        have := R.size
        omega
      · refine post_bind (post_aget _ _) fun b _ _ =>
          post_bind (schedules_ends _ _) fun s4 _ h7 => post_pure ⟨?_, .inr (.inl ?_)⟩
        · dsimp only at h6 h7 ⊢
          rw [Ranks.St, h7.1, h7.2]; exact h6.1
        · dsimp only at h6 h7 ⊢
          rw [h7.1]; omega
    · exact post_bind (post_pure (P := fun a => a = s1) rfl) fun a _ ha => by
        subst ha
        refine post_pure ⟨h3, .inr ?_⟩
        rcases h5 with h5 | h5
        · exact .inl h5
        · exact .inr ⟨h4, h5⟩
  have mid : ∀ s1 : RenameState, R.St s1 → total isZero s1.rename ≤ total isZero s.rename →
      s1.worklist = w2 → _ := fun s1 (h3 : R.St s1) h4 (h5 : s1.worklist = w2) =>
    show Post (do
        let s ← if m.dropped.contains i then do
            let succ ← aget (← aget m.ir.cfg.blocks i).succs 1
            pure { s1 with worklist := s1.worklist.push succ, rename := ← aset s1.rename i (-succ) }
          else pure s1
        let s ← if (← aget s.rename i) == 0 then do
            let (s, curr) ← numberChain m (m.ir.cfg.blocks.size + 1) s i
            (← aget m.ir.cfg.blocks curr).succs.toList.foldlM schedule s
          else pure s
        return (false, s) : JM (Bool × RenameState)) fun (last, s') => R.St s' ∧ (last = true ∨
          total isZero s'.rename < total isZero s.rename ∨
            total isZero s'.rename ≤ total isZero s.rename ∧
            weight (R.rD · + 1) s'.worklist < weight (R.rD · + 1) s.worklist) by
      refine post_ite (fun hd => ?_) fun _ => ?_
      · refine post_bind (post_aget _ _) fun b h6 _ => post_bind (post_aget _ _) fun t h7 _ =>
          post_bind (post_aset _ _ _) fun r h8 _ => ?_
        have hn := nxtD_eq.2 ⟨hd, b, h6, h7⟩
        have h9 := R.succ _ _ hn
        have h10 := R.hD _ _ hn
        have h11 := weight_push (R.rD · + 1) w2 t
        have h12 := (zeros_aset h8 (by omega)).1
        refine post_bind (post_pure (P := fun a => a =
          ({ s1 with worklist := s1.worklist.push t, rename := r } : RenameState)) rfl) fun a _ ha => ?_
        subst ha
        refine last _ ⟨h3.1.set h8 (R.val_drop hn), h3.2⟩ (by dsimp only; omega) (.inr ?_)
        dsimp only at h11 ⊢
        rw [h5]; omega
      · exact post_bind (post_pure (P := fun a => a = s1) rfl) fun a _ ha => by
          subst ha; exact last _ h3 h4 (.inr (by rw [h5]; omega))
  refine post_bind (post_aget _ _) fun v _ _ => post_ite (fun _ => ?_) fun _ => ?_
  · refine post_bind (post_aset _ _ _) fun r h3 _ => ?_
    refine post_bind (post_pure (P := fun a => a =
      ({ s with worklist := w2, rename := r } : RenameState)) rfl) fun a _ ha => ?_
    subst ha
    exact mid _ ⟨ok.1.set h3 (by rw [R.val_typemin]; omega), hm⟩ (zeros_aset h3 (by decide)).1 rfl
  · exact post_bind (post_pure (P := fun a => a = ({ s with worklist := w2 } : RenameState)) rfl)
      fun a _ ha => by subst ha; exact mid _ ok (Nat.le_refl _) rfl

/-- The loop needs a finite number of turns from every state. -/
theorem renameLoop_ends (R : Ranks m) (z : Nat) : ∀ (w : Nat) s, R.St s →
    total isZero s.rename = z → weight (R.rD · + 1) s.worklist = w →
    ∃ fuel, Post (passes.renameLoop m fuel s) R.St := by
  induction z using Nat.strongRecOn with
  | _ z ihz =>
    intro w
    induction w using Nat.strongRecOn with
    | _ w ihw =>
      intro s ok hz hw
      have ht := renameTurn_ends R s ok
      cases hr : renameTurn m s with
      | error e =>
        refine ⟨1, ?_⟩
        rw [renameLoop_succ, hr]
        exact ⟨fun h => ht.1 (hr.trans (by simpa [bind, Except.bind] using h)),
          fun _ h => by simp [bind, Except.bind] at h⟩
      | ok a =>
        obtain ⟨b, s'⟩ := a
        obtain ⟨h1, h2⟩ := ht.2 _ hr
        cases b with
        | true =>
          refine ⟨1, ?_⟩
          rw [renameLoop_succ, hr]
          exact post_pure h1
        | false =>
          have : ∃ fuel, Post (passes.renameLoop m fuel s') R.St := by
            rcases h2 with h2 | h2 | ⟨h2, h3⟩
            · cases h2
            · exact ihz _ (by omega) _ s' h1 rfl rfl
            · by_cases h4 : total isZero s'.rename = z
              · exact ihw _ (by omega) s' h1 h4 rfl
              · exact ihz _ (by omega) _ s' h1 rfl rfl
          obtain ⟨fuel, h3⟩ := this
          refine ⟨fuel + 1, ?_⟩
          rw [renameLoop_succ, hr]
          exact h3

/-! ### The fixup -/

/-- What is left to do in a pass: the sum over all blocks. -/
def Ranks.left (R : Ranks m) (r : Array Int) : Nat := total R.val r

theorem fixupPass_ends (R : Ranks m) : ∀ (ds : List Int) (r : Array Int) (b : Bool), R.Ok r →
    Post (ds.foldlM (init := (r, b)) fun (rename, resolved) bb => do
      let obb ← aget rename bb
      if obb < 0 && obb != typeminInt then
        let nsucc ← aget rename (-obb)
        let nsucc ← if nsucc == typeminInt then pure (-(← aget m.mergeInto (-obb))) else pure nsucc
        return (← aset rename bb nsucc, false)
      return (rename, resolved)) fun (r', b') =>
      R.Ok r' ∧ R.left r' ≤ R.left r ∧ (b' = b ∨ R.left r' < R.left r)
  | [], r, b, ok => post_pure ⟨ok, Nat.le_refl _, .inl rfl⟩
  | d :: ds, r, b, ok => by
    rw [List.foldlM_cons]
    refine post_bind (Q := fun (r', b') =>
      R.Ok r' ∧ R.left r' ≤ R.left r ∧ (b' = b ∨ R.left r' < R.left r)) ?_ fun ⟨r1, b1⟩ _ h1 => ?_
    · refine post_bind (post_aget _ _) fun obb h1 _ => post_ite (fun h2 => ?_)
        fun _ => post_pure ⟨ok, Nat.le_refl _, .inl rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h2
      have hv : R.val obb = R.far (-obb) + 1 := by unfold Ranks.val; rw [ite_eq_left h2]
      have go : ∀ v r1, aset r d v = .ok r1 → R.val v ≤ R.far (-obb) →
          R.Ok r1 ∧ R.left r1 ≤ R.left r ∧ (false = b ∨ R.left r1 < R.left r) := by
        intro v r1 h3 h4
        have h5 := total_aset R.val h3 h1
        have h6 := ok.val d obb h1
        refine ⟨ok.set h3 (by omega), ?_, .inr ?_⟩ <;> unfold Ranks.left <;> omega
      refine post_bind (post_aget _ _) fun v h3 _ => post_ite (fun h4 => ?_) fun h4 => ?_
      · refine post_bind (post_aget _ _) fun z h5 _ => ?_
        have hz : R.val (-z) ≤ R.far (-obb) := by
          by_cases h0 : z = 0
          · subst h0; rw [R.val_nonneg (by decide)]; omega
          · have h6 := R.inv _ _ h5 h0
            have h7 := R.hM _ _ (nxtM_eq.2 ⟨h6, by omega⟩)
            have h8 : m.dropped.contains z = false := by
              cases h9 : m.dropped.contains z with
              | false => rfl
              | true => have := R.drop z h9 _ h6; omega
            have h9 := R.val_le (t := z)
            have h10 : R.far z = m.mergedSucc.size - R.rM z := by
              unfold Ranks.far; rw [h8]; rfl
            have := R.hMn z
            rw [h10] at h9
            unfold Ranks.far
            split <;> omega
        exact post_bind (post_pure (P := fun a => a = -z) rfl) fun a _ ha => by
          subst ha
          exact post_bind (post_aset _ _ _) fun r1 h6 _ => post_pure (go _ _ h6 hz)
      · exact post_bind (post_pure (P := fun a => a = v) rfl) fun a _ ha => by
          subst ha
          exact post_bind (post_aset _ _ _) fun r1 h6 _ => post_pure (go _ _ h6 (ok.val _ _ h3))
    · refine post_mono (fixupPass_ends R ds r1 b1 h1.1) fun ⟨r2, b2⟩ h2 => ?_
      obtain ⟨-, h3, h4⟩ := h1
      obtain ⟨h5, h6, h7⟩ := h2
      dsimp only at h3 h4 h5 h6 h7 ⊢
      refine ⟨h5, by omega, ?_⟩
      rcases h7 with rfl | h7
      · rcases h4 with rfl | h4
        · exact .inl rfl
        · exact .inr (by omega)
      · exact .inr (by omega)

theorem fixupLoop_ends (R : Ranks m) (ds : List Int) : ∀ (n : Nat) (r : Array Int), R.Ok r →
    R.left r ≤ n → NB (fixupLoop m.mergeInto ds (n + 1) r) := by
  intro n
  induction n with
  | zero =>
    intro r ok h
    unfold fixupLoop
    refine (post_bind (P := fun _ => True) (fixupPass_ends R ds r true ok) fun ⟨r1, b1⟩ _ h1 =>
      post_ite (fun _ => post_pure trivial) fun h2 => ?_).1
    rcases h1.2.2 with h3 | h3
    · exact absurd h3 h2
    · omega
  | succ n ih =>
    intro r ok h
    unfold fixupLoop
    refine (post_bind (P := fun _ => True) (fixupPass_ends R ds r true ok) fun ⟨r1, b1⟩ _ h1 =>
      post_ite (fun _ => post_pure trivial) fun h2 => ?_).1
    rcases h1.2.2 with h3 | h3
    · exact absurd h3 h2
    · exact post_nb (ih r1 h1.1 (by omega))

/-! ### The result -/

theorem ranks_exist {n : Nat} {k : Int} {m : MergeState} (I : Inv k m.ir m.dropped)
    (M : MapInv n k m) : Nonempty (Ranks m) := by
  obtain ⟨rD, h1, -⟩ := exists_rank (nxt := nxtD m.ir.cfg.blocks m.dropped)
    (n := m.ir.cfg.blocks.size) (fun x => (I.ends x).term) fun x t h =>
      have ⟨_, _, h, _⟩ := nxtD_eq.1 h; aget_exists.1 ⟨_, h⟩
  obtain ⟨rM, h2, h3⟩ := exists_rank (nxt := nxtM m.mergedSucc) (n := m.mergedSucc.size) M.term
    fun x t h => aget_exists.1 ⟨_, (nxtM_eq.1 h).1⟩
  exact ⟨⟨rD, rM, h1, h2, h3, M.size.trans M.blocks.symm, fun d hd => (M.drop d hd).2,
    fun d t h => (M.succ d t h).1, M.inv⟩⟩

/-- `cfg_simplify!` with the proposed fix always gives the blocks their new numbers. -/
theorem numberingEnds_fixed : NumberingEnds .fixed := by
  intro ir m h hm
  obtain ⟨I, M⟩ := mergeBlocks_maps hm h.inv
  obtain ⟨R⟩ := ranks_exist I M
  have st : R.St (renameStart m.ir.cfg.blocks.size) := by
    refine ⟨⟨by simp [renameStart, R.size], fun y v hy => ?_⟩, Int.le_refl _⟩
    obtain rfl := aget_replicate hy
    rw [R.val_nonneg (by decide)]; omega
  obtain ⟨fuel, h1⟩ := renameLoop_ends R _ _ _ st rfl rfl
  exact ⟨fuel, h1.1, fun s hs => ⟨_, fixupLoop_ends R _ _ _ (h1.2 s hs).1 (Nat.le_refl _)⟩⟩

end JuliaLean.Proofs.Compiler.src.ssair.passes
