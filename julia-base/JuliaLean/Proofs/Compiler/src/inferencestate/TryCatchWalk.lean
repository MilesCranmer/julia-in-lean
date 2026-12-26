import JuliaLean.Proofs.Compiler.src.inferencestate.TryCatchBasic

/-!
The invariant of the second loop of `ComputeTryCatch`.

`Inv w P` says what holds when the statements `P` are reached but not visited yet: every visited
statement has handed its state to its successors (`Done`), and every index in `handler_at` of a
reached statement stands for an `:enter` that was visited. The second part is why the state at an
`:enter` is known when a `:leave` or `:pop_exception` needs it, whatever the order of the visits.
-/

namespace JuliaLean.Proofs.Compiler.src.inferencestate

open JuliaLean.Compiler.ssair JuliaLean.Compiler.inferencestate

section
variable (code : Array TCStmt) (bbs : Option (Array TCBlock)) (hs : Array Int)
  (hat₀ : Array (Int × Int))

/-- Statement `x` was reached, and its state is `v`. -/
def Val (w : Walk) (x : Int) (v : Int × Int) : Prop :=
  at? w.reached x = some true ∧ at? w.handlerAt x = some v

/-- The index `i` is 0 or stands for an `:enter` that was reached and is not in `P`. -/
def GoodId (w : Walk) (P : List Int) (i : Int) : Prop :=
  i = 0 ∨ ∃ k, at? hs i = some k ∧ at? w.reached k = some true ∧ k ∉ P

/-- `k` steps of `cur_hand = handler_at[get_enter_idx(handlers[cur_hand])][1]` from `a` to `a'`,
through reached `:enter`s. -/
def LeaveTo (w : Walk) : Nat → Int → Int → Prop
  | 0, a, a' => a' = a
  | k + 1, a, a' => ∃ x v, at? hs a = some x ∧ Val w x v ∧ LeaveTo w k v.1 a'

/-- `:enter` `t` is one of the caught exceptions that the index `i` leads to. -/
inductive InExc (hat : Array (Int × Int)) : Int → Int → Prop
  | here {i t} : at? hs i = some t → InExc hat i t
  | outer {i t k v} : at? hs i = some k → at? hat k = some v → InExc hat v.2 t → InExc hat i t

/-- The stack `h` of handlers that the index `a` leads to. -/
def HandlerChain (hat : Array (Int × Int)) : Int → List Int → Prop
  | a, [] => a = 0
  | a, k :: h => at? hs a = some k ∧ ∃ v, at? hat k = some v ∧ HandlerChain hat v.1 h

/-- The stack `e` of exceptions that the index `b` leads to. -/
def ExcChain (hat : Array (Int × Int)) : Int → List Int → Prop
  | b, [] => b = 0
  | b, k :: e => at? hs b = some k ∧ ∃ v, at? hat k = some v ∧ ExcChain hat v.2 e

/-- The visited statement `x` handed its state `(a, b)` on to its successors. -/
def Done (w : Walk) (x : Int) : Prop :=
  ∀ a b, at? w.handlerAt x = some (a, b) →
    let next (v : Int × Int) : Prop := x + 1 ≤ code.size → ¬ Stops bbs x → Val w (x + 1) v
    match at? code x with
    | some (.goto l) => ∀ t, startOf bbs l = some t → t ≤ code.size → Val w t (a, b)
    | some (.gotoIfNot l) => (∀ t, startOf bbs l = some t → Val w t (a, b)) ∧ next (a, b)
    | some (.enter c) =>
      (∀ t, c ≠ 0 → startOf bbs c = some t → ∃ i, at? hs i = some x ∧ Val w t (a, i)) ∧
      ∃ i, at? hs i = some x ∧ next (i, b)
    | some (.leave args) => ∃ a', LeaveTo hs w (liveTokens code args) a a' ∧ next (a', b)
    | some (.popException t) =>
      ∃ b', next (a, b') ∧ (InExc hs w.handlerAt b t → ∃ v, at? w.handlerAt t = some v ∧ b' = v.2)
    | some (.ret _) => True
    | some .nothing | some .other => next (a, b)
    | none => True

/-- A path leads to `x` with the stacks that `v` stands for. -/
def Witness (w : Walk) (x : Int) (v : Int × Int) : Prop :=
  ∃ h e, Reachable code bbs ⟨x, h, e⟩ ∧ HandlerChain hs w.handlerAt v.1 h ∧
    ExcChain hs w.handlerAt v.2 e

/-- The invariant while `cur` (if any) is being visited and `P` waits. -/
structure Inv (w : Walk) (cur : Option Int) (P : List Int) : Prop where
  sizeH : w.handlerAt.size = code.size
  sizeR : w.reached.size = code.size
  init : ∀ x, at? w.reached x = some false → at? w.handlerAt x = at? hat₀ x
  nodup : (cur.toList ++ P).Nodup
  pending : ∀ x ∈ cur.toList ++ P, at? w.reached x = some true
  done : ∀ x, at? w.reached x = some true → x ∉ cur.toList ++ P → Done code bbs hs w x
  good : ∀ x a b, Val w x (a, b) → GoodId hs w P a ∧ GoodId hs w P b
  wit : ∀ x v, Val w x v → Witness code bbs hs w x v
  first : Val w 1 (0, 0)

/-- `w'` reached more statements than `w` and changed nothing at those of `w`. -/
def Ext (w w' : Walk) : Prop := ∀ x v, Val w x v → Val w' x v

end

section
variable {code : Array TCStmt} {bbs : Option (Array TCBlock)} {hs : Array Int}
  {hat₀ : Array (Int × Int)} {w w' : Walk} {P : List Int} {cur : Option Int}

theorem Ext.refl (w : Walk) : Ext w w := fun _ _ h => h
theorem Ext.trans {w₁ w₂ w₃ : Walk} (h : Ext w₁ w₂) (h' : Ext w₂ w₃) : Ext w₁ w₃ :=
  fun x v hv => h' x v (h x v hv)

theorem Inv.val (I : Inv code bbs hs hat₀ w cur P) {x : Int} (h : at? w.reached x = some true) :
    ∃ a b, Val w x (a, b) := by
  have := at?_range h
  obtain ⟨⟨a, b⟩, hv⟩ := at?_of_range (a := w.handlerAt) (i := x)
    (by rw [I.sizeH, ← I.sizeR]; exact this)
  exact ⟨a, b, h, hv⟩

theorem GoodId.val (I : Inv code bbs hs hat₀ w cur P) {i k : Int} (g : GoodId hs w P i)
    (h : at? hs i = some k) : (∃ v, Val w k v) ∧ k ∉ P := by
  rcases g with rfl | ⟨k', h1, h2, h3⟩
  · have := at?_range h; omega
  · rw [h] at h1; cases h1
    obtain ⟨a, b, hv⟩ := I.val h2
    exact ⟨⟨_, hv⟩, h3⟩

theorem LeaveTo.mono (hx : Ext w w') : ∀ {k a a'}, LeaveTo hs w k a a' → LeaveTo hs w' k a a'
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨x, v, h1, h2, h3⟩ => ⟨x, v, h1, hx _ _ h2, LeaveTo.mono hx h3⟩

theorem HandlerChain.mono (I : Inv code bbs hs hat₀ w cur P) (hx : Ext w w') :
    ∀ {h a}, GoodId hs w P a → HandlerChain hs w.handlerAt a h → HandlerChain hs w'.handlerAt a h
  | [], _, _, hc => hc
  | _ :: _, _, g, ⟨h1, v, h2, h3⟩ => by
    obtain ⟨⟨v', hv'⟩, -⟩ := g.val I h1
    have : v' = v := by have := hv'.2; rw [h2] at this; exact (Option.some.inj this).symm
    subst this
    exact ⟨h1, v', (hx _ _ hv').2, HandlerChain.mono I hx (I.good _ _ _ hv').1 h3⟩

theorem ExcChain.mono (I : Inv code bbs hs hat₀ w cur P) (hx : Ext w w') :
    ∀ {e b}, GoodId hs w P b → ExcChain hs w.handlerAt b e → ExcChain hs w'.handlerAt b e
  | [], _, _, hc => hc
  | _ :: _, _, g, ⟨h1, v, h2, h3⟩ => by
    obtain ⟨⟨v', hv'⟩, -⟩ := g.val I h1
    have : v' = v := by have := hv'.2; rw [h2] at this; exact (Option.some.inj this).symm
    subst this
    exact ⟨h1, v', (hx _ _ hv').2, ExcChain.mono I hx (I.good _ _ _ hv').2 h3⟩

/-- Every exception below a good index was reached, and is the same exception before. -/
theorem InExc.back (I : Inv code bbs hs hat₀ w cur P) (hx : Ext w w') {i t : Int}
    (h : InExc hs w'.handlerAt i t) :
    GoodId hs w P i → InExc hs w.handlerAt i t ∧ ∃ v, Val w t v := by
  induction h with
  | here h1 => intro g; exact ⟨.here h1, (g.val I h1).1⟩
  | @outer _ _ _ v h1 h2 _ ih =>
    intro g
    obtain ⟨⟨v', hv'⟩, -⟩ := g.val I h1
    have : v' = v := by have := (hx _ _ hv').2; rw [h2] at this; exact (Option.some.inj this).symm
    subst this
    obtain ⟨h4, h5⟩ := ih (I.good _ _ _ hv').2
    exact ⟨.outer h1 hv'.2 h4, h5⟩

theorem Done.mono (I : Inv code bbs hs hat₀ w cur P) (hx : Ext w w') {x : Int}
    (hr : at? w.reached x = some true) (h : Done code bbs hs w x) : Done code bbs hs w' x := by
  intro a b hab
  obtain ⟨a₀, b₀, hv⟩ := I.val hr
  have he := (hx _ _ hv).2
  rw [hab] at he; cases he
  have h := h a b hv.2
  dsimp only at h ⊢
  split at h
  · exact fun t h1 h2 => hx _ _ (h t h1 h2)
  · exact ⟨fun t h1 => hx _ _ (h.1 t h1), fun h1 h2 => hx _ _ (h.2 h1 h2)⟩
  · obtain ⟨h1, i, h2, h3⟩ := h
    exact ⟨fun t hc ht => let ⟨i, h4, h5⟩ := h1 t hc ht; ⟨i, h4, hx _ _ h5⟩,
      i, h2, fun h4 h5 => hx _ _ (h3 h4 h5)⟩
  · obtain ⟨a', h1, h2⟩ := h
    exact ⟨a', h1.mono hx, fun h3 h4 => hx _ _ (h2 h3 h4)⟩
  · obtain ⟨b', h1, h2⟩ := h
    refine ⟨b', fun h3 h4 => hx _ _ (h1 h3 h4), fun h3 => ?_⟩
    obtain ⟨h5, v', h6⟩ := h3.back I hx (I.good _ _ _ hv).2
    obtain ⟨v, h7, h8⟩ := h2 h5
    exact ⟨v, (hx _ _ ⟨h6.1, h7⟩).2, h8⟩
  · trivial
  · exact fun h1 h2 => hx _ _ (h h1 h2)
  · exact fun h1 h2 => hx _ _ (h h1 h2)
  · trivial

theorem Witness.mono (I : Inv code bbs hs hat₀ w cur P) (hx : Ext w w') {x : Int} {v : Int × Int}
    (g1 : GoodId hs w P v.1) (g2 : GoodId hs w P v.2) (h : Witness code bbs hs w x v) :
    Witness code bbs hs w' x v := by
  obtain ⟨h, e, h1, h2, h3⟩ := h
  exact ⟨h, e, h1, h2.mono I hx g1, h3.mono I hx g2⟩

/-- Reaching a new statement `l` with the state `v` keeps the invariant; `l` now waits. -/
theorem Inv.mark (I : Inv code bbs hs hat₀ w cur P) {l : Int} {v : Int × Int}
    (hl : at? w.reached l = some false) (g1 : GoodId hs w P v.1) (g2 : GoodId hs w P v.2)
    (hw : Witness code bbs hs w l v) :
    ∃ hat' r', aset w.handlerAt l v = .ok hat' ∧ aset w.reached l true = .ok r' ∧
      (∀ x, x ≠ l → at? r' x = at? w.reached x) ∧
      ∀ ip, Inv code bbs hs hat₀ ⟨hat', r', ip⟩ cur (l :: P) ∧ Ext w ⟨hat', r', ip⟩ ∧
        Val ⟨hat', r', ip⟩ l v := by
  have hrange := at?_range hl
  obtain ⟨y, hy⟩ := at?_of_range (a := w.handlerAt) (i := l)
    (by rw [I.sizeH, ← I.sizeR]; exact hrange)
  obtain ⟨hat', e1, z1, a1, -⟩ := aset_some v hy
  obtain ⟨r', e2, z2, a2, -⟩ := aset_some true hl
  refine ⟨hat', r', e1, e2, fun x hx => by rw [a2, ite_eq_right hx], fun ip => ?_⟩
  have hx : Ext w ⟨hat', r', ip⟩ := by
    intro x v' hv'
    have : x ≠ l := by rintro rfl; have := hv'.1; rw [hl] at this; cases this
    exact ⟨by rw [a2, ite_eq_right this]; exact hv'.1, by rw [a1, ite_eq_right this]; exact hv'.2⟩
  have hvl : Val ⟨hat', r', ip⟩ l v :=
    ⟨by rw [a2, ite_eq_left rfl], by rw [a1, ite_eq_left rfl]⟩
  have hnp : ∀ x, at? w.reached x = some true → x ≠ l := by
    rintro x h rfl; rw [hl] at h; cases h
  have good' : ∀ i, GoodId hs w P i → GoodId hs ⟨hat', r', ip⟩ (l :: P) i := by
    rintro i (h | ⟨k, h1, h2, h3⟩)
    · exact .inl h
    · refine .inr ⟨k, h1, by rw [a2, ite_eq_right (hnp k h2)]; exact h2, ?_⟩
      simp only [List.mem_cons, not_or]; exact ⟨hnp k h2, h3⟩
  have old : ∀ x v', Val ⟨hat', r', ip⟩ x v' → x ≠ l → Val w x v' := by
    intro x v' hv' hne
    have h1 := hv'.1; have h2 := hv'.2
    rw [a2, ite_eq_right hne] at h1; rw [a1, ite_eq_right hne] at h2
    exact ⟨h1, h2⟩
  have hlP : l ∉ cur.toList ++ P := fun h => hnp l (I.pending l h) rfl
  refine ⟨⟨z1.trans I.sizeH, z2.trans I.sizeR, ?_, ?_, ?_, ?_, ?_, ?_, hx _ _ I.first⟩, hx, hvl⟩
  · intro x hxf
    have : x ≠ l := by rintro rfl; rw [a2, ite_eq_left rfl] at hxf; cases hxf
    rw [a2, ite_eq_right this] at hxf
    rw [a1, ite_eq_right this]; exact I.init x hxf
  · have h := I.nodup
    cases cur with
    | none => exact List.nodup_cons.mpr ⟨hlP, h⟩
    | some c =>
      simp only [Option.toList, List.singleton_append, List.nodup_cons, List.mem_cons, not_or]
        at h hlP ⊢
      exact ⟨⟨fun h => hlP.1 h.symm, h.1⟩, hlP.2, h.2⟩
  · intro x hxm
    simp only [List.mem_append, List.mem_cons] at hxm
    by_cases h : x = l
    · subst h; exact hvl.1
    · rw [a2, ite_eq_right h]
      refine I.pending x (List.mem_append.mpr ?_)
      rcases hxm with h1 | h1 | h1
      · exact .inl h1
      · exact (h h1).elim
      · exact .inr h1
  · intro x hxr hxn
    simp only [List.mem_append, List.mem_cons, not_or] at hxn
    rw [a2, ite_eq_right hxn.2.1] at hxr
    exact (I.done x hxr (by simp only [List.mem_append, not_or]; exact ⟨hxn.1, hxn.2.2⟩)).mono I hx hxr
  · intro x a b hv'
    by_cases h : x = l
    · subst h
      have := hv'.2; rw [hvl.2] at this; cases this
      exact ⟨good' _ g1, good' _ g2⟩
    · have := I.good x a b (old _ _ hv' h)
      exact ⟨good' _ this.1, good' _ this.2⟩
  · intro x v' hv'
    by_cases h : x = l
    · subst h
      have := hv'.2; rw [hvl.2] at this; cases this
      exact hw.mono I hx g1 g2
    · have ho := old _ _ hv' h
      have hg := I.good x v'.1 v'.2 ho
      exact (I.wit _ _ ho).mono I hx hg.1 hg.2

/-- Start the visit of `pc`. -/
theorem Inv.enter {pc : Int} (I : Inv code bbs hs hat₀ w none (pc :: P)) :
    Inv code bbs hs hat₀ w (some pc) P :=
  ⟨I.sizeH, I.sizeR, I.init, I.nodup, I.pending, I.done, fun x a b h => by
    have weak : ∀ i, GoodId hs w (pc :: P) i → GoodId hs w P i := by
      rintro i (h | ⟨k, h1, h2, h3⟩)
      · exact .inl h
      · exact .inr ⟨k, h1, h2, fun h => h3 (List.mem_cons_of_mem _ h)⟩
    have := I.good x a b h
    exact ⟨weak _ this.1, weak _ this.2⟩, I.wit, I.first⟩

/-- End the visit of `pc`. -/
theorem Inv.leave {pc : Int} (I : Inv code bbs hs hat₀ w (some pc) P)
    (hd : Done code bbs hs w pc) : Inv code bbs hs hat₀ w none P := by
  have h := I.nodup
  simp only [Option.toList, List.singleton_append, List.nodup_cons] at h
  refine ⟨I.sizeH, I.sizeR, I.init, h.2, fun x hx => I.pending x (List.mem_append_right _ hx),
    fun x hr hn => ?_, I.good, I.wit, I.first⟩
  by_cases hp : x = pc
  · exact hp ▸ hd
  · refine I.done x hr ?_
    simp only [Option.toList, List.singleton_append, List.mem_cons, not_or]
    exact ⟨hp, hn⟩

/-- The handler and exception that an index stands for, from two chains with the same head. -/
theorem head_inj (hinj : ∀ i j k, at? hs i = some k → at? hs j = some k → i = j)
    {hat : Array (Int × Int)} {a a' : Int} {h h' : List Int} (c : HandlerChain hs hat a h)
    (c' : HandlerChain hs hat a' h') (hh : h.head? = h'.head?) : a = a' := by
  cases h <;> cases h' <;> simp only [List.head?] at hh
  · exact (show a = 0 from c).trans (show a' = 0 from c').symm
  · cases hh
  · cases hh
  · cases hh; exact hinj _ _ _ c.1 c'.1

theorem head_inj' (hinj : ∀ i j k, at? hs i = some k → at? hs j = some k → i = j)
    {hat : Array (Int × Int)} {a a' : Int} {h h' : List Int} (c : ExcChain hs hat a h)
    (c' : ExcChain hs hat a' h') (hh : h.head? = h'.head?) : a = a' := by
  cases h <;> cases h' <;> simp only [List.head?] at hh
  · exact (show a = 0 from c).trans (show a' = 0 from c').symm
  · cases hh
  · cases hh
  · cases hh; exact hinj _ _ _ c.1 c'.1

/-- Two witnesses for one statement of well-formed code stand for the same state. -/
theorem Witness.unique (hinj : ∀ i j k, at? hs i = some k → at? hs j = some k → i = j)
    (wf : WellFormed code bbs) {x : Int} {v v' : Int × Int} (h : Witness code bbs hs w x v)
    (h' : Witness code bbs hs w x v') : v = v' := by
  obtain ⟨h1, e1, r1, c1, d1⟩ := h
  obtain ⟨h2, e2, r2, c2, d2⟩ := h'
  have := wf.agree _ _ _ _ _ r1 r2
  exact Prod.ext (head_inj hinj c1 c2 this.1) (head_inj' hinj d1 d2 this.2)

/-! ### `:leave` -/

theorem countLeave_spec (args : List (Option Int)) :
    match countLeave code args with
    | .ok k => k = liveTokens code args
    | .error s => s ≠ "outOfBudget" ∧
        ¬ ∀ t, some t ∈ args → at? code t = some .nothing ∨ ∃ c, at? code t = some (.enter c) := by
  induction args with
  | nil => rfl
  | cons a args ih =>
    have weak : (¬ ∀ t, some t ∈ args → at? code t = some .nothing ∨ ∃ c, at? code t = some (.enter c)) →
        ¬ ∀ t, some t ∈ a :: args → at? code t = some .nothing ∨ ∃ c, at? code t = some (.enter c) :=
      fun h h' => h fun t ht => h' t (List.mem_cons_of_mem _ ht)
    cases a with
    | none =>
      simp only [countLeave]
      split at ih
      · rename_i k h; simpa [liveTokens, isLiveToken] using ih
      · rename_i s h; exact ⟨ih.1, weak ih.2⟩
    | some t =>
      simp only [countLeave]
      cases ht : at? code t with
      | none =>
        rw [aget_none ht]
        exact ⟨by decide, fun h => by
          rcases h t (List.mem_cons_self ..) with h | ⟨c, h⟩ <;> rw [ht] at h <;> cases h⟩
      | some st =>
        rw [aget_some ht]
        cases st with
        | nothing =>
          simp only [bind, Except.bind]
          split at ih
          · rename_i k h; simpa [liveTokens, isLiveToken, ht] using ih
          · rename_i s h; exact ⟨ih.1, weak ih.2⟩
        | enter c =>
          simp only [bind, Except.bind]
          split at ih
          · rename_i k h
            rw [h]; show k + 1 = _
            simp [liveTokens, isLiveToken, ht, ih]
          · rename_i s h; rw [h]; exact ⟨ih.1, weak ih.2⟩
        | _ =>
          exact ⟨by decide, fun h => by
            rcases h t (List.mem_cons_self ..) with h | ⟨c, h⟩ <;> rw [ht] at h <;> cases h⟩

theorem leaveHandlers_spec (I : Inv code bbs hs hat₀ w cur P) :
    ∀ (k : Nat) (a : Int), GoodId hs w P a →
      match leaveHandlers hs w.handlerAt k a with
      | .ok a' => LeaveTo hs w k a a' ∧ GoodId hs w P a' ∧
          ∀ h, HandlerChain hs w.handlerAt a h → k ≤ h.length ∧ HandlerChain hs w.handlerAt a' (h.drop k)
      | .error s => s ≠ "outOfBudget" ∧ ∀ h, HandlerChain hs w.handlerAt a h → ¬ k ≤ h.length
  | 0, a, g => ⟨rfl, g, fun h hc => ⟨Nat.zero_le _, hc⟩⟩
  | k + 1, a, g => by
    simp only [leaveHandlers]
    cases ha : at? hs a with
    | none =>
      rw [aget_none ha]
      refine ⟨by decide, fun h hc hk => ?_⟩
      cases h with
      | nil => simp at hk
      | cons x h => rw [hc.1] at ha; cases ha
    | some x =>
      obtain ⟨⟨v, hv⟩, -⟩ := g.val I ha
      rw [aget_some ha]
      simp only [bind, Except.bind, aget_some hv.2]
      have ih := leaveHandlers_spec I k v.1 (I.good _ _ _ hv).1
      have hc' : ∀ h, HandlerChain hs w.handlerAt a h →
          ∃ h', h = x :: h' ∧ HandlerChain hs w.handlerAt v.1 h' := by
        intro h hc
        cases h with
        | nil => have := at?_range ha; have : a = 0 := hc; omega
        | cons y h =>
          obtain ⟨h1, v', h2, h3⟩ := hc
          rw [ha] at h1; cases h1; rw [hv.2] at h2; cases h2
          exact ⟨h, rfl, h3⟩
      split at ih
      · rename_i a' h
        refine ⟨⟨x, v, ha, hv, ih.1⟩, ih.2.1, fun h hc => ?_⟩
        obtain ⟨h', rfl, h3⟩ := hc' h hc
        have := ih.2.2 h' h3
        exact ⟨by simpa using this.1, this.2⟩
      · rename_i s h
        refine ⟨ih.1, fun h hc hk => ?_⟩
        obtain ⟨h', rfl, h3⟩ := hc' h hc
        exact ih.2 h' h3 (by simpa using hk)

end

end JuliaLean.Proofs.Compiler.src.inferencestate
