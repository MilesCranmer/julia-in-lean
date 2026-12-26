import JuliaLean.JuliaLowering.src.scope_analysis.WellFormed

/-!
Soundness of the def-use analysis for code without loops, labels and `break`.

The proof follows one variable `v` with one assignment. `v` is alive when it is in `unused` or
`live`. Two facts carry it:

* `exec_within`: a form only does what is written in it. So after the assignment of `v` nothing
  assigns or declares `v` again;
* `visit_ok`: while `v` is not in `live`, a read or a capture on any path kills `v` for good.
-/

namespace JuliaLean.Proofs.JuliaLowering.src.binding_analysis

open JuliaLean.JuliaLowering.scope

/-! ### Lists of forms -/

theorem head_mk (h : H) (a : Attr) (cs : List Syn) : (Syn.mk h a cs).head = h := rfl
theorem children_mk (h : H) (a : Attr) (cs : List Syn) : (Syn.mk h a cs).children = cs := rfl

theorem assignsL_append (a b : List Syn) : assignsL (a ++ b) = assignsL a ++ assignsL b := by
  induction a with
  | nil => rfl
  | cons e es ih => simp [assignsL, ih]
theorem startsL_append (a b : List Syn) : startsL (a ++ b) = startsL a ++ startsL b := by
  induction a with
  | nil => rfl
  | cons e es ih => simp [startsL, ih]
theorem fnamesL_append (a b : List Syn) : fnamesL (a ++ b) = fnamesL a ++ fnamesL b := by
  induction a with
  | nil => rfl
  | cons e es ih => simp [fnamesL, ih]
theorem mem_wfL {ok c} {cs : List Syn} : wfL ok c cs = true ↔ ∀ e ∈ cs, wfE ok c e = true := by
  induction cs with
  | nil => simp [wfL]
  | cons e es ih => simp [wfL, ih]
theorem mem_assignsL {w : Nat} {cs : List Syn} : w ∈ assignsL cs ↔ ∃ e ∈ cs, w ∈ assignsE e := by
  induction cs with
  | nil => simp [assignsL]
  | cons e es ih => simp [assignsL, ih]
theorem mem_startsL {w : Nat} {cs : List Syn} : w ∈ startsL cs ↔ ∃ e ∈ cs, w ∈ startsE e := by
  induction cs with
  | nil => simp [startsL]
  | cons e es ih => simp [startsL, ih]

variable {c : List Nat}

theorem ordered_cons {e : Syn} {es : List Syn} : ordered c (e :: es) = true ↔
    (∀ w ∈ assignsE e, w ∈ c → w ∉ startsL es) ∧ ordered c es = true := by
  simp [ordered, Decidable.imp_iff_not_or]

theorem ordered_append (a b : List Syn) : ordered c (a ++ b) = true ↔
    ordered c a = true ∧ ordered c b = true ∧ ∀ w ∈ assignsL a, w ∈ c → w ∉ startsL b := by
  induction a with
  | nil => simp [ordered, assignsL]
  | cons e es ih =>
    simp only [List.cons_append, ordered_cons, ih, startsL_append, List.mem_append, assignsL]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨fun x hx hc h => h1 x hx hc (.inl h), h2⟩, h3, fun w hw hc h => by
        rcases hw with hw | hw
        · exact h1 w hw hc (.inr h)
        · exact h4 w hw hc h⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨fun x hx hc h => h.elim (h1 x hx hc) (h4 x (.inl hx) hc), h2, h3,
        fun w hw => h4 w (.inr hw)⟩

/-- What a list of forms must satisfy, for one variable `v`. -/
structure Fit (o : H → Bool) (c : List Nat) (v : Nat) (cs : List Syn) : Prop where
  wf : ∀ e ∈ cs, wfE o c e = true
  ord : ordered c cs = true
  one : ((assignsL cs).filter (· = v)).length ≤ 1
  fn : v ∉ fnamesL cs

variable {o : H → Bool} {v : Nat}

theorem Fit.tail {e : Syn} {es : List Syn} (h : Fit o c v (e :: es)) : Fit o c v es where
  wf := fun x hx => h.wf x (List.mem_cons_of_mem _ hx)
  ord := (ordered_cons.1 h.ord).2
  one := by have := h.one; simp [assignsL, List.filter_append] at this; omega
  fn := fun hf => h.fn (by simp [fnamesL, hf])

theorem not_mem_of_filter {l : List Nat} (h : (l.filter (· = v)).length = 0) : v ∉ l := by
  intro hv
  have : v ∈ l.filter (· = v) := by simp [hv]
  rw [List.length_eq_zero_iff.1 h] at this
  exact absurd this (by simp)

theorem pos_of_mem {l : List Nat} (h : v ∈ l) : 1 ≤ (l.filter (· = v)).length := by
  apply Nat.one_le_iff_ne_zero.2
  intro h0; exact not_mem_of_filter h0 h

/-- After a form that assigns `v`, the next ones do not assign or declare it. -/
theorem Fit.sep {e : Syn} {es : List Syn} (h : Fit o c v (e :: es)) (hc : v ∈ c)
    (hv : v ∈ assignsE e) : v ∉ assignsL es ∧ v ∉ startsL es := by
  refine ⟨fun h' => ?_, (ordered_cons.1 h.ord).1 v hv hc⟩
  have h1 := h.one
  have h2 := pos_of_mem hv
  have h3 := pos_of_mem h'
  simp only [assignsL, List.filter_append, List.length_append] at h1
  omega

/-- One form is a list of one. -/
theorem Fit.head {e : Syn} {es : List Syn} (h : Fit o c v (e :: es)) : Fit o c v [e] where
  wf := fun x hx => h.wf x (by simp at hx; simp [hx])
  ord := by simp [ordered, startsL]
  one := by have := h.one; simp [assignsL, List.filter_append] at this ⊢; omega
  fn := fun hf => h.fn (by simp [fnamesL] at hf; simp [fnamesL, hf])

theorem Fit.children {k : H} {a : Attr} {cs : List Syn} (h : Fit o c v [.mk k a cs]) (hl : k ≠ .lambda) :
    Fit o c v cs := by
  have hw := h.wf _ (List.mem_singleton_self _)
  simp only [wfE, hl, decide_false, Bool.false_or, Bool.and_eq_true] at hw
  refine ⟨mem_wfL.1 hw.2.2, hw.2.1, ?_, fun hf => h.fn ?_⟩
  · have := h.one; simp [assignsL, assignsE, hl, List.filter_append] at this; omega
  · simp [fnamesL, fnamesE, hl, hf]

theorem Fit.mem {e : Syn} {cs : List Syn} (h : Fit o c v cs) (he : e ∈ cs) : Fit o c v [e] := by
  induction cs with
  | nil => simp at he
  | cons x xs ih =>
    rcases List.mem_cons.1 he with rfl | he
    · exact h.head
    · exact ih h.tail he

theorem flatten_cons {k : H} {n : Nat} {e : Syn} {es ts : List Syn}
    (h : flattenEx k (n + 1) (e :: es) = some ts) :
    ∃ xs ys, (if e.head = k then flattenEx k n e.children else some [e]) = some xs ∧
      flattenEx k n es = some ys ∧ ts = xs ++ ys := by
  by_cases he : e.head = k <;> simp [flattenEx, he, Option.bind_eq_some_iff] at h ⊢
  · obtain ⟨xs, hx, ys, hy, h⟩ := h
    exact ⟨xs, hx, ys, hy, h.symm⟩
  · obtain ⟨ys, hy, h⟩ := h
    exact ⟨ys, hy, h.symm⟩

/-- Flattening `&&` keeps what the terms do. -/
theorem flatten_fit {k : H} (hk : k = .and ∨ k = .or) : ∀ (n : Nat) {cs ts : List Syn},
    flattenEx k n cs = some ts → Fit o c v cs →
    Fit o c v ts ∧ assignsL ts = assignsL cs ∧ startsL ts = startsL cs ∧ fnamesL ts = fnamesL cs := by
  intro n
  induction n with
  | zero => intro cs ts h; simp [flattenEx] at h
  | succ n ih =>
    intro cs ts h hf
    cases cs with
    | nil => simp [flattenEx] at h; subst h; exact ⟨hf, rfl, rfl, rfl⟩
    | cons e es =>
      obtain ⟨xs, ys, hx, hy, rfl⟩ := flatten_cons h
      obtain ⟨f2, a2, s2, n2⟩ := ih hy hf.tail
      have key : Fit o c v xs ∧ assignsL xs = assignsE e ∧ startsL xs = startsE e ∧
          fnamesL xs = fnamesE e := by
        split at hx
        · rename_i he
          obtain ⟨h', a, cs'⟩ := e
          simp only [Syn.head] at he
          subst he
          have hne : h' ≠ .lambda := by rcases hk with rfl | rfl <;> simp
          obtain ⟨g1, g2, g3, g4⟩ := ih hx (hf.head.children hne)
          rcases hk with rfl | rfl <;> simp [assignsE, startsE, fnamesE, g1, g2, g3, g4, Syn.children]
        · simp at hx; subst hx
          exact ⟨hf.head, by simp [assignsL], by simp [startsL], by simp [fnamesL]⟩
      obtain ⟨f1, a1, s1, n1⟩ := key
      refine ⟨⟨?_, (ordered_append _ _).2 ⟨f1.ord, f2.ord, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
      · intro x hx; exact (List.mem_append.1 hx).elim (f1.wf x) (f2.wf x)
      · rw [a1, s2]; exact (ordered_cons.1 hf.ord).1
      · rw [assignsL_append, a1, a2]; exact hf.one
      · rw [fnamesL_append, n1, n2]; exact hf.fn
      · rw [assignsL_append, a1, a2]; rfl
      · rw [startsL_append, s1, s2]; rfl
      · rw [fnamesL_append, n1, n2]; rfl

/-- Enough fuel always gives the same terms. -/
theorem flatten_det {k : H} : ∀ (n m : Nat) {cs ts us : List Syn},
    flattenEx k n cs = some ts → flattenEx k m cs = some us → ts = us := by
  intro n
  induction n with
  | zero => intro m cs ts us h; simp [flattenEx] at h
  | succ n ih =>
    intro m cs ts us h h'
    cases m with
    | zero => simp [flattenEx] at h'
    | succ m =>
      cases cs with
      | nil => simp [flattenEx] at h h'; rw [h, h']
      | cons e es =>
        obtain ⟨xs, ys, hx, hy, rfl⟩ := flatten_cons h
        obtain ⟨xs', ys', hx', hy', rfl⟩ := flatten_cons h'
        have e2 := ih m hy hy'
        have e1 : xs = xs' := by
          split at hx
          · rename_i he; rw [ite_eq_left he] at hx'; exact ih m hx hx'
          · rename_i he; rw [ite_eq_right he] at hx'; simp at hx hx'; rw [← hx, ← hx']
        rw [e1, e2]

/-! ### Paths -/

/-- Some of the forms ran, in this order. -/
inductive Sub (f : Syn → List Bool → Option Path) : List Syn → List Ev → Prop
  | nil {cs} : Sub f cs []
  | skip {e es evs} : Sub f es evs → Sub f (e :: es) evs
  | take {e es ch p evs} : f e ch = some p → Sub f es evs → Sub f (e :: es) (p.1 ++ evs)

section
variable {f : Syn → List Bool → Option Path}

theorem seqE_cases {e : Syn} {es : List Syn} {ch p} (h : seqE f (e :: es) ch = some p) :
    (f e ch = some p ∧ p.2.1 ≠ .normal) ∨ ∃ ev ch' q, f e ch = some (ev, .normal, ch') ∧
      seqE f es ch' = some q ∧ p.1 = ev ++ q.1 ∧ p.2.1 = q.2.1 := by
  simp only [seqE] at h
  split at h
  · simp at h
  · rename_i ev ch' he
    split at h
    · simp at h
    · rename_i ev' x ch'' hes
      simp at h; subst h
      exact .inr ⟨ev, ch', _, he, hes, rfl, rfl⟩
  · rename_i r hn hr
    simp at h; subst h
    refine .inl ⟨hr, fun hx => ?_⟩
    obtain ⟨a, b, c⟩ := r
    simp at hx; subst hx
    exact hn _ _ rfl

theorem termsE_cases {e : Syn} {es : List Syn} {ch p} (h : termsE f (e :: es) ch = some p) :
    (∃ q, f e ch = some q ∧ p.1 = q.1 ∧ p.2.1 = q.2.1) ∨
      ∃ ev ch' ch'' q, f e ch = some (ev, .normal, ch') ∧
      termsE f es ch'' = some q ∧ p.1 = ev ++ q.1 ∧ p.2.1 = q.2.1 := by
  simp only [termsE] at h
  split at h
  · simp at h
  · rename_i ev ch' he
    split at h
    · simp at h; subst h; exact .inl ⟨_, he, rfl, rfl⟩
    · simp at h; subst h; exact .inl ⟨_, he, rfl, rfl⟩
    · split at h
      · simp at h
      · rename_i hes
        simp at h; subst h
        exact .inr ⟨ev, _, _, _, he, hes, rfl, rfl⟩
    · simp at h
  · rename_i hr
    simp at h; subst h
    exact .inl ⟨_, hr, rfl, rfl⟩

theorem thenE_cases {r : Option Path} {k : List Bool → Option Path} {p} (h : thenE r k = some p) :
    (r = some p ∧ p.2.1 ≠ .normal) ∨ ∃ ev ch' q, r = some (ev, .normal, ch') ∧
      k ch' = some q ∧ p.1 = ev ++ q.1 ∧ p.2.1 = q.2.1 := by
  unfold thenE at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i hk
      simp at h; subst h
      exact .inr ⟨_, _, _, rfl, hk, rfl, rfl⟩
  · rename_i r hn
    simp at h; subst h
    refine .inl ⟨rfl, fun hx => ?_⟩
    obtain ⟨a, b, c⟩ := r
    simp at hx; subst hx
    exact hn _ _ rfl

theorem seqE_sub {cs : List Syn} : ∀ {ch p}, seqE f cs ch = some p → Sub f cs p.1 := by
  induction cs with
  | nil => intro ch p h; simp [seqE] at h; subst h; exact .nil
  | cons e es ih =>
    intro ch p h
    rcases seqE_cases h with ⟨h, -⟩ | ⟨ev, ch', q, h1, h2, h3, -⟩
    · simpa using Sub.take h .nil
    · rw [h3]; exact Sub.take (p := (ev, .normal, ch')) h1 (ih h2)

theorem Sub.single {cs : List Syn} {e : Syn} {ch p} (he : e ∈ cs) (hp : f e ch = some p) :
    Sub f cs p.1 := by
  induction cs with
  | nil => simp at he
  | cons x xs ih =>
    rcases List.mem_cons.1 he with rfl | he
    · simpa using Sub.take hp .nil
    · exact .skip (ih he)

theorem termsE_sub {cs : List Syn} : ∀ {ch p}, termsE f cs ch = some p → Sub f cs p.1 := by
  induction cs with
  | nil => intro ch p h; simp [termsE] at h; subst h; exact .nil
  | cons e es ih =>
    intro ch p h
    rcases termsE_cases h with ⟨q, h, h', -⟩ | ⟨ev, ch', ch'', q, h1, h2, h3, -⟩
    · rw [h']; simpa using Sub.take h .nil
    · rw [h3]; exact Sub.take (p := (ev, .normal, ch')) h1 (ih h2)
end

/-- How control leaves a form of the fragment. -/
def Leaves (x : Exit) : Prop := x = .normal ∨ x = .ret ∨ x = .thr

theorem seqE_leaves {f : Syn → List Bool → Option Path} {cs : List Syn}
    (hf : ∀ e ∈ cs, ∀ ch p, f e ch = some p → Leaves p.2.1) :
    ∀ {ch p}, seqE f cs ch = some p → Leaves p.2.1 := by
  induction cs with
  | nil => intro ch p h; simp [seqE] at h; subst h; exact .inl rfl
  | cons e es ih =>
    intro ch p h
    rcases seqE_cases h with ⟨h, -⟩ | ⟨ev, ch', q, h1, h2, -, h3⟩
    · exact hf e (by simp) _ _ h
    · rw [h3]; exact ih (fun e he => hf e (by simp [he])) h2

theorem termsE_leaves {f : Syn → List Bool → Option Path} {cs : List Syn}
    (hf : ∀ e ∈ cs, ∀ ch p, f e ch = some p → Leaves p.2.1) :
    ∀ {ch p}, termsE f cs ch = some p → Leaves p.2.1 := by
  induction cs with
  | nil => intro ch p h; simp [termsE] at h; subst h; exact .inl rfl
  | cons e es ih =>
    intro ch p h
    rcases termsE_cases h with ⟨q, h, -, h'⟩ | ⟨ev, ch', ch'', q, h1, h2, -, h3⟩
    · rw [h']; exact hf e (by simp) _ _ h
    · rw [h3]; exact ih (fun e he => hf e (by simp [he])) h2

theorem one_eq {evs ch p} (h : one evs ch = some p) : p = (evs, .normal, ch) := by
  simpa [one] using h.symm

/-- The cases of `exec` for the fragment, with the block already a plain sequence. -/
theorem blockE_seq {f : Syn → List Bool → Option Path} {all cs : List Syn} {n : Nat}
    (hf : ∀ e ∈ cs, ∀ ch p, f e ch = some p → Leaves p.2.1) {ch p}
    (h : blockE f all n cs ch = some p) : seqE f cs ch = some p := by
  cases n with
  | zero => simp [blockE] at h
  | succ n =>
    simp only [blockE] at h
    split at h
    · rename_i hs
      have := seqE_leaves hf hs
      simp [Leaves] at this
    · exact h

/-- `evs` only assigns `v` if `v ∈ A`, and only declares it if `v ∈ S`. -/
def Within (v : Nat) (A S : List Nat) (evs : List Ev) : Prop :=
  (.asg v ∈ evs → v ∈ A) ∧ (.decl v ∈ evs → v ∈ S)

theorem Within.mono {A S A' S' : List Nat} {evs : List Ev} (h : Within v A S evs)
    (ha : v ∈ A → v ∈ A') (hs : v ∈ S → v ∈ S') : Within v A' S' evs :=
  ⟨fun hw => ha (h.1 hw), fun hw => hs (h.2 hw)⟩

theorem Within.append {A S : List Nat} {a b : List Ev} (h : Within v A S a) (h' : Within v A S b) :
    Within v A S (a ++ b) :=
  ⟨fun hw => (List.mem_append.1 hw).elim h.1 h'.1, fun hw => (List.mem_append.1 hw).elim h.2 h'.2⟩

theorem Sub.within {f : Syn → List Bool → Option Path} {cs : List Syn} {evs : List Ev}
    (hf : ∀ e ∈ cs, ∀ ch p, f e ch = some p → Within v (assignsE e) (startsE e) p.1)
    (h : Sub f cs evs) : Within v (assignsL cs) (startsL cs) evs := by
  induction h with
  | nil => simp [Within]
  | skip _ ih =>
    exact (ih fun e he => hf e (List.mem_cons_of_mem _ he)).mono
      (by simp +contextual [assignsL]) (by simp +contextual [startsL])
  | take h1 _ ih =>
    exact ((hf _ (List.mem_cons_self ..) _ _ h1).mono (by simp +contextual [assignsL])
        (by simp +contextual [startsL])).append
      ((ih fun e he => hf e (List.mem_cons_of_mem _ he)).mono (by simp +contextual [assignsL])
        (by simp +contextual [startsL]))

/-- `exec` only assigns and declares what is written in the form, and does not jump out of it. -/
theorem exec_within (env : DuEnv) (v : Nat) : ∀ n e, Fit straightH c v [e] →
    ∀ ch p, exec env n e ch = some p →
      Within v (assignsE e) (startsE e) p.1 ∧ Leaves p.2.1 := by
  intro n
  induction n with
  | zero => intro e _ ch p h; simp [exec] at h
  | succ n ih =>
    rintro ⟨k, a, cs⟩ hfit ch p h
    have hs := hfit.wf _ (List.mem_singleton_self _)
    by_cases hl : k = .lambda
    · subst hl
      cases cs with
      | nil => simp [wfE, shape] at hs
      | cons l cs =>
        simp only [exec, head_mk, children_mk] at h
        rw [one_eq h]; simp [Within, Leaves]
    simp only [wfE, hl, decide_false, Bool.false_or, Bool.and_eq_true] at hs
    obtain ⟨⟨⟨hj, hsh⟩, hleaf⟩, -⟩ := hs
    have hfitc := hfit.children hl
    have hcs : ∀ e ∈ cs, Fit straightH c v [e] := fun e he => hfitc.mem he
    have hA : v ∈ assignsL cs → v ∈ assignsE (.mk k a cs) := by
      intro hw; simp [assignsE, hl, hw]
    have hS : v ∈ startsL cs → v ∈ startsE (.mk k a cs) := by
      intro hw; simp [startsE, hl, hw]
    have hx : ∀ e ∈ cs, ∀ ch p, exec env n e ch = some p → Leaves p.2.1 :=
      fun e he ch p hp => (ih e (hcs e he) ch p hp).2
    have hsub : ∀ evs, Sub (exec env n) cs evs →
        Within v (assignsE (.mk k a cs)) (startsE (.mk k a cs)) evs := fun evs h =>
      (h.within fun e he ch p hp => (ih e (hcs e he) ch p hp).1).mono hA hS
    have hseq : ∀ ds, (∀ d ∈ ds, d ∈ cs) → ∀ ch p, seqE (exec env n) ds ch = some p →
        Within v (assignsE (.mk k a cs)) (startsE (.mk k a cs)) p.1 ∧ Leaves p.2.1 := by
      intro ds hd ch p hp
      refine ⟨((seqE_sub hp).within fun e he ch p hp => (ih e (hcs e (hd e he)) ch p hp).1).mono
        (fun hw => hA ?_) (fun hw => hS ?_), seqE_leaves (fun e he => hx e (hd e he)) hp⟩
      · obtain ⟨e, he, hw⟩ := mem_assignsL.1 hw; exact mem_assignsL.2 ⟨e, hd e he, hw⟩
      · obtain ⟨e, he, hw⟩ := mem_startsL.1 hw; exact mem_startsL.2 ⟨e, hd e he, hw⟩
    have hnil : Within v (assignsE (.mk k a cs)) (startsE (.mk k a cs)) [] := by simp [Within]
    have hone : ∀ evs ch p, one evs ch = some p →
        Within v (assignsE (.mk k a cs)) (startsE (.mk k a cs)) evs →
        Within v (assignsE (.mk k a cs)) (startsE (.mk k a cs)) p.1 ∧ Leaves p.2.1 := by
      intro evs ch p h hw; rw [one_eq h]; exact ⟨hw, .inl rfl⟩
    have hmem : ∀ e ∈ cs, ∀ ch p, exec env n e ch = some p →
        Within v (assignsE (.mk k a cs)) (startsE (.mk k a cs)) p.1 ∧ Leaves p.2.1 :=
      fun e he ch p hp => by
        have := hsub (p.1 ++ []) ?_
        · exact ⟨by simpa using this, hx e he ch p hp⟩
        · simpa using Sub.single he hp
    have hthen : ∀ {r : Option Path} {g : List Bool → Option Path} {p : Path}, (∀ q, r = some q →
          Within v (assignsE (.mk k a cs)) (startsE (.mk k a cs)) q.1 ∧ Leaves q.2.1) →
        (∀ ch q, g ch = some q →
          Within v (assignsE (.mk k a cs)) (startsE (.mk k a cs)) q.1 ∧ Leaves q.2.1) →
        thenE r g = some p →
          Within v (assignsE (.mk k a cs)) (startsE (.mk k a cs)) p.1 ∧ Leaves p.2.1 := by
      intro r g p hr hg h
      rcases thenE_cases h with ⟨h, -⟩ | ⟨ev, ch', q, h1, h2, h3, h4⟩
      · exact hr _ h
      · rw [h3, h4]; exact ⟨(hr _ h1).1.append (hg _ _ h2).1, (hg _ _ h2).2⟩
    cases k with
    | symboliclabel | label | break_ | symbolicgoto | while_ | doWhile | symbolicblock =>
      simp [straightH, jumps] at hj
    | lambda => exact absurd rfl hl
    | bindingid =>
      simp only [exec, head_mk, children_mk] at h
      exact hone _ _ _ h (by simp [Within])
    | functionType =>
      cases cs with
      | nil => simp [shape] at hsh
      | cons d ds =>
        simp only [exec, head_mk, children_mk] at h
        by_cases hd : d.head = .bindingid
        · rw [ite_eq_left hd] at h; exact hone _ _ _ h hnil
        · rw [ite_eq_right hd] at h; exact hmem d (by simp) _ _ h
    | return_ =>
      simp only [exec, head_mk, children_mk] at h
      refine hthen (fun q hq => hseq cs (fun _ h => h) _ _ hq) (fun ch q hq => ?_) h
      simp at hq; subst hq; exact ⟨hnil, .inr (.inl rfl)⟩
    | call =>
      simp only [exec, head_mk, children_mk] at h
      refine hthen (fun q hq => hseq cs (fun _ h => h) _ _ hq) (fun ch q hq => ?_) h
      split at hq
      · simp at hq; subst hq; exact ⟨hnil, .inr (.inr rfl)⟩
      · exact hone _ _ _ hq hnil
      · simp at hq
    | assign =>
      match cs, hsh with
      | [lhs, rhs], _ =>
        simp only [exec, head_mk, children_mk] at h
        refine hthen (fun q hq => hmem rhs (by simp) _ _ hq) (fun ch q hq => ?_) h
        refine hone _ _ _ hq ?_
        by_cases hd : lhs.head = .bindingid
        · rw [ite_eq_left hd]; simp +contextual [Within, assignsE, hd]
        · rw [ite_eq_right hd]; exact hnil
    | local_ =>
      simp only [exec, head_mk, children_mk] at h
      refine hone _ _ _ h ?_
      simp only [Within, startsE]
      simp
      intro x hx hx' he
      exact .inl ⟨x, ⟨hx, hx'⟩, he⟩
    | decl =>
      match cs, hsh with
      | [x, ty], _ =>
        simp only [exec, head_mk, children_mk] at h
        exact hmem ty (by simp) _ _ h
    | functionDecl =>
      cases cs with
      | nil => simp [shape] at hsh
      | cons d ds =>
        simp only [exec, head_mk, children_mk] at h
        split at h
        · exact hone _ _ _ h (by simp [Within])
        · exact hone _ _ _ h hnil
    | methodDefs =>
      cases cs with
      | nil => simp [shape] at hsh
      | cons d ds =>
        simp only [exec, head_mk, children_mk] at h
        refine hthen (fun q hq => hseq ds (by simp +contextual) _ _ hq)
          (fun ch q hq => ?_) h
        refine hone _ _ _ hq ?_
        by_cases hd : d.head = .bindingid
        · rw [ite_eq_left hd]; simp +contextual [Within, assignsE, hd]
        · rw [ite_eq_right hd]; exact hnil
    | noMethodDefs =>
      cases cs with
      | nil => simp [shape] at hsh
      | cons d ds =>
        simp only [exec, head_mk, children_mk] at h
        exact hone _ _ _ h (by simp +contextual [Within, assignsE])
    | method =>
      cases cs with
      | nil => simp [shape] at hsh
      | cons d ds =>
        simp only [exec, head_mk, children_mk] at h
        exact hseq ds (by simp +contextual) _ _ h
    | and | or =>
      simp only [exec, head_mk, children_mk] at h
      split at h
      · simp at h
      · rename_i ts hts
        obtain ⟨f1, a1, s1, -⟩ := flatten_fit (by simp) _ hts hfitc
        refine ⟨((termsE_sub h).within fun e he ch p hp => (ih e (f1.mem he) ch p hp).1).mono ?_ ?_,
          termsE_leaves (fun e he ch p hp => (ih e (f1.mem he) ch p hp).2) h⟩
        · rw [a1]; exact hA
        · rw [s1]; exact hS
    | if_ | elseif =>
      cases cs with
      | nil => simp [shape] at hsh
      | cons d ds =>
        simp only [exec, head_mk, children_mk] at h
        refine hthen (fun q hq => hmem d (by simp) _ _ hq) (fun ch q hq => ?_) h
        split at hq
        · split at hq
          · exact hmem _ (by simp) _ _ hq
          · exact hone _ _ _ hq hnil
        · split at hq
          · exact hmem _ (by simp) _ _ hq
          · exact hone _ _ _ hq hnil
        · simp at hq
    | trycatchelse =>
      match cs, hsh with
      | b :: d :: ds, _ =>
        simp only [exec, head_mk, children_mk] at h
        split at h
        · rename_i hb
          split at h
          · simp at h
          · rename_i hd
            simp at h; subst h
            exact ⟨(hmem b (by simp) _ _ hb).1.append (hmem d (by simp) _ _ hd).1,
              (hmem d (by simp) _ _ hd).2⟩
        · exact hthen (fun q hq => hmem b (by simp) _ _ hq)
            (fun ch q hq => hseq ds (by simp +contextual) _ _ hq) h
    | tryfinally =>
      cases cs with
      | nil => simp [shape] at hsh
      | cons d ds =>
        simp only [exec, head_mk, children_mk] at h
        split at h
        · simp at h
        · rename_i hb
          have h1 := hmem d (by simp) _ _ hb
          split at h
          · simp at h
          · rename_i hd
            simp at h; subst h
            exact ⟨h1.1.append (hseq ds (by simp +contextual) _ _ hd).1, h1.2⟩
          · rename_i hd
            simp at h; subst h
            exact ⟨h1.1.append (hseq ds (by simp +contextual) _ _ hd).1,
              (hseq ds (by simp +contextual) _ _ hd).2⟩
    | block =>
      simp only [exec, head_mk, children_mk] at h
      exact hseq cs (fun _ h => h) _ _ (blockE_seq hx h)
    | _ =>
      simp only [exec, head_mk, children_mk] at h
      split at h
      · exact hone _ _ _ h hnil
      · exact hseq cs (fun _ h => h) _ _ h

/-! ### The sets of the visitor -/

theorem mem_ins {l : List Nat} {x w : Nat} : w ∈ ins l x ↔ w ∈ l ∨ w = x := by
  unfold ins; split <;> simp_all [or_comm]
theorem mem_del {l : List Nat} {x w : Nat} : w ∈ del l x ↔ w ∈ l ∧ w ≠ x := by simp [del]
theorem mem_unionL {a b : List Nat} {w : Nat} : w ∈ unionL a b ↔ w ∈ a ∨ w ∈ b := by
  unfold unionL
  induction b generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, mem_ins, or_assoc]

/-- `v` can still get the claim. -/
def Alive (v : Nat) (s : DefUse) : Prop := v ∈ s.unused ∨ v ∈ s.live

/-- Only candidates are in the sets. -/
structure Inv (c : List Nat) (s : DefUse) : Prop where
  pool : ∀ w, w ∈ s.unused ∨ w ∈ s.live → w ∈ c

/-- How a visit of forms that assign `A` changes the sets. -/
structure Step (c : List Nat) (v : Nat) (A : List Nat) (s s' : DefUse) : Prop where
  inv : Inv c s'
  alive : Alive v s' → Alive v s
  live : v ∈ s'.live → v ∈ s.live ∨ v ∈ A
  seen : ∀ w ∈ s'.seen, w ∈ s.seen ∨ (w ∈ A ∧ w ∈ c)

variable {s s' s'' : DefUse} {A B : List Nat}

theorem Step.refl (h : Inv c s) : Step c v [] s s := ⟨h, id, .inl, fun _ h => .inl h⟩
theorem Step.mono (h : Step c v A s s') (hs : ∀ w ∈ A, w ∈ B) : Step c v B s s' :=
  ⟨h.inv, h.alive, fun hv => (h.live hv).imp_right (hs v),
    fun w hw => (h.seen w hw).imp_right (.imp_left (hs w))⟩
theorem Step.trans (h : Step c v A s s') (h' : Step c v B s' s'') : Step c v (A ++ B) s s'' where
  inv := h'.inv
  alive := h.alive ∘ h'.alive
  live hv := by
    rcases h'.live hv with hv | hv
    · exact (h.live hv).imp_right (by simp +contextual)
    · simp [hv]
  seen w hw := by
    rcases h'.seen w hw with hw | hw
    · exact (h.seen w hw).imp_right (by simp +contextual)
    · simp [hw]

theorem alive_kill : Alive v s.kill ↔ Alive v s := by simp [Alive, DefUse.kill, mem_unionL]
theorem Step.kill (h : Step c v A s s') : Step c v A s s'.kill where
  inv := ⟨fun w hw => h.inv.pool w (by simpa [DefUse.kill, mem_unionL] using hw)⟩
  alive hv := h.alive (alive_kill.1 hv)
  live hv := by simp [DefUse.kill] at hv
  seen := h.seen

theorem mem_restore {prev : List Nat} {w : Nat} : w ∈ (s'.restore prev).live ↔
    w ∈ prev ∧ ¬(w ∈ s'.declOutsideLoop ∧ w ∉ s'.unused) := by
  simp [DefUse.restore, Decidable.imp_iff_not_or]
theorem restore_live {prev : List Nat} (h : v ∈ (s'.restore prev).live) : v ∈ prev :=
  (mem_restore.1 h).1
theorem mem_restore_unused {prev : List Nat} {w : Nat} (h : w ∈ (s'.restore prev).unused) :
    w ∈ s'.unused ∨ w ∈ s'.live := by
  simp only [DefUse.restore, mem_unionL, List.mem_filter] at h
  exact h.imp_right (·.1)
theorem alive_restore {prev : List Nat} (hv : v ∉ prev) : Alive v (s'.restore prev) → Alive v s'
  | .inl h => mem_restore_unused h
  | .inr h => absurd (restore_live h) hv
theorem Step.restore (hi : Inv c s) (h : Step c v A s s') : Step c v A s (s'.restore s.live) where
  inv := ⟨fun w hw => hw.elim (fun h' => h.inv.pool w (mem_restore_unused h'))
    fun h' => hi.pool w (.inr (restore_live h'))⟩
  alive hv := by
    by_cases hl : v ∈ s.live
    · exact .inr hl
    · exact h.alive (alive_restore hl hv)
  live hv := .inl (restore_live hv)
  seen := h.seen

theorem step_del (hi : Inv c s) (w : Nat) : Step c v [] s { s with unused := del s.unused w } where
  inv := ⟨fun x hx => hi.pool x (hx.imp_left fun h => (mem_del.1 h).1)⟩
  alive := Or.imp_left fun h => (mem_del.1 h).1
  live := .inl
  seen _ := .inl
theorem step_markUsed (hi : Inv c s) (args : List Nat) (w : Nat) : Step c v [] s (s.markUsed args w) := by
  unfold DefUse.markUsed; split
  · exact step_del hi w
  · exact .refl hi
theorem step_markCaptured (hi : Inv c s) (w : Nat) : Step c v [] s (s.markCaptured w) := by
  unfold DefUse.markCaptured; split
  · exact step_del hi w
  · exact .refl hi
theorem markCaptured_live (w : Nat) : (s.markCaptured w).live = s.live := by
  unfold DefUse.markCaptured; split <;> rfl
theorem markUsed_live (args : List Nat) (w : Nat) : (s.markUsed args w).live = s.live := by
  unfold DefUse.markUsed; split <;> rfl
theorem step_markAll (vs : List Nat) : ∀ {s}, Inv c s → Step c v [] s (duMarkAll vs s) := by
  induction vs with
  | nil => intro s hi; exact .refl hi
  | cons w ws ih =>
    intro s hi
    have h1 := step_markCaptured (v := v) hi w
    exact h1.trans (ih h1.inv)
theorem markAll_live (vs : List Nat) : ∀ {s : DefUse}, (duMarkAll vs s).live = s.live := by
  induction vs with
  | nil => intro s; rfl
  | cons w ws ih => intro s; exact (ih (s := s.markCaptured w)).trans (markCaptured_live w)
/-- A capture of `v` kills it. -/
theorem markAll_dead (vs : List Nat) : ∀ {s}, Inv c s → v ∈ vs → v ∉ s.live →
    ¬ Alive v (duMarkAll vs s) := by
  induction vs with
  | nil => intro s _ h; simp at h
  | cons w ws ih =>
    intro s hi hv hl ha
    have h1 := step_markCaptured (v := v) hi w
    by_cases hw : v ∈ ws
    · exact ih h1.inv hw (by rw [markCaptured_live]; exact hl) ha
    · obtain rfl : v = w := by simpa [hw] using hv
      have := (step_markAll (v := v) ws h1.inv).alive ha
      rcases this with h | h
      · revert h; unfold DefUse.markCaptured; split <;> simp_all [mem_del]
      · rw [markCaptured_live] at h; exact hl h
theorem step_assign (hi : Inv c s) (w : Nat) : Step c v [w] s (s.assign w) := by
  unfold DefUse.assign; split
  · rename_i hw
    have hw : w ∈ s.unused := by simpa using hw
    refine ⟨⟨fun x hx => ?_⟩, fun hv => ?_, fun hv => ?_, fun x hx => ?_⟩
    · simp only [mem_del, mem_ins] at hx
      rcases hx with hx | hx | rfl
      · exact hi.pool x (.inl hx.1)
      · exact hi.pool x (.inr hx)
      · exact hi.pool x (.inl hw)
    · simp only [Alive, mem_del, mem_ins] at hv
      rcases hv with hv | hv | rfl
      · exact .inl hv.1
      · exact .inr hv
      · exact .inl hw
    · simpa [mem_ins] using hv
    · rcases mem_ins.1 hx with hx | rfl
      · exact .inl hx
      · exact .inr ⟨by simp, hi.pool x (.inl hw)⟩
  · exact (Step.refl hi).mono (by simp)
theorem step_declare (hi : Inv c s) (w : Nat) : Step c v [] s (s.declare w) := by
  unfold DefUse.declare; split
  · exact ⟨⟨hi.pool⟩, id, .inl, fun _ => .inl⟩
  · exact .refl hi

/-! ### Good paths -/

/-- No read, capture or assignment of `v`. Reads of an argument do not count. -/
def Clean (args : List Nat) (v : Nat) (evs : List Ev) : Prop :=
  (v ∉ args → .use v ∉ evs) ∧ .cap v ∉ evs ∧ .asg v ∉ evs
/-- `v` is never read or captured before its only assignment. -/
def Good (args : List Nat) (v : Nat) (evs : List Ev) : Prop :=
  Clean args v evs ∨ ∃ a b, evs = a ++ .asg v :: b ∧ Clean args v a ∧ .asg v ∉ b ∧ .decl v ∉ b

variable {args : List Nat} {a b : List Ev}

theorem Clean.append (h : Clean args v a) (h' : Clean args v b) : Clean args v (a ++ b) := by
  simp only [Clean, List.mem_append, not_or] at *
  exact ⟨fun ha => ⟨h.1 ha, h'.1 ha⟩, ⟨h.2.1, h'.2.1⟩, h.2.2, h'.2.2⟩
theorem good_nil : Good args v [] := .inl (by simp [Clean])
theorem Good.append (h : Good args v a) (h1 : .asg v ∈ a → .asg v ∉ b ∧ .decl v ∉ b)
    (h2 : .asg v ∉ a → Good args v b) : Good args v (a ++ b) := by
  rcases h with h | ⟨x, y, rfl, hx, hy⟩
  · rcases h2 h.2.2 with h' | ⟨x, y, rfl, hx, hy⟩
    · exact .inl (h.append h')
    · exact .inr ⟨a ++ x, y, by simp, h.append hx, hy⟩
  · have := h1 (by simp)
    exact .inr ⟨x, y ++ b, by simp, hx, by simp [hy, this]⟩

theorem good_defined {evs : List Ev} (h : Good args v evs) (ha : v ∉ args) :
    definedOk v false evs = true := by
  have clean : ∀ {a b}, Clean args v a → definedOk v false b = true →
      definedOk v false (a ++ b) = true := by
    intro a b h hb
    induction a with
    | nil => exact hb
    | cons x xs ih =>
      simp only [Clean, List.mem_cons, not_or] at h
      have ih := ih ⟨fun ha => (h.1 ha).2, h.2.1.2, h.2.2.2⟩
      have h1 := h.1 ha
      cases x <;> simp_all [definedOk] <;> grind
  rcases h with h | ⟨x, y, rfl, hx, hy, hd⟩
  · simpa using clean h (b := []) rfl
  · refine clean hx ?_
    simp only [definedOk]
    simp only [beq_self_eq_true, Bool.or_true]
    induction y with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.mem_cons, not_or] at hy hd
      have ih := ih hy.2 hd.2
      cases x <;> simp_all [definedOk] <;> grind

theorem good_frozen {evs : List Ev} (h : Good args v evs) : frozenOk v false evs = true := by
  have clean : ∀ {a b}, Clean args v a → frozenOk v false b = true →
      frozenOk v false (a ++ b) = true := by
    intro a b h hb
    induction a with
    | nil => exact hb
    | cons x xs ih =>
      simp only [Clean, List.mem_cons, not_or] at h
      have ih := ih ⟨fun ha => (h.1 ha).2, h.2.1.2, h.2.2.2⟩
      cases x <;> simp_all [frozenOk] <;> grind
  have after : ∀ {b} c, .asg v ∉ b → frozenOk v c b = true := by
    intro b
    induction b with
    | nil => intros; rfl
    | cons x xs ih =>
      intro c h
      simp only [List.mem_cons, not_or] at h
      cases x <;> simp [frozenOk, ih _ h.2] <;> grind
  rcases h with h | ⟨x, y, rfl, hx, hy, -⟩
  · simpa using clean h (b := []) rfl
  · exact clean hx (by simp [frozenOk, after _ hy])

/-! ### Visits -/

/-- A visit went from `s` to `s'`, and `R` holds for the paths of the visited forms. `full`: the
visited forms ran to their end when a path ends normally. -/
structure Ok (args c : List Nat) (v : Nat) (full : Prop) (A : List Nat) (s s' : DefUse)
    (R : Path → Prop) : Prop where
  step : Step c v A s s'
  good : v ∉ s.live → Alive v s' → ∀ p, R p → Good args v p.1
  live : full → v ∉ s.live → v ∈ s'.live → ∀ p, R p → p.2.1 = .normal → .asg v ∈ p.1

variable {full : Prop} {R R' : Path → Prop} {S : List Nat}

theorem Ok.anti (h : Ok args c v full A s s' R) (hr : ∀ p, R' p → R p) (hA : ∀ w ∈ A, w ∈ B) :
    Ok args c v full B s s' R' :=
  ⟨h.step.mono hA, fun a b p hp => h.good a b p (hr p hp), fun f a b p hp => h.live f a b p (hr p hp)⟩
theorem Ok.weak (h : Ok args c v True A s s' R) : Ok args c v full A s s' R :=
  ⟨h.step, h.good, fun _ => h.live trivial⟩

/-- One visit after another. A path can stop after the first forms. -/
theorem Ok.seq {S' : List Nat} (h : Ok args c v True A s s' R) (h' : Ok args c v full B s' s'' R')
    (w : ∀ p, R p → Within v A S p.1) (w' : ∀ p, R' p → Within v B S' p.1)
    (sep : v ∈ A → v ∉ B ∧ v ∉ S') :
    Ok args c v full (A ++ B) s s'' (fun p =>
      (∃ q, R q ∧ p.1 = q.1 ∧ p.2.1 = q.2.1 ∧
        (¬ full ∨ p.2.1 ≠ .normal ∨ (v ∈ s''.live → v ∈ s'.live))) ∨
      ∃ q q', R q ∧ q.2.1 = .normal ∧ R' q' ∧ p.1 = q.1 ++ q'.1 ∧ p.2.1 = q'.2.1) where
  step := h.step.trans h'.step
  good hl ha p hp := by
    have g := h.good hl (h'.step.alive ha)
    rcases hp with ⟨q, hq, e, -⟩ | ⟨q, q', hq, hn, hq', e, -⟩
    · rw [e]; exact g q hq
    · rw [e]
      refine (g q hq).append (fun hv => ?_) (fun hv => ?_)
      · have := sep ((w q hq).1 hv)
        exact ⟨fun h => this.1 ((w' q' hq').1 h), fun h => this.2 ((w' q' hq').2 h)⟩
      · exact h'.good (fun hv' => hv (h.live trivial hl hv' q hq hn)) ha q' hq'
  live hf hl hv p hp hn := by
    rcases hp with ⟨q, hq, e, e', hs⟩ | ⟨q, q', hq, hqn, hq', e, e'⟩
    · rw [e]
      rcases hs with hs | hs | hs
      · exact absurd hf hs
      · exact absurd hn hs
      · exact h.live trivial hl (hs hv) q hq (e' ▸ hn)
    · rw [e]
      by_cases hv' : v ∈ s'.live
      · exact List.mem_append_left _ (h.live trivial hl hv' q hq hqn)
      · exact List.mem_append_right _ (h'.live hf hv' hv q' hq' (e' ▸ hn))

/-- No local function that these forms declare was defined before. -/
def Fresh (s : DefUse) (S : List Nat) : Prop := ∀ w ∈ s.seen, w ∉ S

theorem Fresh.head {e : Syn} {es : List Syn} (h : Fresh s (startsL (e :: es))) :
    Fresh s (startsE e) := fun w hw hs => h w hw (by simp [startsL, hs])
theorem Fresh.tail {e : Syn} {es : List Syn} (h : Fresh s (startsL (e :: es)))
    (hf : Fit o c v (e :: es)) (hs : Step c v (assignsE e) s s') : Fresh s' (startsL es) := by
  intro w hw hs'
  rcases hs.seen w hw with hw | hw
  · exact h w hw (by simp [startsL, hs'])
  · exact (ordered_cons.1 hf.ord).1 w hw.1 hw.2 hs'

variable {env : DuEnv} {f : Syn → DefUse → Option (Bool × DefUse)}

/-- `f` is right about `e`. -/
def Vis (env : DuEnv) (c : List Nat) (v : Nat) (full : Prop)
    (f : Syn → DefUse → Option (Bool × DefUse)) (e : Syn) : Prop :=
  ∀ s h s', Inv c s → Fresh s (startsE e) → f e s = some (h, s') → h = false ∧ ∀ m,
    Ok env.args c v full (assignsE e) s s' (fun p => ∃ ch, exec env m e ch = some p)

theorem seqE_within {cs : List Syn} (hf : Fit straightH c v cs) {m ch p}
    (h : seqE (exec env m) cs ch = some p) : Within v (assignsL cs) (startsL cs) p.1 :=
  (seqE_sub h).within fun e he ch p hp => (exec_within env v m e (hf.mem he) ch p hp).1
theorem termsE_within {cs : List Syn} (hf : Fit straightH c v cs) {m ch p}
    (h : termsE (exec env m) cs ch = some p) : Within v (assignsL cs) (startsL cs) p.1 :=
  (termsE_sub h).within fun e he ch p hp => (exec_within env v m e (hf.mem he) ch p hp).1

theorem ok_refl (hi : Inv c s) (hr : ∀ p, R p → p.1 = []) : Ok args c v full [] s s R :=
  ⟨.refl hi, fun _ _ p hp => by rw [hr p hp]; exact good_nil, fun _ h h' => absurd h' h⟩

/-- Forms in a row, as statements and as the terms of `&&`. -/
theorem list_ok (hc : v ∈ c) : ∀ cs, Fit straightH c v cs → (∀ e ∈ cs, Vis env c v True f e) →
    ∀ hl s h s', Inv c s → Fresh s (startsL cs) → duList f cs hl s = some (h, s') → h = hl ∧ ∀ m,
      Ok env.args c v True (assignsL cs) s s' (fun p => ∃ ch, seqE (exec env m) cs ch = some p) ∧
      Ok env.args c v False (assignsL cs) s s' (fun p => ∃ ch, termsE (exec env m) cs ch = some p) := by
  intro cs
  induction cs with
  | nil =>
    intro _ _ hl s h s' hi _ hv
    simp [duList] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact ⟨rfl, fun m => ⟨ok_refl hi (by rintro p ⟨ch, h⟩; simp [seqE] at h; simp [← h]),
      ok_refl hi (by rintro p ⟨ch, h⟩; simp [termsE] at h; simp [← h])⟩⟩
  | cons e es ih =>
    intro hf hvis hl s h s' hi hfr hv
    simp only [duList] at hv
    split at hv
    · simp at hv
    · rename_i h1 s1 he
      obtain ⟨rfl, o1⟩ := hvis e (by simp) s h1 s1 hi hfr.head he
      have st := (o1 0).step
      obtain ⟨rfl, o2⟩ := ih hf.tail (fun e he => hvis e (by simp [he])) _ s1 h s' st.inv
        (hfr.tail hf st) hv
      refine ⟨by simp, fun m => ⟨?_, ?_⟩⟩
      · refine ((o1 m).seq (o2 m).1 (S := startsE e) (S' := startsL es)
          (fun p ⟨ch, hp⟩ => (exec_within env v m e hf.head ch p hp).1)
          (fun p ⟨ch, hp⟩ => seqE_within hf.tail hp) (hf.sep hc)).anti ?_ (by simp [assignsL])
        rintro p ⟨ch, hp⟩
        rcases seqE_cases hp with ⟨hp, hn⟩ | ⟨ev, ch', q, h1, h2, h3, h4⟩
        · exact .inl ⟨p, ⟨ch, hp⟩, rfl, rfl, .inr (.inl hn)⟩
        · exact .inr ⟨_, q, ⟨ch, h1⟩, rfl, ⟨ch', h2⟩, h3, h4⟩
      · refine ((o1 m).seq (o2 m).2 (S := startsE e) (S' := startsL es)
          (fun p ⟨ch, hp⟩ => (exec_within env v m e hf.head ch p hp).1)
          (fun p ⟨ch, hp⟩ => termsE_within hf.tail hp) (hf.sep hc)).anti ?_ (by simp [assignsL])
        rintro p ⟨ch, hp⟩
        rcases termsE_cases hp with ⟨q, hp, h3, h4⟩ | ⟨ev, ch', ch'', q, h1, h2, h3, h4⟩
        · exact .inl ⟨q, ⟨ch, hp⟩, h3, h4, .inl id⟩
        · exact .inr ⟨_, q, ⟨ch, h1⟩, rfl, ⟨ch'', h2⟩, h3, h4⟩

/-- Statements in a row where the last one is a condition. -/
theorem list_test_ok (hc : v ∈ c) {l : Syn} {g : Syn → DefUse → Option (Bool × DefUse)}
    (hl : Vis env c v False g l) : ∀ cs, Fit straightH c v (cs ++ [l]) → (∀ e ∈ cs, Vis env c v True f e) →
    ∀ hl s h1 s1 h2 s2, Inv c s → Fresh s (startsL (cs ++ [l])) → duList f cs hl s = some (h1, s1) →
      g l s1 = some (h2, s2) → h1 = hl ∧ h2 = false ∧ ∀ m,
      Ok env.args c v False (assignsL (cs ++ [l])) s s2
        (fun p => ∃ ch, seqE (exec env m) (cs ++ [l]) ch = some p) := by
  intro cs
  induction cs with
  | nil =>
    intro hf _ hb s h1 s1 h2 s2 hi hfr hv hg
    simp [duList] at hv
    obtain ⟨rfl, rfl⟩ := hv
    obtain ⟨rfl, o⟩ := hl s h2 s2 hi hfr.head hg
    refine ⟨rfl, rfl, fun m => ⟨(o m).step.mono (by simp [assignsL]), fun a b p hp => ?_, False.elim⟩⟩
    obtain ⟨ch, hp⟩ := hp
    rcases seqE_cases hp with ⟨hp, -⟩ | ⟨ev, ch', q, h1, h2, h3, -⟩
    · exact (o m).good a b p ⟨ch, hp⟩
    · simp [seqE] at h2; subst h2
      rw [h3]; simpa using (o m).good a b _ ⟨ch, h1⟩
  | cons e es ih =>
    intro hf hvis hb s h1 s1 h2 s2 hi hfr hv hg
    simp only [duList] at hv
    split at hv
    · simp at hv
    · rename_i h' s' he
      obtain ⟨rfl, o1⟩ := hvis e (by simp) s h' s' hi hfr.head he
      have st := (o1 0).step
      obtain ⟨rfl, rfl, o2⟩ := ih hf.tail (fun e he => hvis e (by simp [he])) _ s' h1 s1 h2 s2 st.inv
        (hfr.tail hf st) hv hg
      refine ⟨by simp, rfl, fun m => ?_⟩
      refine ((o1 m).seq (o2 m) (S := startsE e) (S' := startsL (es ++ [l]))
        (fun p ⟨ch, hp⟩ => (exec_within env v m e hf.head ch p hp).1)
        (fun p ⟨ch, hp⟩ => seqE_within hf.tail hp) (hf.sep hc)).anti ?_ (by simp [assignsL])
      rintro p ⟨ch, hp⟩
      rcases seqE_cases hp with ⟨hp, hn⟩ | ⟨ev, ch', q, h1, h2, h3, h4⟩
      · exact .inl ⟨p, ⟨ch, hp⟩, rfl, rfl, .inr (.inl hn)⟩
      · exact .inr ⟨_, q, ⟨ch, h1⟩, rfl, ⟨ch', h2⟩, h3, h4⟩

theorem Ok.restore (hi : Inv c s) (h : Ok args c v full A s.kill s' R) :
    Ok args c v True A s (s'.kill.restore s.live) R where
  step := by simpa using Step.restore hi (((Step.refl hi).kill.trans h.step).kill)
  good hl ha := h.good (by simp [DefUse.kill]) (alive_kill.1 (alive_restore hl ha))
  live _ hl hv := absurd (restore_live hv) hl

/-- The terms of `&&` and `||` after the first one. -/
theorem terms_ok (hc : v ∈ c) : ∀ ts, Fit straightH c v ts → (∀ e ∈ ts, Vis env c v True f e) →
    ∀ prevs0 hl s prevs h s2, Inv c s → Fresh s (startsL ts) →
      duTerms f ts prevs0 hl s = some (prevs, h, s2) → h = hl ∧ ∃ q, prevs = q ++ prevs0 ∧
      (v ∈ (duUnwind false q s2).live → v ∈ s.live) ∧ ∀ m,
      Ok env.args c v True (assignsL ts) s (duUnwind false q s2)
        (fun p => ∃ ch, termsE (exec env m) ts ch = some p) := by
  intro ts
  induction ts with
  | nil =>
    intro _ _ prevs0 hl s prevs h s2 hi _ hv
    simp [duTerms] at hv
    obtain ⟨rfl, rfl, rfl⟩ := hv
    exact ⟨rfl, [], by simp, by simp [duUnwind], fun m =>
      ok_refl hi (by rintro p ⟨ch, h⟩; simp [termsE] at h; simp [← h])⟩
  | cons e es ih =>
    intro hf hvis prevs0 hl s prevs h s2 hi hfr hv
    simp only [duTerms] at hv
    split at hv
    · simp at hv
    · rename_i h1 s1 he
      obtain ⟨rfl, o1⟩ := hvis e (by simp) s.kill h1 s1 (Step.refl (v := v) hi).kill.inv hfr.head he
      have st := (o1 0).step
      obtain ⟨rfl, q, rfl, -, o2⟩ := ih hf.tail (fun e he => hvis e (by simp [he])) _ _ s1 prevs h s2
        st.inv (Fresh.tail (s := s.kill) hfr hf st) hv
      have key : ∀ m, Ok env.args c v True (assignsL (e :: es)) s
          (duUnwind false (q ++ [s.live]) s2)
          (fun p => ∃ ch, termsE (exec env m) (e :: es) ch = some p) := by
        intro m
        have := (o1 m).seq (o2 m).weak (full := False) (S := startsE e) (S' := startsL es)
          (fun p ⟨ch, hp⟩ => (exec_within env v m e hf.head ch p hp).1)
          (fun p ⟨ch, hp⟩ => termsE_within hf.tail hp) (hf.sep hc)
        have := this.restore hi
        simp only [duUnwind, List.foldl_append, List.foldl_cons, List.foldl_nil, Bool.false_eq_true,
          ite_false] at this ⊢
        refine this.anti ?_ (by simp [assignsL])
        rintro p ⟨ch, hp⟩
        rcases termsE_cases hp with ⟨q, hp, h3, h4⟩ | ⟨ev, ch', ch'', q, h1, h2, h3, h4⟩
        · exact .inl ⟨q, ⟨ch, hp⟩, h3, h4, .inl id⟩
        · exact .inr ⟨_, q, ⟨ch, h1⟩, rfl, ⟨ch'', h2⟩, h3, h4⟩
      refine ⟨by simp, q ++ [s.live], by simp, ?_, key⟩
      simp only [duUnwind, List.foldl_append, List.foldl_cons, List.foldl_nil, Bool.false_eq_true,
        ite_false]
      exact restore_live

/-- Branches: on one path any of them can run or not. -/
theorem branches_ok (hc : v ∈ c) : ∀ cs, Fit straightH c v cs → (∀ e ∈ cs, Vis env c v True f e) →
    ∀ hl s h s', Inv c s → Fresh s (startsL cs) → duBranches f cs hl s = some (h, s') → h = hl ∧
      Step c v (assignsL cs) s s' ∧ (v ∉ s.live → v ∉ s'.live) ∧ ∀ m, v ∉ s.live → Alive v s' →
      ∀ evs, Sub (exec env m) cs evs → Good env.args v evs := by
  intro cs
  induction cs with
  | nil =>
    intro _ _ hl s h s' hi _ hv
    simp [duBranches] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact ⟨rfl, .refl hi, id, fun m _ _ evs h => by cases h; exact good_nil⟩
  | cons e es ih =>
    intro hf hvis hl s h s' hi hfr hv
    simp only [duBranches] at hv
    split at hv
    · simp at hv
    · rename_i h1 s1 he
      obtain ⟨rfl, o1⟩ := hvis e (by simp) s h1 s1 hi hfr.head he
      have st := (o1 0).step.kill
      have hk : v ∉ s1.kill.live := by simp [DefUse.kill]
      obtain ⟨rfl, st2, l2, g2⟩ := ih hf.tail (fun e he => hvis e (by simp [he])) _ s1.kill h s' st.inv
        (hfr.tail hf st) hv
      refine ⟨by simp, st.trans st2, fun _ => l2 hk, fun m hl ha evs hs => ?_⟩
      cases hs with
      | nil => exact good_nil
      | skip hs => exact g2 m hk ha _ hs
      | take hp hs =>
        have hw := (exec_within env v m e hf.head _ _ hp).1
        have hw' := hs.within fun e he ch p hp => (exec_within env v m e (hf.tail.mem he) ch p hp).1
        refine ((o1 m).good hl (alive_kill.1 (st2.alive ha)) _ ⟨_, hp⟩).append (fun hv => ?_)
          (fun _ => g2 m hk ha _ hs)
        have := hf.sep hc (hw.1 hv)
        exact ⟨fun h => this.1 (hw'.1 h), fun h => this.2 (hw'.2 h)⟩

theorem Ok.map (h : Ok args c v full A s s' R) (hr : ∀ p, R' p → ∃ q, R q ∧ p.1 = q.1 ∧
    (p.2.1 = .normal → q.2.1 = .normal)) : Ok args c v full A s s' R' where
  step := h.step
  good a b p hp := by obtain ⟨q, hq, e, -⟩ := hr p hp; rw [e]; exact h.good a b q hq
  live f a b p hp hn := by obtain ⟨q, hq, e, hn'⟩ := hr p hp; rw [e]; exact h.live f a b q hq (hn' hn)

theorem good_asg (w : Nat) : Good args v [.asg w] := by
  by_cases h : w = v
  · exact .inr ⟨[], [], by simp [h], by simp [Clean], by simp, by simp⟩
  · exact .inl (by simp [Clean]; exact fun e => h e.symm)

theorem duList_one {e : Syn} {h : Bool} (hv : duList f [e] false s = some (h, s')) :
    ∃ h1, f e s = some (h1, s') ∧ h = h1 := by
  simp only [duList] at hv
  split at hv
  · simp at hv
  · rename_i h1 s1 he
    simp at hv; obtain ⟨rfl, rfl⟩ := hv
    exact ⟨_, he, rfl⟩

theorem step_declares (cs : List Syn) : ∀ {s}, Inv c s →
    Step c v [] s (cs.foldl (fun s c => if c.head = .bindingid then s.declare c.attr.id else s) s) ∧
    (cs.foldl (fun s c => if c.head = .bindingid then s.declare c.attr.id else s) s).live = s.live := by
  induction cs with
  | nil => intro s hi; exact ⟨.refl hi, rfl⟩
  | cons d ds ih =>
    intro s hi
    simp only [List.foldl_cons]
    split
    · have st := step_declare (v := v) hi d.attr.id
      refine ⟨st.trans (ih st.inv).1, (ih st.inv).2.trans ?_⟩
      unfold DefUse.declare; split <;> rfl
    · exact ih hi

theorem try_sub {k : H} {a : Attr} {cs : List Syn} {m ch p} (hsh : shape k cs = true)
    (h : exec env (m + 1) (.mk k a cs) ch = some p) (hk : k = .trycatchelse ∨ k = .tryfinally) :
    Sub (exec env m) cs p.1 := by
  rcases hk with rfl | rfl
  · match cs, hsh with
    | b :: d :: ds, _ =>
      simp only [exec, head_mk, children_mk] at h
      split at h
      · rename_i hb
        split at h
        · simp at h
        · rename_i hd
          simp at h; subst h
          exact .take (p := (_, _, _)) hb (by simpa using Sub.take hd .nil)
      · rcases thenE_cases h with ⟨h, -⟩ | ⟨ev, ch', q, h1, h2, h3, -⟩
        · exact Sub.single (by simp) h
        · rw [h3]; exact .take (p := (_, _, _)) h1 (.skip (seqE_sub h2))
  · match cs, hsh with
    | b :: ds, _ =>
      simp only [exec, head_mk, children_mk] at h
      split at h
      · simp at h
      · rename_i hb
        split at h
        · simp at h
        all_goals
          rename_i hd
          simp at h; subst h
          exact .take (p := (_, _, _)) hb (seqE_sub hd)

theorem and_path {k : H} (hk : k = .and ∨ k = .or) {n m : Nat} {a : Attr} {cs ts : List Syn} {p}
    (hts : flattenEx k n cs = some ts) (h : ∃ ch, exec env (m + 1) (.mk k a cs) ch = some p) :
    ∃ ch, termsE (exec env m) ts ch = some p := by
  obtain ⟨ch, hp⟩ := h
  rcases hk with rfl | rfl
  all_goals
    simp only [exec, head_mk, children_mk] at hp
    split at hp
    · simp at hp
    · rename_i us hus
      rw [flatten_det _ _ hts hus]; exact ⟨ch, hp⟩

theorem exec_succ {e : Syn} (h : ∀ m, Ok args c v full A s s' (fun p => ∃ ch, exec env (m + 1) e ch = some p))
    (m : Nat) : Ok args c v full A s s' (fun p => ∃ ch, exec env m e ch = some p) := by
  cases m with
  | zero => exact (h 0).anti (by rintro p ⟨ch, hp⟩; simp [exec] at hp) (fun _ h => h)
  | succ m => exact h m

/-- Forms without an assignment of `v` that is live at the end. -/
theorem ok_dead (st : Step c v A s s') (hl : v ∉ s.live → v ∉ s'.live)
    (hg : v ∉ s.live → Alive v s' → ∀ p, R p → Good args v p.1) : Ok args c v full A s s' R :=
  ⟨st, hg, fun _ h h' => absurd h' (hl h)⟩

/-- Forms after `x`, when `x` has no effect on the path. -/
theorem skip_ok (hc : v ∈ c) {x : Syn} {xs : List Syn} (hf : Fit straightH c v (x :: xs))
    (hvis : ∀ e ∈ x :: xs, Vis env c v True f e) (hx : assignsE x = [])
    {hl s h s'} (hi : Inv c s) (hfr : Fresh s (startsL (x :: xs)))
    (hv : duList f (x :: xs) hl s = some (h, s')) : h = hl ∧ ∀ m,
      Ok env.args c v True (assignsL (x :: xs)) s s'
        (fun p => ∃ ch, seqE (exec env m) xs ch = some p) := by
  simp only [duList] at hv
  split at hv
  · simp at hv
  · rename_i h1 s1 he
    obtain ⟨rfl, o1⟩ := hvis x (by simp) s h1 s1 hi hfr.head he
    have st := (o1 0).step
    obtain ⟨rfl, o2⟩ := list_ok hc xs hf.tail (fun e he => hvis e (by simp [he])) _ s1 h s' st.inv
      (hfr.tail hf st) hv
    have hl1 : v ∉ s.live → v ∉ s1.live := fun h h' => by
      rcases st.live h' with h' | h'
      · exact h h'
      · simp [hx] at h'
    refine ⟨by simp, fun m => ⟨by simpa [assignsL] using st.trans (o2 m).1.step, fun a => (o2 m).1.good (hl1 a),
      fun _ a => (o2 m).1.live trivial (hl1 a)⟩⟩

theorem clean_one {evs ch p} (hp : one evs ch = some p) (h : Clean args v evs) : Good args v p.1 := by
  rw [one_eq hp]; exact .inl h

/-- The visitor is right about every form of the fragment. -/
theorem visit_ok (hc : v ∈ c) : ∀ n e, Fit straightH c v [e] →
    Vis env c v True (duVisit env n) e ∧ Vis env c v False (duVisitTest env n) e := by
  intro n
  induction n with
  | zero => intro e _; exact ⟨fun s h s' _ _ h => by simp [duVisit] at h,
      fun s h s' _ _ h => by simp [duVisitTest] at h⟩
  | succ n ih =>
    intro e hfit
    constructor
    · obtain ⟨k, a, cs⟩ := e
      intro s h s' hi hfr hv
      have hs := hfit.wf _ (List.mem_singleton_self _)
      by_cases hl : k = .lambda
      · subst hl
        cases cs with
        | nil => simp [wfE, shape] at hs
        | cons l cs =>
          simp only [duVisit, head_mk, children_mk] at hv
          simp at hv
          obtain ⟨rfl, rfl⟩ := hv
          refine ⟨rfl, exec_succ fun m => ok_dead ((step_markAll _ hi).mono (by simp))
            (by rw [markAll_live]; exact id) ?_⟩
          rintro hl ha p ⟨ch, hp⟩
          simp only [exec, head_mk, children_mk] at hp
          refine clean_one hp ⟨by simp, ?_, by simp⟩
          simp
          exact fun hw => markAll_dead _ hi hw hl ha
      simp only [wfE, hl, decide_false, Bool.false_or, Bool.and_eq_true] at hs
      obtain ⟨⟨⟨hj, hsh⟩, hleaf⟩, -⟩ := hs
      have hf := hfit.children hl
      have hvis : ∀ e ∈ cs, Vis env c v True (duVisit env n) e := fun e he => (ih e (hf.mem he)).1
      have hvist : ∀ e ∈ cs, Vis env c v False (duVisitTest env n) e :=
        fun e he => (ih e (hf.mem he)).2
      have hA : ∀ w ∈ assignsL cs, w ∈ assignsE (.mk k a cs) := by
        intro w hw; simp [assignsE, hl, hw]
      have hfrc : Fresh s (startsL cs) := fun w hw h => hfr w hw (by simp [startsE, hl, h])
      have hfre : ∀ e ∈ cs, Fresh s (startsE e) := fun e he w hw h =>
        hfrc w hw (mem_startsL.2 ⟨e, he, h⟩)
      have hAe : ∀ e ∈ cs, ∀ w ∈ assignsE e, w ∈ assignsE (.mk k a cs) := fun e he w hw =>
        hA w (mem_assignsL.2 ⟨e, he, hw⟩)
      have hdef : (if duIgnored (.mk k a cs) = true then some (false, s)
            else duList (duVisit env n) cs false s) = some (h, s') → h = false ∧
          ((duIgnored (.mk k a cs) = true ∧ s' = s) ∨ (duIgnored (.mk k a cs) = false ∧
            duList (duVisit env n) cs false s = some (h, s'))) := by
        intro hv
        split at hv
        · rename_i hig; simp at hv; exact ⟨by simp [hv.1], .inl ⟨hig, hv.2.symm⟩⟩
        · rename_i hig
          exact ⟨(list_ok hc _ hf hvis _ s h s' hi hfrc hv).1, .inr ⟨by simpa using hig, hv⟩⟩
      cases k with
      | symboliclabel | label | break_ | symbolicgoto | while_ | doWhile | symbolicblock =>
        simp [straightH, jumps] at hj
      | lambda => exact absurd rfl hl
      | bindingid =>
        simp only [duVisit, head_mk, children_mk] at hv
        simp at hv
        obtain ⟨rfl, rfl⟩ := hv
        refine ⟨rfl, exec_succ fun m => ok_dead ((step_markUsed hi _ _).mono (by simp))
          (by rw [markUsed_live]; exact id) ?_⟩
        rintro hl ha p ⟨ch, hp⟩
        simp only [exec, head_mk, children_mk] at hp
        refine clean_one hp ⟨fun hna => ?_, by simp, by simp⟩
        simp
        rintro rfl
        rcases ha with ha | ha
        · revert ha; unfold DefUse.markUsed; split
          · simp [mem_del, Syn.attr]
          · intro ha; simp_all [Syn.attr]
        · rw [markUsed_live] at ha; exact hl ha
      | functionType =>
        match cs, hsh with
        | [d], _ =>
          simp only [duVisit, head_mk, children_mk] at hv
          obtain ⟨rfl, ⟨hig, -⟩ | ⟨-, hv⟩⟩ := hdef hv
          · simp [duIgnored, Syn.isLeaf, Syn.attr, isQuoted, head_mk] at hig hleaf
            simp [hig] at hleaf
          · obtain ⟨h1, hv, -⟩ := duList_one hv
            obtain ⟨-, o⟩ := hvis d (by simp) s h1 s' hi (hfre d (by simp)) hv
            refine ⟨rfl, exec_succ fun m => ?_⟩
            by_cases hd : d.head = .bindingid
            · refine ok_dead ((o 0).step.mono (hAe d (by simp))) (fun hl hl' => ?_) ?_
              · have := (o 1).live trivial hl hl' ([.use d.attr.id], .normal, [])
                  ⟨[], by simp [exec, hd, one]⟩ rfl
                simp at this
              · rintro hl ha p ⟨ch, hp⟩
                simp only [exec, head_mk, children_mk] at hp
                rw [ite_eq_left hd] at hp
                exact clean_one hp (by simp [Clean])
            · refine (o m).anti ?_ (hAe d (by simp))
              rintro p ⟨ch, hp⟩
              simp only [exec, head_mk, children_mk] at hp
              rw [ite_eq_right hd] at hp
              exact ⟨ch, hp⟩
      | return_ =>
        simp only [duVisit, head_mk, children_mk] at hv
        have hv : ∃ s1, duList (duVisit env n) cs false s = some (h, s1) ∧ s' = s1.kill := by
          match cs, hsh with
          | [], _ => simp at hv; exact ⟨s, by simp [duList, hv.1], hv.2.symm⟩
          | [d], _ =>
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
            obtain ⟨⟨h1, s1⟩, he, hv⟩ := hv
            simp at hv
            exact ⟨s1, by simp [duList, he, hv.1], hv.2.symm⟩
        obtain ⟨s1, hb, rfl⟩ := hv
        obtain ⟨rfl, o⟩ := list_ok hc _ hf hvis _ s h s1 hi hfrc hb
        refine ⟨rfl, exec_succ fun m => ok_dead ((o 0).1.step.kill.mono hA)
          (fun _ => by simp [DefUse.kill]) ?_⟩
        rintro hl ha p ⟨ch, hp⟩
        simp only [exec, head_mk, children_mk] at hp
        rcases thenE_cases hp with ⟨hp, -⟩ | ⟨ev, ch', q, h1, h2, h3, -⟩
        · exact (o m).1.good hl (alive_kill.1 ha) p ⟨ch, hp⟩
        · simp at h2; subst h2
          rw [h3]; simpa using (o m).1.good hl (alive_kill.1 ha) _ ⟨ch, h1⟩
      | call =>
        simp only [duVisit, head_mk, children_mk] at hv
        have hv : h = false ∧ duList (duVisit env n) cs false s = some (h, s') := by
          obtain ⟨rfl, ⟨hig, rfl⟩ | ⟨-, hv⟩⟩ := hdef hv
          · simp [duIgnored, Syn.isLeaf, Syn.attr, isQuoted, head_mk] at hig hleaf
            simp [hig] at hleaf; simp [hleaf, duList]
          · exact ⟨rfl, hv⟩
        obtain ⟨rfl, hv⟩ := hv
        obtain ⟨-, o⟩ := list_ok hc _ hf hvis _ s _ s' hi hfrc hv
        refine ⟨rfl, exec_succ fun m => ((o m).1.anti (fun _ h => h) hA).map ?_⟩
        rintro p ⟨ch, hp⟩
        simp only [exec, head_mk, children_mk] at hp
        rcases thenE_cases hp with ⟨hp, -⟩ | ⟨ev, ch', q, h1, h2, h3, -⟩
        · exact ⟨p, ⟨ch, hp⟩, rfl, id⟩
        · refine ⟨_, ⟨ch, h1⟩, ?_, fun _ => rfl⟩
          rw [h3]
          split at h2
          · simp at h2; simp [← h2]
          · simp [one_eq h2]
          · simp at h2
      | assign =>
        match cs, hsh with
        | [lhs, rhs], _ =>
          simp only [duVisit, head_mk, children_mk] at hv
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
          obtain ⟨⟨h1, s1⟩, hv, hv'⟩ := hv
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv'
          obtain ⟨rfl, rfl⟩ := hv'
          obtain ⟨rfl, o⟩ := hvis rhs (by simp) s h1 s1 hi (hfre rhs (by simp)) hv
          refine ⟨rfl, exec_succ fun m => ?_⟩
          by_cases hd : lhs.head = .bindingid
          · rw [ite_eq_left hd]
            have st := step_assign (v := v) (o m).step.inv lhs.attr.id
            have hone : v = lhs.attr.id → v ∉ assignsE rhs := by
              intro e hr
              have h1 := hfit.one
              have h2 := pos_of_mem (v := v) (l := assignsL [lhs, rhs]) (by simp [assignsL, hr])
              have h3 := pos_of_mem (v := v) (l := [lhs.attr.id]) (by simp [e])
              rw [assignsL, assignsL, List.append_nil, assignsE] at h1
              simp only [hd, ite_true, List.filter_append, List.length_append] at h1
              rw [ite_eq_right (by simp)] at h1
              omega
            refine ⟨((o m).step.trans st).mono ?_, ?_, ?_⟩
            · intro w hw
              rcases List.mem_append.1 hw with hw | hw
              · exact hAe rhs (by simp) w hw
              · simp at hw; simp [assignsE, hd, hw]
            · rintro hl ha p ⟨ch, hp⟩
              simp only [exec, head_mk, children_mk] at hp
              rw [ite_eq_left hd] at hp
              have g := (o m).good hl (st.alive ha)
              rcases thenE_cases hp with ⟨hp, -⟩ | ⟨ev, ch', q, h1, h2, h3, -⟩
              · exact g p ⟨ch, hp⟩
              · rw [h3, one_eq h2]
                refine (g _ ⟨ch, h1⟩).append (fun hv => ?_) (fun _ => good_asg _)
                have hw := (exec_within env v m rhs (hf.mem (by simp)) _ _ h1).1.1 hv
                simp
                exact fun e => hone e hw
            · rintro - hl hl' p ⟨ch, hp⟩ hn
              simp only [exec, head_mk, children_mk] at hp
              rw [ite_eq_left hd] at hp
              rcases thenE_cases hp with ⟨-, hn'⟩ | ⟨ev, ch', q, h1, h2, h3, -⟩
              · exact absurd hn hn'
              · rw [h3, one_eq h2]
                rcases st.live hl' with hl' | hl'
                · exact List.mem_append_left _ ((o m).live trivial hl hl' _ ⟨ch, h1⟩ rfl)
                · simp at hl'; simp [hl']
          · rw [ite_eq_right hd]
            refine ((o m).anti (fun _ h => h) (hAe rhs (by simp))).map ?_
            rintro p ⟨ch, hp⟩
            simp only [exec, head_mk, children_mk] at hp
            rw [ite_eq_right hd] at hp
            rcases thenE_cases hp with ⟨hp, -⟩ | ⟨ev, ch', q, h1, h2, h3, -⟩
            · exact ⟨p, ⟨ch, hp⟩, rfl, id⟩
            · exact ⟨_, ⟨ch, h1⟩, by simp [h3, one_eq h2], fun _ => rfl⟩
      | local_ =>
        simp only [duVisit, head_mk, children_mk] at hv
        simp at hv
        obtain ⟨rfl, rfl⟩ := hv
        have := step_declares (v := v) cs hi
        refine ⟨rfl, exec_succ fun m => ok_dead (this.1.mono (by simp)) (by simp only [this.2]; exact id) ?_⟩
        rintro hl ha p ⟨ch, hp⟩
        simp only [exec, head_mk, children_mk] at hp
        exact clean_one hp (by simp [Clean])
      | decl =>
        match cs, hsh with
        | [x, ty], _ =>
          simp only [duVisit, head_mk, children_mk] at hv
          obtain ⟨rfl, o⟩ := hvis ty (by simp) s h s' hi (hfre ty (by simp)) hv
          refine ⟨rfl, exec_succ fun m => (o m).anti ?_ (hAe ty (by simp))⟩
          rintro p ⟨ch, hp⟩
          simp only [exec, head_mk, children_mk] at hp
          exact ⟨ch, hp⟩
      | functionDecl =>
        match cs, hsh with
        | d :: ds, _ =>
          simp only [duVisit, head_mk, children_mk] at hv
          split at hv
          · rename_i hw
            exact absurd (by simp [startsE]) (hfr d.attr.id (by simpa using hw))
          · split at hv
            · rename_i lams hck
              simp at hv
              obtain ⟨rfl, rfl⟩ := hv
              refine ⟨rfl, exec_succ fun m => ok_dead ((step_markAll _ hi).mono (by simp))
                (by rw [markAll_live]; exact id) ?_⟩
              rintro hl ha p ⟨ch, hp⟩
              simp only [exec, head_mk, children_mk, hck] at hp
              refine clean_one hp ⟨by simp, ?_, by simp⟩
              have := fun hw => markAll_dead (v := v) _ hi hw hl ha
              simpa using this
            · rename_i hck
              simp at hv
              obtain ⟨rfl, rfl⟩ := hv
              refine ⟨rfl, exec_succ fun m => (ok_refl hi ?_).anti (fun _ h => h) (by simp)⟩
              rintro p ⟨ch, hp⟩
              simp only [exec, head_mk, children_mk, hck] at hp
              simp [one_eq hp]
      | methodDefs =>
        match cs, hsh with
        | d :: ds, hsh =>
          simp only [duVisit, head_mk, children_mk] at hv
          simp [shape] at hsh
          have hne : v ≠ d.attr.id := fun e => hfit.fn (by simp [fnamesL, fnamesE, e])
          obtain ⟨s0, hs0, st0, hl0, hfr0⟩ : ∃ s0, s0 = (if d.head = .bindingid then s.assign d.attr.id
              else s) ∧ Step c v (assignsE (.mk .methodDefs a (d :: ds))) s s0 ∧
              (v ∉ s.live → v ∉ s0.live) ∧ Fresh s0 (startsL (d :: ds)) := by
            refine ⟨_, rfl, ?_⟩
            by_cases hd : d.head = .bindingid
            · rw [ite_eq_left hd]
              have st := step_assign (v := v) hi d.attr.id
              refine ⟨st.mono (by simp [assignsE, hd]), fun h h' => ?_, fun w hw h' => ?_⟩
              · rcases st.live h' with h' | h'
                · exact h h'
                · simp at h'; exact hne h'
              · rcases st.seen w hw with hw | ⟨hw, -⟩
                · exact hfrc w hw h'
                · simp at hw; subst hw; exact hsh.2 h'
            · rw [ite_eq_right hd]
              exact ⟨(Step.refl hi).mono (by simp), id, hfrc⟩
          rw [← hs0] at hv
          obtain ⟨rfl, o⟩ := skip_ok hc hf hvis hsh.1 st0.inv hfr0 hv
          refine ⟨rfl, exec_succ fun m => ⟨(st0.trans (o m).step).mono (by
              intro w hw; exact (List.mem_append.1 hw).elim id (hA w)), ?_, ?_⟩⟩
          all_goals
            have hb : ∀ ch q, one (if d.head = .bindingid then [Ev.asg d.attr.id] else []) ch = some q →
                Clean env.args v q.1 := by
              intro ch q hq
              rw [one_eq hq]; split <;> simp [Clean, hne]
          · rintro hl ha p ⟨ch, hp⟩
            simp only [exec, head_mk, children_mk] at hp
            rcases thenE_cases hp with ⟨hp, -⟩ | ⟨ev, ch', q, h1, h2, h3, -⟩
            · exact (o m).good (hl0 hl) ha p ⟨ch, hp⟩
            · rw [h3]
              refine ((o m).good (hl0 hl) ha _ ⟨ch, h1⟩).append (fun _ => ⟨(hb _ _ h2).2.2, ?_⟩)
                (fun _ => .inl (hb _ _ h2))
              rw [one_eq h2]; split <;> simp
          · rintro - hl hl' p ⟨ch, hp⟩ hn
            simp only [exec, head_mk, children_mk] at hp
            rcases thenE_cases hp with ⟨-, hn'⟩ | ⟨ev, ch', q, h1, h2, h3, -⟩
            · exact absurd hn hn'
            · rw [h3]; exact List.mem_append_left _ ((o m).live trivial (hl0 hl) hl' _ ⟨ch, h1⟩ rfl)
      | noMethodDefs =>
        match cs, hsh with
        | d :: ds, _ =>
          simp only [duVisit, head_mk, children_mk] at hv
          simp at hv
          obtain ⟨rfl, rfl⟩ := hv
          have st := step_assign (v := v) hi d.attr.id
          refine ⟨rfl, exec_succ fun m => ⟨st.mono (by simp [assignsE]), ?_, ?_⟩⟩
          · rintro hl ha p ⟨ch, hp⟩
            simp only [exec, head_mk, children_mk] at hp
            rw [one_eq hp]; exact good_asg _
          · rintro - hl hl' p ⟨ch, hp⟩ -
            simp only [exec, head_mk, children_mk] at hp
            rw [one_eq hp]
            rcases st.live hl' with hl' | hl'
            · exact absurd hl' hl
            · simpa using hl'
      | method =>
        match cs, hsh with
        | d :: ds, hsh =>
          simp only [duVisit, head_mk, children_mk] at hv
          simp [shape] at hsh
          obtain ⟨rfl, ⟨hig, -⟩ | ⟨-, hv⟩⟩ := hdef hv
          · simp [duIgnored, Syn.isLeaf, Syn.attr, isQuoted, head_mk] at hig hleaf
            simp [hig] at hleaf
          · obtain ⟨-, o⟩ := skip_ok hc hf hvis hsh hi hfrc hv
            refine ⟨rfl, exec_succ fun m => (o m).anti ?_ hA⟩
            rintro p ⟨ch, hp⟩
            simp only [exec, head_mk, children_mk] at hp
            exact ⟨ch, hp⟩
      | and | or =>
        simp only [duVisit, head_mk, children_mk] at hv
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
        obtain ⟨ts, hts, hv⟩ := hv
        obtain ⟨f1, a1, s1, -⟩ := flatten_fit (by simp) _ hts hf
        rw [← a1] at hA; rw [← s1] at hfrc
        have hvis : ∀ e ∈ ts, Vis env c v True (duVisit env n) e := fun e he => (ih e (f1.mem he)).1
        have hex := fun m p => and_path (env := env) (m := m) (a := a) (p := p) (by simp) hts
        cases ts with
        | nil =>
          simp at hv
          obtain ⟨rfl, rfl⟩ := hv
          refine ⟨rfl, exec_succ fun m => (ok_refl hi ?_).anti (hex m) (by simp)⟩
          rintro p ⟨ch, h⟩; simp [termsE] at h; simp [← h]
        | cons t ts =>
          simp only [Option.bind_eq_some_iff] at hv
          obtain ⟨⟨h1, s1⟩, he, ⟨prevs, h2, s2⟩, ht, hv⟩ := hv
          obtain ⟨rfl, o1⟩ := hvis t (by simp) s h1 s1 hi hfrc.head he
          have st := (o1 0).step
          obtain ⟨rfl, q, hq, hlv, o2⟩ := terms_ok hc ts f1.tail (fun e he => hvis e (by simp [he]))
            [] _ s1 prevs h2 s2 st.inv (hfrc.tail f1 st) ht
          simp at hq; subst hq
          simp at hv
          obtain ⟨rfl, rfl⟩ := hv
          refine ⟨rfl, exec_succ fun m => ?_⟩
          refine ((o1 m).seq (o2 m) (S := startsE t) (S' := startsL ts)
            (fun p ⟨ch, hp⟩ => (exec_within env v m t f1.head ch p hp).1)
            (fun p ⟨ch, hp⟩ => termsE_within f1.tail hp) (f1.sep hc)).anti ?_
            (fun w hw => hA w (by simpa [assignsL] using hw))
          intro p hp
          obtain ⟨ch, hp⟩ := hex m p hp
          rcases termsE_cases hp with ⟨q, hp, h3, h4⟩ | ⟨ev, ch', ch'', q, h1, h2, h3, h4⟩
          · exact .inl ⟨q, ⟨ch, hp⟩, h3, h4, .inr (.inr hlv)⟩
          · exact .inr ⟨_, q, ⟨ch, h1⟩, rfl, ⟨ch'', h2⟩, h3, h4⟩
      | if_ | elseif =>
        match cs, hsh with
        | d :: ds, _ =>
          simp only [duVisit, head_mk, children_mk] at hv
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
          obtain ⟨⟨h1, s1⟩, he, ⟨h2, s2⟩, hb, hv⟩ := hv
          obtain ⟨rfl, o1⟩ := hvist d (by simp) s h1 s1 hi hfrc.head he
          have st := (o1 0).step.kill
          have hk : v ∉ s1.kill.live := by simp [DefUse.kill]
          obtain ⟨rfl, st2, l2, g2⟩ := branches_ok hc ds hf.tail (fun e he => hvis e (by simp [he])) _
            s1.kill h2 s2 st.inv (hfrc.tail hf st) hb
          simp at hv
          obtain ⟨rfl, rfl⟩ := hv
          have stt := st.trans st2
          refine ⟨rfl, exec_succ fun m => ok_dead ((stt.restore hi).mono (by
              simpa [assignsL] using hA)) (fun h h' => h (restore_live h')) ?_⟩
          rintro hl ha p ⟨ch, hp⟩
          have ha := alive_restore hl ha
          simp only [exec, head_mk, children_mk] at hp
          have g1 := (o1 m).good hl (alive_kill.1 (st2.alive ha))
          rcases thenE_cases hp with ⟨hp, -⟩ | ⟨ev, ch', q, h1, h2, h3, -⟩
          · exact g1 p ⟨ch, hp⟩
          · have hsub : Sub (exec env m) ds q.1 := by
              split at h2
              · split at h2
                · exact Sub.single (by simp) h2
                · rw [one_eq h2]; exact .nil
              · split at h2
                · exact Sub.single (by simp) h2
                · rw [one_eq h2]; exact .nil
              · simp at h2
            have hw := (exec_within env v m d hf.head _ _ h1).1
            have hw' := hsub.within fun e he ch p hp => (exec_within env v m e (hf.tail.mem he) ch p hp).1
            rw [h3]
            refine (g1 _ ⟨ch, h1⟩).append (fun hv => ?_) (fun _ => g2 m hk ha _ hsub)
            have := hf.sep hc (hw.1 hv)
            exact ⟨fun h => this.1 (hw'.1 h), fun h => this.2 (hw'.2 h)⟩
      | trycatchelse | tryfinally =>
        have hv : ∃ s1, duBranches (duVisit env n) cs false s = some (h, s1) ∧
            s' = if h then s1 else s1.restore s.live := by
          simp only [duVisit, head_mk, children_mk] at hv
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
          obtain ⟨⟨h1, s1⟩, hb, hv⟩ := hv
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl, rfl⟩ := hv
          exact ⟨s1, hb, rfl⟩
        obtain ⟨s1, hb, rfl⟩ := hv
        obtain ⟨rfl, st, -, g⟩ := branches_ok hc cs hf hvis _ s h s1 hi hfrc hb
        simp only [Bool.false_eq_true, ite_false]
        refine ⟨trivial, exec_succ fun m => ok_dead ((st.restore hi).mono hA)
          (fun h h' => h (restore_live h')) ?_⟩
        rintro hl ha p ⟨ch, hp⟩
        refine g m hl (alive_restore hl ha) _ ?_
        exact try_sub hsh hp (by simp)
      | block =>
        simp only [duVisit, head_mk, children_mk] at hv
        have hv : h = false ∧ duList (duVisit env n) cs false s = some (h, s') := by
          obtain ⟨rfl, ⟨hig, rfl⟩ | ⟨-, hv⟩⟩ := hdef hv
          · simp [duIgnored, Syn.isLeaf, Syn.attr, isQuoted, head_mk] at hig hleaf
            simp [hig] at hleaf; simp [hleaf, duList]
          · exact ⟨rfl, hv⟩
        obtain ⟨rfl, hv⟩ := hv
        obtain ⟨-, o⟩ := list_ok hc _ hf hvis _ s _ s' hi hfrc hv
        refine ⟨rfl, exec_succ fun m => (o m).1.anti ?_ hA⟩
        rintro p ⟨ch, hp⟩
        simp only [exec, head_mk, children_mk] at hp
        exact ⟨ch, blockE_seq (fun e he ch p hp => (exec_within env v m e (hf.mem he) ch p hp).2) hp⟩
      | _ =>
        simp only [duVisit, head_mk, children_mk] at hv
        obtain ⟨rfl, ⟨hig, rfl⟩ | ⟨hig, hv⟩⟩ := hdef hv
        · refine ⟨rfl, exec_succ fun m => (ok_refl hi ?_).anti (fun _ h => h) (by simp)⟩
          rintro p ⟨ch, hp⟩
          simp only [exec, head_mk, children_mk, hig, ite_true] at hp
          simp [one_eq hp]
        · obtain ⟨-, o⟩ := list_ok hc _ hf hvis _ s _ s' hi hfrc hv
          refine ⟨rfl, exec_succ fun m => (o m).1.anti ?_ hA⟩
          rintro p ⟨ch, hp⟩
          simp only [exec, head_mk, children_mk, hig, Bool.false_eq_true, ite_false] at hp
          exact ⟨ch, hp⟩
    · intro s h s' hi hfr hv
      have fallback : duVisit env n e s = some (h, s') → h = false ∧ ∀ m,
          Ok env.args c v False (assignsE e) s s' (fun p => ∃ ch, exec env m e ch = some p) :=
        fun hv => ((ih e hfit).1 s h s' hi hfr hv).imp_right fun o m => (o m).weak
      obtain ⟨k, a, cs⟩ := e
      by_cases hk : k = .and ∨ k = .block
      · have hl : k ≠ .lambda := by rintro rfl; simp at hk
        have hf := hfit.children hl
        have hA : ∀ w ∈ assignsL cs, w ∈ assignsE (.mk k a cs) := by
          intro w hw; simp [assignsE, hl, hw]
        have hfrc : Fresh s (startsL cs) := fun w hw h => hfr w hw (by simp [startsE, hl, h])
        rcases hk with rfl | rfl
        · simp only [duVisitTest, head_mk, children_mk] at hv
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
          obtain ⟨ts, hts, hv⟩ := hv
          obtain ⟨f1, a1, s1, -⟩ := flatten_fit (by simp) _ hts hf
          rw [← a1] at hA; rw [← s1] at hfrc
          obtain ⟨rfl, o⟩ := list_ok hc ts f1 (fun e he => (ih e (f1.mem he)).1) _ s h s' hi hfrc hv
          refine ⟨rfl, exec_succ fun m => (o m).2.anti ?_ hA⟩
          exact fun p hp => and_path (.inl rfl) hts hp
        · simp only [duVisitTest, head_mk, children_mk] at hv
          split at hv
          · exact fallback hv
          · rename_i l hlast
            have hcs : cs = cs.dropLast ++ [l] := by
              rw [List.getLast?_eq_some_iff] at hlast
              obtain ⟨ys, rfl⟩ := hlast; simp
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
            obtain ⟨⟨h1, s1⟩, hd, ⟨h2, s2⟩, ht, hv⟩ := hv
            have hf' := hf
            rw [hcs] at hf' hfrc
            obtain ⟨rfl, rfl, o⟩ := list_test_ok hc (g := duVisitTest env n)
              (ih l (hf.mem (by rw [hcs]; simp))).2 _ hf'
              (fun e he => (ih e (hf'.mem (List.mem_append_left _ he))).1) _ s h1 s1 h2 s2 hi hfrc hd ht
            simp at hv
            obtain ⟨rfl, rfl⟩ := hv
            rw [← hcs] at o
            refine ⟨rfl, exec_succ fun m => (o m).anti ?_ hA⟩
            rintro p ⟨ch, hp⟩
            simp only [exec, head_mk, children_mk] at hp
            exact ⟨ch, blockE_seq (fun e he ch p hp => (exec_within env v m e (hf.mem he) ch p hp).2) hp⟩
      · refine fallback ?_
        simp only [not_or] at hk
        cases k <;> first | exact absurd rfl hk.1 | exact absurd rfl hk.2 | simpa only [duVisitTest, head_mk] using hv

/-- The claims of the pass hold on every path of the fragment. -/
theorem claimed_good {i : Input} (hw : i.wf straightH = true) (hcl : i.claimed) {evs : List Ev}
    (hr : i.runs evs) : Good i.env.args i.v evs := by
  simp only [Input.wf, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at hw
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hw
  have hf : Fit straightH i.cands i.v i.body := ⟨mem_wfL.1 h1, h2, h4, h5⟩
  obtain ⟨n, h, s, hd, -, hl⟩ := hcl
  obtain ⟨m, ch, x, ch', hr⟩ := hr
  obtain ⟨-, o⟩ := list_ok h3 i.body hf (fun e he => (visit_ok h3 n e (hf.mem he)).1) _ _ h s
    ⟨by simp [DefUse.init]⟩ (by simp [Fresh, DefUse.init]) hd
  exact (o m).1.good (by simp [DefUse.init]) hl.symm _ ⟨ch, hr⟩

/-- Without jumps, a local that is marked as always defined has a value at every read. -/
def definedOnStraight : Prop := DefinedOn straightH
/-- Without jumps, a variable without a box does not change after a closure captured it. -/
def frozenOnStraight : Prop := FrozenOn straightH

theorem definedStraight : definedOnStraight := fun _ hw hcl ha _ hr =>
  good_defined (claimed_good hw hcl hr) ha
theorem frozenStraight : frozenOnStraight := fun _ hw hcl _ hr => good_frozen (claimed_good hw hcl hr)

end JuliaLean.Proofs.JuliaLowering.src.binding_analysis
