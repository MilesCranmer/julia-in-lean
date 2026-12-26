import JuliaLean.Proofs.JuliaLowering.src.binding_analysis.Straight

/-!
The always-defined claim of the def-use analysis for code with loops, `@goto` and labeled blocks,
but without `break`.

The proof is the one of `Straight.lean` for a weaker fact. While `v` is not in `live`, every path
through a form reads `v` only after it assigned `v` itself. So forms can run in any order and any
number of times.
-/

namespace JuliaLean.Proofs.JuliaLowering.src.binding_analysis.Jumps

open JuliaLean.JuliaLowering.scope

variable {o : H → Bool} {c : List Nat} {v : Nat}

/-! ### Values -/

/-- Whether `v` has a value after the events. -/
def val (v : Nat) : Bool → List Ev → Bool
  | a, [] => a
  | a, .use _ :: evs | a, .cap _ :: evs => val v a evs
  | a, .asg w :: evs => val v (a || w == v) evs
  | a, .decl w :: evs => val v (a && w != v) evs

theorem ok_append (x y : List Ev) : ∀ a, definedOk v a (x ++ y) =
    (definedOk v a x && definedOk v (val v a x) y) := by
  induction x with
  | nil => intro a; rfl
  | cons e x ih => intro a; cases e <;> simp [definedOk, val, ih, Bool.and_assoc]
theorem val_append (x y : List Ev) : ∀ a, val v a (x ++ y) = val v (val v a x) y := by
  induction x with
  | nil => intro a; rfl
  | cons e x ih => intro a; cases e <;> simp [val, ih]
theorem mono (x : List Ev) : (definedOk v false x = true → ∀ a, definedOk v a x = true) ∧
    (val v false x = true → ∀ a, val v a x = true) := by
  have key : ∀ a b, (a = true → b = true) → (definedOk v a x = true → definedOk v b x = true) ∧
      (val v a x = true → val v b x = true) := by
    induction x with
    | nil => intro a b h; exact ⟨fun _ => rfl, h⟩
    | cons e x ih =>
      intro a b h
      cases e <;> simp only [definedOk, val, Bool.and_eq_true]
      · exact ⟨fun h' => ⟨by revert h'; cases a <;> cases b <;> simp_all, (ih a b h).1 h'.2⟩, (ih a b h).2⟩
      · exact ⟨fun h' => ⟨by revert h'; cases a <;> cases b <;> simp_all, (ih a b h).1 h'.2⟩, (ih a b h).2⟩
      · exact ih _ _ (by cases a <;> cases b <;> simp_all)
      · exact ih _ _ (by cases a <;> cases b <;> simp_all)
  exact ⟨fun h a => (key false a (by simp)).1 h, fun h a => (key false a (by simp)).2 h⟩
/-- After the assignment every read is fine until `v` is declared again. -/
theorem kept (x : List Ev) (h : .decl v ∉ x) : definedOk v true x = true ∧ val v true x = true := by
  induction x with
  | nil => simp [definedOk, val]
  | cons e x ih =>
    simp only [List.mem_cons, not_or] at h
    have ih := ih h.2
    cases e with
    | decl w =>
      have : w ≠ v := fun e => h.1 (by rw [e])
      have : (w != v) = true := by simp [this]
      simp only [definedOk, val, Bool.true_and, this]; exact ih
    | _ => simp [definedOk, val, ih]
theorem ok_seq {x y : List Ev} (h : definedOk v false x = true) (h' : definedOk v false y = true) :
    definedOk v false (x ++ y) = true := by
  rw [ok_append, h, (mono y).1 h']; rfl

/-! ### Paths -/

/-- What holds for every form without `break`: it declares only what is written in it. -/
def Tidy (v : Nat) (S : List Nat) (p : Path) : Prop := (.decl v ∈ p.1 → v ∈ S) ∧ ∀ l, p.2.1 ≠ .brk l

variable {S : List Nat} {f : Syn → List Bool → Option Path}

theorem seqE_tidy {cs : List Syn} (hf : ∀ e ∈ cs, ∀ ch p, f e ch = some p → Tidy v S p) :
    ∀ {ch p}, seqE f cs ch = some p → Tidy v S p := by
  induction cs with
  | nil => intro ch p h; simp [seqE] at h; subst h; simp [Tidy]
  | cons e es ih =>
    intro ch p h
    rcases seqE_cases h with ⟨h, -⟩ | ⟨ev, ch', q, h1, h2, h3, h4⟩
    · exact hf e (by simp) _ _ h
    · have a := hf e (by simp) _ _ h1
      have b := ih (fun e he => hf e (by simp [he])) h2
      exact ⟨by rw [h3]; exact fun hd => (List.mem_append.1 hd).elim a.1 b.1, by rw [h4]; exact b.2⟩
theorem termsE_tidy {cs : List Syn} (hf : ∀ e ∈ cs, ∀ ch p, f e ch = some p → Tidy v S p) :
    ∀ {ch p}, termsE f cs ch = some p → Tidy v S p := by
  induction cs with
  | nil => intro ch p h; simp [termsE] at h; subst h; simp [Tidy]
  | cons e es ih =>
    intro ch p h
    rcases termsE_cases h with ⟨q, h, h3, h4⟩ | ⟨ev, ch', ch'', q, h1, h2, h3, h4⟩
    · have a := hf e (by simp) _ _ h
      exact ⟨by rw [h3]; exact a.1, by rw [h4]; exact a.2⟩
    · have a := hf e (by simp) _ _ h1
      have b := ih (fun e he => hf e (by simp [he])) h2
      exact ⟨by rw [h3]; exact fun hd => (List.mem_append.1 hd).elim a.1 b.1, by rw [h4]; exact b.2⟩
theorem thenE_tidy {r : Option Path} {g : List Bool → Option Path} (hr : ∀ q, r = some q → Tidy v S q)
    (hg : ∀ ch q, g ch = some q → Tidy v S q) {p} (h : thenE r g = some p) : Tidy v S p := by
  rcases thenE_cases h with ⟨h, -⟩ | ⟨ev, ch', q, h1, h2, h3, h4⟩
  · exact hr _ h
  · have a := hr _ h1
    have b := hg _ _ h2
    exact ⟨by rw [h3]; exact fun hd => (List.mem_append.1 hd).elim a.1 b.1, by rw [h4]; exact b.2⟩

theorem afterLabel_sub {l : NameKey} {all rest : List Syn} (h : afterLabel l all = some rest) :
    ∀ e ∈ rest, e ∈ all := by
  induction all with
  | nil => simp [afterLabel] at h
  | cons x xs ih =>
    simp only [afterLabel] at h
    split at h
    · simp at h; subst h; exact fun e he => List.mem_cons_of_mem _ he
    · exact fun e he => List.mem_cons_of_mem _ (ih h e he)

/-- A path through a block is a chain of paths from the start or from a label. -/
theorem blockE_ind {P : Path → Prop} {G : List Syn → Prop} {all : List Syn}
    (hG : ∀ l rest, afterLabel l all = some rest → G rest)
    (hs : ∀ cur, G cur → ∀ ch p, seqE f cur ch = some p → P p)
    (hj : ∀ ev l ch p, P (ev, .goto l, ch) → P p → P (ev ++ p.1, p.2)) :
    ∀ n cur, G cur → ∀ ch p, blockE f all n cur ch = some p → P p := by
  intro n
  induction n with
  | zero => intro cur _ ch p h; simp [blockE] at h
  | succ n ih =>
    intro cur hc ch p h
    simp only [blockE] at h
    split at h
    · rename_i ev l ch' he
      split at h
      · simp at h; subst h; exact hs cur hc _ _ he
      · rename_i rest hr
        split at h
        · simp at h
        · rename_i ev' x ch'' hb
          simp at h; subst h
          exact hj _ _ _ _ (hs cur hc _ _ he) (ih rest (hG _ _ hr) _ _ hb)
    · exact hs cur hc _ _ h

theorem loopE_ind {P : Path → Prop} {g : List Bool → Option (Bool × Path)}
    (hg : ∀ ch b p, g ch = some (b, p) → P p)
    (hj : ∀ ev ch p, P (ev, .normal, ch) → P p → P (ev ++ p.1, p.2)) :
    ∀ n ch p, loopE g n ch = some p → P p := by
  intro n
  induction n with
  | zero => intro ch p h; simp [loopE] at h
  | succ n ih =>
    intro ch p h
    simp only [loopE] at h
    split at h
    · simp at h
    · rename_i ev ch' he
      split at h
      · simp at h
      · rename_i hl
        simp at h; subst h
        exact hj _ _ _ (hg _ _ _ he) (ih _ _ hl)
    · rename_i he
      simp at h; subst h
      exact hg _ _ _ he

theorem andE_cases {e : Syn} {es : List Syn} {ch b p} (h : andE f (e :: es) ch = some (b, p)) :
    (b = false ∧ ∃ q, f e ch = some q ∧ p.1 = q.1 ∧ p.2.1 = q.2.1) ∨
      ∃ ev ch' ch'' q, f e ch = some (ev, .normal, ch') ∧
      andE f es ch'' = some (b, q) ∧ p.1 = ev ++ q.1 ∧ p.2.1 = q.2.1 := by
  simp only [andE] at h
  split at h
  · simp at h
  · simp at h
  · rename_i he
    simp at h; obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨rfl, _, he, rfl, rfl⟩
  · rename_i he
    split at h
    · simp at h
    · rename_i hes
      simp at h; obtain ⟨rfl, rfl⟩ := h
      exact .inr ⟨_, _, _, _, he, hes, rfl, rfl⟩
  · rename_i hr
    simp at h; obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨rfl, _, hr, rfl, rfl⟩
theorem andE_tidy {cs : List Syn} (hf : ∀ e ∈ cs, ∀ ch p, f e ch = some p → Tidy v S p) :
    ∀ {ch b p}, andE f cs ch = some (b, p) → Tidy v S p := by
  induction cs with
  | nil => intro ch b p h; simp [andE] at h; obtain ⟨rfl, rfl⟩ := h; simp [Tidy]
  | cons e es ih =>
    intro ch b p h
    rcases andE_cases h with ⟨-, q, h, h3, h4⟩ | ⟨ev, ch', ch'', q, h1, h2, h3, h4⟩
    · have a := hf e (by simp) _ _ h
      exact ⟨by rw [h3]; exact a.1, by rw [h4]; exact a.2⟩
    · have a := hf e (by simp) _ _ h1
      have b := ih (fun e he => hf e (by simp [he])) h2
      exact ⟨by rw [h3]; exact fun hd => (List.mem_append.1 hd).elim a.1 b.1, by rw [h4]; exact b.2⟩

theorem tidy_join {ev : List Ev} {x : Exit} {ch : List Bool} {p : Path} (a : Tidy v S (ev, x, ch))
    (b : Tidy v S p) : Tidy v S (ev ++ p.1, p.2) :=
  ⟨fun hd => (List.mem_append.1 hd).elim a.1 b.1, b.2⟩

/-- One round of a `while` loop. -/
theorem while_cases {g : Syn → List Bool → Option Path} {n : Nat} {d : Syn} {cs : List Syn} {ch b p}
    (h : (match condE g n d ch with
        | some (true, r) => (thenE (some r) (seqE g cs)).map (true, ·)
        | r => r) = some (b, p)) :
    (∃ b, condE g n d ch = some (b, p)) ∨ ∃ ev ch' q, condE g n d ch = some (true, ev, .normal, ch') ∧
      seqE g cs ch' = some q ∧ p.1 = ev ++ q.1 ∧ p.2.1 = q.2.1 := by
  split at h
  · rename_i r hr
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨q, h, h'⟩ := h
    simp at h'; obtain ⟨rfl, rfl⟩ := h'
    rcases thenE_cases h with ⟨h, -⟩ | ⟨ev, ch', q', h1, h2, h3, h4⟩
    · simp at h; subst h; exact .inl ⟨_, hr⟩
    · simp at h1; subst h1; exact .inr ⟨ev, ch', q', hr, h2, h3, h4⟩
  · exact .inl ⟨b, h⟩

theorem doWhile_cases {g : Syn → List Bool → Option Path} {cs : List Syn} {ch b p}
    (h : (match seqE g cs ch with
        | none => none
        | some (ev, .normal, b :: ch) => some (b, ev, .normal, ch)
        | some (_, .normal, []) => none
        | some r => some (false, r)) = some (b, p)) :
    ∃ q, seqE g cs ch = some q ∧ p.1 = q.1 ∧ p.2.1 = q.2.1 := by
  split at h
  · simp at h
  · rename_i hr; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨_, hr, rfl, rfl⟩
  · simp at h
  · rename_i hr; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨_, hr, rfl, rfl⟩

/-- `exec` only declares what is written in the form, and does not leave a block around it. -/
theorem exec_tidy (env : DuEnv) (v : Nat) : ∀ n e, Fit noBreakH c v [e] →
    ∀ ch p, exec env n e ch = some p → Tidy v (startsE e) p := by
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
        rw [one_eq h]; simp [Tidy]
    simp only [wfE, hl, decide_false, Bool.false_or, Bool.and_eq_true] at hs
    obtain ⟨⟨⟨hj, hsh⟩, hleaf⟩, -⟩ := hs
    have hfitc := hfit.children hl
    have hmem : ∀ e ∈ cs, ∀ ch p, exec env n e ch = some p → Tidy v (startsE (.mk k a cs)) p :=
      fun e he ch p hp => by
        have := ih e (hfitc.mem he) ch p hp
        exact ⟨fun hd => by simp [startsE, hl, mem_startsL.2 ⟨e, he, this.1 hd⟩], this.2⟩
    have hseq : ∀ ds, (∀ d ∈ ds, d ∈ cs) → ∀ ch p, seqE (exec env n) ds ch = some p →
        Tidy v (startsE (.mk k a cs)) p := fun ds hd ch p hp =>
      seqE_tidy (fun e he => hmem e (hd e he)) hp
    have hnil : ∀ ch p, one [] ch = some p → Tidy v (startsE (.mk k a cs)) p := by
      intro ch p h; rw [one_eq h]; simp [Tidy]
    have hts : k = .and ∨ k = .or → ∀ ts, flattenEx k n cs = some ts →
        ∀ e ∈ ts, ∀ ch p, exec env n e ch = some p → Tidy v (startsE (.mk k a cs)) p := by
      intro hk ts hts e he ch p hp
      obtain ⟨f1, -, s1, -⟩ := flatten_fit hk _ hts hfitc
      have := ih e (f1.mem he) ch p hp
      refine ⟨fun hd => ?_, this.2⟩
      have := mem_startsL.2 ⟨e, he, this.1 hd⟩
      rw [s1] at this
      simp [startsE, hl, this]
    cases k with
    | break_ => simp [noBreakH] at hj
    | lambda => exact absurd rfl hl
    | bindingid =>
      simp only [exec, head_mk, children_mk] at h
      rw [one_eq h]; simp [Tidy]
    | symbolicgoto =>
      simp only [exec, head_mk, children_mk] at h
      simp at h; subst h; simp [Tidy]
    | functionType =>
      match cs, hsh with
      | [d], _ =>
        simp only [exec, head_mk, children_mk] at h
        by_cases hd : d.head = .bindingid
        · rw [ite_eq_left hd] at h; exact hnil _ _ h
        · rw [ite_eq_right hd] at h; exact hmem d (by simp) _ _ h
    | return_ =>
      simp only [exec, head_mk, children_mk] at h
      refine thenE_tidy (fun q hq => hseq cs (fun _ h => h) _ _ hq) (fun ch q hq => ?_) h
      simp at hq; subst hq; simp [Tidy]
    | call =>
      simp only [exec, head_mk, children_mk] at h
      refine thenE_tidy (fun q hq => hseq cs (fun _ h => h) _ _ hq) (fun ch q hq => ?_) h
      split at hq
      · simp at hq; subst hq; simp [Tidy]
      · exact hnil _ _ hq
      · simp at hq
    | assign =>
      match cs, hsh with
      | [lhs, rhs], _ =>
        simp only [exec, head_mk, children_mk] at h
        refine thenE_tidy (fun q hq => hmem rhs (by simp) _ _ hq) (fun ch q hq => ?_) h
        rw [one_eq hq]; split <;> simp [Tidy]
    | local_ =>
      simp only [exec, head_mk, children_mk] at h
      rw [one_eq h]
      refine ⟨?_, by simp⟩
      simp only [startsE]
      simp
      intro x hx hx' he
      exact .inl ⟨x, ⟨hx, hx'⟩, he⟩
    | decl =>
      match cs, hsh with
      | [x, ty], _ =>
        simp only [exec, head_mk, children_mk] at h
        exact hmem ty (by simp) _ _ h
    | functionDecl =>
      match cs, hsh with
      | d :: ds, _ =>
        simp only [exec, head_mk, children_mk] at h
        split at h
        · rw [one_eq h]; simp [Tidy]
        · exact hnil _ _ h
    | methodDefs =>
      match cs, hsh with
      | d :: ds, _ =>
        simp only [exec, head_mk, children_mk] at h
        refine thenE_tidy (fun q hq => hseq ds (by simp +contextual) _ _ hq) (fun ch q hq => ?_) h
        rw [one_eq hq]; split <;> simp [Tidy]
    | noMethodDefs =>
      match cs, hsh with
      | d :: ds, _ =>
        simp only [exec, head_mk, children_mk] at h
        rw [one_eq h]; simp [Tidy]
    | method =>
      match cs, hsh with
      | d :: ds, _ =>
        simp only [exec, head_mk, children_mk] at h
        exact hseq ds (by simp +contextual) _ _ h
    | and | or =>
      simp only [exec, head_mk, children_mk] at h
      split at h
      · simp at h
      · rename_i ts ht
        exact termsE_tidy (hts (by simp) ts ht) h
    | if_ | elseif =>
      match cs, hsh with
      | d :: ds, _ =>
        simp only [exec, head_mk, children_mk] at h
        refine thenE_tidy (fun q hq => hmem d (by simp) _ _ hq) (fun ch q hq => ?_) h
        split at hq
        · split at hq
          · exact hmem _ (by simp) _ _ hq
          · exact hnil _ _ hq
        · split at hq
          · exact hmem _ (by simp) _ _ hq
          · exact hnil _ _ hq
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
            exact tidy_join (hmem b (by simp) _ _ hb) (hmem d (by simp) _ _ hd)
        · exact thenE_tidy (fun q hq => hmem b (by simp) _ _ hq)
            (fun ch q hq => hseq ds (by simp +contextual) _ _ hq) h
    | tryfinally =>
      match cs, hsh with
      | d :: ds, _ =>
        simp only [exec, head_mk, children_mk] at h
        split at h
        · simp at h
        · rename_i hb
          have h1 := hmem d (by simp) _ _ hb
          split at h
          · simp at h
          · rename_i hd
            simp at h; subst h
            exact ⟨(tidy_join h1 (hseq ds (by simp +contextual) _ _ hd)).1, h1.2⟩
          · rename_i hd
            simp at h; subst h
            exact tidy_join h1 (hseq ds (by simp +contextual) _ _ hd)
    | while_ =>
      match cs, hsh with
      | d :: ds, _ =>
        simp only [exec, head_mk, children_mk] at h
        refine loopE_ind (P := Tidy v (startsE (.mk .while_ a (d :: ds)))) (fun ch b p hp => ?_)
          (fun _ _ _ => tidy_join) _ _ _ h
        have hcond : ∀ b ch p, condE (exec env n) n d ch = some (b, p) →
            Tidy v (startsE (.mk .while_ a (d :: ds))) p := by
          intro b ch p hc
          unfold condE at hc
          split at hc
          · rename_i hd
            split at hc
            · simp at hc
            · rename_i ts ht
              refine andE_tidy (fun e he ch p hpe => ?_) hc
              obtain ⟨k', a', cs'⟩ := d
              simp only [head_mk] at hd; subst hd
              obtain ⟨f1, -, s1, -⟩ := flatten_fit (.inl rfl) _ ht (hfitc.head.children (by simp))
              have := ih e (f1.mem he) ch p hpe
              refine ⟨fun hd => ?_, this.2⟩
              have := mem_startsL.2 ⟨e, he, this.1 hd⟩
              rw [s1, children_mk] at this
              simp [startsE, startsL, this]
          · exact andE_tidy (fun e he => hmem e (by simp at he; simp [he])) hc
        rcases while_cases hp with ⟨b, hp⟩ | ⟨ev, ch', q, h1, h2, h3, h4⟩
        · exact hcond _ _ _ hp
        · have := tidy_join (hcond _ _ _ h1) (hseq ds (by simp +contextual) _ _ h2)
          exact ⟨by rw [h3]; exact this.1, by rw [h4]; exact this.2⟩
    | doWhile =>
      simp only [exec, head_mk, children_mk] at h
      refine loopE_ind (P := Tidy v (startsE (.mk .doWhile a cs))) (fun ch b p hp => ?_)
        (fun _ _ _ => tidy_join) _ _ _ h
      obtain ⟨q, hq, h3, h4⟩ := doWhile_cases hp
      have := hseq cs (fun _ h => h) _ _ hq
      exact ⟨by rw [h3]; exact this.1, by rw [h4]; exact this.2⟩
    | symbolicblock =>
      match cs, hsh with
      | d :: ds, _ =>
        simp only [exec, head_mk, children_mk] at h
        split at h
        · rename_i hb
          exact absurd rfl ((hseq ds (by simp +contextual) _ _ hb).2 _)
        · exact hseq ds (by simp +contextual) _ _ h
    | block =>
      simp only [exec, head_mk, children_mk] at h
      exact blockE_ind (P := Tidy v (startsE (.mk .block a cs))) (G := fun ds => ∀ d ∈ ds, d ∈ cs)
        (fun l rest h => afterLabel_sub h) (fun cur hc => hseq cur hc) (fun _ _ _ _ => tidy_join)
        _ _ (fun _ h => h) _ _ h
    | _ =>
      simp only [exec, head_mk, children_mk] at h
      split at h
      · exact hnil _ _ h
      · exact hseq cs (fun _ h => h) _ _ h

/-! ### Visits -/

/-- As `Ok` in `Straight.lean`, for the weaker fact. -/
structure OkD (c : List Nat) (v : Nat) (full : Prop) (A : List Nat) (s s' : DefUse)
    (R : Path → Prop) : Prop where
  step : Step c v A s s'
  good : v ∉ s.live → Alive v s' → ∀ p, R p → definedOk v false p.1 = true
  live : full → v ∉ s.live → v ∈ s'.live → ∀ p, R p → p.2.1 = .normal → val v false p.1 = true

variable {s s' s'' : DefUse} {A B : List Nat} {full : Prop} {R R' : Path → Prop}

theorem OkD.map (h : OkD c v full A s s' R) (hA : ∀ w ∈ A, w ∈ B)
    (hr : ∀ p, R' p → ∃ q, R q ∧ p.1 = q.1 ∧ (p.2.1 = .normal → q.2.1 = .normal)) :
    OkD c v full B s s' R' where
  step := h.step.mono hA
  good a b p hp := by obtain ⟨q, hq, e, -⟩ := hr p hp; rw [e]; exact h.good a b q hq
  live f a b p hp hn := by obtain ⟨q, hq, e, hn'⟩ := hr p hp; rw [e]; exact h.live f a b q hq (hn' hn)
theorem OkD.anti (h : OkD c v full A s s' R) (hA : ∀ w ∈ A, w ∈ B) (hr : ∀ p, R' p → R p) :
    OkD c v full B s s' R' := h.map hA fun p hp => ⟨p, hr p hp, rfl, id⟩
theorem OkD.weak (h : OkD c v True A s s' R) : OkD c v full A s s' R :=
  ⟨h.step, h.good, fun _ => h.live trivial⟩

theorem OkD.seq {S' : List Nat} (h : OkD c v True A s s' R) (h' : OkD c v full B s' s'' R')
    (w' : ∀ p, R' p → Tidy v S' p) (sep : v ∈ A → v ∉ S') :
    OkD c v full (A ++ B) s s'' (fun p =>
      (∃ q, R q ∧ p.1 = q.1 ∧ p.2.1 = q.2.1 ∧
        (¬ full ∨ p.2.1 ≠ .normal ∨ (v ∈ s''.live → v ∈ s'.live))) ∨
      ∃ q q', R q ∧ q.2.1 = .normal ∧ R' q' ∧ p.1 = q.1 ++ q'.1 ∧ p.2.1 = q'.2.1) where
  step := h.step.trans h'.step
  good hl ha p hp := by
    have g := h.good hl (h'.step.alive ha)
    rcases hp with ⟨q, hq, e, -⟩ | ⟨q, q', hq, hn, hq', e, -⟩
    · rw [e]; exact g q hq
    · rw [e]
      by_cases hv : v ∈ s'.live
      · have hA := (h.step.live hv).resolve_left hl
        rw [ok_append, g q hq, h.live trivial hl hv q hq hn]
        exact (kept q'.1 fun hd => sep hA ((w' q' hq').1 hd)).1
      · exact ok_seq (g q hq) (h'.good hv ha q' hq')
  live hf hl hv p hp hn := by
    rcases hp with ⟨q, hq, e, e', hs⟩ | ⟨q, q', hq, hqn, hq', e, e'⟩
    · rw [e]
      rcases hs with hs | hs | hs
      · exact absurd hf hs
      · exact absurd hn hs
      · exact h.live trivial hl (hs hv) q hq (e' ▸ hn)
    · rw [e, val_append]
      by_cases hv' : v ∈ s'.live
      · have hA := (h.step.live hv').resolve_left hl
        rw [h.live trivial hl hv' q hq hqn]
        exact (kept q'.1 fun hd => sep hA ((w' q' hq').1 hd)).2
      · exact (mono _).2 (h'.live hf hv' hv q' hq' (e' ▸ hn)) _

/-- Forms without an assignment of `v` that is live at the end. -/
theorem okd_dead (st : Step c v A s s') (hl : v ∉ s.live → v ∉ s'.live)
    (hg : v ∉ s.live → Alive v s' → ∀ p, R p → definedOk v false p.1 = true) :
    OkD c v full A s s' R := ⟨st, hg, fun _ h h' => absurd h' (hl h)⟩
theorem okd_refl (hi : Inv c s) (hr : ∀ p, R p → p.1 = []) : OkD c v full [] s s R :=
  okd_dead (.refl hi) id fun _ _ p hp => by rw [hr p hp]; rfl

variable {env : DuEnv} {f : Syn → DefUse → Option (Bool × DefUse)}

/-- `f` is right about `e`. -/
def VisD (env : DuEnv) (c : List Nat) (v : Nat) (f : Syn → DefUse → Option (Bool × DefUse))
    (e : Syn) : Prop :=
  ∀ s h s', Inv c s → Fresh s (startsE e) → f e s = some (h, s') → ∀ m,
    OkD c v True (assignsE e) s s' (fun p => ∃ ch, exec env m e ch = some p)

/-- Forms in a row, as statements, as the terms of `&&`, and as a condition that is true. -/
theorem list_okd (hc : v ∈ c) : ∀ cs, Fit noBreakH c v cs → (∀ e ∈ cs, VisD env c v f e) →
    ∀ hl s h s', Inv c s → Fresh s (startsL cs) → duList f cs hl s = some (h, s') → ∀ m,
      OkD c v True (assignsL cs) s s' (fun p => ∃ ch, seqE (exec env m) cs ch = some p) ∧
      OkD c v False (assignsL cs) s s' (fun p => ∃ ch, termsE (exec env m) cs ch = some p) ∧
      OkD c v False (assignsL cs) s s' (fun p => ∃ ch b, andE (exec env m) cs ch = some (b, p)) ∧
      OkD c v True (assignsL cs) s s' (fun p => ∃ ch, andE (exec env m) cs ch = some (true, p)) := by
  intro cs
  induction cs with
  | nil =>
    intro _ _ hl s h s' hi _ hv m
    simp [duList] at hv
    obtain ⟨-, rfl⟩ := hv
    refine ⟨okd_refl hi ?_, okd_refl hi ?_, okd_refl hi ?_, okd_refl hi ?_⟩
    · rintro p ⟨ch, h⟩; simp [seqE] at h; simp [← h]
    · rintro p ⟨ch, h⟩; simp [termsE] at h; simp [← h]
    · rintro p ⟨ch, b, h⟩; simp [andE] at h; simp [← h.2]
    · rintro p ⟨ch, h⟩; simp [andE] at h; simp [← h]
  | cons e es ih =>
    intro hf hvis hl s h s' hi hfr hv m
    simp only [duList] at hv
    split at hv
    · simp at hv
    · rename_i h1 s1 he
      have o1 := hvis e (by simp) s h1 s1 hi hfr.head he m
      have st := o1.step
      obtain ⟨i1, i2, i3, i4⟩ := ih hf.tail (fun e he => hvis e (by simp [he])) _ s1 h s' st.inv
        (hfr.tail hf st) hv m
      have td : ∀ x ∈ es, ∀ ch p, exec env m x ch = some p → Tidy v (startsL es) p := by
        intro x hx ch p hp
        have := exec_tidy env v m x (hf.tail.mem hx) ch p hp
        exact ⟨fun h => mem_startsL.2 ⟨x, hx, this.1 h⟩, this.2⟩
      have sep : v ∈ assignsE e → v ∉ startsL es := fun h => (hf.sep hc h).2
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine (o1.seq i1 (fun p ⟨ch, hp⟩ => seqE_tidy td hp) sep).anti (by simp [assignsL]) ?_
        rintro p ⟨ch, hp⟩
        rcases seqE_cases hp with ⟨hp, hn⟩ | ⟨ev, ch', q, h1, h2, h3, h4⟩
        · exact .inl ⟨p, ⟨ch, hp⟩, rfl, rfl, .inr (.inl hn)⟩
        · exact .inr ⟨_, q, ⟨ch, h1⟩, rfl, ⟨ch', h2⟩, h3, h4⟩
      · refine (o1.seq i2 (fun p ⟨ch, hp⟩ => termsE_tidy td hp) sep).anti (by simp [assignsL]) ?_
        rintro p ⟨ch, hp⟩
        rcases termsE_cases hp with ⟨q, hp, h3, h4⟩ | ⟨ev, ch', ch'', q, h1, h2, h3, h4⟩
        · exact .inl ⟨q, ⟨ch, hp⟩, h3, h4, .inl id⟩
        · exact .inr ⟨_, q, ⟨ch, h1⟩, rfl, ⟨ch'', h2⟩, h3, h4⟩
      · refine (o1.seq i3 (fun p ⟨ch, b, hp⟩ => andE_tidy td hp) sep).anti (by simp [assignsL]) ?_
        rintro p ⟨ch, b, hp⟩
        rcases andE_cases hp with ⟨-, q, hp, h3, h4⟩ | ⟨ev, ch', ch'', q, h1, h2, h3, h4⟩
        · exact .inl ⟨q, ⟨ch, hp⟩, h3, h4, .inl id⟩
        · exact .inr ⟨_, q, ⟨ch, h1⟩, rfl, ⟨ch'', b, h2⟩, h3, h4⟩
      · refine (o1.seq i4 (fun p ⟨ch, hp⟩ => andE_tidy td hp) sep).anti (by simp [assignsL]) ?_
        rintro p ⟨ch, hp⟩
        rcases andE_cases hp with ⟨hb, -⟩ | ⟨ev, ch', ch'', q, h1, h2, h3, h4⟩
        · simp at hb
        · exact .inr ⟨_, q, ⟨ch, h1⟩, rfl, ⟨ch'', h2⟩, h3, h4⟩

/-- The statements after a label: no value is known there. -/
theorem label_okd (hc : v ∈ c) (hlab : ∀ e s h s', e.head = .symboliclabel → f e s = some (h, s') →
    s'.live = []) : ∀ cs, Fit noBreakH c v cs → (∀ e ∈ cs, VisD env c v f e) →
    ∀ hl s h s', Inv c s → Fresh s (startsL cs) → duList f cs hl s = some (h, s') →
    ∀ l rest, afterLabel l cs = some rest → ∀ m, ∃ s1, v ∉ s1.live ∧
      OkD c v True (assignsL rest) s1 s' (fun p => ∃ ch, seqE (exec env m) rest ch = some p) := by
  intro cs
  induction cs with
  | nil => intro _ _ hl s h s' _ _ _ l rest h; simp [afterLabel] at h
  | cons e es ih =>
    intro hf hvis hl s h s' hi hfr hv l rest hr m
    simp only [duList] at hv
    split at hv
    · simp at hv
    · rename_i h1 s1 he
      have st := (hvis e (by simp) s h1 s1 hi hfr.head he m).step
      have hvis' := fun e he => hvis e (List.mem_cons_of_mem _ he)
      simp only [afterLabel] at hr
      split at hr
      · rename_i hel
        simp at hr; subst hr
        exact ⟨s1, by simp [hlab e s h1 s1 hel.1 he],
          (list_okd hc es hf.tail hvis' _ s1 h s' st.inv (hfr.tail hf st) hv m).1⟩
      · exact ih hf.tail hvis' _ s1 h s' st.inv (hfr.tail hf st) hv l rest hr m

theorem block_okd (hc : v ∈ c) (hlab : ∀ e s h s', e.head = .symboliclabel → f e s = some (h, s') →
    s'.live = []) {cs : List Syn} (hf : Fit noBreakH c v cs) (hvis : ∀ e ∈ cs, VisD env c v f e)
    {hl s h s'} (hi : Inv c s) (hfr : Fresh s (startsL cs)) (hv : duList f cs hl s = some (h, s'))
    (m : Nat) : OkD c v True (assignsL cs) s s'
      (fun p => ∃ ch, blockE (exec env m) cs m cs ch = some p) := by
  have o := (list_okd hc cs hf hvis _ s h s' hi hfr hv m).1
  refine ⟨o.step, fun hl ha p ⟨ch, hp⟩ => ?_, fun _ hl hl' p ⟨ch, hp⟩ => ?_⟩
  · refine blockE_ind (P := fun p => definedOk v false p.1 = true)
      (G := fun ds => ∀ ch p, seqE (exec env m) ds ch = some p → definedOk v false p.1 = true)
      (fun l rest hr ch p hp => ?_) (fun _ h => h) (fun _ _ _ _ => ok_seq) _ _
      (fun ch p hp => o.good hl ha p ⟨ch, hp⟩) _ _ hp
    obtain ⟨s1, h1, o1⟩ := label_okd hc hlab cs hf hvis _ s h s' hi hfr hv l rest hr m
    exact o1.good h1 ha p ⟨ch, hp⟩
  · refine blockE_ind (P := fun p => p.2.1 = .normal → val v false p.1 = true)
      (G := fun ds => ∀ ch p, seqE (exec env m) ds ch = some p → p.2.1 = .normal →
        val v false p.1 = true)
      (fun l rest hr ch p hp => ?_) (fun _ h => h)
      (fun ev l ch p _ h hn => by rw [val_append]; exact (mono _).2 (h hn) _) _ _
      (fun ch p hp => o.live trivial hl hl' p ⟨ch, hp⟩) _ _ hp
    obtain ⟨s1, h1, o1⟩ := label_okd hc hlab cs hf hvis _ s h s' hi hfr hv l rest hr m
    exact o1.live trivial h1 hl' p ⟨ch, hp⟩

/-- A list of forms where the last one is visited by `g`, as a condition. -/
theorem list_test_okd (hc : v ∈ c) {l : Syn} {g : Syn → DefUse → Option (Bool × DefUse)}
    (hl : ∀ s h s', Inv c s → Fresh s (startsE l) → g l s = some (h, s') → ∀ m,
      OkD c v False (assignsE l) s s' (fun p => ∃ ch, exec env m l ch = some p)) :
    ∀ cs, Fit noBreakH c v (cs ++ [l]) → (∀ e ∈ cs, VisD env c v f e) →
    ∀ hl s h1 s1 h2 s2, Inv c s → Fresh s (startsL (cs ++ [l])) → duList f cs hl s = some (h1, s1) →
      g l s1 = some (h2, s2) → ∀ m,
      OkD c v False (assignsL (cs ++ [l])) s s2
        (fun p => ∃ ch, seqE (exec env m) (cs ++ [l]) ch = some p) := by
  intro cs
  induction cs with
  | nil =>
    intro hf _ hb s h1 s1 h2 s2 hi hfr hv hg m
    simp [duList] at hv
    obtain ⟨-, rfl⟩ := hv
    refine (hl s h2 s2 hi hfr.head hg m).map (by simp [assignsL]) ?_
    rintro p ⟨ch, hp⟩
    rcases seqE_cases hp with ⟨hp, -⟩ | ⟨ev, ch', q, h1, h2, h3, -⟩
    · exact ⟨p, ⟨ch, hp⟩, rfl, id⟩
    · simp [seqE] at h2; subst h2
      exact ⟨_, ⟨ch, h1⟩, by simp [h3], fun _ => rfl⟩
  | cons e es ih =>
    intro hf hvis hb s h1 s1 h2 s2 hi hfr hv hg m
    simp only [duList] at hv
    split at hv
    · simp at hv
    · rename_i h' s' he
      have o1 := hvis e (by simp) s h' s' hi hfr.head he m
      have o2 := ih hf.tail (fun e he => hvis e (by simp [he])) _ s' h1 s1 h2 s2 o1.step.inv
        (hfr.tail hf o1.step) hv hg m
      have td : ∀ x ∈ es ++ [l], ∀ ch p, exec env m x ch = some p → Tidy v (startsL (es ++ [l])) p := by
        intro x hx ch p hp
        have := exec_tidy env v m x (hf.tail.mem hx) ch p hp
        exact ⟨fun h => mem_startsL.2 ⟨x, hx, this.1 h⟩, this.2⟩
      refine (o1.seq o2 (fun p ⟨ch, hp⟩ => seqE_tidy td hp) (fun h => (hf.sep hc h).2)).anti
        (by simp [assignsL]) ?_
      rintro p ⟨ch, hp⟩
      rcases seqE_cases hp with ⟨hp, hn⟩ | ⟨ev, ch', q, h1, h2, h3, h4⟩
      · exact .inl ⟨p, ⟨ch, hp⟩, rfl, rfl, .inr (.inl hn)⟩
      · exact .inr ⟨_, q, ⟨ch, h1⟩, rfl, ⟨ch', h2⟩, h3, h4⟩

theorem label_test_okd (hc : v ∈ c) (hlab : ∀ e s h s', e.head = .symboliclabel →
    f e s = some (h, s') → s'.live = []) {l : Syn} {g : Syn → DefUse → Option (Bool × DefUse)}
    (hl : ∀ s h s', Inv c s → Fresh s (startsE l) → g l s = some (h, s') → ∀ m,
      OkD c v False (assignsE l) s s' (fun p => ∃ ch, exec env m l ch = some p)) :
    ∀ cs, Fit noBreakH c v (cs ++ [l]) → (∀ e ∈ cs, VisD env c v f e) →
    ∀ hl s h1 s1 h2 s2, Inv c s → Fresh s (startsL (cs ++ [l])) → duList f cs hl s = some (h1, s1) →
      g l s1 = some (h2, s2) → Alive v s2 → ∀ k rest, afterLabel k (cs ++ [l]) = some rest → ∀ m ch p,
      seqE (exec env m) rest ch = some p → definedOk v false p.1 = true := by
  intro cs
  induction cs with
  | nil =>
    intro _ _ _ s h1 s1 h2 s2 _ _ _ _ _ k rest hr m ch p hp
    simp only [List.nil_append, afterLabel] at hr
    split at hr
    · simp at hr; subst hr; simp [seqE] at hp; subst hp; rfl
    · simp at hr
  | cons e es ih =>
    intro hf hvis hb s h1 s1 h2 s2 hi hfr hv hg ha k rest hr m
    simp only [duList] at hv
    split at hv
    · simp at hv
    · rename_i h' s' he
      have st := (hvis e (by simp) s h' s' hi hfr.head he m).step
      have hvis' := fun e he => hvis e (List.mem_cons_of_mem _ he)
      simp only [List.cons_append, afterLabel] at hr
      split at hr
      · rename_i hel
        simp at hr; subst hr
        intro ch p hp
        exact (list_test_okd hc hl es hf.tail hvis' _ s' h1 s1 h2 s2 st.inv (hfr.tail hf st) hv hg m).good
          (by simp [hlab e s h' s' hel.1 he]) ha p ⟨ch, hp⟩
      · exact ih hf.tail hvis' _ s' h1 s1 h2 s2 st.inv (hfr.tail hf st) hv hg ha k rest hr m

theorem OkD.restore (hi : Inv c s) (h : OkD c v full A s.kill s' R) :
    OkD c v True A s (s'.kill.restore s.live) R where
  step := by simpa using Step.restore hi (((Step.refl hi).kill.trans h.step).kill)
  good hl ha := h.good (by simp [DefUse.kill]) (alive_kill.1 (alive_restore hl ha))
  live _ hl hv := absurd (restore_live hv) hl
theorem OkD.kill (hi : Inv c s) (h : OkD c v full A s.kill s' R) : OkD c v True A s s'.kill R where
  step := by simpa using ((Step.refl hi).kill.trans h.step).kill
  good hl ha := h.good (by simp [DefUse.kill]) (alive_kill.1 ha)
  live _ hl hv := by simp [DefUse.kill] at hv

theorem OkD.unwind (hi : Inv c s) (h : OkD c v full A s.kill s' R) (b : Bool) :
    OkD c v True A s (if b = true then s'.kill else s'.kill.restore s.live) R := by
  split
  · exact h.kill hi
  · exact h.restore hi

/-- The terms of `&&` and `||` after the first one. `b`: one of them has a label. -/
theorem terms_okd (hc : v ∈ c) (b : Bool) : ∀ ts, Fit noBreakH c v ts →
    (∀ e ∈ ts, VisD env c v f e) → ∀ prevs0 hl s prevs h s2, Inv c s → Fresh s (startsL ts) →
      duTerms f ts prevs0 hl s = some (prevs, h, s2) → ∃ q, prevs = q ++ prevs0 ∧
      (v ∈ (duUnwind b q s2).live → v ∈ s.live) ∧ ∀ m,
      OkD c v True (assignsL ts) s (duUnwind b q s2)
        (fun p => ∃ ch, termsE (exec env m) ts ch = some p) := by
  intro ts
  induction ts with
  | nil =>
    intro _ _ prevs0 hl s prevs h s2 hi _ hv
    simp [duTerms] at hv
    obtain ⟨rfl, -, rfl⟩ := hv
    exact ⟨[], by simp, by simp [duUnwind], fun m =>
      okd_refl hi (by rintro p ⟨ch, h⟩; simp [termsE] at h; simp [← h])⟩
  | cons e es ih =>
    intro hf hvis prevs0 hl s prevs h s2 hi hfr hv
    simp only [duTerms] at hv
    split at hv
    · simp at hv
    · rename_i h1 s1 he
      have o1 := hvis e (by simp) s.kill h1 s1 (Step.refl (v := v) hi).kill.inv hfr.head he
      have st := (o1 0).step
      obtain ⟨q, rfl, -, o2⟩ := ih hf.tail (fun e he => hvis e (by simp [he])) _ _ s1 prevs h s2
        st.inv (Fresh.tail (s := s.kill) hfr hf st) hv
      have hu : duUnwind b (q ++ [s.live]) s2 = if b = true then (duUnwind b q s2).kill else
          (duUnwind b q s2).kill.restore s.live := by
        simp only [duUnwind, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨q ++ [s.live], by simp, ?_, fun m => ?_⟩
      · rw [hu]; split
        · simp [DefUse.kill]
        · exact restore_live
      · have td : ∀ x ∈ es, ∀ ch p, exec env m x ch = some p → Tidy v (startsL es) p := by
          intro x hx ch p hp
          have := exec_tidy env v m x (hf.tail.mem hx) ch p hp
          exact ⟨fun h => mem_startsL.2 ⟨x, hx, this.1 h⟩, this.2⟩
        have := (o1 m).seq (o2 m).weak (full := False) (fun p ⟨ch, hp⟩ => termsE_tidy td hp)
          (fun h => (hf.sep hc h).2)
        rw [hu]
        refine (this.unwind hi b).anti (by simp [assignsL]) ?_
        rintro p ⟨ch, hp⟩
        rcases termsE_cases hp with ⟨q, hp, h3, h4⟩ | ⟨ev, ch', ch'', q, h1, h2, h3, h4⟩
        · exact .inl ⟨q, ⟨ch, hp⟩, h3, h4, .inl id⟩
        · exact .inr ⟨_, q, ⟨ch, h1⟩, rfl, ⟨ch'', h2⟩, h3, h4⟩

/-- Branches: on one path any of them can run or not. -/
theorem branches_okd : ∀ cs, Fit noBreakH c v cs → (∀ e ∈ cs, VisD env c v f e) →
    ∀ hl s h s', Inv c s → Fresh s (startsL cs) → duBranches f cs hl s = some (h, s') →
      Step c v (assignsL cs) s s' ∧ (v ∉ s.live → v ∉ s'.live) ∧ ∀ m, v ∉ s.live → Alive v s' →
      ∀ evs, Sub (exec env m) cs evs → definedOk v false evs = true := by
  intro cs
  induction cs with
  | nil =>
    intro _ _ hl s h s' hi _ hv
    simp [duBranches] at hv
    obtain ⟨-, rfl⟩ := hv
    exact ⟨.refl hi, id, fun m _ _ evs h => by cases h; rfl⟩
  | cons e es ih =>
    intro hf hvis hl s h s' hi hfr hv
    simp only [duBranches] at hv
    split at hv
    · simp at hv
    · rename_i h1 s1 he
      have o1 := hvis e (by simp) s h1 s1 hi hfr.head he
      have st := (o1 0).step.kill
      have hk : v ∉ s1.kill.live := by simp [DefUse.kill]
      obtain ⟨st2, l2, g2⟩ := ih hf.tail (fun e he => hvis e (by simp [he])) _ s1.kill h s' st.inv
        (hfr.tail hf st) hv
      refine ⟨st.trans st2, fun _ => l2 hk, fun m hl ha evs hs => ?_⟩
      cases hs with
      | nil => rfl
      | skip hs => exact g2 m hk ha _ hs
      | take hp hs =>
        exact ok_seq ((o1 m).good hl (alive_kill.1 (st2.alive ha)) _ ⟨_, hp⟩) (g2 m hk ha _ hs)

theorem execd_succ {e : Syn}
    (h : ∀ m, OkD c v full A s s' (fun p => ∃ ch, exec env (m + 1) e ch = some p))
    (m : Nat) : OkD c v full A s s' (fun p => ∃ ch, exec env m e ch = some p) := by
  cases m with
  | zero => exact (h 0).anti (fun _ h => h) (by rintro p ⟨ch, hp⟩; simp [exec] at hp)
  | succ m => exact h m

/-- The visitor of conditions is right about `e`. -/
def VisT (env : DuEnv) (c : List Nat) (v : Nat) (f : Syn → DefUse → Option (Bool × DefUse))
    (e : Syn) : Prop :=
  ∀ s h s', Inv c s → Fresh s (startsE e) → f e s = some (h, s') → ∀ m,
    OkD c v False (assignsE e) s s' (fun p => ∃ ch, exec env m e ch = some p) ∧
    (e.head ≠ .block → ∀ k,
      OkD c v False (assignsE e) s s' (fun p => ∃ ch b, condE (exec env m) k e ch = some (b, p)) ∧
      OkD c v True (assignsE e) s s' (fun p => ∃ ch, condE (exec env m) k e ch = some (true, p)))

theorem ok_caps {vs : List Nat} (h : v ∉ vs) : definedOk v false (vs.map .cap) = true := by
  induction vs with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.mem_cons, not_or] at h
    simp [definedOk, ih h.2, Ne.symm h.1]
theorem ok_decls (cs : List Syn) : definedOk v false (cs.map fun c => .decl c.attr.id) = true := by
  induction cs with
  | nil => rfl
  | cons w ws ih => simpa [definedOk] using ih

/-- Forms after `x`, when `x` has no effect on the path. -/
theorem skip_okd (hc : v ∈ c) {x : Syn} {xs : List Syn} (hf : Fit noBreakH c v (x :: xs))
    (hvis : ∀ e ∈ x :: xs, VisD env c v f e) (hx : assignsE x = [])
    {hl s h s'} (hi : Inv c s) (hfr : Fresh s (startsL (x :: xs)))
    (hv : duList f (x :: xs) hl s = some (h, s')) : ∀ m,
      OkD c v True (assignsL (x :: xs)) s s' (fun p => ∃ ch, seqE (exec env m) xs ch = some p) := by
  simp only [duList] at hv
  split at hv
  · simp at hv
  · rename_i h1 s1 he
    have st := (hvis x (by simp) s h1 s1 hi hfr.head he 0).step
    have o2 := list_okd hc xs hf.tail (fun e he => hvis e (by simp [he])) _ s1 h s' st.inv
      (hfr.tail hf st) hv
    have hl1 : v ∉ s.live → v ∉ s1.live := fun h h' => by
      rcases st.live h' with h' | h'
      · exact h h'
      · simp [hx] at h'
    exact fun m => ⟨by simpa [assignsL] using st.trans (o2 m).1.step,
      fun a => (o2 m).1.good (hl1 a), fun _ a => (o2 m).1.live trivial (hl1 a)⟩

/-- Only the step of the sets changes when the visitor enters and leaves a loop. -/
theorem step_loop {x y : List Nat} (hi : Inv c s) (h : Step c v A s.enterLoop s') (b : Bool) :
    Step c v A s (if b = true then { s' with decl := x, declOutsideLoop := y }.kill
      else { s' with decl := x, declOutsideLoop := y }.restore s.live) := by
  have st : Step c v A s { s' with decl := x, declOutsideLoop := y } :=
    ⟨⟨h.inv.pool⟩, h.alive, h.live, h.seen⟩
  split
  · exact st.kill
  · exact st.restore hi
theorem alive_loop {x y : List Nat} {b : Bool} (hl : v ∉ s.live)
    (ha : Alive v (if b = true then { s' with decl := x, declOutsideLoop := y }.kill
      else { s' with decl := x, declOutsideLoop := y }.restore s.live)) : Alive v s' := by
  split at ha
  · exact alive_kill.1 ha
  · have := alive_restore hl ha; exact this
theorem dead_loop {b : Bool} (hl : v ∉ s.live) :
    v ∉ (if b = true then s'.kill else s'.restore s.live).live := by
  split
  · simp [DefUse.kill]
  · exact fun h => hl (restore_live h)

theorem duVisit_label {n : Nat} : ∀ e s h s', e.head = .symboliclabel →
    duVisit env n e s = some (h, s') → s'.live = [] := by
  rintro ⟨k, a, cs⟩ s h s' hk hv
  simp only [head_mk] at hk; subst hk
  cases n with
  | zero => simp [duVisit] at hv
  | succ n =>
    simp only [duVisit, head_mk, children_mk] at hv
    simp at hv; simp [← hv.2, DefUse.kill]

/-- The visitor is right about every form without `break`. -/
theorem visit_okd (hc : v ∈ c) (hna : v ∉ env.args) : ∀ n e, Fit noBreakH c v [e] →
    VisD env c v (duVisit env n) e ∧ VisT env c v (duVisitTest env n) e := by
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
          obtain ⟨-, rfl⟩ := hv
          refine execd_succ fun m => okd_dead ((step_markAll _ hi).mono (by simp))
            (by rw [markAll_live]; exact id) ?_
          rintro hl ha p ⟨ch, hp⟩
          simp only [exec, head_mk, children_mk] at hp
          rw [one_eq hp]
          exact ok_caps fun hw => markAll_dead _ hi hw hl ha
      simp only [wfE, hl, decide_false, Bool.false_or, Bool.and_eq_true] at hs
      obtain ⟨⟨⟨hj, hsh⟩, hleaf⟩, -⟩ := hs
      have hf := hfit.children hl
      have hvis : ∀ e ∈ cs, VisD env c v (duVisit env n) e := fun e he => (ih e (hf.mem he)).1
      have hvist : ∀ e ∈ cs, VisT env c v (duVisitTest env n) e :=
        fun e he => (ih e (hf.mem he)).2
      have hA : ∀ w ∈ assignsL cs, w ∈ assignsE (.mk k a cs) := by
        intro w hw; simp [assignsE, hl, hw]
      have hfrc : Fresh s (startsL cs) := fun w hw h => hfr w hw (by simp [startsE, hl, h])
      have hfre : ∀ e ∈ cs, Fresh s (startsE e) := fun e he w hw h =>
        hfrc w hw (mem_startsL.2 ⟨e, he, h⟩)
      have hAe : ∀ e ∈ cs, ∀ w ∈ assignsE e, w ∈ assignsE (.mk k a cs) := fun e he w hw =>
        hA w (mem_assignsL.2 ⟨e, he, hw⟩)
      have hnoleaf : cs ≠ [] → a.leaf = false := by
        intro h; cases cs <;> simp_all
      have hdef : isQuoted (.mk k a cs) = false → (duIgnored (.mk k a cs) = true → a.leaf = true) →
          (if duIgnored (.mk k a cs) = true then some (false, s)
            else duList (duVisit env n) cs false s) = some (h, s') →
          duList (duVisit env n) cs false s = some (h, s') := by
        intro _ hq hv2
        by_cases hig : duIgnored (.mk k a cs) = true
        · have := hq hig
          rw [ite_eq_left hig] at hv2
          cases cs with
          | nil => simpa only [duList] using hv2
          | cons d ds => simp [hnoleaf (by simp)] at this
        · rw [ite_eq_right hig] at hv2; exact hv2
      cases k with
      | break_ => simp [noBreakH] at hj
      | lambda => exact absurd rfl hl
      | bindingid =>
        simp only [duVisit, head_mk, children_mk] at hv
        simp at hv
        obtain ⟨-, rfl⟩ := hv
        refine execd_succ fun m => okd_dead ((step_markUsed hi _ _).mono (by simp))
          (by rw [markUsed_live]; exact id) ?_
        rintro hl ha p ⟨ch, hp⟩
        simp only [exec, head_mk, children_mk] at hp
        rw [one_eq hp]
        have : v ≠ a.id := by
          rintro rfl
          rcases ha with ha | ha
          · revert ha; unfold DefUse.markUsed; split
            · simp [mem_del, Syn.attr]
            · intro ha; simp_all [Syn.attr]
          · rw [markUsed_live] at ha; exact hl ha
        simp [definedOk, Syn.attr, Ne.symm this]
      | symboliclabel | label =>
        simp only [duVisit, head_mk, children_mk] at hv
        simp at hv
        obtain ⟨-, rfl⟩ := hv
        refine execd_succ fun m => okd_dead ((Step.refl hi).kill.mono (by simp))
          (fun _ => by simp [DefUse.kill]) ?_
        rintro hl ha p ⟨ch, hp⟩
        obtain rfl : cs = [] := by simpa [shape] using hsh
        simp only [exec, head_mk, children_mk] at hp
        split at hp
        · rw [one_eq hp]; rfl
        · simp [seqE] at hp; subst hp; rfl
      | symbolicgoto =>
        simp only [duVisit, head_mk, children_mk] at hv
        simp at hv
        obtain ⟨-, rfl⟩ := hv
        refine execd_succ fun m => okd_dead ((Step.refl hi).kill.mono (by simp))
          (fun _ => by simp [DefUse.kill]) ?_
        rintro hl ha p ⟨ch, hp⟩
        simp only [exec, head_mk, children_mk] at hp
        simp at hp; subst hp; rfl
      | functionType =>
        match cs, hsh with
        | [d], _ =>
          simp only [duVisit, head_mk, children_mk] at hv
          have hv := hdef rfl (by simp [duIgnored, isQuoted, head_mk, Syn.isLeaf, Syn.attr]) hv
          obtain ⟨h1, hv, -⟩ := duList_one hv
          have o := hvis d (by simp) s h1 s' hi (hfre d (by simp)) hv
          refine execd_succ fun m => ?_
          by_cases hd : d.head = .bindingid
          · refine okd_dead ((o 0).step.mono (hAe d (by simp))) (fun hl hl' => ?_) ?_
            · have := (o 1).live trivial hl hl' ([.use d.attr.id], .normal, [])
                ⟨[], by simp [exec, hd, one]⟩ rfl
              simp [val] at this
            · rintro hl ha p ⟨ch, hp⟩
              simp only [exec, head_mk, children_mk] at hp
              rw [ite_eq_left hd] at hp
              rw [one_eq hp]; rfl
          · refine (o m).anti (hAe d (by simp)) ?_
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
        have o := list_okd hc _ hf hvis _ s h s1 hi hfrc hb
        refine execd_succ fun m => okd_dead ((o 0).1.step.kill.mono hA)
          (fun _ => by simp [DefUse.kill]) ?_
        rintro hl ha p ⟨ch, hp⟩
        simp only [exec, head_mk, children_mk] at hp
        rcases thenE_cases hp with ⟨hp, -⟩ | ⟨ev, ch', q, h1, h2, h3, -⟩
        · exact (o m).1.good hl (alive_kill.1 ha) p ⟨ch, hp⟩
        · simp at h2; subst h2
          rw [h3]; simpa using (o m).1.good hl (alive_kill.1 ha) _ ⟨ch, h1⟩
      | call =>
        simp only [duVisit, head_mk, children_mk] at hv
        have hv := hdef rfl (by simp [duIgnored, isQuoted, head_mk, Syn.isLeaf, Syn.attr]) hv
        have o := list_okd hc _ hf hvis _ s _ s' hi hfrc hv
        refine execd_succ fun m => (o m).1.map hA ?_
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
          obtain ⟨-, rfl⟩ := hv'
          have o := hvis rhs (by simp) s h1 s1 hi (hfre rhs (by simp)) hv
          refine execd_succ fun m => ?_
          by_cases hd : lhs.head = .bindingid
          · rw [ite_eq_left hd]
            have st := step_assign (v := v) (o m).step.inv lhs.attr.id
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
                exact ok_seq (g _ ⟨ch, h1⟩) rfl
            · rintro - hl hl' p ⟨ch, hp⟩ hn
              simp only [exec, head_mk, children_mk] at hp
              rw [ite_eq_left hd] at hp
              rcases thenE_cases hp with ⟨-, hn'⟩ | ⟨ev, ch', q, h1, h2, h3, -⟩
              · exact absurd hn hn'
              · rw [h3, one_eq h2, val_append]
                rcases st.live hl' with hl' | hl'
                · rw [(o m).live trivial hl hl' _ ⟨ch, h1⟩ rfl]; simp [val]
                · simp at hl'; simp [val, hl']
          · rw [ite_eq_right hd]
            refine (o m).map (hAe rhs (by simp)) ?_
            rintro p ⟨ch, hp⟩
            simp only [exec, head_mk, children_mk] at hp
            rw [ite_eq_right hd] at hp
            rcases thenE_cases hp with ⟨hp, -⟩ | ⟨ev, ch', q, h1, h2, h3, -⟩
            · exact ⟨p, ⟨ch, hp⟩, rfl, id⟩
            · exact ⟨_, ⟨ch, h1⟩, by simp [h3, one_eq h2], fun _ => rfl⟩
      | local_ =>
        simp only [duVisit, head_mk, children_mk] at hv
        simp at hv
        obtain ⟨-, rfl⟩ := hv
        have := step_declares (v := v) cs hi
        refine execd_succ fun m => okd_dead (this.1.mono (by simp)) (by simp only [this.2]; exact id) ?_
        rintro hl ha p ⟨ch, hp⟩
        simp only [exec, head_mk, children_mk] at hp
        rw [one_eq hp]; exact ok_decls _
      | decl =>
        match cs, hsh with
        | [x, ty], _ =>
          simp only [duVisit, head_mk, children_mk] at hv
          have o := hvis ty (by simp) s h s' hi (hfre ty (by simp)) hv
          refine execd_succ fun m => (o m).anti (hAe ty (by simp)) ?_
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
              obtain ⟨-, rfl⟩ := hv
              refine execd_succ fun m => okd_dead ((step_markAll _ hi).mono (by simp))
                (by rw [markAll_live]; exact id) ?_
              rintro hl ha p ⟨ch, hp⟩
              simp only [exec, head_mk, children_mk, hck] at hp
              rw [one_eq hp]
              exact ok_caps fun hw => markAll_dead _ hi hw hl ha
            · rename_i hck
              simp at hv
              obtain ⟨-, rfl⟩ := hv
              refine execd_succ fun m => (okd_refl hi ?_).anti (by simp) (fun _ h => h)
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
          have o := skip_okd hc hf hvis hsh.1 st0.inv hfr0 hv
          have hb : ∀ ch q, one (if d.head = .bindingid then [Ev.asg d.attr.id] else []) ch = some q →
              ∀ b, definedOk v b q.1 = true ∧ val v b q.1 = b := by
            intro ch q hq b
            rw [one_eq hq]; split <;> simp [definedOk, val, Ne.symm hne]
          refine execd_succ fun m => ⟨(st0.trans (o m).step).mono (by
              intro w hw; exact (List.mem_append.1 hw).elim id (hA w)), ?_, ?_⟩
          · rintro hl ha p ⟨ch, hp⟩
            simp only [exec, head_mk, children_mk] at hp
            rcases thenE_cases hp with ⟨hp, -⟩ | ⟨ev, ch', q, h1, h2, h3, -⟩
            · exact (o m).good (hl0 hl) ha p ⟨ch, hp⟩
            · rw [h3]; exact ok_seq ((o m).good (hl0 hl) ha _ ⟨ch, h1⟩) (hb _ _ h2 _).1
          · rintro - hl hl' p ⟨ch, hp⟩ hn
            simp only [exec, head_mk, children_mk] at hp
            rcases thenE_cases hp with ⟨-, hn'⟩ | ⟨ev, ch', q, h1, h2, h3, -⟩
            · exact absurd hn hn'
            · rw [h3, val_append, (hb _ _ h2 _).2]
              exact (o m).live trivial (hl0 hl) hl' _ ⟨ch, h1⟩ rfl
      | noMethodDefs =>
        match cs, hsh with
        | d :: ds, _ =>
          simp only [duVisit, head_mk, children_mk] at hv
          simp at hv
          obtain ⟨-, rfl⟩ := hv
          have st := step_assign (v := v) hi d.attr.id
          refine execd_succ fun m => ⟨st.mono (by simp [assignsE]), ?_, ?_⟩
          · rintro hl ha p ⟨ch, hp⟩
            simp only [exec, head_mk, children_mk] at hp
            rw [one_eq hp]; rfl
          · rintro - hl hl' p ⟨ch, hp⟩ -
            simp only [exec, head_mk, children_mk] at hp
            rw [one_eq hp]
            rcases st.live hl' with hl' | hl'
            · exact absurd hl' hl
            · simp at hl'; simp [val, hl']
      | method =>
        match cs, hsh with
        | d :: ds, hsh =>
          simp only [duVisit, head_mk, children_mk] at hv
          simp [shape] at hsh
          have hv := hdef rfl (by simp [duIgnored, isQuoted, head_mk, Syn.isLeaf, Syn.attr]) hv
          have o := skip_okd hc hf hvis hsh hi hfrc hv
          refine execd_succ fun m => (o m).anti hA ?_
          rintro p ⟨ch, hp⟩
          simp only [exec, head_mk, children_mk] at hp
          exact ⟨ch, hp⟩
      | and | or =>
        simp only [duVisit, head_mk, children_mk] at hv
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
        obtain ⟨ts, hts, hv⟩ := hv
        obtain ⟨f1, a1, s1, -⟩ := flatten_fit (by simp) _ hts hf
        rw [← a1] at hA; rw [← s1] at hfrc
        have hvis : ∀ e ∈ ts, VisD env c v (duVisit env n) e := fun e he => (ih e (f1.mem he)).1
        have hex := fun m p => and_path (env := env) (m := m) (a := a) (p := p) (by simp) hts
        cases ts with
        | nil =>
          simp at hv
          obtain ⟨-, rfl⟩ := hv
          refine execd_succ fun m => (okd_refl hi ?_).anti (by simp) (hex m)
          rintro p ⟨ch, h⟩; simp [termsE] at h; simp [← h]
        | cons t ts =>
          simp only [Option.bind_eq_some_iff] at hv
          obtain ⟨⟨h1, s1⟩, he, ⟨prevs, h2, s2⟩, ht, hv⟩ := hv
          have o1 := hvis t (by simp) s h1 s1 hi hfrc.head he
          have st := (o1 0).step
          obtain ⟨q, hq, hlv, o2⟩ := terms_okd hc h2 ts f1.tail (fun e he => hvis e (by simp [he]))
            [] _ s1 prevs h2 s2 st.inv (hfrc.tail f1 st) ht
          simp at hq; subst hq
          simp at hv
          obtain ⟨-, rfl⟩ := hv
          refine execd_succ fun m => ?_
          have td : ∀ x ∈ ts, ∀ ch p, exec env m x ch = some p → Tidy v (startsL ts) p := by
            intro x hx ch p hp
            have := exec_tidy env v m x (f1.tail.mem hx) ch p hp
            exact ⟨fun h => mem_startsL.2 ⟨x, hx, this.1 h⟩, this.2⟩
          refine ((o1 m).seq (o2 m) (fun p ⟨ch, hp⟩ => termsE_tidy td hp)
            (fun h => (f1.sep hc h).2)).anti
            (fun w hw => hA w (by simpa [assignsL] using hw)) ?_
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
          have o1 := fun m => (hvist d (by simp) s h1 s1 hi hfrc.head he m).1
          have st := (o1 0).step.kill
          have hk : v ∉ s1.kill.live := by simp [DefUse.kill]
          obtain ⟨st2, l2, g2⟩ := branches_okd ds hf.tail (fun e he => hvis e (by simp [he])) _
            s1.kill h2 s2 st.inv (hfrc.tail hf st) hb
          simp at hv
          obtain ⟨-, rfl⟩ := hv
          have stt := (st.trans st2).mono (B := assignsE (.mk _ a (d :: ds)))
            (by simpa [assignsL] using hA)
          refine execd_succ fun m => okd_dead ?_ ?_ ?_
          · split
            · exact stt
            · exact stt.restore hi
          · intro hl; split
            · exact l2 hk
            · exact fun h => hl (restore_live h)
          rintro hl ha p ⟨ch, hp⟩
          have ha : Alive v s2 := by
            split at ha
            · exact ha
            · exact alive_restore hl ha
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
            rw [h3]; exact ok_seq (g1 _ ⟨ch, h1⟩) (g2 m hk ha _ hsub)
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
        obtain ⟨st, l2, g⟩ := branches_okd cs hf hvis _ s h s1 hi hfrc hb
        refine execd_succ fun m => okd_dead ?_ ?_ ?_
        · split
          · exact st.mono hA
          · exact (st.restore hi).mono hA
        · intro hl; split
          · exact l2 hl
          · exact fun h => hl (restore_live h)
        rintro hl ha p ⟨ch, hp⟩
        have ha : Alive v s1 := by
          split at ha
          · exact ha
          · exact alive_restore hl ha
        exact g m hl ha _ (try_sub hsh hp (by simp))
      | while_ =>
        match cs, hsh with
        | d :: ds, hsh =>
          simp only [duVisit, head_mk, children_mk] at hv
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
          obtain ⟨⟨h1, s1⟩, he, ⟨h2, s2⟩, hb, hv⟩ := hv
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
          obtain ⟨-, rfl⟩ := hv
          have hd : d.head ≠ .block := by
            cases ds with
            | nil => simp [shape] at hsh
            | cons _ _ => simpa [shape] using hsh
          have o1 := fun m => (hvist d (by simp) s.enterLoop h1 s1 ⟨hi.pool⟩ hfrc.head he m).2 hd
          have st := (o1 0 0).1.step
          have o2 := list_okd hc ds hf.tail (fun e he => hvis e (by simp [he])) _ s1 h2 s2 st.inv
            (Fresh.tail (s := s.enterLoop) hfrc hf st) hb
          have stt := (st.trans (o2 0).1.step).mono (B := assignsE (.mk _ a (d :: ds)))
            (by simpa [assignsL] using hA)
          refine execd_succ fun m => okd_dead (step_loop hi stt _) dead_loop ?_
          rintro hl ha p ⟨ch, hp⟩
          have ha := alive_loop hl ha
          simp only [exec, head_mk, children_mk] at hp
          refine loopE_ind (P := fun p => definedOk v false p.1 = true) (fun ch b p hp => ?_)
            (fun _ _ _ => ok_seq) _ _ _ hp
          have td : ∀ x ∈ ds, ∀ ch p, exec env m x ch = some p → Tidy v (startsL ds) p := by
            intro x hx ch p hp
            have := exec_tidy env v m x (hf.tail.mem hx) ch p hp
            exact ⟨fun h => mem_startsL.2 ⟨x, hx, this.1 h⟩, this.2⟩
          rcases while_cases hp with ⟨b, hp⟩ | ⟨ev, ch', q, h1, h2, h3, h4⟩
          · exact (o1 m m).1.good hl ((o2 m).1.step.alive ha) p ⟨ch, b, hp⟩
          · refine ((o1 m m).2.seq (o2 m).1 (fun p ⟨ch, hp⟩ => seqE_tidy td hp)
              (fun h => (hf.sep hc h).2)).good hl ha p (.inr ⟨_, q, ⟨ch, h1⟩, rfl, ⟨ch', h2⟩, h3, h4⟩)
      | doWhile =>
        simp only [duVisit, head_mk, children_mk] at hv
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
        obtain ⟨⟨h2, s2⟩, hb, hv⟩ := hv
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨-, rfl⟩ := hv
        have o := list_okd hc cs hf hvis _ s.enterLoop h2 s2 ⟨hi.pool⟩ hfrc hb
        refine execd_succ fun m => okd_dead (step_loop hi ((o 0).1.step.mono hA) _) dead_loop ?_
        rintro hl ha p ⟨ch, hp⟩
        have ha := alive_loop hl ha
        simp only [exec, head_mk, children_mk] at hp
        refine loopE_ind (P := fun p => definedOk v false p.1 = true) (fun ch b p hp => ?_)
          (fun _ _ _ => ok_seq) _ _ _ hp
        obtain ⟨q, hq, h3, -⟩ := doWhile_cases hp
        rw [h3]; exact (o m).1.good hl ha q ⟨ch, hq⟩
      | symbolicblock =>
        match cs, hsh with
        | d :: ds, _ =>
          simp only [duVisit, head_mk, children_mk] at hv
          have o := list_okd hc ds hf.tail (fun e he => hvis e (by simp [he])) _ s h s' hi
            (fun w hw h => hfrc w hw (by simp [startsL, h])) hv
          refine execd_succ fun m => (o m).1.anti (fun w hw => hA w (by simp [assignsL, hw])) ?_
          rintro p ⟨ch, hp⟩
          simp only [exec, head_mk, children_mk] at hp
          split at hp
          · rename_i hb
            have td : ∀ x ∈ ds, ∀ ch p, exec env m x ch = some p → Tidy v (startsL ds) p := by
              intro x hx ch p hp
              have := exec_tidy env v m x (hf.tail.mem hx) ch p hp
              exact ⟨fun h => mem_startsL.2 ⟨x, hx, this.1 h⟩, this.2⟩
            exact absurd rfl ((seqE_tidy td hb).2 _)
          · exact ⟨ch, hp⟩
      | block =>
        simp only [duVisit, head_mk, children_mk] at hv
        have hv := hdef rfl (by simp [duIgnored, isQuoted, head_mk, Syn.isLeaf, Syn.attr]) hv
        have o := block_okd hc duVisit_label hf hvis hi hfrc hv
        refine execd_succ fun m => (o m).anti hA ?_
        rintro p ⟨ch, hp⟩
        simp only [exec, head_mk, children_mk] at hp
        exact ⟨ch, hp⟩
      | _ =>
        simp only [duVisit, head_mk, children_mk] at hv
        split at hv
        · rename_i hig
          simp at hv; obtain ⟨-, rfl⟩ := hv
          refine execd_succ fun m => (okd_refl hi ?_).anti (by simp) (fun _ h => h)
          rintro p ⟨ch, hp⟩
          simp only [exec, head_mk, children_mk, hig, ite_true] at hp
          simp [one_eq hp]
        · rename_i hig
          have o := list_okd hc _ hf hvis _ s _ s' hi hfrc hv
          refine execd_succ fun m => (o m).1.anti hA ?_
          rintro p ⟨ch, hp⟩
          simp only [exec, head_mk, children_mk, hig, Bool.false_eq_true, ite_false] at hp
          exact ⟨ch, hp⟩
    · intro s h s' hi hfr hv m
      have fallback : e.head ≠ .and → duVisit env n e s = some (h, s') →
          OkD c v False (assignsE e) s s' (fun p => ∃ ch, exec env m e ch = some p) ∧
          (e.head ≠ .block → ∀ k,
            OkD c v False (assignsE e) s s' (fun p => ∃ ch b, condE (exec env m) k e ch = some (b, p)) ∧
            OkD c v True (assignsE e) s s' (fun p => ∃ ch, condE (exec env m) k e ch = some (true, p))) := by
        intro hk hv
        refine ⟨((ih e hfit).1 s h s' hi hfr hv m).weak, fun _ k => ?_⟩
        have o := list_okd hc [e] hfit (fun x hx => by simp at hx; subst hx; exact (ih x hfit).1)
          false s h s' hi (by simpa [startsL] using hfr) (by simp [duList, hv]) m
        exact ⟨o.2.2.1.anti (by simp [assignsL]) fun p ⟨ch, b, hp⟩ =>
            ⟨ch, b, by simpa only [condE, ite_eq_right hk] using hp⟩,
          o.2.2.2.anti (by simp [assignsL]) fun p ⟨ch, hp⟩ =>
            ⟨ch, by simpa only [condE, ite_eq_right hk] using hp⟩⟩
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
          have o := list_okd hc ts f1 (fun e he => (ih e (f1.mem he)).1) _ s h s' hi hfrc hv
          have hcond : ∀ k ch b p, condE (exec env m) k (.mk .and a cs) ch = some (b, p) →
              andE (exec env m) ts ch = some (b, p) := by
            intro k ch b p hp
            simp only [condE, head_mk, children_mk, ite_true] at hp
            split at hp
            · simp at hp
            · rename_i us hus
              rw [flatten_det _ _ hts hus]; exact hp
          refine ⟨?_, fun _ k => ⟨(o m).2.2.1.anti hA fun p ⟨ch, b, hp⟩ => ⟨ch, b, hcond _ _ _ _ hp⟩,
            (o m).2.2.2.anti hA fun p ⟨ch, hp⟩ => ⟨ch, hcond _ _ _ _ hp⟩⟩⟩
          cases m with
          | zero => exact (o 0).2.1.anti hA (by rintro p ⟨ch, hp⟩; simp [exec] at hp)
          | succ m => exact (o m).2.1.anti hA fun p hp => and_path (.inl rfl) hts hp
        · refine ⟨?_, fun h => absurd rfl h⟩
          simp only [duVisitTest, head_mk, children_mk] at hv
          split at hv
          · exact (fallback (by simp [head_mk]) hv).1
          · rename_i l hlast
            have hcs : cs = cs.dropLast ++ [l] := by
              rw [List.getLast?_eq_some_iff] at hlast
              obtain ⟨ys, rfl⟩ := hlast; simp
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
            obtain ⟨⟨h1, s1⟩, hd, ⟨h2, s2⟩, ht, hv⟩ := hv
            simp at hv
            obtain ⟨-, rfl⟩ := hv
            have hf' := hf
            rw [hcs] at hf' hfrc
            have hvl : ∀ s h s', Inv c s → Fresh s (startsE l) → duVisitTest env n l s = some (h, s') →
                ∀ m, OkD c v False (assignsE l) s s' (fun p => ∃ ch, exec env m l ch = some p) :=
              fun s h s' hi hfr hv m => ((ih l (hf.mem (by rw [hcs]; simp))).2 s h s' hi hfr hv m).1
            have hvd := fun e he => (ih e (hf'.mem (List.mem_append_left _ he))).1
            have o := list_test_okd hc hvl _ hf' hvd _ s h1 s1 h2 s2 hi hfrc hd ht
            have ol := label_test_okd hc duVisit_label hvl _ hf' hvd _ s h1 s1 h2 s2 hi hfrc hd ht
            rw [← hcs] at o ol
            cases m with
            | zero => exact (o 0).anti hA (by rintro p ⟨ch, hp⟩; simp [exec] at hp)
            | succ m =>
              refine ⟨(o m).step.mono hA, fun hl ha p ⟨ch, hp⟩ => ?_, False.elim⟩
              simp only [exec, head_mk, children_mk] at hp
              exact blockE_ind (P := fun p => definedOk v false p.1 = true)
                (G := fun ds => ∀ ch p, seqE (exec env m) ds ch = some p → definedOk v false p.1 = true)
                (fun k rest hr ch p hp => ol ha k rest hr m ch p hp) (fun _ h => h)
                (fun _ _ _ _ => ok_seq) _ _ (fun ch p hp => (o m).good hl ha p ⟨ch, hp⟩) _ _ hp
      · simp only [not_or] at hk
        refine fallback hk.1 ?_
        cases k <;> first | exact absurd rfl hk.1 | exact absurd rfl hk.2 | simpa only [duVisitTest, head_mk] using hv

/-- Without `break`, a local that is marked as always defined has a value at every read. -/
def definedNoBreak : Prop := DefinedOn noBreakH

theorem definedNoBreak_proven : definedNoBreak := by
  intro i hw hcl ha evs hr
  simp only [Input.wf, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at hw
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hw
  have hf : Fit noBreakH i.cands i.v i.body := ⟨mem_wfL.1 h1, h2, h4, h5⟩
  obtain ⟨n, h, s, hd, -, hl⟩ := hcl
  obtain ⟨m, ch, x, ch', hr⟩ := hr
  have o := list_okd h3 i.body hf (fun e he => (visit_okd h3 ha n e (hf.mem he)).1) _ _ h s
    ⟨by simp [DefUse.init]⟩ (by simp [Fresh, DefUse.init]) hd m
  exact o.1.good (by simp [DefUse.init]) hl.symm _ ⟨ch, hr⟩

end JuliaLean.Proofs.JuliaLowering.src.binding_analysis.Jumps
