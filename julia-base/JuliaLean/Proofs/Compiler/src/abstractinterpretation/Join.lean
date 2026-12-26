import JuliaLean.Proofs.Compiler.src.abstractinterpretation.Refine

/-!
The join of two states at the start of a basic block (`stupdate!`, used by `update_bbstate!`).
-/

namespace JuliaLean.Proofs.Compiler.src.abstractinterpretation

open JuliaLean.Compiler JuliaLean.C JuliaLean.Proofs.Compiler.Lattice
open JuliaLean.Proofs.Compiler.src.typelattice JuliaLean.Proofs.Compiler.src.inferenceresult

/-- What the constructors guarantee of an element in a state: no slot wrapper and no
`LimitedAccuracy` inside a slot wrapper, no nested `LimitedAccuracy`, no return-value wrapper. -/
def WellFormed (x : LElt) : Prop :=
  match ignorelimited x with
  | .conditional _ _ t e _ => Plain t ∧ Plain e
  | .mustAlias _ _ vt _ f => Plain vt ∧ Plain f
  | .interConditional .. | .interMustAlias .. | .limitedAccuracy .. => False
  | _ => True

theorem wf_plain {x : LElt} (h : Plain x) : WellFormed x := by
  cases x <;> first | trivial | (cases h.1; done) | (cases h.2; done)

theorem wf_mkConditional (slot d : Int) (t e : LElt) (i : Bool) :
    Returns (mkConditional slot d t e i) WellFormed := by
  intro s r s' hr
  have sp := conditionalCtorSpec_proven slot d t e i
  cases hw : (t.isSlotWrapper || e.isSlotWrapper)
  · cases hl : (t.isLimited || e.isLimited)
    · rw [sp.2.1 hw hl] at hr
      cases hr
      simp only [Bool.or_eq_false_iff] at hw hl
      exact ⟨⟨hw.1, hl.1⟩, hw.2, hl.2⟩
    · obtain ⟨cs, cid, rfl, -⟩ := sp.2.2 hw hl s r s' hr
      trivial
  · obtain ⟨msg, he⟩ := sp.1 hw s
    rw [he] at hr; cases hr

theorem wf_mkMustAlias (slot d k : Int) {vt f : LElt} (hf : Plain f) :
    Returns (mkMustAlias slot d vt k f) WellFormed := by
  intro s r s' hr
  have sp := mustAliasCtorSpec_proven slot d vt k f
  cases hw : (vt.isSlotWrapper || f.isSlotWrapper)
  · cases hl : (vt.isLimited || f.isLimited)
    · rw [sp.2.1 hw hl] at hr
      cases hr
      simp only [Bool.or_eq_false_iff] at hw hl
      exact ⟨⟨hw.1, hl.1⟩, hf⟩
    · obtain ⟨cs, cid, rfl, -⟩ := sp.2.2 hw hl (fun h' => by rw [hf.2] at h'; cases h') s r s' hr
      have := wf_plain hf
      rw [plain_ignore hf]
      unfold WellFormed at this
      rw [plain_ignore hf] at this
      exact this
  · obtain ⟨msg, he⟩ := sp.1 hw s
    rw [he] at hr; cases hr

theorem plain_widen {x : LElt} (h : WellFormed x) (hl : x.isLimited = false) :
    Returns (widenslotwrapper x) Plain := by
  cases x
  case conditional s d t e i =>
    have : widenslotwrapper (.conditional s d t e i) = widenconditional (.conditional s d t e i) := by
      simp [widenslotwrapper, LElt.isAnyConditional, LElt.isConditional]
    rw [this]
    unfold widenconditional
    simp only []
    split <;> exact returns_pure ⟨rfl, rfl⟩
  case mustAlias s d vt k f => exact returns_pure h.2
  case interConditional => exact h.elim
  case interMustAlias => exact h.elim
  case limitedAccuracy => cases hl
  all_goals exact returns_pure ⟨rfl, rfl⟩

/-- What `renumber_slotwrapper` keeps: a value of the element before is a value after it, for
every later table of definitions `δ'` in which a slot has definition 0 (the argument) only if it
had it before. -/
theorem renumber_ok (S : Sem) (L : S.Laws) {typ : LElt} {frm to : List VarState} {pc : Int}
    (hwf : WellFormed typ) :
    Returns (renumberSlotwrapper typ frm to pc) (fun r => WellFormed r ∧
      ∀ (σ : Env S) (δ' : Int → Int) (v : S.V), (∀ s, δ' s = 0 → ssadefs frm s = 0) →
        Sat S σ (ssadefs frm) typ v → Sat S σ δ' r v) := by
  -- the wrapper inside a possible `LimitedAccuracy` first
  have wrap : ∀ w' : LElt, (WellFormed w' ∧ ∀ (σ : Env S) (δ' : Int → Int) (v : S.V),
        (∀ s, δ' s = 0 → ssadefs frm s = 0) → Sat S σ (ssadefs frm) typ v → Sat S σ δ' w' v) →
      Returns (match typ with
        | .limitedAccuracy _ cs cid => mkLimitedAccuracy w' (some (cs, cid))
        | _ => pure w') (fun r => WellFormed r ∧
        ∀ (σ : Env S) (δ' : Int → Int) (v : S.V), (∀ s, δ' s = 0 → ssadefs frm s = 0) →
          Sat S σ (ssadefs frm) typ v → Sat S σ δ' r v) := by
    intro w' hw'
    split
    · intro s r s' hr
      cases hl : w'.isLimited
      · rw [mkLimitedAccuracy_some hl] at hr
        cases hr
        have hi : ignorelimited w' = w' := by cases w' <;> first | rfl | cases hl
        unfold WellFormed Sat at *
        rw [hi] at hw'
        exact hw'
      · obtain ⟨msg, he⟩ := limitedAccuracyCtorSpec_proven.2.1 w' _ _ hl s
        rw [he] at hr; cases hr
    · exact returns_pure hw'
  unfold renumberSlotwrapper
  cases hw : ignorelimited typ
  case conditional slot d t e i =>
    have hp : Plain t ∧ Plain e := by unfold WellFormed at hwf; rw [hw] at hwf; exact hwf
    simp only [pure_bind]
    refine returns_ite (fun h0 => returns_pure ⟨hwf, ?_⟩) (fun h0 => ?_)
    · intro σ δ' v hδ hs
      unfold Sat at *; rw [hw] at hs ⊢
      have hd : d = 0 := eq_of_beq h0
      exact ⟨hs.1, hs.2.1, hs.2.2.1, fun h => hs.2.2.2 (by rw [hd, hδ slot (by rw [← h, hd])])⟩
    refine returns_bind (returns_jlIndex _ _) (fun vs hvs => ?_)
    have hδs : ssadefs frm slot = vs.ssadef := ssadefs_some (by omega) hvs.2
    have fin : Returns (if (d != vs.ssadef) = true then widenslotwrapper (.conditional slot d t e i)
        else mkConditional slot pc t e i) (fun w' => WellFormed w' ∧
        ∀ (σ : Env S) (δ' : Int → Int) (v : S.V), (∀ s, δ' s = 0 → ssadefs frm s = 0) →
          Sat S σ (ssadefs frm) typ v → Sat S σ δ' w' v) := by
      refine returns_ite (fun _ => ?_) (fun hne => ?_)
      · intro s r s' hr
        have hpl := plain_widen (x := .conditional slot d t e i) hp rfl s r s' hr
        refine ⟨wf_plain hpl, fun σ δ' v _ hs => ?_⟩
        unfold Sat at hs; rw [hw] at hs
        exact (sat_plain hpl).2 ((satW_plain hpl).1 (returns_widenslotwrapper L (δ' := δ') hs s r s' hr).1)
      · intro s r s' hr
        refine ⟨wf_mkConditional _ _ _ _ _ s r s' hr, fun σ δ' v _ hs => ?_⟩
        unfold Sat at hs; rw [hw] at hs
        exact returns_mkConditional L hs.2.2.1 (fun _ => hs.2.2.2 (by rw [hδs]; simpa using hne)) s r s' hr
    have rest := returns_ite (c := (d != vs.ssadef) = true)
      (fun h => returns_bind (by simpa only [h, ite_true] using fin) wrap)
      (fun h => returns_bind (by simpa only [h, ite_false] using fin) wrap)
    refine returns_ite (fun hd => ?_) (fun _ => rest)
    refine returns_bind (returns_jlIndex _ _) (fun vt _ => ?_)
    refine returns_ite (fun _ => returns_pure ⟨hwf, ?_⟩) (fun _ => rest)
    intro σ δ' v hδ hs
    unfold Sat at *; rw [hw] at hs ⊢
    exact ⟨hs.1, hs.2.1, hs.2.2.1, fun _ => hs.2.2.2 (by rw [hδs]; exact eq_of_beq hd)⟩
  case mustAlias slot d vty k f =>
    have hp : Plain vty ∧ Plain f := by unfold WellFormed at hwf; rw [hw] at hwf; exact hwf
    simp only [pure_bind]
    refine returns_ite (fun h0 => returns_pure ⟨hwf, ?_⟩) (fun h0 => ?_)
    · intro σ δ' v hδ hs
      unfold Sat at *; rw [hw] at hs ⊢
      have hd : d = 0 := eq_of_beq h0
      exact ⟨hs.1, hs.2.1, hs.2.2.1, fun h => hs.2.2.2 (by rw [hd, hδ slot (by rw [← h, hd])])⟩
    refine returns_bind (returns_jlIndex _ _) (fun vs hvs => ?_)
    have hδs : ssadefs frm slot = vs.ssadef := ssadefs_some (by omega) hvs.2
    have fin : Returns (if (d != vs.ssadef) = true then widenslotwrapper (.mustAlias slot d vty k f)
        else mkMustAlias slot pc vty k f) (fun w' => WellFormed w' ∧
        ∀ (σ : Env S) (δ' : Int → Int) (v : S.V), (∀ s, δ' s = 0 → ssadefs frm s = 0) →
          Sat S σ (ssadefs frm) typ v → Sat S σ δ' w' v) := by
      refine returns_ite (fun _ => ?_) (fun hne => ?_)
      · intro s r s' hr
        have hpl := plain_widen (x := .mustAlias slot d vty k f) hp rfl s r s' hr
        refine ⟨wf_plain hpl, fun σ δ' v _ hs => ?_⟩
        unfold Sat at hs; rw [hw] at hs
        exact (sat_plain hpl).2 ((satW_plain hpl).1 (returns_widenslotwrapper L (δ' := δ') hs s r s' hr).1)
      · intro s r s' hr
        refine ⟨wf_mkMustAlias _ _ _ hp.2 s r s' hr, fun σ δ' v _ hs => ?_⟩
        unfold Sat at hs; rw [hw] at hs
        exact returns_mkMustAlias hp.2 hs.2.2.1 (fun _ => hs.2.2.2 (by rw [hδs]; simpa using hne)) s r s' hr
    have rest := returns_ite (c := (d != vs.ssadef) = true)
      (fun h => returns_bind (by simpa only [h, ite_true] using fin) wrap)
      (fun h => returns_bind (by simpa only [h, ite_false] using fin) wrap)
    refine returns_ite (fun hd => ?_) (fun _ => rest)
    refine returns_bind (returns_jlIndex _ _) (fun vt _ => ?_)
    refine returns_ite (fun _ => returns_pure ⟨hwf, ?_⟩) (fun _ => rest)
    intro σ δ' v hδ hs
    unfold Sat at *; rw [hw] at hs ⊢
    exact ⟨hs.1, hs.2.1, hs.2.2.1, fun _ => hs.2.2.2 (by rw [hδs]; exact eq_of_beq hd)⟩
  all_goals
    refine returns_pure ⟨hwf, fun σ δ' v _ hs => ?_⟩
    unfold Sat at *; rw [hw] at hs ⊢; exact hs

/-- The laws of `⊑`, `===` and `tmerge` that the join relies on, for elements the constructors
can build. -/
structure JoinLaws (S : Sem) (n : Nat) (E : CEnv) (tmerge : Lattice → LElt → LElt → CM LElt)
    (Lt : Lattice) : Prop where
  egal : ∀ a b, WellFormed a → WellFormed b → Returns (eltEgal n E a b) (fun r => r = true →
    ∀ (σ : Env S) (δ : Int → Int) (v : S.V), Sat S σ δ a v ↔ Sat S σ δ b v)
  sub : ∀ a b, WellFormed a → WellFormed b → Returns (sqsub n E Lt a b) (fun r => r = true →
    ∀ (σ : Env S) (δ : Int → Int) (v : S.V), Sat S σ δ a v → Sat S σ δ b v)
  merge : ∀ a b, WellFormed a → WellFormed b → Returns (tmerge Lt a b) (fun r => WellFormed r ∧
    ∀ (σ : Env S) (δ : Int → Int) (v : S.V), Sat S σ δ a v ∨ Sat S σ δ b v → Sat S σ δ r v)

/-- A join keeps the state right: a run that arrives with the state `state` or with the state
`changes` satisfies the state that `stupdate!(𝕃ᵢ, state, changes, join_pc)` stores.

This includes the `Conditional`s and `MustAlias`es in the two states, although the join gives a
slot a new definition when the two sides disagree. A condition that one side made about its own
definition of a slot is then either renumbered to the join, dropped, or stays stale. It never
becomes true of the value that the other side brings. That was the bug behind
`compiler-isa-flag-loop`. -/
def StateJoinSound : Prop :=
  ∀ (S : Sem), S.Laws → ∀ (n : Nat) (E : CEnv) (tmerge : Lattice → LElt → LElt → CM LElt)
    (Lt : Lattice), JoinLaws S n E tmerge Lt →
    ∀ (state changes : List VarState) (joinPc : Int), joinPc ≠ 0 →
      state.length = changes.length →
      (∀ vs ∈ state, WellFormed vs.typ) → (∀ vs ∈ changes, WellFormed vs.typ) →
    Returns (stupdate n E tmerge Lt state changes joinPc)
      (fun r => ∀ σ : Env S, StateOk S σ state ∨ StateOk S σ changes → StateOk S σ r.1)

/-- What the first loop of `stupdate!` makes of an entry of the old state. -/
def Renumbered (S : Sem) (δ : Int → Int) (old new : VarState) : Prop :=
  new.ssadef = old.ssadef ∧ new.undef = old.undef ∧ WellFormed new.typ ∧
  ∀ (σ : Env S) (δ' : Int → Int) (v : S.V), (∀ s, δ' s = 0 → δ s = 0) →
    Sat S σ δ old.typ v → Sat S σ δ' new.typ v

/-- What the second loop makes of the entries `a` (old state) and `b` (arriving state). -/
def Joined (S : Sem) (δa δb : Int → Int) (pc : Int) (a b new : VarState) : Prop :=
  ((new.ssadef = a.ssadef ∧ a.ssadef = b.ssadef) ∨ new.ssadef = pc) ∧
  (a.undef = true ∨ b.undef = true → new.undef = true) ∧
  ∀ (σ : Env S) (δ' : Int → Int) (v : S.V), (∀ s, δ' s = 0 → δa s = 0 ∧ δb s = 0) →
    Sat S σ δa a.typ v ∨ Sat S σ δb b.typ v → Sat S σ δ' new.typ v

theorem returns_schanged {S : Sem} {n : Nat} {E : CEnv} {tmerge : Lattice → LElt → LElt → CM LElt}
    {Lt : Lattice} (J : JoinLaws S n E tmerge Lt) {nv ov : VarState} {pc : Int}
    (hn : WellFormed nv.typ) (ho : WellFormed ov.typ) :
    Returns (schanged n E Lt (some nv) (some ov) pc) (fun c => c = false →
      (nv.ssadef = ov.ssadef ∨ ov.ssadef = pc) ∧ (nv.undef = true → ov.undef = true) ∧
      ∀ (σ : Env S) (δ : Int → Int) (v : S.V), Sat S σ δ nv.typ v → Sat S σ δ ov.typ v) := by
  have jp : ∀ same : Bool, (same = true → (nv.ssadef = ov.ssadef ∧ nv.undef = ov.undef) ∧
      ∀ (σ : Env S) (δ : Int → Int) (v : S.V), Sat S σ δ nv.typ v ↔ Sat S σ δ ov.typ v) →
      Returns (if same = true then pure false else
        if (!((!nv.undef || ov.undef) && (nv.ssadef == ov.ssadef || ov.ssadef == pc))) = true then
          pure true
        else do
          let c ← sqsub n E Lt nv.typ ov.typ
          pure !c : CM Bool) (fun c => c = false →
        (nv.ssadef = ov.ssadef ∨ ov.ssadef = pc) ∧ (nv.undef = true → ov.undef = true) ∧
        ∀ (σ : Env S) (δ : Int → Int) (v : S.V), Sat S σ δ nv.typ v → Sat S σ δ ov.typ v) := by
    intro same hsame
    refine returns_ite (fun h => returns_pure (fun _ => ?_)) (fun _ => ?_)
    · have := hsame h
      exact ⟨Or.inl this.1.1, fun hu => this.1.2 ▸ hu, fun σ δ v => (this.2 σ δ v).1⟩
    refine returns_ite (fun _ => returns_pure (fun h => by cases h)) (fun h => ?_)
    refine returns_bind (J.sub _ _ hn ho) (fun c hc => returns_pure (fun h' => ?_))
    simp only [Bool.not_eq_false, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_false] at h h'
    refine ⟨h.2, fun hu => ?_, hc h'⟩
    rcases h.1 with h1 | h1
    · rw [hu] at h1; cases h1
    · exact h1
  unfold schanged
  refine returns_ite (fun h => ?_) (fun _ => jp false (fun h => by cases h))
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact returns_bind (J.egal _ _ hn ho) (fun same hs => jp same (fun h' => ⟨h, hs h'⟩))

theorem returns_smerge {S : Sem} {n : Nat} {E : CEnv} {tmerge : Lattice → LElt → LElt → CM LElt}
    {Lt : Lattice} (J : JoinLaws S n E tmerge Lt) {nv ov : VarState} {pc : Int}
    (hn : WellFormed nv.typ) (ho : WellFormed ov.typ) :
    Returns (smerge n E tmerge Lt (some ov) (some nv) pc) (fun r => ∃ new, r = some new ∧
      ((new.ssadef = ov.ssadef ∧ ov.ssadef = nv.ssadef) ∨ new.ssadef = pc) ∧
      (ov.undef = true ∨ nv.undef = true → new.undef = true) ∧
      ∀ (σ : Env S) (δ : Int → Int) (v : S.V), Sat S σ δ ov.typ v ∨ Sat S σ δ nv.typ v →
        Sat S σ δ new.typ v) := by
  unfold smerge
  refine returns_bind (J.egal _ _ ho hn) (fun c hc => ?_)
  refine returns_ite (fun h => returns_pure ⟨ov, rfl, ?_⟩) (fun _ => ?_)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact ⟨Or.inl ⟨rfl, h2⟩, fun hu => hu.elim id (h3 ▸ ·), fun σ δ v hv => hv.elim id (hc h1 σ δ v).2⟩
  · refine returns_bind (J.merge _ _ ho hn) (fun t ht => returns_pure ⟨_, rfl, ?_, ?_, ht.2⟩)
    · by_cases h : ov.ssadef = nv.ssadef
      · exact Or.inl ⟨by simp [h], h⟩
      · exact Or.inr (by simp [h])
    · simp

/-- The body of the second loop, after the arriving entry was renumbered to `nv`. -/
theorem join_step {S : Sem} {n : Nat} {E : CEnv} {tmerge : Lattice → LElt → LElt → CM LElt}
    {Lt : Lattice} (J : JoinLaws S n E tmerge Lt) {δa δb : Int → Int} {a b ov nv : VarState}
    {pc : Int} (ha : Renumbered S δa a ov) (hb : Renumbered S δb b nv)
    (cur : List VarState) (i : Nat) (ch : Bool) (hcur : cur[i]? = some ov) :
    Returns (do
      if (← schanged n E Lt (some nv) (some ov) pc) = true then
        match ← smerge n E tmerge Lt (some ov) (some nv) pc with
        | some st => pure (ForInStep.yield (cur.set i st, true))
        | _ => pure (ForInStep.yield (cur, true))
      else pure (ForInStep.yield (cur, ch)) : CM (ForInStep (List VarState × Bool)))
      (fun r => ∃ st : List VarState × Bool, r = .yield st ∧ ∃ new, Joined S δa δb pc a b new ∧
        st.1[i]? = some new ∧ st.1.length = cur.length ∧ ∀ k, k ≠ i → st.1[k]? = cur[k]?) := by
  have hlt : i < cur.length := by
    rcases Nat.lt_or_ge i cur.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hcur; cases hcur
  refine returns_bind (returns_schanged J hb.2.2.1 ha.2.2.1) (fun c hc => ?_)
  refine returns_ite (fun _ => ?_) (fun h => returns_pure ⟨_, rfl, ov, ?_, hcur, rfl, fun _ _ => rfl⟩)
  · refine returns_bind (returns_smerge J hb.2.2.1 ha.2.2.1) (fun r hr => ?_)
    obtain ⟨new, rfl, h1, h2, h3⟩ := hr
    refine returns_pure ⟨_, rfl, new, ⟨?_, ?_, ?_⟩, by simp [hlt], by simp, fun k hk => ?_⟩
    · rw [ha.1, hb.1] at h1; exact h1
    · rw [ha.2.1, hb.2.1] at h2; exact h2
    · intro σ δ' v hδ hv
      exact h3 σ δ' v (hv.imp (ha.2.2.2 σ δ' v (fun s hs => (hδ s hs).1))
        (hb.2.2.2 σ δ' v (fun s hs => (hδ s hs).2)))
    · exact List.getElem?_set_ne (Ne.symm hk)
  · obtain ⟨h1, h2, h3⟩ := hc (by simpa using h)
    refine ⟨?_, ?_, ?_⟩
    · rcases h1 with h1 | h1
      · rw [hb.1, ha.1] at h1; exact Or.inl ⟨ha.1, h1.symm⟩
      · exact Or.inr h1
    · rintro (hu | hu)
      · rw [ha.2.1]; exact hu
      · exact h2 (by rw [hb.2.1]; exact hu)
    · rintro σ δ' v hδ (hv | hv)
      · exact ha.2.2.2 σ δ' v (fun s hs => (hδ s hs).1) hv
      · exact h3 σ δ' v (hb.2.2.2 σ δ' v (fun s hs => (hδ s hs).2) hv)

theorem renumbered_same {S : Sem} {n : Nat} {E : CEnv} {tmerge : Lattice → LElt → LElt → CM LElt}
    {Lt : Lattice} (J : JoinLaws S n E tmerge Lt) {δ : Int → Int} {a : VarState} {t : LElt}
    (hwa : WellFormed a.typ) (hwt : WellFormed t)
    (h : ∀ (σ : Env S) (δ' : Int → Int) (v : S.V), (∀ s, δ' s = 0 → δ s = 0) →
      Sat S σ δ a.typ v → Sat S σ δ' t v) :
    Returns (eltEgal n E t a.typ) (fun c => c = true → Renumbered S δ a a) :=
  returns_mono (J.egal _ _ hwt hwa) (fun _ hr hc =>
    ⟨rfl, rfl, hwa, fun σ δ' v hδ hv => (hr hc σ δ' v).1 (h σ δ' v hδ hv)⟩)

theorem ssadefs_congr {xs ys : List VarState} (hl : xs.length = ys.length)
    (h : ∀ (k : Nat) (a : VarState), xs[k]? = some a →
      ∃ b : VarState, ys[k]? = some b ∧ b.ssadef = a.ssadef) :
    ssadefs ys = ssadefs xs := by
  funext s
  unfold ssadefs
  refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
  cases hx : xs[s.toNat - 1]? with
  | none =>
    have : ys[s.toNat - 1]? = none := by
      rw [List.getElem?_eq_none_iff] at hx ⊢; omega
    rw [this]
  | some a => obtain ⟨b, hb, hd⟩ := h _ a hx; rw [hb]; simp [hd]

/-- `returns_forIn_range'` with the upper bound of the index. -/
theorem returns_forIn_range_lt {β : Type} (I : Nat → β → Prop) (f : Nat → β → CM (ForInStep β)) :
    ∀ k start b, (∀ i b, start ≤ i → i < start + k → I i b →
        Returns (f i b) (fun r => ∃ b', r = .yield b' ∧ I (i + 1) b')) →
      I start b → Returns (forIn (List.range' start k) b f) (I (start + k)) := by
  intro k
  induction k with
  | zero => intro start b _ hb; simp only [List.range'_zero, List.forIn_nil]; exact returns_pure hb
  | succ k ih =>
    intro start b hstep hb
    simp only [List.range'_succ, List.forIn_cons]
    refine returns_bind (hstep start b (Nat.le_refl _) (by omega) hb) ?_
    rintro r ⟨b', rfl, hb'⟩
    rw [show start + (k + 1) = start + 1 + k by omega]
    exact ih (start + 1) b' (fun i b h1 h2 => hstep i b (by omega) (by omega)) hb'

theorem getElem_some {α : Type} {xs : List α} {i : Nat} (h : i < xs.length) : ∃ a, xs[i]? = some a :=
  ⟨xs[i], List.getElem?_eq_getElem h⟩

theorem stateJoinSound_proven : StateJoinSound := by
  intro S L n E tmerge Lt J state changes pc hpc hlen hws hwc
  unfold stupdate
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  have hsize : ∀ k, Std.Legacy.Range.size [:k] = k := by intro k; simp [Std.Legacy.Range.size]
  have look : ∀ (xs : List VarState) (i : Nat) (a : VarState), xs[i]? = some a → xs[i]! = a := by
    intro xs i a h; rw [List.getElem!_eq_getElem?_getD, h]; rfl
  -- the first loop
  have loop₁ := fun f h => returns_forIn_range_lt (fun i (st : List VarState × Bool) =>
    st.1.length = state.length ∧ ∀ (k : Nat) (a : VarState), state[k]? = some a →
      ∃ new : VarState, st.1[k]? = some new ∧
        if k < i then Renumbered S (ssadefs state) a new else new = a) f state.length 0 (state, false) h
      ⟨rfl, fun k a h => ⟨a, h, by simp⟩⟩
  rw [hsize]
  refine returns_bind (loop₁ _ ?_) (fun st₁ h₁ => ?_)
  · intro i st _ hi ⟨hl, hst⟩
    have hi : i < state.length := by omega
    obtain ⟨a, ha⟩ := getElem_some hi
    obtain ⟨cur, hcur, hc⟩ := hst i a ha
    simp only [Nat.lt_irrefl, ite_false] at hc
    subst hc
    have hδ : ssadefs st.1 = ssadefs state := ssadefs_congr hl.symm (fun k b hb => by
      obtain ⟨new, h1, h2⟩ := hst k b hb
      refine ⟨new, h1, ?_⟩
      split at h2
      · exact h2.1
      · rw [h2])
    rw [look _ _ _ hcur]
    have hwa := hws cur (List.mem_of_getElem? ha)
    refine returns_bind (renumber_ok S L hwa) (fun t ht => ?_)
    rw [hδ] at ht
    have next : ∀ (st' : List VarState) (new : VarState), st'.length = st.1.length →
        st'[i]? = some new → (∀ k, k ≠ i → st'[k]? = st.1[k]?) →
        Renumbered S (ssadefs state) cur new →
        st'.length = state.length ∧ ∀ (k : Nat) (a : VarState), state[k]? = some a →
          ∃ new : VarState, st'[k]? = some new ∧
            if k < i + 1 then Renumbered S (ssadefs state) a new else new = a := by
      intro st' new h1 h2 h3 h4
      refine ⟨h1.trans hl, fun k b hb => ?_⟩
      by_cases hk : k = i
      · subst hk; rw [ha] at hb; cases hb
        exact ⟨new, h2, by rw [ite_eq_left (by omega)]; exact h4⟩
      · obtain ⟨new', h5, h6⟩ := hst k b hb
        refine ⟨new', (h3 k hk).trans h5, ?_⟩
        by_cases hki : k < i
        · rw [ite_eq_left (by omega)]; rwa [ite_eq_left hki] at h6
        · rw [ite_eq_right (by omega)]; rwa [ite_eq_right hki] at h6
    refine returns_bind (renumbered_same J hwa ht.1 (fun σ δ' v => ht.2 σ δ' v)) (fun c hc => ?_)
    refine returns_ite (fun _ => returns_pure ⟨_, rfl, ?_⟩) (fun h => returns_pure ⟨_, rfl, ?_⟩)
    · exact next _ ⟨t, cur.ssadef, cur.undef⟩ (by simp) (by simp [hl, hi])
        (fun k hk => List.getElem?_set_ne (Ne.symm hk)) ⟨rfl, rfl, ht.1, ht.2⟩
    · exact next _ cur rfl hcur (fun _ _ => rfl) (hc (by simpa using h))
  rw [Nat.zero_add] at h₁
  have h₁r : ∀ (k : Nat) (a : VarState), state[k]? = some a →
      ∃ new : VarState, st₁.1[k]? = some new ∧ Renumbered S (ssadefs state) a new := by
    intro k a ha
    obtain ⟨new, h1, h2⟩ := h₁.2 k a ha
    have hk : k < state.length := by
      rcases Nat.lt_or_ge k state.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at ha; cases ha
    rw [ite_eq_left hk] at h2
    exact ⟨new, h1, h2⟩
  -- the second loop
  have loop₂ := fun f h => returns_forIn_range_lt (fun i (st : List VarState × Bool) =>
    st.1.length = state.length ∧ ∀ (k : Nat) (a b : VarState), state[k]? = some a →
      changes[k]? = some b → ∃ new : VarState, st.1[k]? = some new ∧
        if k < i then Joined S (ssadefs state) (ssadefs changes) pc a b new
        else Renumbered S (ssadefs state) a new) f state.length 0 (st₁.1, st₁.2) h
      ⟨h₁.1, fun k a b h _ => by
        obtain ⟨new, h1, h2⟩ := h₁r k a h
        exact ⟨new, h1, by simpa using h2⟩⟩
  rw [hsize, h₁.1]
  refine returns_bind (loop₂ _ ?_) (fun st₂ h₂ => returns_pure (fun σ hσ => ?_))
  · intro i st _ hi ⟨hl, hst⟩
    have hi : i < state.length := by omega
    obtain ⟨a, ha⟩ := getElem_some hi
    obtain ⟨b, hb⟩ := getElem_some (hlen ▸ hi)
    obtain ⟨ov, hov, ho⟩ := hst i a b ha hb
    simp only [Nat.lt_irrefl, ite_false] at ho
    refine returns_bind (returns_jlIndex _ _) (fun nt hnt => ?_)
    have : nt = b := by have := hnt.2; rw [Nat.add_sub_cancel, hb] at this; cases this; rfl
    subst this
    rw [look _ _ _ hov]
    have hwb := hwc nt (List.mem_of_getElem? hb)
    refine returns_bind (renumber_ok S L hwb) (fun t ht => ?_)
    have next : ∀ r : ForInStep (List VarState × Bool),
        (∃ st' : List VarState × Bool, r = .yield st' ∧ ∃ new,
          Joined S (ssadefs state) (ssadefs changes) pc a nt new ∧
          st'.1[i]? = some new ∧ st'.1.length = st.1.length ∧ ∀ k, k ≠ i → st'.1[k]? = st.1[k]?) →
        ∃ st' : List VarState × Bool, r = .yield st' ∧ st'.1.length = state.length ∧
          ∀ (k : Nat) (a b : VarState), state[k]? = some a → changes[k]? = some b →
            ∃ new : VarState, st'.1[k]? = some new ∧
              if k < i + 1 then Joined S (ssadefs state) (ssadefs changes) pc a b new
              else Renumbered S (ssadefs state) a new := by
      rintro r ⟨st', rfl, new, h4, h2, h1, h3⟩
      refine ⟨st', rfl, h1.trans hl, fun k a' b' ha' hb' => ?_⟩
      by_cases hk : k = i
      · subst hk; rw [ha] at ha'; rw [hb] at hb'; cases ha'; cases hb'
        exact ⟨new, h2, by rw [ite_eq_left (by omega)]; exact h4⟩
      · obtain ⟨new', h5, h6⟩ := hst k a' b' ha' hb'
        refine ⟨new', (h3 k hk).trans h5, ?_⟩
        by_cases hki : k < i
        · rw [ite_eq_left (by omega)]; rwa [ite_eq_left hki] at h6
        · rw [ite_eq_right (by omega)]; rwa [ite_eq_right hki] at h6
    refine returns_bind (renumbered_same J hwb ht.1 (fun σ δ' v => ht.2 σ δ' v)) (fun c hc => ?_)
    refine returns_ite (fun _ => ?_) (fun h => ?_)
    · exact returns_mono (join_step (b := nt) (nv := ⟨t, nt.ssadef, nt.undef⟩) (δb := ssadefs changes) J ho ⟨rfl, rfl, ht.1, ht.2⟩ st.1 i st.2 hov) next
    · exact returns_mono (join_step J ho (hc (by simpa using h)) st.1 i st.2 hov) next
  rw [Nat.zero_add] at h₂
  -- the joined state is right
  have hj : ∀ (k : Nat) (new : VarState), st₂.1[k]? = some new → ∃ a b, state[k]? = some a ∧
      changes[k]? = some b ∧ Joined S (ssadefs state) (ssadefs changes) pc a b new := by
    intro k new hnew
    have hk : k < state.length := by
      rcases Nat.lt_or_ge k state.length with h | h
      · exact h
      · rw [List.getElem?_eq_none (by omega)] at hnew; cases hnew
    obtain ⟨a, ha⟩ := getElem_some hk
    obtain ⟨b, hb⟩ := getElem_some (hlen ▸ hk)
    obtain ⟨new', h1, h2⟩ := h₂.2 k a b ha hb
    rw [hnew] at h1; cases h1
    rw [ite_eq_left hk] at h2
    exact ⟨a, b, ha, hb, h2⟩
  have hδ : ∀ s, ssadefs st₂.1 s = 0 → ssadefs state s = 0 ∧ ssadefs changes s = 0 := by
    intro s hs
    by_cases h1 : s < 1
    · simp [ssadefs, h1]
    cases hx : st₂.1[s.toNat - 1]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at hx
      have e1 : state[s.toNat - 1]? = none := by rw [List.getElem?_eq_none_iff]; omega
      have e2 : changes[s.toNat - 1]? = none := by rw [List.getElem?_eq_none_iff]; omega
      simp [ssadefs, e1, e2]
    | some new =>
      obtain ⟨a, b, ha, hb, hJ⟩ := hj _ _ hx
      rw [ssadefs_some (by omega) hx] at hs
      rw [ssadefs_some (by omega) ha, ssadefs_some (by omega) hb]
      rcases hJ.1 with ⟨h2, h3⟩ | h2 <;> omega
  intro k new hnew
  obtain ⟨a, b, ha, hb, hJ⟩ := hj k new hnew
  refine ⟨fun v hv => hJ.2.2 σ _ v hδ ?_, fun hn => hJ.2.1 ?_⟩
  · exact hσ.imp (fun h => (h k a ha).1 v hv) (fun h => (h k b hb).1 v hv)
  · exact hσ.imp (fun h => (h k a ha).2 hn) (fun h => (h k b hb).2 hn)

end JuliaLean.Proofs.Compiler.src.abstractinterpretation
