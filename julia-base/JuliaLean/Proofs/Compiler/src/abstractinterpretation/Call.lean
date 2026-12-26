import JuliaLean.Proofs.Compiler.src.abstractinterpretation.Sem

/-!
What a returned condition tells the caller: `propagate_conditional`, `conditional_argtype` and
`from_interconditional`.

A callee returns `InterConditional(i, t, e)` when its result is a `Bool` that says whether its
argument `i` has type `t` (true) or `e` (false). The caller turns that into a `Conditional` about
one of its own slots.
-/

namespace JuliaLean.Proofs.Compiler.src.abstractinterpretation

open JuliaLean.Compiler JuliaLean.C JuliaLean.Proofs.Compiler.Lattice
open JuliaLean.Proofs.Compiler.src.typelattice JuliaLean.Proofs.Compiler.src.inferenceresult

/-- `v` is a possible result of a call with the arguments `arg 1, arg 2, …` whose return type is
`rt`. -/
def RetOk (S : Sem) (arg : Int → S.V) (rt : LElt) (v : S.V) : Prop :=
  match rt with
  | .interConditional i t e => (v = S.tr ∧ S.Mem t (arg i)) ∨ (v = S.fa ∧ S.Mem e (arg i))
  | _ => S.Mem rt v

/-- The laws of `tmeet` and `widenconst` used below. For a slot wrapper, `Mem` is the
meaning of its widened element, and for a `Vararg` it is the meaning of the element type. `field`
is about a refined field: if a value of `vartyp` has a field value in `t`,
`form_mustalias_refinement` gives a type that has the value. -/
structure CallLaws (S : Sem) (ops : TmeetOps) (n : Nat) (E : CEnv) (Lt : Lattice) : Prop where
  any : ∀ v, S.Mem (.ty anyType) v
  vararg : ∀ t v, S.Mem (.ty t) v → S.Mem (.ty (unwrapva t)) v
  widen : ∀ a, Returns (widenconst n E a) (fun t => ∀ v, S.Mem a v → S.Mem (.ty t) v)
  meet : ∀ a t, Returns (tmeet ops n E Lt a t) (fun r => ∀ v, S.Mem a v → S.Mem (.ty t) v → S.Mem r v)
  field : ∀ slot d vt k f t, Returns (formMustaliasRefinement n E (.mustAlias slot d vt k f) t)
    (fun r => ∀ x, S.Mem vt x → S.Mem t (S.fld x k) → ∃ r', r = some r' ∧ S.Mem r' x)

/-- The caller's view of the arguments is right. `argtypes[i]` holds the value of argument `i`,
a `MustAlias` in it is current, and `slots[i]` is a slot that holds argument `i`. These are the
types and slots that `abstract_call` collects, after `widen_stale_slotwrapper`. -/
def ArgsOk (S : Sem) (σ : Env S) (δ : Int → Int) (arg : Int → S.V) (argtypes : List LElt)
    (slots : List (Option Int)) : Prop :=
  ∀ (i : Nat) (a : LElt), argtypes[i]? = some a →
    (∀ s, slots[i]? = some (some s) → 1 ≤ s ∧ σ s = some (arg ((i : Int) + 1))) ∧
    (a.isVarargElt = false → Sat S σ δ a (arg ((i : Int) + 1))) ∧
    (∀ s d vt k f, a = .mustAlias s d vt k f → 1 ≤ s ∧ d = δ s ∧ σ s ≠ none)

/-- The types that `from_interconditional` reads for argument `i` are right: the first one if the
call returned `true`, the second one if it returned `false`. -/
def InfoOk (S : Sem) (ops : TmeetOps) (n : Nat) (E : CEnv) (Lt : Lattice) (arg : Int → S.V)
    (rt : LElt) (v : S.V) (argtypes : List LElt) (info : CondInfo) : Prop :=
  match info with
  | .refined ts es => ∀ i : Nat, (∀ t, ts[i]? = some t → v = S.tr → S.Mem t (arg ((i : Int) + 1))) ∧
      (∀ e, es[i]? = some e → v = S.fa → S.Mem e (arg ((i : Int) + 1)))
  | .sig sig => ∀ i : Nat, Returns (conditionalArgtype ops n E Lt rt sig argtypes i)
      (fun r => ∀ s t e, r = .interConditional s t e →
        (v = S.tr → S.Mem t (arg i)) ∧ (v = S.fa → S.Mem e (arg i)))

/-- A returned condition refines the right slot of the caller (`from_interconditional`). If the
call returned `v`, the condition that the caller stores for the call result is true of the
caller's slots. The slot of the result holds the argument that the callee tested, also when that
argument is a field of the slot's value (`MustAlias`) and when the callee has varargs. A result
of `Union{}` means that the call cannot have returned. -/
def FromInterconditionalSound : Prop :=
  ∀ (S : Sem), S.Laws → ∀ (ops : TmeetOps) (n : Nat) (E : CEnv) (Lt : Lattice),
    CallLaws S ops n E Lt →
    ∀ (σ : Env S) (vtypes : List VarState) (arg : Int → S.V) (i : Int) (t e : LElt) (v : S.V)
      (slots : Option (List (Option Int))) (argtypes : List LElt) (info : CondInfo),
    1 ≤ i → RetOk S arg (.interConditional i t e) v →
    ArgsOk S σ (ssadefs vtypes) arg argtypes (slots.getD []) →
    InfoOk S ops n E Lt arg (.interConditional i t e) v argtypes info →
    Returns (fromInterconditional ops n E Lt (.interConditional i t e) slots argtypes info vtypes)
      (fun r => Sat S σ (ssadefs vtypes) r v)

/-- The types that `conditional_argtype` gives for argument `i` from the callee's signature are
right. This is the information that `from_interconditional` uses when there was no refined result
of inference. `tmatch` is the declared type of the parameter, which has the argument because the
call reached this method. -/
def ConditionalArgtypeSound : Prop :=
  ∀ (S : Sem), S.Laws → ∀ (ops : TmeetOps) (n : Nat) (E : CEnv) (Lt : Lattice),
    CallLaws S ops n E Lt →
    ∀ (σ : Env S) (δ : Int → Int) (arg : Int → S.V) (rt : LElt) (v : S.V) (sig : Val)
      (argtypes : List LElt) (i : Nat) (a : LElt),
    rt.isInterConditional = true → RetOk S arg rt v →
    argtypes[i - 1]? = some a → a.isLimited = false → Sat S σ δ a (arg i) →
    Returns (fieldtypeJ n E sig i) (fun T => S.Mem (.ty T) (arg i)) →
    Returns (conditionalArgtype ops n E Lt rt sig argtypes i)
      (fun r => ∀ s t e, r = .interConditional s t e →
        (v = S.tr → S.Mem t (arg i)) ∧ (v = S.fa → S.Mem e (arg i)))

/-! ## Proofs -/

theorem retOk_bool {S : Sem} (L : S.Laws) {arg : Int → S.V} {i : Int} {t e : LElt} {v : S.V}
    (h : RetOk S arg (.interConditional i t e) v) :
    (v = S.tr ∧ t.isBottom = false) ∨ (v = S.fa ∧ e.isBottom = false) :=
  h.imp (fun h => ⟨h.1, mem_not_bottom L h.2⟩) (fun h => ⟨h.1, mem_not_bottom L h.2⟩)

theorem maybeExtract_inter (i : Int) (t e : LElt) :
    maybeExtractConstBool (.interConditional i t e) =
      if (t.isBottom && !e.isBottom) = true then some false
      else if (e.isBottom && !t.isBottom) = true then some true else none := rfl

theorem condval_false {S : Sem} (L : S.Laws) {arg : Int → S.V} {i : Int} {t e : LElt} {v : S.V}
    (h : RetOk S arg (.interConditional i t e) v)
    (hc : maybeExtractConstBool (.interConditional i t e) = some false) : v ≠ S.tr := by
  rintro rfl
  rcases h with ⟨_, h⟩ | ⟨h, _⟩
  · have := mem_not_bottom L h
    rw [maybeExtract_inter, this] at hc
    simp at hc
  · exact L.ne h

theorem condval_true {S : Sem} (L : S.Laws) {arg : Int → S.V} {i : Int} {t e : LElt} {v : S.V}
    (h : RetOk S arg (.interConditional i t e) v)
    (hc : maybeExtractConstBool (.interConditional i t e) = some true) : v ≠ S.fa := by
  rintro rfl
  rcases h with ⟨h, _⟩ | ⟨_, h⟩
  · exact L.ne h.symm
  · have := mem_not_bottom L h
    rw [maybeExtract_inter, this] at hc
    simp at hc

theorem sat_mem_widen {S : Sem} (L : S.Laws) {σ : Env S} {δ : Int → Int} {a : LElt} {v : S.V}
    (h : Sat S σ δ a v) (hl : a.isLimited = false) :
    Returns (widenslotwrapper a) (fun r => S.Mem r v ∧ Plain r) := by
  have hi : ignorelimited a = a := by cases a <;> first | rfl | cases hl
  unfold Sat at h; rw [hi] at h
  exact returns_mono (returns_widenslotwrapper L (δ' := δ) h) (fun r hr => ⟨(satW_plain hr.2).1 hr.1, hr.2⟩)

theorem returns_widenInter {S : Sem} (L : S.Laws) {σ : Env S} {δ : Int → Int} {arg : Int → S.V}
    {i : Int} {t e : LElt} {v : S.V} (h : RetOk S arg (.interConditional i t e) v) :
    Returns (widenconditional (.interConditional i t e)) (fun r => Sat S σ δ r v) := by
  have hb := retOk_bool L h
  by_cases ht : t = .ty .bottom
  · subst ht
    refine returns_pure (?_ : S.Mem (.const (boolVal false)) v)
    rcases hb with ⟨_, hb⟩ | ⟨h, _⟩
    · cases hb
    · exact (L.constF v).2 h
  · by_cases he : e = .ty .bottom
    · subst he
      have : widenconditional (.interConditional i t (.ty .bottom)) = pure (.const (boolVal true)) := by
        simp [widenconditional]
      rw [this]
      rcases hb with ⟨h, _⟩ | ⟨_, hb⟩
      · exact returns_pure ((L.constT v).2 h)
      · cases hb
    · have : widenconditional (.interConditional i t e) = pure (.ty boolTy) := by
        simp [widenconditional]
      rw [this]
      exact returns_pure ((L.boolT v).2 (hb.imp And.left And.left))

/-! ### `propagate_conditional` -/

theorem isConstBool_mem {S : Sem} (L : S.Laws) {x : LElt} {b : Bool} {v : S.V}
    (h : x.isConstBool b = true) (hm : S.Mem x v) : v = if b then S.tr else S.fa := by
  cases x <;> try (cases h; done)
  rename_i c
  exact (L.const c b (by simpa [LElt.isConstBool] using h) v).1 hm

theorem constBool_cases {x : LElt} (h : isConstBoolOrBottom x = true) :
    x.isBottom = true ∨ x.isConstBool true = true ∨ x.isConstBool false = true := by
  cases x <;> try (exact Or.inl h)
  rename_i c
  simp only [isConstBoolOrBottom] at h
  cases hc : asBool? c with
  | none => rw [hc] at h; cases h
  | some b => cases b <;> simp [LElt.isConstBool, hc]

theorem isConstBool_excl {x : LElt} {b : Bool} (h : x.isConstBool b = true) :
    x.isConstBool (!b) = false := by
  cases x <;> try (cases h; done)
  simp only [LElt.isConstBool, beq_iff_eq] at h ⊢
  rw [h]; cases b <;> rfl

theorem propagate_ok {S : Sem} (L : S.Laws) {σ : Env S} {δ : Int → Int} {arg : Int → S.V}
    {i slot d : Int} {t e ct ce : LElt} {isdef : Bool} {v : S.V}
    (hr : RetOk S arg (.interConditional i t e) v)
    (ht : isConstBoolOrBottom t = true) (he : isConstBoolOrBottom e = true)
    (hc : SatW S σ δ (.conditional slot d ct ce isdef) (arg i)) :
    Returns (propagateConditional (.interConditional i t e) (.conditional slot d ct ce isdef))
      (fun r => Sat S σ δ r v) := by
  obtain ⟨-, -, hcb, hcur⟩ := hc
  -- the branch types of the new condition
  have hthen : v = S.tr → (if t.isConstBool false = true then ce else ct).isBottom = false ∧
      (d = δ slot → ∀ x, σ slot = some x → S.Mem (if t.isConstBool false = true then ce else ct) x) := by
    intro hv
    have hm : S.Mem t (arg i) := by
      rcases hr with h | h
      · exact h.2
      · exact absurd (hv.symm.trans h.1) L.ne
    rcases constBool_cases ht with h | h | h
    · rw [mem_not_bottom L hm] at h; cases h
    · have ha : arg i = S.tr := isConstBool_mem L h hm
      rw [show t.isConstBool false = false from isConstBool_excl h]
      refine ⟨?_, fun hd => ((hcur hd).1 ha).1⟩
      rcases hcb with h | h
      · exact h.2
      · exact absurd (ha.symm.trans h.1) L.ne
    · have ha : arg i = S.fa := isConstBool_mem L h hm
      rw [h]
      refine ⟨?_, fun hd => (hcur hd).2 ha⟩
      rcases hcb with h | h
      · exact absurd (h.1.symm.trans ha) L.ne
      · exact h.2
  have helse : v = S.fa → (if e.isConstBool true = true then ct else ce).isBottom = false ∧
      (d = δ slot → ∀ x, σ slot = some x → S.Mem (if e.isConstBool true = true then ct else ce) x) := by
    intro hv
    have hm : S.Mem e (arg i) := by
      rcases hr with h | h
      · exact absurd (h.1.symm.trans hv) L.ne
      · exact h.2
    rcases constBool_cases he with h | h | h
    · rw [mem_not_bottom L hm] at h; cases h
    · have ha : arg i = S.tr := isConstBool_mem L h hm
      rw [h]
      refine ⟨?_, fun hd => ((hcur hd).1 ha).1⟩
      rcases hcb with h | h
      · exact h.2
      · exact absurd (ha.symm.trans h.1) L.ne
    · have ha : arg i = S.fa := isConstBool_mem L h hm
      rw [show e.isConstBool true = false from isConstBool_excl h]
      refine ⟨?_, fun hd => (hcur hd).2 ha⟩
      rcases hcb with h | h
      · exact absurd (h.1.symm.trans ha) L.ne
      · exact h.2
  have hv := retOk_bool L hr
  have key : ∀ a b : LElt,
      (v = S.tr → a = if t.isConstBool false = true then ce else ct) →
      (v = S.fa → b = if e.isConstBool true = true then ct else ce) →
      Returns (mkConditional slot d a b) (fun r => Sat S σ δ r v) := by
    intro a b ha hb
    refine returns_mkConditional L ?_ (fun hd => ⟨fun h => ⟨?_, fun h => by cases h⟩, fun h => ?_⟩)
    · rcases hv with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl ⟨h, ha h ▸ (hthen h).1⟩
      · exact Or.inr ⟨h, hb h ▸ (helse h).1⟩
    · rw [ha h]; exact (hthen h).2 hd
    · rw [hb h]; exact (helse h).2 hd
  unfold propagateConditional
  simp only []
  refine returns_ite (fun hb => ?_) (fun _ => returns_ite (fun hb => ?_) (fun _ => ?_))
  · refine returns_ite (fun _ => returns_jlThrow _ _ _) (fun _ => ?_)
    refine key _ _ (fun h => ?_) (fun _ => rfl)
    rcases hv with ⟨_, h'⟩ | ⟨h', _⟩
    · rw [hb] at h'; cases h'
    · exact absurd (h.symm.trans h') L.ne
  · refine key _ _ (fun _ => rfl) (fun h => ?_)
    rcases hv with ⟨h', _⟩ | ⟨_, h'⟩
    · exact absurd (h'.symm.trans h) L.ne
    · rw [hb] at h'; cases h'
  · exact key _ _ (fun _ => rfl) (fun _ => rfl)

/-! ### The argument loop -/

/-- `y` is the value that `(alias, slot)` stands for: the slot's value, or the aliased field of it. -/
def TargetVal (S : Sem) (σ : Env S) (δ : Int → Int) (alias : Option LElt) (slot : Int) (y : S.V) : Prop :=
  match alias with
  | none => σ slot = some y
  | some a => ∃ d vt k f x, a = .mustAlias slot d vt k f ∧ d = δ slot ∧ σ slot = some x ∧
      S.Mem vt x ∧ y = S.fld x k

/-- What the loop knows so far. -/
def IcOk (S : Sem) (σ : Env S) (δ : Int → Int) (v : S.V) (st : IcState) : Prop :=
  st = {} ∨ (1 ≤ st.slot ∧ ∃ y, TargetVal S σ δ st.alias st.slot y ∧
    (v = S.tr → S.Mem st.thentype y) ∧ (v = S.fa → S.Mem st.elsetype y))

theorem icTarget_ok {S : Sem} {n : Nat} {E : CEnv} {σ : Env S} {δ : Int → Int}
    {st : IcState} {argtyp : LElt} {arg : Option Int} {w : S.V}
    (h1 : ∀ s, arg = some s → 1 ≤ s ∧ σ s = some w)
    (h2 : argtyp.isVarargElt = false → Sat S σ δ argtyp w)
    (h3 : ∀ s d vt k f, argtyp = .mustAlias s d vt k f → 1 ≤ s ∧ d = δ s ∧ σ s ≠ none) :
    Returns (icTarget n E st argtyp arg) (fun r => ∀ old id al, r = some (old, id, al) →
      1 ≤ id ∧ TargetVal S σ δ al id w ∧
      (id = st.slot → ∀ y, TargetVal S σ δ st.alias st.slot y → y = w)) := by
  -- a current `MustAlias` stands for its field
  have aliasVal : ∀ s d vt k f, argtyp = .mustAlias s d vt k f →
      1 ≤ s ∧ TargetVal S σ δ (some argtyp) s w := by
    intro s d vt k f ha
    subst ha
    obtain ⟨hs, hd, hx⟩ := h3 _ _ _ _ _ rfl
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hx
    have := (h2 rfl).2.2.2 hd x hx
    exact ⟨hs, d, vt, k, f, x, rfl, hd, hx, this⟩
  unfold icTarget
  cases hal : st.alias with
  | none =>
    simp only []
    have tail : Returns (match (generalizing := false) argtyp with
        | .mustAlias aslot _ _ _ fldtyp =>
          if st.slot == 0 then pure (some (fldtyp, aslot, some argtyp)) else pure none
        | _ => pure none : CM (Option (LElt × Int × Option LElt)))
        (fun r => ∀ old id al, r = some (old, id, al) → 1 ≤ id ∧ TargetVal S σ δ al id w ∧
          (id = st.slot → ∀ y, TargetVal S σ δ none st.slot y → y = w)) := by
      split
      · refine returns_ite (fun h0 => returns_pure ?_) (fun _ => returns_pure (fun _ _ _ h => by cases h))
        intro old id al h
        cases h
        obtain ⟨hs, ht⟩ := aliasVal _ _ _ _ _ rfl
        exact ⟨hs, ht, fun h => by have := eq_of_beq h0; omega⟩
      · exact returns_pure (fun _ _ _ h => by cases h)
    cases arg with
    | none => exact tail
    | some s =>
      refine returns_bind (returns_true _) (fun wt _ => ?_)
      refine returns_ite (fun _ => returns_pure ?_) (fun _ => tail)
      intro old id al h
      cases h
      obtain ⟨hs, hσ⟩ := h1 _ rfl
      refine ⟨hs, hσ, fun h y hy => ?_⟩
      have hy : σ st.slot = some y := hy
      rw [← h, hσ] at hy; cases hy; rfl
  | some alias =>
    simp only []
    refine returns_ite (fun hm => ?_) (fun _ => returns_pure (fun _ _ _ h => by cases h))
    cases argtyp <;> try (cases hm; done)
    rename_i s d vt k f
    refine returns_bind (Q := fun b => b = true → isSameAlias (.mustAlias s d vt k f) alias = true) ?_
      (fun b hb => ?_)
    · cases alias <;> first
        | exact returns_bind (returns_jlThrow _ _ (fun _ => False)) (fun _ h => h.elim)
        | (simp only [issubalias, pure_bind]
           refine returns_ite (fun _ => returns_pure (fun h => by cases h)) (fun h => ?_)
           exact returns_mono (returns_true _) (fun _ _ _ => by simpa using h))
    refine returns_ite (fun hc => ?_) (fun _ => returns_pure (fun _ _ _ h => by cases h))
    have hs := hb hc
    cases alias <;> try (cases hs; done)
    rename_i s' d' vt' k' f'
    refine returns_pure (fun old id al h => ?_)
    cases h
    simp only [isSameAlias, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨h1', h2'⟩ := aliasVal _ _ _ _ _ rfl
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
    refine ⟨h1', h2', fun _ y hy => ?_⟩
    obtain ⟨_, _, _, _, x, he, _, hx, _, hv⟩ := h2'
    obtain ⟨_, _, _, _, x', he', _, hx', _, hy'⟩ := hy
    cases he; cases he'
    rw [hx] at hx'; cases hx'
    rw [hv, hy']

theorem icNarrow_ok {S : Sem} {ops : TmeetOps} {n : Nat} {E : CEnv} {Lt : Lattice}
    (C : CallLaws S ops n E Lt) {old new : LElt} {y : S.V} (h1 : S.Mem old y) (h2 : S.Mem new y) :
    Returns (icNarrow ops n E Lt old new) (fun r => S.Mem r y) := by
  unfold icNarrow
  refine returns_bind (returns_true _) (fun c _ => ?_)
  refine returns_ite (fun _ => returns_pure h2) (fun _ => ?_)
  refine returns_bind (C.widen new) (fun t ht => ?_)
  exact returns_mono (C.meet old t) (fun r hr => hr y h1 (ht y h2))

theorem icStep_ok {S : Sem} (L : S.Laws) {ops : TmeetOps} {n : Nat} {E : CEnv} {Lt : Lattice}
    (C : CallLaws S ops n E Lt) {σ : Env S} {δ : Int → Int} {arg : Int → S.V} {r : Int}
    {t e : LElt} {v : S.V} (hr : RetOk S arg (.interConditional r t e) v)
    {argtypes : List LElt} {info : CondInfo}
    (hi : InfoOk S ops n E Lt arg (.interConditional r t e) v argtypes info)
    {st : IcState} (hst : IcOk S σ δ v st) {i : Nat} {argtyp : LElt} {a : Option Int}
    (h1 : ∀ s, a = some s → 1 ≤ s ∧ σ s = some (arg i))
    (h2 : argtyp.isVarargElt = false → Sat S σ δ argtyp (arg i))
    (h3 : ∀ s d vt k f, argtyp = .mustAlias s d vt k f → 1 ≤ s ∧ d = δ s ∧ σ s ≠ none) :
    Returns (icStep ops n E Lt (.interConditional r t e) info argtypes
      (maybeExtractConstBool (.interConditional r t e)) st i argtyp a) (IcOk S σ δ v) := by
  unfold icStep
  refine returns_bind (icTarget_ok h1 h2 h3) (fun tg htg => ?_)
  cases tg with
  | none => exact returns_pure hst
  | some p =>
    obtain ⟨old, id, al⟩ := p
    obtain ⟨hid, hval, hsame⟩ := htg _ _ _ rfl
    simp only []
    refine returns_ite (fun _ => returns_pure hst) (fun hguard => ?_)
    -- the old refinement is about the same value
    have hold : (v = S.tr → S.Mem st.thentype (arg i)) ∧ (v = S.fa → S.Mem st.elsetype (arg i)) := by
      rcases hst with rfl | ⟨hs, y, hy, ht, he⟩
      · exact ⟨fun _ => C.any _, fun _ => C.any _⟩
      · simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, beq_iff_eq] at hguard
        have : id = st.slot := by omega
        have := hsame this y hy
        subst this
        exact ⟨ht, he⟩
    -- the end of the step, for refinements that are right
    have last : ∀ th el : LElt, (v = S.tr → S.Mem th (arg i)) → (v = S.fa → S.Mem el (arg i)) →
        Returns (do
          if st.slot > 0 || maybeExtractConstBool (.interConditional r t e) != some false then
            if ← sqsubStrictNe n E Lt th old then return ⟨id, al, th, el⟩
          if st.slot > 0 || maybeExtractConstBool (.interConditional r t e) != some true then
            if ← sqsubStrictNe n E Lt el old then return ⟨id, al, th, el⟩
          return ({} : IcState) : CM IcState) (IcOk S σ δ v) := by
      intro th el hth hel
      have good : IcOk S σ δ v ⟨id, al, th, el⟩ := Or.inr ⟨hid, _, hval, hth, hel⟩
      have second : Returns (do
          if st.slot > 0 || maybeExtractConstBool (.interConditional r t e) != some true then
            if ← sqsubStrictNe n E Lt el old then return ⟨id, al, th, el⟩
          return ({} : IcState) : CM IcState) (IcOk S σ δ v) := by
        refine returns_ite (fun _ => ?_) (fun _ => returns_pure (Or.inl rfl))
        refine returns_bind (returns_true _) (fun c _ => ?_)
        exact returns_ite (fun _ => returns_pure good) (fun _ => returns_pure (Or.inl rfl))
      refine returns_ite (fun _ => ?_) (fun _ => second)
      refine returns_bind (returns_true _) (fun c _ => ?_)
      exact returns_ite (fun _ => returns_pure good) (fun _ => second)
    have narrowT : ∀ nt, (v = S.tr → S.Mem nt (arg i)) →
        Returns (icNarrow ops n E Lt st.thentype nt) (fun x => v = S.tr → S.Mem x (arg i)) :=
      fun nt h s x s' hx hv => icNarrow_ok C (hold.1 hv) (h hv) s x s' hx
    have narrowE : ∀ ne, (v = S.fa → S.Mem ne (arg i)) →
        Returns (icNarrow ops n E Lt st.elsetype ne) (fun x => v = S.fa → S.Mem x (arg i)) :=
      fun ne h s x s' hx hv => icNarrow_ok C (hold.2 hv) (h hv) s x s' hx
    have cont : ∀ nt ne : LElt, (v = S.tr → S.Mem nt (arg i)) → (v = S.fa → S.Mem ne (arg i)) →
        Returns (do
          let thentype ← if maybeExtractConstBool (.interConditional r t e) == some false then
              pure (.ty .bottom) else icNarrow ops n E Lt st.thentype nt
          let elsetype ← if maybeExtractConstBool (.interConditional r t e) == some true then
              pure (.ty .bottom) else icNarrow ops n E Lt st.elsetype ne
          if st.slot > 0 || maybeExtractConstBool (.interConditional r t e) != some false then
            if ← sqsubStrictNe n E Lt thentype old then return ⟨id, al, thentype, elsetype⟩
          if st.slot > 0 || maybeExtractConstBool (.interConditional r t e) != some true then
            if ← sqsubStrictNe n E Lt elsetype old then return ⟨id, al, thentype, elsetype⟩
          return ({} : IcState) : CM IcState) (IcOk S σ δ v) := by
      intro nt ne hnt hne
      have mid : ∀ th, (v = S.tr → S.Mem th (arg i)) → Returns (do
          let elsetype ← if maybeExtractConstBool (.interConditional r t e) == some true then
              pure (.ty .bottom) else icNarrow ops n E Lt st.elsetype ne
          if st.slot > 0 || maybeExtractConstBool (.interConditional r t e) != some false then
            if ← sqsubStrictNe n E Lt th old then return ⟨id, al, th, elsetype⟩
          if st.slot > 0 || maybeExtractConstBool (.interConditional r t e) != some true then
            if ← sqsubStrictNe n E Lt elsetype old then return ⟨id, al, th, elsetype⟩
          return ({} : IcState) : CM IcState) (IcOk S σ δ v) := by
        intro th hth
        refine returns_ite (fun h => ?_) (fun _ => ?_)
        · exact last th _ hth (fun hv => absurd hv (condval_true L hr (eq_of_beq h)))
        · exact returns_bind (narrowE ne hne) (fun el hel => last th el hth hel)
      refine returns_ite (fun h => ?_) (fun _ => ?_)
      · exact mid _ (fun hv => absurd hv (condval_false L hr (eq_of_beq h)))
      · exact returns_bind (narrowT nt hnt) (fun th hth => mid th hth)
    cases info with
    | refined ts es =>
      refine returns_bind (returns_jlIndex ts i) (fun nt hnt => ?_)
      refine returns_bind (returns_jlIndex es i) (fun ne hne => ?_)
      have h1 := (hi (i - 1)).1 nt hnt.2
      have h2 := (hi (i - 1)).2 ne hne.2
      rw [show (((i - 1 : Nat) : Int) + 1) = (i : Int) by omega] at h1 h2
      exact cont nt ne h1 h2
    | sig sig =>
      refine returns_bind (hi i) (fun q hq => ?_)
      cases q <;> first | exact returns_bind (returns_jlThrow _ _ (fun _ => False)) (fun _ h => h.elim) | skip
      obtain ⟨h1, h2⟩ := hq _ _ _ rfl
      exact cont _ _ h1 h2

theorem icLoop_ok {S : Sem} (L : S.Laws) {ops : TmeetOps} {n : Nat} {E : CEnv} {Lt : Lattice}
    (C : CallLaws S ops n E Lt) {σ : Env S} {δ : Int → Int} {arg : Int → S.V} {r : Int}
    {t e : LElt} {v : S.V} (hr : RetOk S arg (.interConditional r t e) v)
    {argtypes : List LElt} {info : CondInfo}
    (hi : InfoOk S ops n E Lt arg (.interConditional r t e) v argtypes info) :
    ∀ (ps : List (LElt × Option Int)) (i : Nat) (st : IcState), IcOk S σ δ v st →
      (∀ (k : Nat) (p : LElt × Option Int), ps[k]? = some p →
        (∀ s, p.2 = some s → 1 ≤ s ∧ σ s = some (arg ((i + k : Nat) : Int))) ∧
        (p.1.isVarargElt = false → Sat S σ δ p.1 (arg ((i + k : Nat) : Int))) ∧
        (∀ s d vt k f, p.1 = .mustAlias s d vt k f → 1 ≤ s ∧ d = δ s ∧ σ s ≠ none)) →
      Returns (icLoop ops n E Lt (.interConditional r t e) info argtypes
        (maybeExtractConstBool (.interConditional r t e)) ps i st) (IcOk S σ δ v) := by
  intro ps
  induction ps with
  | nil => intro i st hst _; exact returns_pure hst
  | cons p ps ih =>
    intro i st hst hp
    obtain ⟨h1, h2, h3⟩ := hp 0 p rfl
    refine returns_bind (icStep_ok L C hr hi hst h1 h2 h3) (fun st' hst' => ?_)
    refine ih (i + 1) st' hst' (fun k q hq => ?_)
    have := hp (k + 1) q (by simpa using hq)
    rw [show i + (k + 1) = i + 1 + k by omega] at this
    exact this

theorem formMustaliasConditional_ok {S : Sem} (L : S.Laws) {ops : TmeetOps} {n : Nat} {E : CEnv}
    {Lt : Lattice} (C : CallLaws S ops n E Lt) {σ : Env S} {δ : Int → Int} {slot d k : Int}
    {vt f t e : LElt} {x v : S.V} (hx : σ slot = some x) (hvt : S.Mem vt x)
    (hv : v = S.tr ∨ v = S.fa) (h1 : v = S.tr → S.Mem t (S.fld x k))
    (h2 : v = S.fa → S.Mem e (S.fld x k)) :
    Returns (formMustaliasConditional n E (.mustAlias slot d vt k f) t e)
      (fun r => Sat S σ δ r v) := by
  have refine_ok : ∀ u : LElt, Returns (if u.isBottom = true then pure (.ty .bottom) else do
        pure ((← formMustaliasRefinement n E (.mustAlias slot d vt k f) u).getD (.ty .bottom)) : CM LElt)
      (fun r => S.Mem u (S.fld x k) → S.Mem r x) := by
    intro u
    refine returns_ite (fun hb => returns_pure (fun h => ?_)) (fun _ => ?_)
    · rw [mem_not_bottom L h] at hb; cases hb
    · refine returns_bind (C.field slot d vt k f u) (fun r hr => returns_pure (fun h => ?_))
      obtain ⟨r', rfl, h'⟩ := hr x hvt h
      exact h'
  unfold formMustaliasConditional
  refine returns_bind (refine_ok t) (fun tr' htr => ?_)
  refine returns_bind (refine_ok e) (fun fa' hfa => ?_)
  refine returns_mkConditional L ?_ (fun _ => ⟨fun h => ⟨fun y hy => ?_, fun h => by cases h⟩, fun h y hy => ?_⟩)
  · rcases hv with h | h
    · exact Or.inl ⟨h, mem_not_bottom L (htr (h1 h))⟩
    · exact Or.inr ⟨h, mem_not_bottom L (hfa (h2 h))⟩
  · rw [hx] at hy; cases hy; exact htr (h1 h)
  · rw [hx] at hy; cases hy; exact hfa (h2 h)

theorem fromInterconditionalSound_proven : FromInterconditionalSound := by
  intro S L ops n E Lt C σ vtypes arg i t e v slots argtypes info hi1 hr ha hi
  have hw := returns_widenInter (σ := σ) (δ := ssadefs vtypes) L hr
  have hbool : v = S.tr ∨ v = S.fa := hr.imp And.left And.left
  unfold fromInterconditional
  refine returns_ite (fun _ => hw) (fun _ => ?_)
  cases slots with
  | none => exact hw
  | some slots =>
    simp only [Option.getD_some] at ha
    refine returns_bind (Q := fun c => c = true → isConstBoolOrBottom t = true ∧
        isConstBoolOrBottom e = true ∧ ∃ c, argtypes[i.toNat - 1]? = some c ∧ c.isConditional = true)
      ?_ (fun c hc => ?_)
    · unfold canPropagateConditional
      refine returns_ite (fun _ => ?_) (fun _ => ?_)
      · refine returns_bind (returns_true _) (fun _ _ => ?_)
        exact returns_ite (fun _ => returns_bind (returns_jlThrow _ _ (fun _ => False)) (fun _ h => h.elim))
          (fun _ => returns_pure (fun h => by cases h))
      · refine returns_bind (returns_jlIndex _ _) (fun c hc => returns_pure (fun h => ?_))
        simp only [Bool.and_eq_true] at h
        exact ⟨h.1.2, h.2, c, hc.2, h.1.1⟩
    have loop := icLoop_ok (σ := σ) (δ := ssadefs vtypes) L C hr hi (argtypes.zip slots) 1 {} (Or.inl rfl) (by
      intro k p hp
      rw [List.getElem?_zip_eq_some] at hp
      obtain ⟨h1, h2, h3⟩ := ha k p.1 hp.1
      have hk : ((1 + k : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hk]
      exact ⟨fun s hs => h1 s (by rw [hp.2, hs]), h2, h3⟩)
    refine returns_ite (fun hct => ?_) (fun _ => ?_)
    · obtain ⟨ht, he, c, hcc, hcond⟩ := hc hct
      refine returns_bind (returns_jlIndex _ _) (fun c' hc' => ?_)
      have : c' = c := by have := hc'.2; rw [hcc] at this; cases this; rfl
      subst this
      cases c' <;> try (cases hcond; done)
      have hsat := (ha _ _ hcc).2.1 rfl
      rw [show ((i.toNat - 1 : Nat) : Int) + 1 = i by omega] at hsat
      exact propagate_ok L hr ht he hsat
    · refine returns_bind loop (fun st hst => ?_)
      refine returns_ite (fun hb => ?_) (fun _ => returns_ite (fun hs => ?_) (fun _ => hw))
      · exfalso
        simp only [Bool.and_eq_true] at hb
        rcases hst with rfl | ⟨_, y, _, h1, h2⟩
        · cases hb.1
        · rcases hbool with h | h
          · rw [mem_not_bottom L (h1 h)] at hb; cases hb.1
          · rw [mem_not_bottom L (h2 h)] at hb; cases hb.2
      · rcases hst with rfl | ⟨h0, y, hy, h1, h2⟩
        · cases hs
        · cases hal : st.alias with
          | some al =>
            rw [hal] at hy
            obtain ⟨d, vt, k, f, x, rfl, hd, hx, hvt, rfl⟩ := hy
            exact formMustaliasConditional_ok L C hx hvt hbool h1 h2
          | none =>
            rw [hal] at hy
            have hy : σ st.slot = some y := hy
            refine returns_bind (returns_vtGet _ _) (fun vs hvs => ?_)
            refine returns_mkConditional L ?_ (fun _ => ⟨fun h => ⟨fun z hz => ?_, fun h => by cases h⟩, fun h z hz => ?_⟩)
            · rcases hbool with h | h
              · exact Or.inl ⟨h, mem_not_bottom L (h1 h)⟩
              · exact Or.inr ⟨h, mem_not_bottom L (h2 h)⟩
            · rw [hy] at hz; cases hz; exact h1 h
            · rw [hy] at hz; cases hz; exact h2 h

theorem conditionalArgtypeSound_proven : ConditionalArgtypeSound := by
  intro S L ops n E Lt C σ δ arg rt v sig argtypes i a hic hr hai hva hsat hfld
  cases rt <;> try (cases hic; done)
  rename_i slot t e
  unfold conditionalArgtype
  refine returns_bind (returns_jlIndex _ _) (fun a' ha' => ?_)
  have : a' = a := by have := ha'.2; rw [hai] at this; cases this; rfl
  subst this
  refine returns_bind (sat_mem_widen L hsat hva) (fun w hw => ?_)
  -- after the meet with the declared type
  have main : ∀ x : LElt, S.Mem x (arg i) → Returns (do
      let argt ← tmeet ops n E Lt x (← fieldtypeJ n E sig i)
      if slot == (i : Int) then
        let wt ← widenconst n E argt
        return .interConditional i (← tmeet ops n E Lt t wt) (← tmeet ops n E Lt e wt)
      let condval := maybeExtractConstBool (.interConditional slot t e)
      return .interConditional i (if condval == some false then .ty .bottom else argt)
        (if condval == some true then .ty .bottom else argt) : CM LElt)
      (fun r => ∀ s t e, r = .interConditional s t e →
        (v = S.tr → S.Mem t (arg i)) ∧ (v = S.fa → S.Mem e (arg i))) := by
    intro x hx
    refine returns_bind hfld (fun T hT => ?_)
    refine returns_bind (C.meet x T) (fun m hm => ?_)
    have hm := hm _ hx hT
    refine returns_ite (fun hs => ?_) (fun _ => returns_pure ?_)
    · have hs : slot = i := eq_of_beq hs
      subst hs
      refine returns_bind (C.widen m) (fun wt hwt => ?_)
      have hwt := hwt _ hm
      refine returns_bind (C.meet t wt) (fun t' ht' => ?_)
      refine returns_bind (C.meet e wt) (fun e' he' => returns_pure ?_)
      intro _ _ _ h
      cases h
      refine ⟨fun hv => ht' _ ?_ hwt, fun hv => he' _ ?_ hwt⟩
      · rcases hr with h | h
        · exact h.2
        · exact absurd (hv.symm.trans h.1) L.ne
      · rcases hr with h | h
        · exact absurd (h.1.symm.trans hv) L.ne
        · exact h.2
    · intro _ _ _ h
      cases h
      refine ⟨fun hv => ?_, fun hv => ?_⟩
      · split
        · rename_i hc; exact absurd hv (condval_false L hr (eq_of_beq hc))
        · exact hm
      · split
        · rename_i hc; exact absurd hv (condval_true L hr (eq_of_beq hc))
        · exact hm
  refine returns_ite (fun _ => ?_) (fun _ => main w hw.1)
  refine returns_bind (returns_true _) (fun _ _ => ?_)
  refine returns_ite (fun _ => returns_bind (returns_jlThrow _ _ (fun _ => False)) (fun _ h => h.elim))
    (fun _ => ?_)
  cases w <;> first
    | exact main _ (C.vararg _ _ hw.1)
    | exact main _ hw.1

end JuliaLean.Proofs.Compiler.src.abstractinterpretation
