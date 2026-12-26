import JuliaLean.Proofs.Compiler.src.abstractinterpretation.Join

/-!
Where conditions come from: `isa_condition`, `egal_condition` and the `not_int` branch of
`abstract_call_builtin`. The two branches of a condition together must cover the original type.
Also `widen_stale_slotwrapper`, which every read of a slot wrapper goes through.
-/

namespace JuliaLean.Proofs.Compiler.src.abstractinterpretation

open JuliaLean.Compiler JuliaLean.C JuliaLean.Proofs.Compiler.Lattice
open JuliaLean.Proofs.Compiler.src.typelattice JuliaLean.Proofs.Compiler.src.inferenceresult

/-- The laws of the type operations behind a condition. `subtract` has a known counterexample for
some `UnionAll`s (`compiler-unionsplit-typesubtract-unionall-diagonal`). So the two statements
below hold where `typesubtract` is right. -/
structure CondLaws (S : Sem) (n : Nat) (E : CEnv) (m : Int) : Prop where
  widen : ∀ a, Returns (widenconst n E a) (fun t => ∀ v, S.Mem a v → S.Mem (.ty t) v)
  unwrap : ∀ a, Returns (widenslotwrapper a) (fun r => ∀ v, S.Mem a v → S.Mem r v)
  meet : ∀ a b, Returns (typeintersect n E a b) (fun r =>
    ∀ v, S.Mem (.ty a) v → S.Mem (.ty b) v → S.Mem (.ty r) v)
  subtract : ∀ a b, Returns (typesubtract n E a b m) (fun r =>
    ∀ v, S.Mem (.ty a) v → ¬S.Mem (.ty b) v → S.Mem (.ty r) v)
  valid : ∀ t, Returns (validAsLattice n E t true) (fun r => r = false → ∀ v, ¬S.Mem (.ty t) v)

/-- Both branches of `isa(x, T)` together cover the type of `x`. If `isa(x, T)` is true for a
value `x` of type `xt`, the then type has `x`; if it is false, the else type has it. `ty` is the
lattice element of the second argument and `isT` says which values are instances of it. This also
holds for the shortcut that only looks at a constant result `rt`. -/
def IsaConditionCovers : Prop :=
  ∀ (S : Sem), S.Laws → ∀ (n : Nat) (E : CEnv) (m : Int), CondLaws S n E m →
    ∀ (xt ty rt : LElt) (isT : S.V → Prop),
    Returns (instanceofTfunc n E ty true) (fun r => r.2.1 = true → ∀ v, isT v ↔ S.Mem (.ty r.1) v) →
    Returns (isaConditionRt n E xt ty m rt) (fun r => ∀ c, r = some c → ∀ x, S.Mem xt x →
      (isT x → S.Mem rt S.tr → S.Mem c.thentype x) ∧ (¬isT x → S.Mem rt S.fa → S.Mem c.elsetype x))

/-- Both branches of `x === c` together cover the type of `x`: the then type has the value `z` of
the constant, and the else type has every other value of `xt`. -/
def EgalConditionCovers : Prop :=
  ∀ (S : Sem), S.Laws → ∀ (n : Nat) (E : CEnv) (m : Int), CondLaws S n E m →
    ∀ (c : Val) (xt rt : LElt) (z : S.V), (∀ v, S.Mem (.const c) v ↔ v = z) →
    Returns (issingletontype n E (typeOf c)) (fun r => r = true → ∀ v, S.Mem (.ty (typeOf c)) v → v = z) →
    Returns (egalConditionRt n E c xt m rt) (fun r => ∀ x, S.Mem xt x →
      (x = z → S.Mem rt S.tr → S.Mem r.thentype x) ∧ (x ≠ z → S.Mem rt S.fa → S.Mem r.elsetype x))

/-- `not_int` of a current condition is the condition with the branches exchanged. `w` is the
value of the argument, `v` the other `Bool`, and `rt` what `not_int` is inferred to return. -/
def NotIntCallSound : Prop :=
  ∀ (S : Sem), S.Laws → ∀ (σ : Env S) (vtypes : List VarState) (rt aty : LElt) (w v : S.V),
    Sat S σ (ssadefs vtypes) aty w → (∀ s d, refersTo aty = some (s, d) → d = ssadefs vtypes s) →
    (v = S.tr ∧ w = S.fa ∨ v = S.fa ∧ w = S.tr) → Sat S σ (ssadefs vtypes) rt v →
    Returns (notIntCall rt aty vtypes) (fun r => Sat S σ (ssadefs vtypes) r v)

/-- `widen_stale_slotwrapper` gives back only slot wrappers whose slot still has the definition
that they are about, and the result still has every value of the element. -/
def WidenStaleSlotwrapperSpec : Prop :=
  ∀ (S : Sem), S.Laws → ∀ (typ : LElt) (vtypes : List VarState), WellFormed typ → typ.isLimited = false →
    Returns (widenStaleSlotwrapper typ (some vtypes)) (fun r =>
      (∀ s d, refersTo r = some (s, d) → d = ssadefs vtypes s) ∧
      ∀ (σ : Env S) (v : S.V), Sat S σ (ssadefs vtypes) typ v → Sat S σ (ssadefs vtypes) r v)

/-! ## Proofs -/

theorem isConst_of_isConstBool {x : LElt} {b : Bool} (h : x.isConstBool b = true) (S : Sem)
    (L : S.Laws) (v : S.V) : S.Mem x v ↔ v = if b then S.tr else S.fa := by
  cases x <;> try (cases h; done)
  exact L.const _ b (by simpa [LElt.isConstBool] using h) v

theorem isaCondition_ok {S : Sem} {n : Nat} {E : CEnv} {m : Int} (C : CondLaws S n E m)
    {xt ty : LElt} {isT : S.V → Prop}
    (hT : Returns (instanceofTfunc n E ty true) (fun r => r.2.1 = true → ∀ v, isT v ↔ S.Mem (.ty r.1) v)) :
    Returns (isaCondition n E xt ty m) (fun r => ∀ c, r = some c → ∀ x, S.Mem xt x →
      (isT x → S.Mem c.thentype x) ∧ (¬isT x → S.Mem c.elsetype x)) := by
  unfold isaCondition
  refine returns_bind hT (fun p hp => ?_)
  obtain ⟨T, ex, p3, p4⟩ := p
  refine returns_bind (C.widen xt) (fun tty htty => ?_)
  refine returns_ite (fun hex => ?_) (fun _ => returns_pure (fun _ h => by cases h))
  simp only [Bool.and_eq_true] at hex
  have hp := hp hex.1
  refine returns_ite (fun _ => ?_) (fun _ => returns_pure (fun _ h => by cases h))
  refine returns_bind (C.meet tty T) (fun th hth => ?_)
  -- the kind case and the check of the intersection
  have fin : ∀ th' : Val, (∀ x, S.Mem xt x → isT x → S.Mem (.ty th') x) → Returns (do
      let mut thentype := th'
      if !(← validAsLattice n E thentype true) then thentype := .bottom
      let elsetype ← typesubtract n E tty T m
      return some (⟨.ty thentype, .ty elsetype⟩ : ConditionalTypes) : CM (Option ConditionalTypes))
      (fun r => ∀ c, r = some c → ∀ x, S.Mem xt x →
        (isT x → S.Mem c.thentype x) ∧ (¬isT x → S.Mem c.elsetype x)) := by
    intro th' hth'
    refine returns_bind (C.valid th') (fun ok hok => ?_)
    have sub : ∀ th'' : Val, (∀ x, S.Mem xt x → isT x → S.Mem (.ty th'') x) → Returns (do
        let elsetype ← typesubtract n E tty T m
        return some (⟨.ty th'', .ty elsetype⟩ : ConditionalTypes) : CM (Option ConditionalTypes))
        (fun r => ∀ c, r = some c → ∀ x, S.Mem xt x →
          (isT x → S.Mem c.thentype x) ∧ (¬isT x → S.Mem c.elsetype x)) := by
      intro th'' hth''
      refine returns_bind (C.subtract tty T) (fun el hel => returns_pure ?_)
      intro c h x hx
      cases h
      exact ⟨hth'' x hx, fun hn => hel x (htty x hx) (fun h => hn ((hp x).2 h))⟩
    refine returns_ite (fun h => ?_) (fun _ => sub _ hth')
    refine sub _ (fun x hx hi => ?_)
    exact absurd (hth' x hx hi) (hok (by simpa using h) x)
  refine returns_ite (fun _ => ?_) (fun _ => ?_)
  · exact fin T (fun x _ hi => (hp x).1 hi)
  · exact fin th (fun x hx hi => hth x (htty x hx) ((hp x).1 hi))

theorem isaConditionCovers_proven : IsaConditionCovers := by
  intro S L n E m C xt ty rt isT hT
  have base := returns_mono (isaCondition_ok (xt := xt) C hT)
    (Q := fun r => ∀ c, r = some c → ∀ x, S.Mem xt x →
      (isT x → S.Mem rt S.tr → S.Mem c.thentype x) ∧ (¬isT x → S.Mem rt S.fa → S.Mem c.elsetype x))
    (fun r hr c hc x hx => ⟨fun h _ => (hr c hc x hx).1 h, fun h _ => (hr c hc x hx).2 h⟩)
  unfold isaConditionRt
  refine returns_ite (fun hrt => ?_) (fun _ => base)
  refine returns_bind (C.unwrap xt) (fun xw hxw => ?_)
  refine returns_ite (fun h => returns_pure ?_) (fun _ => ?_)
  · intro c hc x hx
    cases hc
    exact ⟨fun _ hm => absurd ((isConst_of_isConstBool h S L _).1 hm) L.ne, fun _ _ => hxw x hx⟩
  refine returns_ite (fun h => returns_pure ?_) (fun _ => ?_)
  · intro c hc x hx
    cases hc
    exact ⟨fun _ _ => hxw x hx, fun _ hm => absurd ((isConst_of_isConstBool h S L _).1 hm) (Ne.symm L.ne)⟩
  · refine returns_mono (isaCondition_ok (xt := xw) C hT) (fun r hr c hc x hx => ?_)
    have := hr c hc x (hxw x hx)
    exact ⟨fun h _ => this.1 h, fun h _ => this.2 h⟩

theorem egalConditionCovers_proven : EgalConditionCovers := by
  intro S L n E m C c xt rt z hz hsing
  unfold egalConditionRt
  refine returns_bind (C.unwrap xt) (fun xw hxw => ?_)
  refine returns_ite (fun h => returns_pure ?_) (fun _ => ?_)
  · intro x hx
    exact ⟨fun _ hm => absurd ((isConst_of_isConstBool h S L _).1 hm) L.ne, fun _ _ => hxw x hx⟩
  refine returns_ite (fun h => returns_pure ?_) (fun _ => ?_)
  · intro x hx
    exact ⟨fun h _ => (hz x).2 h, fun _ hm => absurd ((isConst_of_isConstBool h S L _).1 hm) (Ne.symm L.ne)⟩
  refine returns_bind (Q := fun el => ∀ x, S.Mem xw x → x ≠ z → S.Mem el x) ?_
    (fun el hel => returns_pure (fun x hx => ⟨fun h _ => (hz x).2 h, fun h _ => hel x (hxw x hx) h⟩))
  unfold egalSubtract
  have same : Returns (pure xw : CM LElt) (fun el => ∀ x, S.Mem xw x → x ≠ z → S.Mem el x) :=
    returns_pure (fun x hx _ => hx)
  cases xw <;> try exact same
  rename_i t
  refine returns_ite (fun _ => ?_) (fun _ => same)
  refine returns_bind hsing (fun b hb => ?_)
  refine returns_ite (fun h => ?_) (fun _ => same)
  refine returns_bind (C.subtract t (typeOf c)) (fun r hr => returns_pure (fun x hx hne => ?_))
  exact hr x hx (fun h' => hne (hb h x h'))

theorem notIntCallSound_proven : NotIntCallSound := by
  intro S L σ vtypes rt aty w v hs hcur hv hrt
  unfold notIntCall
  cases aty <;> try exact returns_pure hrt
  rename_i slot d t e i
  have hd := hcur slot d rfl
  obtain ⟨-, -, hb, hc⟩ := hs
  have hc := hc hd
  have hrt' : ∀ b, rt.isConstBool b = true → v = if b then S.tr else S.fa := by
    intro b h
    have : S.Mem rt v := by cases rt <;> first | exact hrt | cases h
    exact (isConst_of_isConstBool h S L v).1 this
  refine returns_bind (returns_vtGet _ _) (fun vs _ => ?_)
  refine returns_mkConditional L ?_ (fun _ => ⟨fun h => ⟨fun x hx => ?_, fun h => by cases h⟩, fun h x hx => ?_⟩)
  · rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine Or.inl ⟨rfl, ?_⟩
      rw [ite_eq_right (fun h => L.ne (hrt' false h))]
      rcases hb with h | h
      · exact absurd h.1.symm L.ne
      · exact h.2
    · refine Or.inr ⟨rfl, ?_⟩
      rw [ite_eq_right (fun h => L.ne (hrt' true h).symm)]
      rcases hb with h | h
      · exact h.2
      · exact absurd h.1 L.ne
  · rw [ite_eq_right (fun h' => L.ne (h.symm.trans (hrt' false h')))]
    rcases hv with ⟨_, h'⟩ | ⟨h', _⟩
    · exact hc.2 h' x hx
    · exact absurd (h.symm.trans h') L.ne
  · rw [ite_eq_right (fun h' => L.ne ((hrt' true h').symm.trans h))]
    rcases hv with ⟨h', _⟩ | ⟨_, h'⟩
    · exact absurd (h'.symm.trans h) L.ne
    · exact (hc.1 h').1 x hx

theorem refersTo_plain {x : LElt} (h : Plain x) : refersTo x = none := by
  unfold refersTo; rw [plain_ignore h]
  cases x <;> first | rfl | (cases h.1; done)

theorem widenStaleSlotwrapperSpec_proven : WidenStaleSlotwrapperSpec := by
  intro S L typ vtypes hwf hl
  have wide : typ.isAnyConditional = true ∨ typ.isAnyMustAlias = true → Returns (widenslotwrapper typ) (fun r =>
      (∀ s d, refersTo r = some (s, d) → d = ssadefs vtypes s) ∧
      ∀ (σ : Env S) (v : S.V), Sat S σ (ssadefs vtypes) typ v → Sat S σ (ssadefs vtypes) r v) := by
    intro _ s r s' hr
    have hp := plain_widen hwf hl s r s' hr
    refine ⟨fun s d h => (by rw [refersTo_plain hp] at h; cases h), fun σ v hv => ?_⟩
    have hi : ignorelimited typ = typ := by cases typ <;> first | rfl | cases hl
    unfold Sat at hv; rw [hi] at hv
    exact (sat_plain hp).2 ((satW_plain hp).1 (returns_widenslotwrapper L (δ' := ssadefs vtypes) hv s r s' hr).1)
  unfold widenStaleSlotwrapper
  cases typ
  case conditional slot d t e i =>
    have hw : widenslotwrapper (.conditional slot d t e i) = widenconditional (.conditional slot d t e i) := by
      simp [widenslotwrapper, LElt.isAnyConditional, LElt.isConditional]
    refine returns_bind (Q := fun b => b = true → d = ssadefs vtypes slot) ?_ (fun b hb => ?_)
    · unfold conditionalValid
      refine returns_ite (fun _ => returns_jlThrow _ _ _) (fun _ => ?_)
      refine returns_bind (returns_vtGet _ _) (fun x hx => returns_pure (fun h => ?_))
      rw [ssadefs_some hx.1 hx.2]; exact (eq_of_beq h).symm
    refine returns_ite (fun h => returns_pure ⟨fun s d' h' => ?_, fun σ v hv => hv⟩) (fun _ => ?_)
    · cases h'; exact hb h
    · rw [← hw]; exact wide (Or.inl rfl)
  case mustAlias slot d vt k f =>
    refine returns_bind (returns_vtGet _ _) (fun x hx => ?_)
    refine returns_ite (fun h => returns_pure ⟨fun s d' h' => ?_, fun σ v hv => hv⟩) (fun _ => wide (Or.inr rfl))
    cases h'
    rw [ssadefs_some hx.1 hx.2]; exact (eq_of_beq h).symm
  case interConditional => exact hwf.elim
  case interMustAlias => exact hwf.elim
  case limitedAccuracy => cases hl
  all_goals exact returns_pure ⟨fun s d h => (by cases h), fun σ v hv => hv⟩

end JuliaLean.Proofs.Compiler.src.abstractinterpretation
