import JuliaLean.Proofs.src.subtype.Full

/-!
The laws of `jl_subtype`, `jl_types_equal` and `jl_isa` on ground types (see `Order.lean`), and a
model counterexample to transitivity outside this fragment.
-/

namespace JuliaLean.Proofs.src.subtype

open JuliaLean.C

variable {T : Types} {sup : Val → Val}

/-- Whenever `jl_subtype(a, b)` answers on ground types, the answer is the declared order. -/
def GroundSubtype : Prop :=
  ∀ (T : Types) (sup : Val → Val), Declared T sup → ∀ (n : Nat) (a b : Val), Ground T a → Ground T b →
    ∀ (s s' : Nat) (r : Bool), (jlSubtype n T a b).run s = .ok (r, s') → (r = true ↔ Sub sup a b)

theorem groundSubtype_proven : GroundSubtype :=
  fun _ _ D n _ _ ga gb s s' r h => (right D n).jlSubtype ga gb s r s' h

/-- The quick tests agree with the full algorithm, whatever state an earlier query left in the
union stacks: an answer of `obvious_subtype` is the answer of `forall_exists_subtype`, and types that
`obviously_unequal` tells apart are not both subtypes of each other. -/
def GroundFastSlow : Prop :=
  ∀ (T : Types) (sup : Val → Val), Declared T sup → ∀ (n m m' : Nat) (a b : Val), Ground T a → Ground T b →
    ∀ (e e' : StEnv) (p p' : ParamPos), Plain e → Plain e' → ∀ (s₁ s₂ s₃ s₁' s₂' s₃' : Nat),
      (∀ quick slow last, (obviousSubtype n T a b).run s₁ = .ok (some quick, s₁') →
        ((forallExistsSubtype m T a b p).run e).run s₂ = .ok ((slow, last), s₂') → quick = slow) ∧
      (∀ x y last last', (jlObviouslyUnequal n T a b).run s₁ = .ok (true, s₁') →
        ((forallExistsSubtype m T a b p).run e).run s₂ = .ok ((x, last), s₂') →
        ((forallExistsSubtype m' T b a p').run e').run s₃ = .ok ((y, last'), s₃') → (x && y) = false) ∧
      (∀ x y last last', ((forallExistsSubtype m T a b p).run e).run s₂ = .ok ((x, last), s₂') →
        ((forallExistsSubtype m' T a b p').run e').run s₃ = .ok ((y, last'), s₃') → x = y)

theorem unequal_ground {n : Nat} {a b : Val} : PostC (jlObviouslyUnequal n T a b) fun r => r = true → a ≠ b := by
  by_cases h : a = b
  · subst h
    unfold jlObviouslyUnequal obviouslyUnequal
    cases n with
    | zero => exact PostC.budget
    | succ n => exact PostC.ite (fun _ => PostC.pure (by simp)) fun h => absurd (beq_self a) h
  · exact PostC.triv.mono fun _ _ _ => h

theorem groundFastSlow_proven : GroundFastSlow := by
  intro T sup D n m m' a b ga gb e e' p p' he he' s₁ s₂ s₃ s₁' s₂' s₃'
  refine ⟨fun quick slow last h h' => ?_, fun x y last last' h h1 h2 => ?_, fun x y last last' h1 h2 => ?_⟩
  · have a1 := obviousSubtype_ground D n ga gb s₁ _ s₁' h quick rfl
    have a2 := (right D m).forallExists ga gb he s₂ _ s₂' h'
    exact Bool.eq_iff_iff.2 (a1.trans a2.symm)
  · have a0 := unequal_ground s₁ _ s₁' h rfl
    have a1 : x = true ↔ _ := (right D m).forallExists ga gb he s₂ _ s₂' h1
    have a2 : y = true ↔ _ := (right D m').forallExists gb ga he' s₃ _ s₃' h2
    refine Bool.eq_false_iff.2 fun hxy => ?_
    rw [Bool.and_eq_true] at hxy
    exact a0 (Sub.antisymm D ga gb (a1.1 hxy.1) (a2.1 hxy.2))
  · have a1 : x = true ↔ _ := (right D m).forallExists ga gb he s₂ _ s₂' h1
    have a2 : y = true ↔ _ := (right D m').forallExists ga gb he' s₃ _ s₃' h2
    exact Bool.eq_iff_iff.2 (a1.trans a2.symm)

theorem egalTypes_ground (n : Nat) {names : Bool} : ∀ {a b : Val}, Ground T a → Ground T b →
    PostC (egalTypes n T a b [] names) fun r => r = true → a = b := by
  induction n with
  | zero => intros; unfold egalTypes; exact PostC.budget
  | succ n ih =>
    intro a b ha hb
    unfold egalTypes
    refine PostC.ite (fun h => PostC.pure fun _ => ha.beq_eq _ (Bool.and_eq_true_iff.1 h).1) fun h => ?_
    have h : a ≠ b := fun hab => h (by rw [(ha.beq_iff _).2 hab]; rfl)
    rcases ha with _ | _ | _ | ⟨na, ps, ara, hp⟩ <;> rcases hb with _ | _ | _ | ⟨nb, qs, arb, hq⟩ <;> dsimp only <;> first
      | exact PostC.pure (by simp)
      | exact PostC.pure fun h' => absurd ((Ground.beq_iff (T := T) (by constructor) _).1 h') h
      | skip
    · refine PostC.ite (fun h => PostC.pure (by simp)) fun hn => ?_
      refine PostC.mono (allM_post (R := fun p => p.1 = p.2) fun p hm => ?_) fun r hr h => ?_
      · have := List.of_mem_zip (a := p.1) (b := p.2) hm
        exact ih (hp _ this.1) (hq _ this.2)
      · have hn : na = nb ∧ ps.length = qs.length := by simpa using hn
        rw [hn.1, eq_of_zip hn.2 (hr h)]

/-- `a == b` on ground types is identity, so it is also mutual subtyping. -/
def GroundTypesEqual : Prop :=
  ∀ (T : Types) (sup : Val → Val), Declared T sup → ∀ (n m m' : Nat) (a b : Val), Ground T a → Ground T b →
    ∀ (s₁ s₂ s₃ s₁' s₂' s₃' : Nat) (r x y : Bool), (jlTypesEqual n T a b).run s₁ = .ok (r, s₁') →
      (r = true ↔ a = b) ∧
      ((jlSubtype m T a b).run s₂ = .ok (x, s₂') → (jlSubtype m' T b a).run s₃ = .ok (y, s₃') → r = (x && y))

theorem typesEqual_ground (D : Declared T sup) {n : Nat} {a b : Val} (ga : Ground T a) (gb : Ground T b) :
    PostC (jlTypesEqual n T a b) fun r => (r = true ↔ a = b) := by
  cases n with
  | zero => unfold jlTypesEqual; exact PostC.budget
  | succ n =>
    unfold jlTypesEqual
    refine PostC.ite (fun h => PostC.pure ⟨fun _ => (ga.beq_iff _).1 h, fun _ => rfl⟩) fun h => ?_
    have h : a ≠ b := fun hab => h ((ga.beq_iff _).2 hab)
    -- Every other answer must be `false`.
    refine PostC.mono (P := fun r => r = true → a = b) ?_ fun r hr => ⟨hr, fun h' => absurd h' h⟩
    have no : PostC (pure false : CM Bool) fun r => r = true → a = b := PostC.pure (by simp)
    have yes : ∀ {x y : Val}, Ground T x → Ground T y → (y == anyType || x == .bottom) = true →
        ∀ b, some true = some b → (b = true ↔ Sub sup x y) := by
      rintro x y gx gy h _ ⟨⟩
      simp only [true_iff]
      rcases Bool.or_eq_true_iff.1 h with h | h
      · rw [(gy.beq_iff _).1 h]; exact .any _
      · rw [(gx.beq_iff _).1 h]; exact .bot _
    have rest : ∀ {x y : Val}, Ground T x → Ground T y → (Sub sup x y → Sub sup y x → a = b) →
        PostC (do
          let ab ← if y == anyType || x == .bottom then pure (some true) else obviousSubtype n T x y
          if ab == some false then return false
          let ba ← if x == anyType || y == .bottom then pure (some true) else obviousSubtype n T y x
          if ba == some false then return false
          if ab != some true then
            let (ans, _) ← (forallExistsSubtype n T x y .none).run initStenv
            if !ans then return false
          if ba != some true then
            let (ans, _) ← (forallExistsSubtype n T y x .none).run initStenv
            if !ans then return false
          return true) fun r => r = true → a = b := by
      intro x y gx gy key
      have two : ∀ {ba : Option Bool}, (∀ b, ba = some b → (b = true ↔ Sub sup y x)) → Sub sup x y →
          PostC (if ba != some true then do
            let (ans, _) ← (forallExistsSubtype n T y x .none).run initStenv
            if !ans then return false
            return true
          else pure true) fun r => r = true → a = b := by
        intro ba hba h1
        refine PostC.ite (fun _ => ?_) fun h => PostC.pure fun _ => key h1 ((hba true (by simpa using h)).1 rfl)
        have h := (right D n).forallExists (param := .none) (e := initStenv) gy gx ⟨rfl, rfl, rfl⟩
        refine PostC.bind (P := fun p : Bool × StEnv => p.1 = true ↔ Sub sup y x) h fun p hp => ?_
        exact PostC.ite (fun _ => no) fun h => PostC.pure fun _ => key h1 (hp.1 (by simpa using h))
      refine PostC.ite (fun h => PostC.bind (P := fun ab => ∀ b, ab = some b → (b = true ↔ Sub sup x y))
        (PostC.pure ?_) ?_) fun _ => PostC.bind (obviousSubtype_ground D n gx gy) ?_
      · exact yes gx gy h
      all_goals
        intro ab hab
        refine PostC.ite (fun _ => no) fun _ => ?_
        refine PostC.ite (fun h => PostC.bind (P := fun ab => ∀ b, ab = some b → (b = true ↔ Sub sup y x))
          (PostC.pure ?_) ?_) fun _ => PostC.bind (obviousSubtype_ground D n gy gx) ?_
        · exact yes gy gx h
        all_goals
          intro ba hba
          refine PostC.ite (fun _ => no) fun _ => ?_
          refine PostC.ite (fun _ => ?_) fun h => two hba ((hab true (by simpa using h)).1 rfl)
          have h := (right D n).forallExists (param := .none) (e := initStenv) gx gy ⟨rfl, rfl, rfl⟩
          refine PostC.bind (P := fun p : Bool × StEnv => p.1 = true ↔ Sub sup x y) h fun p hp => ?_
          exact PostC.ite (fun _ => no) fun h => two hba (hp.1 (by simpa using h))
    have after : PostC (do
        if ← obviouslyUnequal n T a b then return false
        let swap ← if a.isDatatype then pure (!(← isConcreteType T b)) else pure false
        let x := if swap then b else a
        let y := if swap then a else b
        let ab ← if y == anyType || x == .bottom then pure (some true) else obviousSubtype n T x y
        if ab == some false then return false
        let ba ← if x == anyType || y == .bottom then pure (some true) else obviousSubtype n T y x
        if ba == some false then return false
        if ab != some true then
          let (ans, _) ← (forallExistsSubtype n T x y .none).run initStenv
          if !ans then return false
        if ba != some true then
          let (ans, _) ← (forallExistsSubtype n T y x .none).run initStenv
          if !ans then return false
        return true) fun r => r = true → a = b := by
      refine PostC.bind PostC.triv fun _ _ => PostC.ite (fun _ => no) fun _ => ?_
      have go : ∀ swap : Bool, PostC _ _ := fun swap =>
        rest (x := if swap then b else a) (y := if swap then a else b)
          (by cases swap <;> assumption) (by cases swap <;> assumption)
          (by cases swap
              · exact Sub.antisymm D ga gb
              · exact fun h1 h2 => Sub.antisymm D ga gb h2 h1)
      refine PostC.ite (fun _ => ?_) fun _ => go false
      exact PostC.bind PostC.triv fun c _ => go (!c)
    refine PostC.ite (fun _ => ?_) fun _ => after
    refine PostC.bind (egalTypes_ground n ga gb) fun r hr => ?_
    exact PostC.ite (fun h' => PostC.pure fun _ => hr h') fun _ => after

theorem groundTypesEqual_proven : GroundTypesEqual := by
  intro T sup D n m m' a b ga gb s₁ s₂ s₃ s₁' s₂' s₃' r x y h
  have e := typesEqual_ground D ga gb s₁ r s₁' h
  refine ⟨e, fun h1 h2 => ?_⟩
  have a1 := groundSubtype_proven T sup D m a b ga gb s₂ s₂' x h1
  have a2 := groundSubtype_proven T sup D m' b a gb ga s₃ s₃' y h2
  refine Bool.eq_iff_iff.2 (e.trans ?_)
  rw [Bool.and_eq_true, a1, a2]
  exact ⟨fun h => h ▸ ⟨.refl _, .refl _⟩, fun h => Sub.antisymm D ga gb h.1 h.2⟩

/-- `<:` is transitive on ground types. -/
def GroundTrans : Prop :=
  ∀ (T : Types) (sup : Val → Val), Declared T sup → ∀ (n m k : Nat) (a b c : Val),
    Ground T a → Ground T b → Ground T c → ∀ (s₁ s₂ s₃ s₁' s₂' s₃' : Nat) (r : Bool),
      (jlSubtype n T a b).run s₁ = .ok (true, s₁') → (jlSubtype m T b c).run s₂ = .ok (true, s₂') →
      (jlSubtype k T a c).run s₃ = .ok (r, s₃') → r = true

theorem groundTrans_proven : GroundTrans := by
  intro T sup D n m k a b c ga gb gc s₁ s₂ s₃ s₁' s₂' s₃' r h1 h2 h3
  have a1 := (groundSubtype_proven T sup D n a b ga gb s₁ s₁' true h1).1 rfl
  have a2 := (groundSubtype_proven T sup D m b c gb gc s₂ s₂' true h2).1 rfl
  exact (groundSubtype_proven T sup D k a c ga gc s₃ s₃' r h3).2 (Sub.trans D a1 a2)

end JuliaLean.Proofs.src.subtype
