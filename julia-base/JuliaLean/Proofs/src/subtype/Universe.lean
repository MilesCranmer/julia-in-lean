import JuliaLean.Proofs.src.subtype.Laws

/-!
Universes that satisfy `Declared`, the `jl_isa` law, and a counterexample to transitivity.
-/

namespace JuliaLean.Proofs.src.subtype

open JuliaLean.C

variable {T : Types}

/-- A universe where every declared supertype is a type name without parameters, declared with a
smaller rank. Type names themselves can have parameters, as `Rational{T} <: Real` does. -/
structure Simple (T : Types) (rank : String → Nat) : Prop where
  any : ∃ tn, T.names.find? "Core.Any" = some tn ∧ tn.wrapper = anyType ∧ tn.super = none
  anyRank : rank "Core.Any" = 0
  super : ∀ name tn, T.names.find? name = some tn → name ≠ "Core.Any" → name ≠ tupleName →
    ∃ s tn', tn.super = some (.datatype s []) ∧ T.names.find? s = some tn' ∧ wrapperVars tn'.wrapper = [] ∧
      s ≠ tupleName ∧ rank s < rank name ∧ tn'.abstract = true
  tuple : 0 < rank tupleName
  wrapper : ∀ name tn, T.names.find? name = some tn → name ≠ tupleName →
    tn.wrapper.isUnionall = false → tn.wrapper = .datatype name []

/-- `supertype` in a simple universe. -/
def declaredSuper (T : Types) : Val → Val
  | .datatype name _ => if name = tupleName then anyType else
      ((T.names.find? name).bind (·.super)).getD anyType
  | _ => anyType

theorem Simple.step {rank : String → Nat} (S : Simple T rank) {x : Val} (gx : Ground T x) (hx : x ≠ anyType)
    {n : String} (hn : x.name? = some n) : ∃ s, declaredSuper T x = .datatype s [] ∧ rank s < rank n ∧
      Ground T (.datatype s []) ∧ s ≠ tupleName ∧
      (s = "Core.Any" ∨ ∃ tn, T.names.find? s = some tn ∧ tn.abstract = true) := by
  obtain ⟨ta, ha, wa, _⟩ := S.any
  have ga : Ground T anyType := .data _ _ (.inr ⟨ta, ha, by rw [wa]; rfl⟩) (by simp)
  cases gx with
  | data name ps ar hp =>
    have hn : name = n := Option.some.inj hn
    subst hn
    by_cases ht : name = tupleName
    · subst ht
      exact ⟨"Core.Any", by simp [declaredSuper, anyType], by rw [S.anyRank]; exact S.tuple, ga, by decide, .inl rfl⟩
    obtain ⟨tn, h1, h2⟩ := ar.resolve_left ht
    have hna : name ≠ "Core.Any" := by
      rintro rfl
      cases h1.symm.trans ha
      rw [wa] at h2
      exact hx (by rw [List.length_eq_zero_iff.1 h2]; rfl)
    obtain ⟨s, tn', hs, h3, h4, h5, h6, h7⟩ := S.super name tn h1 hna ht
    exact ⟨s, by simp [declaredSuper, ht, h1, hs], h6, .data _ _ (.inr ⟨tn', h3, by simp [h4]⟩) (by simp), h5, .inr ⟨tn', h3, h7⟩⟩
  | _ => cases hn

theorem Simple.top {rank : String → Nat} (S : Simple T rank) : declaredSuper T anyType = anyType := by
  obtain ⟨ta, ha, _, hs⟩ := S.any
  simp [declaredSuper, anyType, ha, hs, show "Core.Any" ≠ tupleName from by decide]

theorem Simple.above {rank : String → Nat} (S : Simple T rank) {x y : Val}
    (h : Above (declaredSuper T) x y) : Ground T x → ∀ n, x.name? = some n → x ≠ anyType →
      ∃ s, y = .datatype s [] ∧ rank s < rank n := by
  have any : ∀ {x y}, Above (declaredSuper T) x y → x = anyType → y = anyType := by
    intro x y h
    induction h with
    | one => rintro rfl; exact S.top
    | more _ ih => rintro rfl; exact ih S.top
  induction h with
  | one x =>
    intro gx n hn hx
    obtain ⟨s, h1, h2, _⟩ := S.step gx hx hn
    exact ⟨s, h1, h2⟩
  | @more x y h ih =>
    intro gx n hn hx
    obtain ⟨s, h1, h2, h3, _⟩ := S.step gx hx hn
    by_cases hs : Val.datatype s [] = anyType
    · refine ⟨"Core.Any", any h (h1.trans hs), ?_⟩
      injection hs with hs _
      rwa [← hs]
    · obtain ⟨t, h4, h5⟩ := ih (h1 ▸ h3) s (by rw [h1]; rfl) (h1 ▸ hs)
      exact ⟨t, h4, by omega⟩

/-- A simple universe satisfies every assumption of the laws in `Laws.lean`. -/
theorem Simple.declared {rank : String → Nat} (S : Simple T rank) : Declared T (declaredSuper T) where
  top := S.top
  tuple ps := by simp [declaredSuper, subtype.tuple]
  wrapper := S.wrapper
  anyParams ps h := by
    obtain ⟨ta, ha, wa, _⟩ := S.any
    cases h with
    | data _ _ ar _ =>
      obtain ⟨tn, h1, h2⟩ := ar.resolve_left (by decide)
      cases h1.symm.trans ha
      rw [wa] at h2
      exact List.length_eq_zero_iff.1 h2
  ground x gx := by
    by_cases hx : x = anyType
    · subst hx; rw [S.top]; exact gx
    cases hn : x.name? with
    | some n =>
      obtain ⟨s, h1, _, h3, _⟩ := S.step gx hx hn
      rw [h1]; exact h3
    | none =>
      obtain ⟨ta, ha, wa, _⟩ := S.any
      cases gx <;> first
        | exact .data _ _ (.inr ⟨ta, ha, by rw [wa]; rfl⟩) (by simp)
        | cases hn
  data x hx := by
    cases x <;> try cases hx
    rename_i name ps
    show (if name = tupleName then anyType else
      ((T.names.find? name).bind (·.super)).getD anyType).isDatatype = true
    by_cases ht : name = tupleName
    · rw [ite_eq_left ht]; rfl
    rw [ite_eq_right ht]
    cases hf : T.names.find? name with
    | none => rfl
    | some tn =>
      by_cases ha : name = "Core.Any"
      · obtain ⟨ta, h1, _, h2⟩ := S.any
        subst ha
        cases h1.symm.trans hf
        simp [h2, anyType, Val.isDatatype]
      · obtain ⟨s, _, h1, _⟩ := S.super name tn hf ha ht
        simp [h1, Val.isDatatype]
  acyclic x y gx h hn := by
    refine Classical.byContradiction fun hx => ?_
    cases hxn : x.name? with
    | some n =>
      obtain ⟨s, rfl, h2⟩ := S.above h gx n hxn hx
      rw [hxn] at hn
      cases hn
      omega
    | none =>
      have : ∀ {x y}, Above (declaredSuper T) x y → x.name? = none ∨ x = anyType → y = anyType := by
        intro x y h
        induction h with
        | one x =>
          rintro (h | rfl)
          · cases x <;> first | rfl | cases h
          · exact S.top
        | @more x y _ ih =>
          rintro (h | rfl)
          · exact ih (.inr (by cases x <;> first | rfl | cases h))
          · exact ih (.inr S.top)
      rw [this h (.inl hxn), hxn] at hn
      cases hn
  super n m x gx := by
    unfold superOf
    refine PostC.ite (fun _ => PostC.budget) fun hn => ?_
    refine PostC.ite (fun h => PostC.pure ?_) fun h => ?_
    · rcases Bool.or_eq_true_iff.1 h with h | h
      · rw [(gx.beq_iff _).1 h, S.top]
      · cases gx <;> simp [Val.isTupleType, Val.name?] at h
        simp [declaredSuper, h]
    have ht : ∀ ps, x ≠ .datatype tupleName ps := by rintro ps rfl; simp [Val.isTupleType, Val.name?] at h
    have ha : x ≠ anyType := fun hx => h (by rw [(gx.beq_iff _).2 hx]; rfl)
    cases gx with
    | data name ps ar hp =>
      refine PostC.bind (typename_post _ _) fun tn htn => ?_
      have hna : name ≠ "Core.Any" := by
        rintro rfl
        obtain ⟨ta, h1, wa, _⟩ := S.any
        obtain ⟨tn', h2, h3⟩ := ar.resolve_left (by decide)
        cases h1.symm.trans h2
        rw [wa] at h3
        exact ha (by rw [List.length_eq_zero_iff.1 h3]; rfl)
      have hnt : name ≠ tupleName := by rintro rfl; exact ht ps rfl
      obtain ⟨s, _, hs, _⟩ := S.super name tn htn hna hnt
      rw [hs]
      refine PostC.ite (fun _ => PostC.error) fun _ => ?_
      refine PostC.bind (P := fun r => r = some (.datatype s [])) ?_ fun r hr => ?_
      · cases n with
        | zero => exact absurd rfl hn
        | succ n => unfold instTypeW; exact PostC.pure rfl
      · subst hr
        exact PostC.pure (by simp [declaredSuper, hnt, htn, hs])
    | _ => exact PostC.error

/-- A type above a non-tuple type other than `Any` and itself is abstract. -/
theorem Simple.sub_abstract {rank : String → Nat} (S : Simple T rank) {x y : Val}
    (h : Sub (declaredSuper T) x y) : Ground T x → ∀ n, x.name? = some n → n ≠ tupleName → y ≠ x → y ≠ anyType →
      ∃ s tn, y = .datatype s [] ∧ T.names.find? s = some tn ∧ tn.abstract = true := by
  induction h with
  | bot => intro _ _ h; cases h
  | any => intro _ _ _ _ _ h; exact absurd rfl h
  | refl => intro _ _ _ _ h; exact absurd rfl h
  | tup => rintro _ _ ⟨⟩ h; exact absurd rfl h
  | up x y hx h ih =>
    intro gx n hn ht hxy hy
    by_cases ha : x = anyType
    · subst ha; rw [S.top] at h; exact absurd (h.of_any S.declared) hy
    obtain ⟨s, h1, _, h3, h4, h5⟩ := S.step gx ha hn
    rw [h1] at h ih
    by_cases hs : y = .datatype s []
    · rcases h5 with rfl | ⟨tn, h5, h6⟩
      · exact absurd hs hy
      · exact ⟨s, tn, hs, h5, h6⟩
    · exact ih h3 s rfl h4 hs hy

/-- `jl_isa(x, t)` is `typeof(x) <: t` for a value `x` that is neither a type nor a tuple and has a
ground type. (`Core.AnyType` is left out: only types and `Intersect`s are instances of it.) -/
def GroundIsa : Prop :=
  ∀ (T : Types) (rank : String → Nat), Simple T rank → ∀ (n m : Nat) (x t : Val), x.isType = false →
    Ground T (typeOf x) → (typeOf x).isDatatype = true → (typeOf x).isTupleType = false → Ground T t → t ≠ anytypeType →
    ∀ (s₁ s₂ s₁' s₂' : Nat) (r r' : Bool), (jlIsa n T x t).run s₁ = .ok (r, s₁') →
      (jlSubtype m T (typeOf x) t).run s₂ = .ok (r', s₂') → r = r'

theorem isConcrete_abstract {s : String} {tn : C.TypeName} (h : T.names.find? s = some tn)
    (ha : tn.abstract = true) : PostC (isConcreteType T (.datatype s [])) (· = false) := by
  unfold isConcreteType
  refine PostC.bind (typename_post _ _) fun tn' h' => ?_
  cases h.symm.trans h'
  exact PostC.ite (fun _ => PostC.pure rfl) fun h => absurd (by simp [ha]) h

theorem groundIsa_proven : GroundIsa := by
  intro T rank S n m x t hx gx hd htup gt hany s₁ s₂ s₁' s₂' r r' h h'
  have D := S.declared
  have a2 := groundSubtype_proven T _ D m _ t gx gt s₂ s₂' r' h'
  refine Bool.eq_iff_iff.2 (Iff.trans ?_ a2.symm)
  refine (?_ : PostC (jlIsa n T x t) fun r => (r = true ↔ Sub (declaredSuper T) (typeOf x) t)) s₁ r s₁' h
  cases n with
  | zero => unfold jlIsa; exact PostC.budget
  | succ n =>
    unfold jlIsa
    refine PostC.ite (fun h => PostC.pure ?_) fun h => ?_
    · simp only [true_iff]
      rcases Bool.or_eq_true_iff.1 h with h | h
      · rw [(gt.beq_iff _).1 h]; exact .any _
      · rw [(gx.beq_iff _).1 h]; exact .refl _
    rw [Bool.or_eq_true, not_or, gt.beq_iff, gx.beq_iff] at h
    refine PostC.ite (fun h => by simp [gt.shape] at h) fun _ => ?_
    refine PostC.ite (fun h => by simp [gt.shape] at h) fun _ => ?_
    refine PostC.ite (fun h => absurd ((gt.beq_iff _).1 h) hany) fun _ => ?_
    refine PostC.ite (fun h => by simp [hx] at h) fun _ => ?_
    have low : PostC (isConcreteType T t) fun r => r = true → ¬ Sub (declaredSuper T) (typeOf x) t := by
      by_cases hs : Sub (declaredSuper T) (typeOf x) t
      · cases hn : (typeOf x).name? with
        | some n =>
          obtain ⟨s, tn, rfl, h1, h2⟩ := S.sub_abstract hs gx n hn
            (by rintro rfl; simp [Val.isTupleType, hn] at htup) (fun h' => h.2 h'.symm) h.1
          exact (isConcrete_abstract h1 h2).mono fun r hr h => by rw [hr] at h; cases h
        | none =>
          cases h' : typeOf x <;> rw [h'] at hd hn <;> first | cases (show some _ = none from hn) | cases hd
      · exact PostC.triv.mono fun _ _ _ => hs
    refine PostC.bind low fun r hr => ?_
    refine PostC.ite (fun h => PostC.pure ⟨fun h => Bool.noConfusion h, fun h' => absurd h' (hr h)⟩) fun _ => ?_
    exact (right D n).jlSubtype gx gt

/-! ## A universe that satisfies the assumptions, and a counterexample outside the fragment -/

def name (s : String) (ps : List Val := []) : Val := .datatype s ps

def param (s : String) (abs mutable : Bool) (sup : Val) : C.TypeName :=
  { name := s, abstract := abs, mutable := mutable, super := some sup
    wrapper := .unionall 5 "T" .bottom anyType (name s [.typevar 5 "T" .bottom anyType]) }

/-- `Any`, `Tuple`, `Number`, `Int64`, `Rational{T} <: Number` and `Array{T}` (with one parameter). -/
def small : Types := { layouts := [], names := [
  { name := "Core.Any", abstract := true, mutable := false, wrapper := anyType, super := none },
  { name := tupleName, abstract := false, mutable := false, super := some anyType
    wrapper := name tupleName [.vararg (some anyType) none] },
  { name := "Core.Number", abstract := true, mutable := false, wrapper := name "Core.Number", super := some anyType },
  { name := "Core.Int64", abstract := false, mutable := false, wrapper := name "Core.Int64",
    super := some (name "Core.Number") },
  param "Base.Rational" false false (name "Core.Number"),
  param "Core.Array" false true anyType] }

def smallRank (s : String) : Nat :=
  if s = "Core.Any" then 0 else if s = tupleName ∨ s = "Core.Number" then 1 else 2

/-- `Tuple{T, T, Array{T}} where T`: `T` is not diagonal, so `(1, "a", Any[])` is an instance. -/
def invariantT : Val := .unionall 0 "T" .bottom anyType
  (name tupleName [.typevar 0 "T" .bottom anyType, .typevar 0 "T" .bottom anyType,
    name "Core.Array" [.typevar 0 "T" .bottom anyType]])

/-- `Tuple{T, T, Any} where T`: `T` is diagonal. -/
def diagonalT : Val := .unionall 0 "T" .bottom anyType
  (name tupleName [.typevar 0 "T" .bottom anyType, .typevar 0 "T" .bottom anyType, anyType])

/-- `Tuple{Any, Any, Array{Any}}`: below `invariantT` with `T = Any`, not below `diagonalT`. -/
def mixed : Val := name tupleName [anyType, anyType, name "Core.Array" [anyType]]

/-- `Array{<:b}` -/
def arraysBelow (b : Val) : Val := .unionall 1 "S" .bottom b (name "Core.Array" [.typevar 1 "S" .bottom b])

/-- `<:` is transitive for all types. -/
def SubtypeTrans : Prop :=
  ∀ (T : Types) (n : Nat) (a b c : Val) (s s₁ s₂ s₃ : Nat) (r : Bool),
    (jlSubtype n T a b).run s = .ok (true, s₁) → (jlSubtype n T b c).run s = .ok (true, s₂) →
    (jlSubtype n T a c).run s = .ok (r, s₃) → r = true

def answer (a b : Val) : Option Bool :=
  match (jlSubtype 32 small a b).run 10 with
  | .ok (r, _) => some r
  | .error _ => none

theorem answer_run {a b : Val} {r : Bool} (h : answer a b = some r) :
    ∃ s, (jlSubtype 32 small a b).run 10 = .ok (r, s) := by
  unfold answer at h
  split at h
  · rename_i r' s hr
    cases h
    exact ⟨s, hr⟩
  · cases h

theorem subtypeTrans_refuted : ¬ SubtypeTrans := by
  intro h
  obtain ⟨s₁, h1⟩ := answer_run (a := name "Core.Array" [mixed]) (b := arraysBelow invariantT) (r := true)
    (by decide +kernel)
  obtain ⟨s₂, h2⟩ := answer_run (a := arraysBelow invariantT) (b := arraysBelow diagonalT) (r := true)
    (by decide +kernel)
  obtain ⟨s₃, h3⟩ := answer_run (a := name "Core.Array" [mixed]) (b := arraysBelow diagonalT) (r := false)
    (by decide +kernel)
  exact absurd (h small 32 _ _ _ 10 s₁ s₂ s₃ false h1 h2 h3) (by decide)

theorem small_find {s : String} {tn : C.TypeName} (h : small.names.find? s = some tn) :
    tn ∈ small.names ∧ tn.name = s := by
  unfold Universe.find? at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem small_simple : Simple small smallRank where
  any := ⟨_, rfl, rfl, rfl⟩
  anyRank := rfl
  tuple := by decide
  super s tn h ha ht := by
    obtain ⟨hm, rfl⟩ := small_find h
    simp only [small, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl ha
    · exact absurd rfl ht
    · exact ⟨"Core.Any", _, rfl, rfl, rfl, by decide, by decide, rfl⟩
    · exact ⟨"Core.Number", _, rfl, rfl, rfl, by decide, by decide, rfl⟩
    · exact ⟨"Core.Number", _, rfl, rfl, rfl, by decide, by decide, rfl⟩
    · exact ⟨"Core.Any", _, rfl, rfl, rfl, by decide, by decide, rfl⟩
  wrapper s tn h ht hw := by
    obtain ⟨hm, rfl⟩ := small_find h
    simp only [small, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | exact (ht rfl).elim | cases hw

end JuliaLean.Proofs.src.subtype
