import JuliaLean.Registry.Types
import JuliaLean.src.subtype_c
import JuliaLean.Proofs.src.subtype.Universe

/-!
Order laws of the entry points of `src/subtype.c`, for all types and type universes. The model has
a recursion budget; each law says from which budget on it holds.
-/

namespace JuliaLean.Proofs.src.subtype

open JuliaLean.C JuliaLean.Registry

mutual
theorem val_beq_refl : ∀ a : Val, Val.beq a a = true
  | .datatype _ ps => by simp [Val.beq, valList_beq_refl ps]
  | .union a b | .intersect a b | .typeapp a b => by simp [Val.beq, val_beq_refl a, val_beq_refl b]
  | .typeeq a | .typeegal a | .unionall _ _ _ _ a => by simp [Val.beq, val_beq_refl a]
  | .typevar .. | .bottom | .long _ | .symbol _ | .mutableRef .. | .module _ => by simp [Val.beq]
  | .vararg t n => by simp [Val.beq, valOpt_beq_refl t, valOpt_beq_refl n]
  | .bits t _ => by simp [Val.beq, val_beq_refl t]
  | .imm t xs => by simp [Val.beq, val_beq_refl t, valList_beq_refl xs]
theorem valList_beq_refl : ∀ as : List Val, Val.beqList as as = true
  | [] => by simp [Val.beqList]
  | a :: as => by simp [Val.beqList, val_beq_refl a, valList_beq_refl as]
theorem valOpt_beq_refl : ∀ a : Option Val, Val.beqOpt a a = true
  | none => by simp [Val.beqOpt]
  | some a => by simp [Val.beqOpt, val_beq_refl a]
end

theorem beq_refl' (a : Val) : (a == a) = true := val_beq_refl a

/-- `a <: a` for every type `a`. -/
def SubtypeRefl : Prop :=
  ∀ (n : Nat) (T : Types) (a : Val) (s : Nat), (jlSubtype (n + 2) T a a).run s = .ok (true, s)

theorem subtypeRefl_proven : SubtypeRefl := by
  intro n T a s
  unfold jlSubtype jlSubtypeEnv
  by_cases h : (a == anyType || a == .bottom) = true
  · simp only [h, if_true]; rfl
  · simp only [h, beq_refl', if_true]; rfl

/-- `Union{} <: b` and `a <: Any` for all types. -/
def SubtypeBounds : Prop :=
  ∀ (n : Nat) (T : Types) (a : Val) (s : Nat),
    (jlSubtype (n + 2) T .bottom a).run s = .ok (true, s) ∧
    (jlSubtype (n + 2) T a anyType).run s = .ok (true, s)

theorem subtypeBounds_proven : SubtypeBounds := by
  intro n T a s
  constructor
  · unfold jlSubtype jlSubtypeEnv
    simp only [beq_refl', Bool.or_true, if_true]; rfl
  · unfold jlSubtype jlSubtypeEnv
    simp only [beq_refl', Bool.true_or, if_true]; rfl

/-- `a == a` for every type `a`, and the quick test `jl_obviously_unequal(a, a)` never says that
a type differs from itself. -/
def TypesEqualRefl : Prop :=
  ∀ (n : Nat) (T : Types) (a : Val) (s : Nat),
    (jlTypesEqual (n + 1) T a a).run s = .ok (true, s) ∧
    (jlObviouslyUnequal (n + 1) T a a).run s = .ok (false, s)

theorem typesEqualRefl_proven : TypesEqualRefl := by
  intro n T a s
  constructor
  · unfold jlTypesEqual
    simp only [beq_refl', if_true]; rfl
  · unfold jlObviouslyUnequal obviouslyUnequal
    simp only [beq_refl', if_true]; rfl

/-- No type is more specific than itself: whenever `jl_type_morespecific(a, a)` answers, the
answer is `false`. -/
def MorespecificIrrefl : Prop :=
  ∀ (n : Nat) (T : Types) (a : Val) (s s' : Nat) (r : Bool),
    (jlTypeMorespecific (n + 2) T a a).run s = .ok (r, s') → r = false

theorem morespecificIrrefl_proven : MorespecificIrrefl := by
  intro n T a s s' r h
  unfold jlTypeMorespecific at h
  simp only [StateT.run_bind] at h
  cases hd : (obviouslyDisjoint (n + 2) T a a true).run s with
  | error e => rw [hd] at h; cases h
  | ok p =>
    obtain ⟨d, s₁⟩ := p
    rw [hd] at h
    cases d with
    | true => cases h; rfl
    | false =>
      cases hf : a.hasFreeTypevars with
      | true => simp only [hf] at h; cases h; rfl
      | false =>
        simp only [hf] at h
        change ((jlSubtype (n + 2) T a a).run s₁ >>= _) = _ at h
        rw [subtypeRefl_proven n T a s₁] at h
        cases h; rfl

/-- Registry entries of `src/subtype.c`. -/
def entries : List Entry := [
  { id := "csubtype-refl", juliaFile := "src/subtype.c",
    juliaFns := ["jl_subtype"],
    statement := "a <: a for every type a, in every type universe.",
    source := "invariant (`<:` is reflexive)",
    status := .proven, prop := ``SubtypeRefl, thm := some ``subtypeRefl_proven },
  { id := "csubtype-bounds", juliaFile := "src/subtype.c",
    juliaFns := ["jl_subtype"],
    statement := "Union{} <: a and a <: Any for every type a.",
    source := "docstrings of Union{} and Any (base/docs/basedocs.jl:3640, 3631)",
    status := .proven, prop := ``SubtypeBounds, thm := some ``subtypeBounds_proven },
  { id := "csubtype-types-equal-refl", juliaFile := "src/subtype.c",
    juliaFns := ["jl_types_equal", "jl_obviously_unequal"],
    statement := "a == a for every type a, and jl_obviously_unequal(a, a) is false.",
    source := "invariant (type equality is mutual subtyping)",
    status := .proven, prop := ``TypesEqualRefl, thm := some ``typesEqualRefl_proven },
  { id := "csubtype-morespecific-irrefl", juliaFile := "src/subtype.c",
    juliaFns := ["jl_type_morespecific"],
    statement := "No type is more specific than itself.",
    source := "doc/src/devdocs/types.md:515 (Specificity is strict; if a is more specific than b, then a does not equal b)",
    status := .proven, prop := ``MorespecificIrrefl, thm := some ``morespecificIrrefl_proven },
  { id := "csubtype-ground-order", juliaFile := "src/subtype.c",
    juliaFns := ["jl_subtype", "jl_subtype_env"],
    statement := "On types without variables and unions, jl_subtype(a, b) is the order that the declared supertypes, invariant parameters and covariant tuples give.",
    source := "doc/src/manual/types.md (Parametric Types, Tuple Types)",
    status := .proven, prop := ``GroundSubtype, thm := some ``groundSubtype_proven,
    notes := "Ground types only: Union{}, declared types with the right number of ground, Int or Symbol parameters, and tuples of fixed length. No Union, UnionAll, Vararg or Type{...}. Says that each answer is right, not that each run ends. The universe satisfies `Declared`; `Simple.declared` shows this when every supertype is abstract and has no parameters." },
  { id := "csubtype-ground-fast-slow", juliaFile := "src/subtype.c",
    juliaFns := ["obvious_subtype", "obviously_unequal", "forall_exists_subtype"],
    statement := "On types without variables and unions, an answer of obvious_subtype is the answer of the full algorithm, types that obviously_unequal tells apart are not mutual subtypes, and the answer does not depend on the union state that an earlier query left.",
    source := "invariant (a fast path gives the answer of the slow path)",
    status := .proven, prop := ``GroundFastSlow, thm := some ``groundFastSlow_proven,
    notes := "Ground types only: Union{}, declared types with the right number of ground, Int or Symbol parameters, and tuples of fixed length. No Union, UnionAll, Vararg or Type{...}. Says that each answer is right, not that each run ends. Same universes as csubtype-ground-order." },
  { id := "csubtype-ground-types-equal", juliaFile := "src/subtype.c",
    juliaFns := ["jl_types_equal"],
    statement := "On types without variables and unions, a == b holds if and only if a and b are identical, and if and only if a <: b and b <: a.",
    source := "invariant (type equality is mutual subtyping)",
    status := .proven, prop := ``GroundTypesEqual, thm := some ``groundTypesEqual_proven,
    notes := "Ground types only: Union{}, declared types with the right number of ground, Int or Symbol parameters, and tuples of fixed length. No Union, UnionAll, Vararg or Type{...}. Says that each answer is right, not that each run ends. Same universes as csubtype-ground-order." },
  { id := "csubtype-ground-trans", juliaFile := "src/subtype.c",
    juliaFns := ["jl_subtype"],
    statement := "On types without variables and unions, a <: b and b <: c give a <: c.",
    source := "invariant (`<:` is a partial order)",
    status := .proven, prop := ``GroundTrans, thm := some ``groundTrans_proven,
    notes := "Ground types only: Union{}, declared types with the right number of ground, Int or Symbol parameters, and tuples of fixed length. No Union, UnionAll, Vararg or Type{...}. Says that each answer is right, not that each run ends. Same universes as csubtype-ground-order. The law for all types is csubtype-trans." },
  { id := "csubtype-ground-isa", juliaFile := "src/subtype.c",
    juliaFns := ["jl_isa"],
    statement := "For a value that is not a type and not a tuple, jl_isa(x, t) is typeof(x) <: t, when t is a type without variables and unions.",
    source := "docstring of isa",
    status := .proven, prop := ``GroundIsa, thm := some ``groundIsa_proven,
    notes := "Ground types only: Union{}, declared types with the right number of ground, Int or Symbol parameters, and tuples of fixed length. No Union, UnionAll, Vararg or Type{...}. Says that each answer is right, not that each run ends. The universe satisfies `Simple`: every supertype is abstract and has no parameters." },
  { id := "csubtype-trans", juliaFile := "src/subtype.c",
    juliaFns := ["jl_subtype"],
    statement := "a <: b and b <: c give a <: c, for all types.",
    source := "invariant (`<:` is a partial order)",
    status := .refuted, prop := ``SubtypeTrans, thm := some ``subtypeTrans_refuted,
    issue := "none found; related #39099, #57754 (queries in bugs/csubtype-trans.yaml)",
    notes := "Fails when a parameter is bounded by a diagonal tuple type: Vector{<:(Tuple{T,T,Vector{T}} where T)} <: Vector{<:(Tuple{T,T,Any} where T)} is wrongly true. Compiled code then folds an isa test to true. Keno Fischer's ece9bdcee1 fixes it. See bugs/csubtype-trans.yaml." }]

end JuliaLean.Proofs.src.subtype
