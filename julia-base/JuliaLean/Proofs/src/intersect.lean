import JuliaLean.Registry.Types
import JuliaLean.src.subtype_c

/-!
Laws of `jl_type_intersection` (`src/subtype.c`). The intersection of two types may be too large.
If it is too small, method lookup misses methods and inference assumes types that values do not have.

The main law is about the types of calls: if the tuple type `x` of some arguments is below `a` and
below `b`, it is below their intersection. It is refuted for three shapes of types. The
counterexamples are checked by kernel evaluation of the model on a small universe, and the files
`repro/intersect-*.jl` show the same in Julia.
-/

namespace JuliaLean.Proofs.src.intersect

set_option maxHeartbeats 0

open JuliaLean.C JuliaLean.Registry

/-- Each type name is registered once, and every declared supertype is a registered abstract type.
Both hold for every universe that Julia can build. -/
def WellFormedNames (T : Types) : Prop :=
  (T.names.map (·.name)).Nodup ∧
  ∀ tn ∈ T.names, ∀ sup, tn.super = some sup → ∃ name ps, sup = .datatype name ps ∧
    ∃ tn' ∈ T.names, tn'.name = name ∧ tn'.abstract = true

/-- `x` is the tuple type of the arguments of a call that matches `a` and `b`. -/
def CallInBoth (n : Nat) (T : Types) (x a b : Val) : Prop :=
  (∃ s s', (jlIsDispatchTupletype T x).run s = .ok (true, s')) ∧
  (∃ s s', (jlSubtype n T x a).run s = .ok (true, s')) ∧
  (∃ s s', (jlSubtype n T x b).run s = .ok (true, s'))

/-- Every run of `m` that ends returns `r`. -/
def Always (m : CM α) (r : α) : Prop := ∀ s x s', m.run s = .ok (x, s') → x = r

mutual
/-- Whether `p` holds for a part of the type `v`. -/
def hasPart (p : Val → Bool) : Val → Bool
  | v@(.datatype _ ps) => p v || hasPartList p ps
  | v@(.union a b) => p v || hasPart p a || hasPart p b
  | v@(.unionall _ _ lb ub body) => p v || hasPart p lb || hasPart p ub || hasPart p body
  | v@(.typevar _ _ lb ub) => p v || hasPart p lb || hasPart p ub
  | v@(.typeeq a) => p v || hasPart p a
  | v@(.typeegal a) => p v || hasPart p a
  | v@(.vararg t n) => p v || hasPartOpt p t || hasPartOpt p n
  | v => p v
def hasPartList (p : Val → Bool) : List Val → Bool
  | [] => false
  | v :: vs => hasPart p v || hasPartList p vs
def hasPartOpt (p : Val → Bool) : Option Val → Bool
  | none => false
  | some v => hasPart p v
end

/-- `Type{...}`. -/
def isTypeArg : Val → Bool | .typeeq _ | .typeegal _ => true | _ => false
def isVarargPart : Val → Bool | .vararg .. => true | _ => false

/-- A call that matches both types is below their intersection. Here neither type has a `Vararg`. -/
def IntersectSoundFixedLength : Prop :=
  ∀ n T a b x s r s', WellFormedNames T → hasPart isVarargPart a = false →
    hasPart isVarargPart b = false → CallInBoth n T x a b →
    (jlTypeIntersection n T a b).run s = .ok (r, s') →
    ¬ ∃ s s', (jlSubtype n T x r).run s = .ok (false, s')

/-- Two types that a call matches have a nonempty intersection. This decides if two methods can be
ambiguous. Here neither type has a `Vararg`. -/
def IntersectNonemptyFixedLength : Prop :=
  ∀ n T a b x s r s', WellFormedNames T → hasPart isVarargPart a = false →
    hasPart isVarargPart b = false → CallInBoth n T x a b →
    (jlTypeIntersection n T a b).run s = .ok (r, s') → r ≠ .bottom

/-- A call that matches both types is below their intersection. Here neither type mentions
`Type{...}`. -/
def IntersectSoundWithoutType : Prop :=
  ∀ n T a b x s r s', WellFormedNames T → hasPart isTypeArg a = false →
    hasPart isTypeArg b = false → CallInBoth n T x a b →
    (jlTypeIntersection n T a b).run s = .ok (r, s') →
    ¬ ∃ s s', (jlSubtype n T x r).run s = .ok (false, s')

/-- If one type is a subtype of the other for sure and the quick test does not call the two disjoint,
the intersection is the smaller type. -/
def IntersectOfSubtype : Prop :=
  ∀ n T a b s r s', Always (jlSubtypeEnv n T a b) true →
    Always (obviouslyDisjoint n T a b false) false →
    (jlTypeIntersection (n + 1) T a b).run s = .ok (r, s') → r = a

/-- The type of a call (a dispatch tuple) meets another type in itself, in the other type, or
nowhere. The result never invents a type. -/
def IntersectDispatchTuple : Prop :=
  ∀ n T a b s r s', Always (jlIsDispatchTupletype T a) true →
    (jlTypeIntersection n T a b).run s = .ok (r, s') → r = a ∨ r = b ∨ r = .bottom

/-- The order of the two types does not decide if a call is below their intersection. -/
def IntersectOrder : Prop :=
  ∀ n T a b x s r₁ s₁ r₂ s₂, WellFormedNames T → CallInBoth n T x a b →
    (jlTypeIntersection n T a b).run s = .ok (r₁, s₁) →
    (jlTypeIntersection n T b a).run s = .ok (r₂, s₂) →
    (∃ s s', (jlSubtype n T x r₁).run s = .ok (true, s')) →
    ¬ ∃ s s', (jlSubtype n T x r₂).run s = .ok (false, s')

/-! ## Laws that hold -/

theorem bind_ok {m : CM α} {f : α → CM β} {s s' : Nat} {r : β}
    (h : (m >>= f).run s = .ok (r, s')) :
    ∃ x s₁, m.run s = .ok (x, s₁) ∧ (f x).run s₁ = .ok (r, s') := by
  simp only [StateT.run_bind] at h
  cases hm : m.run s with
  | error e => rw [hm] at h; cases h
  | ok p => rw [hm] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem intersectOfSubtype_proof : IntersectOfSubtype := by
  intro n T a b s r s' hsub hdis h
  unfold jlTypeIntersection at h
  obtain ⟨⟨ans, env, iss⟩, s₁, h, hr⟩ := bind_ok h
  cases hr
  unfold jlTypeIntersectionEnvS at h
  dsimp only at h
  obtain ⟨_, _, hd, h⟩ := bind_ok h
  cases hdis _ _ _ hd
  rw [ite_eq_right Bool.false_ne_true] at h
  by_cases ht : (a.isTypeapp || b.isTypeapp) = true
  · rw [ite_eq_left ht] at h
    obtain ⟨_, _, he, -⟩ := bind_ok h
    cases he
  rw [ite_eq_right ht] at h
  obtain ⟨_, _, -, h⟩ := bind_ok h
  obtain ⟨_, _, -, h⟩ := bind_ok h
  obtain ⟨_, _, -, h⟩ := bind_ok h
  obtain ⟨_, _, hs, h⟩ := bind_ok h
  cases hsub _ _ _ hs
  rw [ite_eq_left rfl, ite_eq_right (by simp)] at h
  cases h
  rfl

theorem intersectDispatchTuple_proof : IntersectDispatchTuple := by
  intro n T a b s r s' hdt h
  unfold jlTypeIntersection at h
  obtain ⟨⟨ans, env, iss⟩, s₁, h, hr⟩ := bind_ok h
  cases hr
  cases n with
  | zero => cases h
  | succ n =>
  unfold jlTypeIntersectionEnvS at h
  dsimp only at h
  obtain ⟨d, _, -, h⟩ := bind_ok h
  cases d
  case true => rw [ite_eq_left rfl] at h; cases h; exact .inr (.inr rfl)
  rw [ite_eq_right Bool.false_ne_true] at h
  by_cases ht : (a.isTypeapp || b.isTypeapp) = true
  · rw [ite_eq_left ht] at h
    obtain ⟨_, _, he, -⟩ := bind_ok h
    cases he
  rw [ite_eq_right ht] at h
  obtain ⟨_, _, -, h⟩ := bind_ok h
  obtain ⟨lta, _, -, h⟩ := bind_ok h
  obtain ⟨ltb, _, -, h⟩ := bind_ok h
  obtain ⟨d, _, -, h⟩ := bind_ok h
  cases d
  case true => rw [ite_eq_left rfl, ite_eq_right (by simp)] at h; cases h; exact .inl rfl
  rw [ite_eq_right Bool.false_ne_true] at h
  obtain ⟨d, _, -, h⟩ := bind_ok h
  cases d
  case true => rw [ite_eq_left rfl, ite_eq_right (by simp)] at h; cases h; exact .inr (.inl rfl)
  rw [ite_eq_right Bool.false_ne_true] at h
  refine .inr (.inr ?_)
  have last : ∀ {s} {f : Bool → CM (Val × List Val × Bool)}, f true = pure (.bottom, [], false) →
      (jlIsDispatchTupletype T a >>= f).run s = .ok ((r, env, iss), s') → r = .bottom := by
    intro s f hf h
    obtain ⟨_, _, hd, h⟩ := bind_ok h
    cases hdt _ _ _ hd
    rw [hf] at h
    cases h
    rfl
  have mid : ∀ {s c} {f : CM (Val × List Val × Bool)},
      (∀ {s}, f.run s = .ok ((r, env, iss), s') → r = .bottom) →
      (mightIntersectConcrete n c >>= fun d =>
        if (!d) = true then pure (.bottom, [], false) else f).run s = .ok ((r, env, iss), s') →
      r = .bottom := by
    intro s c f hf h
    obtain ⟨d, _, -, h⟩ := bind_ok h
    cases d
    · cases h; rfl
    · exact hf h
  cases lta <;> cases ltb
  · exact last rfl h
  · exact mid (last rfl) h
  · exact mid (last rfl) h
  · exact mid (mid (last rfl)) h

/-! ## The universe of the counterexamples: the kinds, `Integer`, `Int64`,
`String` and `Box{T}` -/

def anyTypeT : Val := .datatype "Core.AnyType" []

def integerT : Val := .datatype "Core.Integer" []

def plainName (n : String) (sup : Val) (abs : Bool := false) : TypeName :=
  { name := n, abstract := abs, mutable := false, wrapper := .datatype n [], super := some sup }

/-- `mutable struct Box{T} end`. -/
def boxName : TypeName :=
  { name := "Main.Box", abstract := false, mutable := true,
    wrapper := .unionall 3 "T" .bottom anyType
      (.datatype "Main.Box" [.typevar 3 "T" .bottom anyType]),
    super := some anyType }

/-- Only `Int64` is a bits type. None is a singleton. -/
def cxLayouts : List Layout :=
  [⟨.datatype "Core.Int64" [], true, false, true⟩, ⟨.datatype "Core.String" [], false, false, true⟩]

def cxT : Types where
  names := [
    { name := "Core.Any", abstract := true, mutable := false, wrapper := anyType, super := none },
    { name := "Core.Tuple", abstract := false, mutable := false,
      wrapper := .datatype "Core.Tuple" [.vararg (some anyType) none], super := some anyType },
    plainName "Core.AnyType" anyType true, plainName "Core.DataType" anyTypeT,
    plainName "Core.UnionAll" anyTypeT, plainName "Core.Union" anyTypeT,
    plainName "Core.TypeofBottom" anyTypeT, plainName "Core.TypeEq" anyTypeT,
    plainName "Core.TypeEgal" anyTypeT, plainName "Core.Integer" anyType true,
    plainName "Core.Int64" integerT, plainName "Core.String" anyType, boxName ]
  layouts := cxLayouts

theorem cxT_wellFormed : WellFormedNames cxT := by
  refine ⟨by decide, ?_⟩
  intro tn h sup hs
  simp only [cxT, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;>
    simp only [plainName, boxName, Option.some.injEq, reduceCtorEq] at hs <;> subst hs
  all_goals first
    | exact ⟨"Core.Any", [], rfl, _, List.mem_cons_self, rfl, rfl⟩
    | exact ⟨"Core.AnyType", [], rfl, plainName "Core.AnyType" anyType true,
        by simp [cxT], rfl, rfl⟩
    | exact ⟨"Core.Integer", [], rfl, plainName "Core.Integer" anyType true,
        by simp [cxT], rfl, rfl⟩

def tup (ps : List Val) : Val := .datatype "Core.Tuple" ps
def box (p : Val) : Val := .datatype "Main.Box" [p]
def var (i : Nat) (n : String) : Val := .typevar i n .bottom anyType
def all (i : Nat) (n : String) (body : Val) : Val := .unionall i n .bottom anyType body
def intT : Val := .datatype "Core.Int64" []
def strT : Val := .datatype "Core.String" []
def dataTypeT : Val := .datatype "Core.DataType" []

/-- Whether a run of the model gives `r`. The number `s` of the next new variable is above all
variables in the types. -/
def gives [BEq α] (m : CM α) (r : α) (s : Nat := 1000) : Bool :=
  match m.run s with | .ok (x, _) => x == r | .error _ => false

theorem of_gives {m : CM Bool} {r : Bool} {s : Nat} (h : gives m r s = true) :
    ∃ s s', m.run s = .ok (r, s') := by
  unfold gives at h
  split at h
  · next x s' hm => exact ⟨s, s', by rw [hm, eq_of_beq h]⟩
  · cases h

theorem run_bottom {m : CM Val} (h : gives m .bottom = true) :
    ∃ s', m.run 1000 = .ok (.bottom, s') := by
  unfold gives at h
  split at h
  · next x s' hm =>
    cases x <;> first | exact ⟨s', hm⟩ | cases h
  · cases h

/-- Whether the call `x` is in `a` and in `b`, and its place in their intersection is `below`. -/
def check (x a b : Val) (below : Bool) : Bool :=
  gives (jlIsDispatchTupletype cxT x) true && gives (jlSubtype 60 cxT x a) true &&
  gives (jlSubtype 60 cxT x b) true &&
  match (jlTypeIntersection 60 cxT a b).run 1000 with
  | .ok (r, _) => gives (jlSubtype 60 cxT x r) below 2000
  | .error _ => false

theorem of_check {x a b : Val} {below : Bool} (h : check x a b below = true) :
    CallInBoth 60 cxT x a b ∧ ∃ r s', (jlTypeIntersection 60 cxT a b).run 1000 = .ok (r, s') ∧
      ∃ s s', (jlSubtype 60 cxT x r).run s = .ok (below, s') := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hd, ha⟩, hb⟩, hr⟩ := h
  refine ⟨⟨of_gives hd, of_gives ha, of_gives hb⟩, ?_⟩
  split at hr
  · next r s' hm => exact ⟨r, s', hm, of_gives hr⟩
  · cases hr

/-- `(::Box{S}, ::S) where S` and `(::Box, ::Type{Int64})` with the call `(Box{DataType}, Int64)`. -/
theorem intersectSoundFixedLength_refuted : ¬ IntersectSoundFixedLength := by
  intro h
  obtain ⟨hc, r, s', hr, hx⟩ := of_check (below := false)
    (x := tup [box dataTypeT, .typeegal intT]) (a := all 10 "S" (tup [box (var 10 "S"), var 10 "S"]))
    (b := tup [all 11 "R" (box (var 11 "R")), .typeeq intT]) (by decide +kernel)
  exact h _ _ _ _ _ _ _ _ cxT_wellFormed (by decide) (by decide) hc hr hx

/-- `(::Box{S}, ::S) where S` and `(::Box{S}, ::Type{S}) where S` with the call `(Box{Any}, Any)`. -/
theorem intersectNonemptyFixedLength_refuted : ¬ IntersectNonemptyFixedLength := by
  intro h
  let a := all 10 "S" (tup [box (var 10 "S"), var 10 "S"])
  let b := all 11 "S" (tup [box (var 11 "S"), .typeeq (var 11 "S")])
  obtain ⟨hc, _⟩ := of_check (below := false)
    (x := tup [box anyType, .typeegal anyType]) (a := a) (b := b) (by decide +kernel)
  have he : gives (jlTypeIntersection 60 cxT a b) .bottom = true := by decide +kernel
  obtain ⟨s', he⟩ := run_bottom he
  exact h _ _ _ _ _ _ _ _ cxT_wellFormed (by decide) (by decide) hc he rfl

/-- `(::Any, ::Int64...)` and `(::S...) where S` with the call `(String,)`. -/
theorem intersectSoundWithoutType_refuted : ¬ IntersectSoundWithoutType := by
  intro h
  obtain ⟨hc, r, s', hr, hx⟩ := of_check (below := false) (x := tup [strT])
    (a := tup [anyType, .vararg (some intT) none])
    (b := all 10 "S" (tup [.vararg (some (var 10 "S")) none])) (by decide +kernel)
  exact h _ _ _ _ _ _ _ _ cxT_wellFormed (by decide) (by decide) hc hr hx

/-- `(::Union{String, N}...) where N` and `(::Union{String, Integer}...)` with the call
`(String, Int64)`. -/
theorem intersectOrder_refuted : ¬ IntersectOrder := by
  intro h
  let a := all 10 "N" (tup [.vararg (some (.union strT (var 10 "N"))) none])
  let b := tup [.vararg (some (.union integerT strT)) none]
  obtain ⟨hc, r₂, s₂, h₂, hx₂⟩ := of_check (below := false)
    (x := tup [strT, intT]) (a := a) (b := b) (by decide +kernel)
  obtain ⟨hc', r₁, s₁, h₁, hx₁⟩ := of_check (below := true)
    (x := tup [strT, intT]) (a := b) (b := a) (by decide +kernel)
  exact h _ _ _ _ _ _ _ _ _ _ cxT_wellFormed hc' h₁ h₂ hx₁ hx₂

def entries : List Entry := [
  { id := "intersect-type-argument-lower-bound", juliaFile := "src/subtype.c",
    juliaFns := ["jl_type_intersection", "intersect_var"],
    statement := "If a call matches the types a and b, without a Vararg in either, then its type is a subtype of their intersection.",
    source := "invariant (the intersection of two types contains their common values)",
    status := .refuted, prop := ``IntersectSoundFixedLength,
    thm := some ``intersectSoundFixedLength_refuted, issue := "none found" },
  { id := "intersect-type-argument-empty", juliaFile := "src/subtype.c",
    juliaFns := ["jl_type_intersection", "intersect_unionall_"],
    statement := "If a call matches the types a and b, without a Vararg in either, then their intersection is not Union{}.",
    source := "invariant (the intersection of two types contains their common values)",
    status := .refuted, prop := ``IntersectNonemptyFixedLength,
    thm := some ``intersectNonemptyFixedLength_refuted, issue := "none found" },
  { id := "intersect-empty-trailing-vararg", juliaFile := "src/subtype.c",
    juliaFns := ["jl_type_intersection", "intersect_varargs"],
    statement := "If a call matches the types a and b, without Type{...} in either, then its type is a subtype of their intersection.",
    source := "invariant (the intersection of two types contains their common values)",
    status := .refuted, prop := ``IntersectSoundWithoutType,
    thm := some ``intersectSoundWithoutType_refuted, issue := "63496" },
  { id := "intersect-union-variable-order", juliaFile := "src/subtype.c",
    juliaFns := ["jl_type_intersection", "intersect_union"],
    statement := "If a call matches a and b and is in the intersection of a and b, it is in the intersection of b and a.",
    source := "invariant (intersection is symmetric)",
    status := .refuted, prop := ``IntersectOrder,
    thm := some ``intersectOrder_refuted, issue := "none found" },
  { id := "intersect-of-subtype", juliaFile := "src/subtype.c",
    juliaFns := ["jl_type_intersection"],
    statement := "If a <: b and the quick test does not call them disjoint, the intersection of a and b is a.",
    source := "invariant (the intersection with a supertype is the type itself)",
    status := .proven, prop := ``IntersectOfSubtype, thm := some ``intersectOfSubtype_proof },
  { id := "intersect-dispatch-tuple", juliaFile := "src/subtype.c",
    juliaFns := ["jl_type_intersection"],
    statement := "If a is the type of a call, the intersection of a and b is a, b or Union{}.",
    source := "invariant (a dispatch tuple has no smaller type with values)",
    status := .proven, prop := ``IntersectDispatchTuple, thm := some ``intersectDispatchTuple_proof }]

end JuliaLean.Proofs.src.intersect
