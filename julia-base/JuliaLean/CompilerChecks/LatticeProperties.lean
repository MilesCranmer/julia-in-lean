import JuliaLean.CompilerChecks.Concretize
import JuliaLean.Registry.Types

/-!
Lattice laws of the inference lattice (`JuliaLean/CompilerChecks/Lattice.lean`) against the
runtime concretization (`JuliaLean/CompilerChecks/Concretize.lean`).

Domain. Laws range over the lattices Julia instantiates (`StdLattice`). Order laws also
take valid elements: native to the lattice (`Lattice.isValid`) and well formed
(`absWF`: every plain type is a type object, no slot wrapper nested inside another
element, no nested `LimitedAccuracy`, `Vararg` only as the last `PartialStruct` field).
`Abs.ShapeWF` also ties a Vararg field to the exact parent tuple parameter and makes
the undef vector match the field vector. The formation paths are
`Compiler/src/typelattice.jl:831-836` and `Compiler/src/tfuncs.jl:2305-2370`.
Runtime values are well formed (`ValWF`), fields agree with their stored values
(`Env.WF`), and `DomainWF` ties exact TypeVar names/bounds and mutable-address type tags
across the whole input.

Fuel. Every law is stated for every fuel and budget, about the results the mirrored
functions return (`= some r`); exhausted fuel or a Julia error (`none`) makes no claim.
Order laws are stated as "never answers the wrong way" (`≠ some false`). That fuel and
budgets only cut computations short is stated as monotonicity (`*FuelMono`,
`*BudgetMono`), and that a large enough budget always answers is `subAdequate`; together
they give adequacy without a false claim that every computation finishes within a fixed
fuel.

The join and meet laws assume the field operations they call are sound
(`FieldOps.Sound`) and that heap contents respect the reported field types
(`Env.Typed`); `JuliaLean/CompilerChecks/Tfuncs.lean` supplies the mirrored field operations.
-/

namespace JuliaLean.CompilerChecks.LatticeProperties

open JuliaLean.C JuliaLean.CompilerChecks


mutual
/-- The type names a type object mentions. -/
def Val.typeNames : Val → List String
  | .datatype name ps => name :: Val.typeNamesList ps
  | .union a b | .intersect a b | .typeapp a b => Val.typeNames a ++ Val.typeNames b
  | .typeeq a | .typeegal a => Val.typeNames a
  | .unionall _ _ lb ub body => Val.typeNames lb ++ Val.typeNames ub ++ Val.typeNames body
  | .typevar _ _ lb ub => Val.typeNames lb ++ Val.typeNames ub
  | .vararg t m => Val.typeNamesOpt t ++ Val.typeNamesOpt m
  | .bits ty _ | .mutableRef ty _ => Val.typeNames ty
  | .imm ty fs => Val.typeNames ty ++ Val.typeNamesList fs
  | .bottom | .long _ | .symbol _ | .module _ => []
def Val.typeNamesList : List Val → List String
  | [] => []
  | v :: vs => Val.typeNames v ++ Val.typeNamesList vs
def Val.typeNamesOpt : Option Val → List String
  | none => []
  | some v => Val.typeNames v
end

mutual
/-- The type names a lattice element mentions. -/
def absTypeNames : Abs → List String
  | .ty t | .const t | .partialTypeVar t .. => Val.typeNames t
  | .partialStruct typ _ fields => Val.typeNames typ ++ absTypeNamesList fields
  | .conditional _ _ tt ee _ | .interConditional _ tt ee => absTypeNames tt ++ absTypeNames ee
  | .mustAlias _ _ _ vt ft | .interMustAlias _ _ vt ft => absTypeNames vt ++ absTypeNames ft
  | .partialTask f => absTypeNames f
  | .partialOpaque typ e _ _ => Val.typeNames typ ++ absTypeNames e
  | .limited t _ => absTypeNames t
def absTypeNamesList : List Abs → List String
  | [] => []
  | a :: as => absTypeNames a ++ absTypeNamesList as
end

/-- Every type name mentioned by `T`'s wrappers and supertypes, and the core names the
lattice functions use, is declared in `T`. -/
def TypesClosed (T : Types) : Prop :=
  ∀ name ∈ (T.names.flatMap fun tn =>
      Val.typeNames tn.wrapper ++ Val.typeNamesOpt tn.super) ++
      ["Core.Any", "Core.Bool", "Core.Task", "Core.TypeVar", "Core.Tuple"],
    (lookupTypename T name).isSome


/-- The element is a valid, well-formed element of `L` over `T`. -/
def ValidElem (T : Types) (L : Lattice) (a : Abs) : Prop :=
  Abs.SourceWF L a ∧ (∀ name ∈ absTypeNames a, (lookupTypename T name).isSome)

/-- `⊑` is sound: `a ⊑ b` means every value `a` describes is described by `b`
(`Compiler/src/abstractlattice.jl:145-153`: the lattice order; on types it is `<:`). -/
def subSound : Prop :=
  ∀ (fuel n : Nat) (T : Types) (L : Lattice) (a b : Abs) (env : Env) (v : Val),
    StdLattice L → ValidElem T L a → ValidElem T L b → DomainWF T env [a, b] [v] →
    env.WF → ValWF v → sub fuel n T L a b = some true →
    concretizesIn T env a v → concretizesIn T env b v

/-- `⊑` is reflexive on valid elements: it never answers `a ⋢ a`
(`Compiler/src/abstractlattice.jl:144-150`, a partial order). -/
def subRefl : Prop :=
  ∀ (fuel n : Nat) (T : Types) (L : Lattice) (a : Abs),
    StdLattice L → ValidElem T L a → DomainWF T Env.default [a] [] →
    sub fuel n T L a a ≠ some false

/-- `⊑` is transitive on valid elements (`Compiler/src/abstractlattice.jl:144-150`). -/
def subTrans : Prop :=
  ∀ (fuel n : Nat) (T : Types) (L : Lattice) (a b c : Abs),
    StdLattice L → ValidElem T L a → ValidElem T L b → ValidElem T L c →
    DomainWF T Env.default [a, b, c] [] →
    sub fuel n T L a b = some true → sub fuel n T L b c = some true →
    sub fuel n T L a c ≠ some false

/-- `is_lattice_equal(a, b)` is `a ⊑ b && b ⊑ a` (`Compiler/src/abstractlattice.jl:171-181`):
antisymmetry identifies exactly the mutually ordered elements. -/
def isLatticeEqualIffMutual : Prop :=
  ∀ (fuel n : Nat) (T : Types) (L : Lattice) (a b : Abs) (r s s' : Bool),
    StdLattice L → ValidElem T L a → ValidElem T L b →
    DomainWF T Env.default [a, b] [] →
    isLatticeEqual fuel n T L a b = some r → sub fuel n T L a b = some s →
    sub fuel n T L b a = some s' → r = (s && s')

/-- Mutually ordered elements describe the same values (antisymmetry up to
concretization). -/
def subAntisymmSemantic : Prop :=
  ∀ (fuel n : Nat) (T : Types) (L : Lattice) (a b : Abs) (env : Env) (v : Val),
    StdLattice L → ValidElem T L a → ValidElem T L b → DomainWF T env [a, b] [v] →
    env.WF → ValWF v →
    sub fuel n T L a b = some true → sub fuel n T L b a = some true →
    (concretizesIn T env a v ↔ concretizesIn T env b v)

/-- `is_lattice_equal` is sound: equal elements describe the same runtime values
(`Compiler/src/abstractlattice.jl:171-177`). -/
def isLatticeEqualSound : Prop :=
  ∀ (fuel n : Nat) (T : Types) (L : Lattice) (a b : Abs) (env : Env) (v : Val),
    StdLattice L → ValidElem T L a → ValidElem T L b → DomainWF T env [a, b] [v] →
    env.WF → ValWF v → isLatticeEqual fuel n T L a b = some true →
    (concretizesIn T env a v ↔ concretizesIn T env b v)

/-- With enough fuel and budget, `⊑` answers on valid elements over a closed set of type
names. -/
def subAdequate : Prop :=
  ∀ (T : Types) (L : Lattice) (a b : Abs),
    TypesClosed T → StdLattice L → ValidElem T L a → ValidElem T L b →
    DomainWF T Env.default [a, b] [] → ∃ fuel n, (sub fuel n T L a b).isSome

/-- `tmerge` is an upper bound: every value either argument describes is described by the
join (`Compiler/src/abstractlattice.jl:116-124`: "a lattice join of elements `a` and `b`";
the docstring relaxes only least-ness). -/
def tmergeSound : Prop :=
  ∀ (fuel n : Nat) (T : Types) (F : FieldOps) (L : Lattice) (a b r : Abs) (env : Env)
    (v : Val),
    StdLattice L → FieldOps.Sound T F → env.WF → env.Typed T F → ValWF v →
    ValidElem T L a → ValidElem T L b → DomainWF T env [a, b] [v] →
    tmerge fuel n T F L a b = some r →
    (concretizesIn T env a v ∨ concretizesIn T env b v) → concretizesIn T env r v

/-- `tmeet` keeps every runtime value in both arguments
(`Compiler/src/abstractlattice.jl:98-107`: the meet, "dropping any results that will not
be inhabited at runtime"). -/
def tmeetSound : Prop :=
  ∀ (fuel n : Nat) (T : Types) (F : FieldOps) (L : Lattice) (a r : Abs) (t : Val)
    (env : Env) (v : Val),
    StdLattice L → FieldOps.Sound T F → env.WF → env.Typed T F → ValWF v →
    ValidElem T L a → DomainWF T env [a, .ty t] [v] →
    tmeet fuel n T F L a t = some r →
    concretizesIn T env a v → Mem T v t → concretizesIn T env r v

/-- `widenconst` over-approximates: `widenconst(x)` is a type containing every value `x`
describes (`Compiler/src/typelattice.jl:730-734`: "Widens extended lattice element `x` to
native `Type` representation"). -/
def widenconstSound : Prop :=
  ∀ (T : Types) (env : Env) (a : Abs) (v : Val),
    DomainWF T env [a] [v] → Abs.ShapeWF a →
    env.WF → ValWF v → concretizesIn T env a v → Mem T v (widenconst a)

/-- `Union{}` is a left identity of `tmerge` on the fallback lattices
(`Compiler/src/typelimits.jl:415,451,543,583,603`: every layer returns the other argument
when one is `Union{}`). -/
def tmergeBottomLeft : Prop :=
  ∀ (fuel n : Nat) (T : Types) (F : FieldOps) (L : Lattice) (b : Abs),
    (L = fallbackLattice ∨ L = fallbackIpoLattice) →
    tmerge (fuel + 8) n T F L absBottom b = some b

theorem tmergeBottomLeft_proven : tmergeBottomLeft := by
  intro fuel n T F L b hL
  rcases hL with rfl | rfl <;> cases b <;> rfl

/-- More fuel and budget never change a result of `⊑`. -/
def subFuelMono : Prop :=
  ∀ (fuel fuel' n n' : Nat) (T : Types) (L : Lattice) (a b : Abs) (r : Bool),
    fuel ≤ fuel' → n ≤ n' → sub fuel n T L a b = some r → sub fuel' n' T L a b = some r

/-- More fuel and budget never change a result of `tmerge`. -/
def tmergeFuelMono : Prop :=
  ∀ (fuel fuel' n n' : Nat) (T : Types) (F : FieldOps) (L : Lattice) (a b r : Abs),
    fuel ≤ fuel' → n ≤ n' → tmerge fuel n T F L a b = some r →
    tmerge fuel' n' T F L a b = some r

/-- More fuel and budget never change a result of `tmeet`. -/
def tmeetFuelMono : Prop :=
  ∀ (fuel fuel' n n' : Nat) (T : Types) (F : FieldOps) (L : Lattice) (a r : Abs) (t : Val),
    fuel ≤ fuel' → n ≤ n' → tmeet fuel n T F L a t = some r →
    tmeet fuel' n' T F L a t = some r

/-- A larger budget never changes an answer of the modelled `jl_isa`
(`src/subtype.c:4253-4309`), so `Mem` is the budget-independent membership. -/
def isaBudgetMono : Prop :=
  ∀ (m m' : Nat) (T : Types) (v t : Val) (r : Bool),
    m ≤ m' → isaRun m T v t = some r → isaRun m' T v t = some r

/-- A larger budget never changes an answer of the modelled `jl_subtype`
(`src/subtype.c:3892-3897`). -/
def subtypeBudgetMono : Prop :=
  ∀ (m m' : Nat) (T : Types) (a b : Val) (r : Bool),
    m ≤ m' → subtypeRun m T a b = some r → subtypeRun m' T a b = some r

private def freeTuple : Val :=
  .datatype tupleName [.typevar 0 "T" .bottom anyType]

private theorem freeTuple_obviousSubtype (k : Nat) :
    obviousSubtype (k + 2) ⟨[], []⟩ datatypeType (.typeeq freeTuple) (.typeeq freeTuple) =
      (pure (some false) : CM (Option Bool)) := by
  rw [obviousSubtype]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.range'_succ, List.forIn_cons]
  rfl

private theorem freeTuple_obviousSubtype_small :
    obviousSubtype 1 ⟨[], []⟩ datatypeType (.typeeq freeTuple) (.typeeq freeTuple) =
      (outOfBudget : CM (Option Bool)) := by
  rw [obviousSubtype]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.range'_zero, List.forIn_nil]
  rfl

private theorem freeTuple_subtypeEnv (n : Nat) :
    jlSubtypeEnv (n + 2) ⟨[], []⟩ datatypeType (.typeeq freeTuple) =
      if n = 0 then outOfBudget else pure false := by
  have hf : (datatypeType == Val.typeeq freeTuple) = false := rfl
  have ha : (Val.typeeq freeTuple == anyType || datatypeType == Val.bottom) = false := rfl
  have he : (typeOf datatypeType == typeOf (.typeeq freeTuple) &&
      ((Val.typeeq freeTuple).isUnionall || (Val.typeeq freeTuple).isUnion ||
        (Val.typeeq freeTuple).isSomeType)) = false := rfl
  have ht : (datatypeType.isTypeapp || (Val.typeeq freeTuple).isTypeapp) = false := rfl
  rw [jlSubtypeEnv]
  simp only [ha, hf, he, ht, Bool.false_eq_true, ↓reduceIte]
  cases n with
  | zero => rw [freeTuple_obviousSubtype_small]; rfl
  | succ n => rw [freeTuple_obviousSubtype]; rfl

private theorem freeTuple_isa (n : Nat) :
    jlIsa (n + 4) ⟨[], []⟩ freeTuple (.typeeq freeTuple) =
      if n = 0 then outOfBudget else pure false := by
  rw [jlIsa]
  have hsub : jlSubtype (n + 3) ⟨[], []⟩ datatypeType (.typeeq freeTuple) =
      if n = 0 then outOfBudget else pure false := freeTuple_subtypeEnv n
  simp only [show (Val.typeeq freeTuple == anyType || typeOf freeTuple == .typeeq freeTuple) =
      false from rfl, Val.isTypeapp, show freeTuple.isType = true from rfl,
    show (!freeTuple.hasFreeTypevars) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    isConcreteType, pure_bind]
  exact hsub

private theorem freeTuple_not_mem : ¬ Mem ⟨[], []⟩ freeTuple (widenconst (.const freeTuple)) := by
  rintro ⟨n, hn⟩
  rcases n with _ | _ | _ | _ | n
  · cases hn
  · cases hn
  · cases hn
  · cases hn
  · change runFresh ⟨[], []⟩ [freeTuple, .typeeq freeTuple]
      (jlIsa (n + 4) ⟨[], []⟩ freeTuple (.typeeq freeTuple)) = some true at hn
    rw [freeTuple_isa] at hn
    split at hn <;> cases hn

/-- Free variables in constant type objects are outside ordinary type-query semantics. -/
theorem widenconstSound_refuted : ¬ widenconstSound := by
  intro h
  let ids : RuntimeIds := ⟨fun _ => some ("T", .bottom, anyType), fun _ => none⟩
  have hd : DomainWF ⟨[], []⟩ Env.default [.const freeTuple] [freeTuple] :=
    ⟨ids, ⟨by simp, by simp⟩, by repeat' constructor, by repeat' constructor,
      ⟨trivial, trivial⟩, Env.default_idWF _⟩
  exact freeTuple_not_mem (h ⟨[], []⟩ Env.default (.const freeTuple) freeTuple
    hd trivial Env.default_wf trivial rfl)

/-- Boxed Bool values cannot inhabit `Union{}` at any budget. -/
private theorem bool_bits_not_bottom_mem (T : Types) (bits : Int) :
    ¬ Mem T (.bits boolType bits) .bottom := by
  rintro ⟨n, hn⟩
  rcases n with _ | _ | _ | _ | n
  · cases hn
  · cases hn
  · cases hn
  · cases hn
  · have hob : obviousSubtype (n + 1) T boolType .bottom .bottom =
        if n = 0 then outOfBudget else pure (some false) := by
      cases n <;> rw [obviousSubtype] <;>
        simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
          Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.range'_zero, List.range'_succ,
          List.forIn_nil, List.forIn_cons] <;> rfl
    have hc : jlSubtypeEnv (n + 2) T boolType .bottom =
        if n = 0 then outOfBudget else pure false := by
      rw [jlSubtypeEnv]
      have hf : (boolType == Val.bottom) = false := rfl
      simp only [hf, show (Val.bottom == anyType) = false from rfl, Bool.false_or,
        show (typeOf boolType == typeOf .bottom &&
          (Val.bottom.isUnionall || Val.bottom.isUnion || Val.bottom.isSomeType)) = false from rfl,
        show (boolType.isTypeapp || Val.bottom.isTypeapp) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, hob]
      by_cases hzero : n = 0 <;> simp only [hzero, ite_true, ite_false] <;> rfl
    have hi : jlIsa (n + 4) T (.bits boolType bits) .bottom =
        if n = 0 then outOfBudget else pure false := by
      rw [jlIsa]
      have hsub : jlSubtype (n + 3) T boolType .bottom =
          if n = 0 then outOfBudget else pure false := hc
      simp only [show (Val.bottom == anyType || typeOf (.bits boolType bits) == .bottom) =
          false from rfl, Val.isTypeapp, show (Val.bits boolType bits).isType = false from rfl,
        Bool.false_eq_true, ↓reduceIte, isConcreteType, pure_bind]
      exact hsub
    change runFresh T [.bits boolType bits, .bottom]
      (jlIsa (n + 4) T (.bits boolType bits) .bottom) =
      some true at hn
    rw [hi] at hn
    split at hn <;> cases hn

theorem bool_not_bottom_mem (T : Types) (b : Bool) : ¬ Mem T (boolVal b) .bottom := by
  cases b
  · exact bool_bits_not_bottom_mem T 0
  · exact bool_bits_not_bottom_mem T 1

/-- A test table that claims Bool has no instances, despite the boxed Bool carrier. -/
def emptyBoolLayout : Types :=
  ⟨[⟨"Core.Bool", false, false, boolType, some anyType⟩], [⟨boolType, true, false, false⟩]⟩

theorem emptyBoolLayout_idWF (ids : RuntimeIds) : Types.IdWF ids emptyBoolLayout := by
  constructor
  · intro tn ht
    simp [emptyBoolLayout] at ht
    subst tn
    exact ⟨trivial, trivial⟩
  · intro layout hl
    simp [emptyBoolLayout] at hl
    subst layout
    trivial

/-- A contradictory layout can make the meet discard actual boxed Bool values. -/
theorem tmeetSound_refuted : ¬ tmeetSound := by
  intro h
  let F : FieldOps := ⟨fun _ _ _ => none, fun _ _ => none, fun _ => none,
    fun _ => none, fun _ _ => none⟩
  have hf : F.Sound emptyBoolLayout := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> contradiction
  have he : Env.default.Typed emptyBoolLayout F := by
    constructor <;> intros <;> contradiction
  have hv : ValidElem emptyBoolLayout .jlType absBool := by
    refine ⟨⟨rfl, rfl, trivial⟩, ?_⟩
    intro name hn
    change name ∈ ["Core.Bool"] at hn
    simp only [List.mem_singleton] at hn
    subst name
    rfl
  let ids : RuntimeIds := ⟨fun _ => none, fun _ => none⟩
  have hd : DomainWF emptyBoolLayout Env.default [absBool, absBool] [boolVal true] :=
    ⟨ids, emptyBoolLayout_idWF ids, by repeat' constructor, by repeat' constructor,
      ⟨trivial, trivial⟩, Env.default_idWF ids⟩
  exact bool_not_bottom_mem _ _
    (h 1 8 emptyBoolLayout F .jlType absBool absBottom boolType Env.default (boolVal true)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) hf Env.default_wf he
      trivial hv hd rfl ⟨1, rfl⟩ ⟨1, rfl⟩)

section ConditionalCounterexamples

private def conditionalTypes : Types :=
  ⟨[{ name := "Core.Any", abstract := true, mutable := false,
      wrapper := anyType, super := none },
    { name := "Core.Bool", abstract := false, mutable := false,
      wrapper := boolType, super := some anyType }], []⟩

private def conditionalWitness (isdef : Bool) : Abs :=
  .conditional 1 1 absAny absBottom isdef

private theorem conditional_valid (isdef : Bool) :
    ValidElem conditionalTypes baseInferenceLattice (conditionalWitness isdef) := by
  refine ⟨⟨rfl, rfl, trivial, trivial⟩, ?_⟩
  intro name hn
  change name ∈ ["Core.Any"] at hn
  simp only [List.mem_singleton] at hn
  subst name
  rfl

private theorem conditional_const_valid :
    ValidElem conditionalTypes baseInferenceLattice (absConstBool true) := by
  refine ⟨⟨rfl, rfl, trivial⟩, ?_⟩
  intro name hn
  change name ∈ ["Core.Bool"] at hn
  simp only [List.mem_singleton] at hn
  subst name
  rfl

private theorem conditional_domain (as : List Abs) (vs : List Val)
    (ha : Abs.IdWFList ⟨fun _ => none, fun _ => none⟩ as)
    (hv : Val.IdWFList ⟨fun _ => none, fun _ => none⟩ vs) (hvalues : ValWFList vs) :
    DomainWF conditionalTypes Env.default as vs := by
  refine ⟨⟨fun _ => none, fun _ => none⟩, ⟨?_, ?_⟩, ha, hv, hvalues, Env.default_idWF _⟩
  · intro tn ht
    change tn ∈ conditionalTypes.names at ht
    simp [conditionalTypes] at ht
    rcases ht with rfl | rfl <;> exact ⟨trivial, trivial⟩
  · simp [conditionalTypes]

private theorem conditional_lattice : StdLattice baseInferenceLattice :=
  Or.inr (Or.inr (Or.inl rfl))

private theorem conditional_const_mem :
    concretizesIn conditionalTypes Env.default (absConstBool true) (boolVal true) := by
  rfl

private theorem conditional_isdef_no_mem :
    ¬ concretizesIn conditionalTypes Env.default (conditionalWitness true) (boolVal true) := by
  simp [concretizesIn, conditionalWitness, boolVal, boolType, valAsBool, Env.default]

/-- A constant contains no evidence that the slot in a conditional is defined. -/
theorem subSound_refuted : ¬ subSound := by
  intro h
  exact conditional_isdef_no_mem
    (h 16 8 conditionalTypes baseInferenceLattice (absConstBool true) (conditionalWitness true)
      Env.default (boolVal true) conditional_lattice conditional_const_valid (conditional_valid true)
      (conditional_domain _ _ (by repeat' constructor) (by repeat' constructor) ⟨trivial, trivial⟩)
      Env.default_wf trivial (by decide) conditional_const_mem)

/-- Comparing through a constant drops the definedness test used between conditionals. -/
theorem subTrans_refuted : ¬ subTrans := by
  intro h
  exact h 16 8 conditionalTypes baseInferenceLattice (conditionalWitness false)
    (absConstBool true) (conditionalWitness true) conditional_lattice
    (conditional_valid false) conditional_const_valid (conditional_valid true)
    (conditional_domain _ _ (by repeat' constructor) trivial trivial)
    (by decide) (by decide) (by decide)

/-- The transitivity law at reasonable fuel and C-model budgets. -/
def subTransReasonable : Prop :=
  ∀ (fuel n : Nat) (T : Types) (L : Lattice) (a b c : Abs),
    fuel ≤ 2 ^ 31 → n ≤ 2 ^ 31 →
    StdLattice L → ValidElem T L a → ValidElem T L b → ValidElem T L c →
    DomainWF T Env.default [a, b, c] [] →
    sub fuel n T L a b = some true → sub fuel n T L b c = some true →
    sub fuel n T L a c ≠ some false

theorem subTransReasonable_weaken : subTrans → subTransReasonable := by
  intro h fuel n T L a b c _ _
  exact h fuel n T L a b c

theorem subTransReasonable_refuted : ¬ subTransReasonable := by
  intro h
  exact h 16 8 conditionalTypes baseInferenceLattice (conditionalWitness false)
    (absConstBool true) (conditionalWitness true) (by decide) (by decide) conditional_lattice
    (conditional_valid false) conditional_const_valid (conditional_valid true)
    (conditional_domain _ _ (by repeat' constructor) trivial trivial)
    (by decide) (by decide) (by decide)

theorem subAntisymmSemantic_refuted : ¬ subAntisymmSemantic := by
  intro h
  exact conditional_isdef_no_mem
    ((h 16 8 conditionalTypes baseInferenceLattice (absConstBool true) (conditionalWitness true)
      Env.default (boolVal true) conditional_lattice conditional_const_valid (conditional_valid true)
      (conditional_domain _ _ (by repeat' constructor) (by repeat' constructor) ⟨trivial, trivial⟩)
      Env.default_wf trivial (by decide) (by decide)).mp conditional_const_mem)

theorem isLatticeEqualSound_refuted : ¬ isLatticeEqualSound := by
  intro h
  exact conditional_isdef_no_mem
    ((h 16 8 conditionalTypes baseInferenceLattice (absConstBool true) (conditionalWitness true)
      Env.default (boolVal true) conditional_lattice conditional_const_valid (conditional_valid true)
      (conditional_domain _ _ (by repeat' constructor) (by repeat' constructor) ⟨trivial, trivial⟩)
      Env.default_wf trivial (by decide)).mp conditional_const_mem)

/-- The limited-accuracy join can select a conditional using the compiler order
even when its slot is undefined in the independent concretization. -/
theorem tmergeSound_refuted : ¬ tmergeSound := by
  intro h
  let a := Abs.limited (absConstBool true) [1]
  let b := conditionalWitness true
  let F : FieldOps := ⟨fun _ _ _ => none, fun _ _ => none, fun _ => none,
    fun _ => none, fun _ _ => none⟩
  have hf : F.Sound conditionalTypes := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> contradiction
  have he : Env.default.Typed conditionalTypes F := by
    constructor <;> intros <;> contradiction
  have ha : ValidElem conditionalTypes fallbackLattice a :=
    ⟨⟨rfl, rfl, trivial⟩, conditional_const_valid.2⟩
  have hb : ValidElem conditionalTypes fallbackLattice b := conditional_valid true
  exact conditional_isdef_no_mem
    (h 32 8 conditionalTypes F fallbackLattice a b b Env.default (boolVal true)
      (Or.inl rfl) hf Env.default_wf he trivial ha hb
      (conditional_domain _ _ (by repeat' constructor) (by repeat' constructor) ⟨trivial, trivial⟩)
      rfl (Or.inl conditional_const_mem))

private def adequateTypes : Types :=
  ⟨["Core.Any", "Core.Bool", "Core.Task", "Core.TypeVar", "Core.Tuple"].map
    (fun name => ⟨name, false, false, .datatype name [], none⟩), []⟩

/-- The constant-versus-partial comparison needs a field count for mutable values. -/
theorem subAdequate_refuted : ¬ subAdequate := by
  intro h
  let a : Abs := .const (.mutableRef taskType 0)
  let b : Abs := .partialStruct taskType [] []
  have hc : TypesClosed adequateTypes := by
    intro name hn
    simp [adequateTypes, Val.typeNames, Val.typeNamesList, Val.typeNamesOpt] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have nameWF : ∀ name ∈ absTypeNames a, (lookupTypename adequateTypes name).isSome := by
    intro name hn
    change name ∈ ["Core.Task"] at hn
    simp only [List.mem_singleton] at hn
    subst name
    rfl
  have ha : ValidElem adequateTypes simpleInferenceLattice a :=
    ⟨⟨rfl, rfl, trivial⟩, nameWF⟩
  have hb : ValidElem adequateTypes simpleInferenceLattice b := by
    refine ⟨⟨rfl, rfl, ?_⟩, nameWF⟩
    exact ⟨⟨rfl, by intro i f hi; simp at hi⟩, trivial⟩
  let ids : RuntimeIds := ⟨fun _ => none, fun _ => some taskType⟩
  have hd : DomainWF adequateTypes Env.default [a, b] [] := by
    refine ⟨ids, ⟨?_, by simp [adequateTypes]⟩, ?_, trivial, trivial, Env.default_idWF _⟩
    · intro tn ht
      simp [adequateTypes] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> exact ⟨trivial, trivial⟩
    · repeat' constructor
  obtain ⟨fuel, n, hanswer⟩ := h adequateTypes simpleInferenceLattice a b
    hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) ha hb hd
  cases fuel with
  | zero => cases hanswer
  | succ fuel => cases fuel <;> cases hanswer

end ConditionalCounterexamples

section SubRefl

mutual
private theorem valBeqAux (v : Val) : Val.beq v v = true := by
  cases v with
  | datatype name params => simp [Val.beq, valListBeqAux params]
  | union a b => simp [Val.beq, valBeqAux a, valBeqAux b]
  | intersect a b => simp [Val.beq, valBeqAux a, valBeqAux b]
  | typeeq t => exact valBeqAux t
  | typeegal t => exact valBeqAux t
  | unionall id name lo hi body => simp [Val.beq, valBeqAux body]
  | typevar id name lo hi => simp [Val.beq]
  | vararg t n => simp [Val.beq, valOptBeqAux t, valOptBeqAux n]
  | bottom => rfl
  | typeapp a b => simp [Val.beq, valBeqAux a, valBeqAux b]
  | long n => simp [Val.beq]
  | symbol name => simp [Val.beq]
  | bits ty n => simp [Val.beq, valBeqAux ty]
  | imm ty fields => simp [Val.beq, valBeqAux ty, valListBeqAux fields]
  | mutableRef ty addr => simp [Val.beq]
  | module name => simp [Val.beq]
termination_by sizeOf v

private theorem valListBeqAux (values : List Val) : Val.beqList values values = true := by
  cases values with
  | nil => rfl
  | cons first rest => simp [Val.beqList, valBeqAux first, valListBeqAux rest]
termination_by sizeOf values

private theorem valOptBeqAux (value : Option Val) : Val.beqOpt value value = true := by
  cases value with
  | none => rfl
  | some v => exact valBeqAux v
termination_by sizeOf value
end

private theorem valBeqSelf (v : Val) : (v == v) = true := valBeqAux v

private theorem idSetSubset_self (xs : List Nat) : idSetSubset xs xs = true :=
  List.all_eq_true.mpr fun _ hx => List.elem_eq_true_of_mem hx

private theorem nf_cases {r : Option Bool} (h : r ≠ some false) :
    r = none ∨ r = some true := by
  cases r with
  | none => exact Or.inl rfl
  | some b =>
    cases b with
    | false => exact (h rfl).elim
    | true => exact Or.inr rfl

/-- `jl_subtype(t, t)` takes the exact-equality fast path before any recursion, so it
either runs out of budget or answers `true`. -/
private theorem subtypeRun_self (n : Nat) (T : Types) (t : Val) :
    subtypeRun n T t t ≠ some false := by
  have hbeq : (t == t) = true := valBeqSelf t
  cases n with
  | zero =>
    have h : subtypeRun 0 T t t = none := rfl
    simp [h]
  | succ m =>
    cases m with
    | zero =>
      have h : subtypeRun 1 T t t = none := rfl
      simp [h]
    | succ k =>
      have hEnv : jlSubtypeEnv (k + 1) T t t = (pure true : CM Bool) := by
        rw [jlSubtypeEnv]
        simp [hbeq]
      have hs : jlSubtype (k + 2) T t t = (pure true : CM Bool) := by
        rw [jlSubtype]
        exact hEnv
      have h : subtypeRun (k + 2) T t t = some true := by
        unfold subtypeRun
        rw [hs]
        rfl
      simp [h]

/-- A list traversal whose body never leaves the initial state except by failing never
answers `some false` after the continuation. -/
private theorem forIn_option_nf {α β : Type} (l : List α) (init : β)
    (F : α → β → Option (ForInStep β)) (K : β → Option Bool)
    (hF : ∀ a, F a init = none ∨ F a init = some (ForInStep.yield init))
    (hK : K init ≠ some false) :
    (forIn l init F >>= K) ≠ some false := by
  induction l with
  | nil => simpa using hK
  | cons a as ih =>
    rcases hF a with h | h
    · simp [h]
    · simpa [h] using ih

private theorem issubconditional_cond_self (n : Nat) (T : Types) (k : Nat)
    (IH : ∀ m, m < k → ∀ (L : Lattice) (a : Abs), sub m n T L a a ≠ some false)
    (L : Lattice) (cd : Bool) (s d : Nat) (tt ee : Abs) (ai : Bool) :
    issubconditional k n T L cd (.conditional s d tt ee ai) (.conditional s d tt ee ai)
      ≠ some false := by
  cases k with
  | zero => simp [issubconditional]
  | succ i =>
    have IHi := IH i (Nat.lt_succ_self i)
    rcases nf_cases (IHi L tt) with h1 | h1 <;> rcases nf_cases (IHi L ee) with h2 | h2 <;>
      cases cd <;> cases ai <;>
      simp [issubconditional, isSameConditionals, h1, h2]

private theorem issubconditional_icond_self (n : Nat) (T : Types) (k : Nat)
    (IH : ∀ m, m < k → ∀ (L : Lattice) (a : Abs), sub m n T L a a ≠ some false)
    (L : Lattice) (cd : Bool) (s : Nat) (tt ee : Abs) :
    issubconditional k n T L cd (.interConditional s tt ee) (.interConditional s tt ee)
      ≠ some false := by
  cases k with
  | zero => simp [issubconditional]
  | succ i =>
    have IHi := IH i (Nat.lt_succ_self i)
    rcases nf_cases (IHi L tt) with h1 | h1 <;> rcases nf_cases (IHi L ee) with h2 | h2 <;>
      simp [issubconditional, isSameConditionals, h1, h2]

private theorem issubalias_must_self (n : Nat) (T : Types) (k : Nat)
    (IH : ∀ m, m < k → ∀ (L : Lattice) (a : Abs), sub m n T L a a ≠ some false)
    (s d f : Nat) (vt ft : Abs) :
    issubalias k n T (.mustAlias s d f vt ft) (.mustAlias s d f vt ft) ≠ some false := by
  cases k with
  | zero => simp [issubalias]
  | succ i =>
    have IHi := IH i (Nat.lt_succ_self i)
    rcases nf_cases (IHi fallbackLattice vt) with h1 | h1 <;>
      simp [issubalias, isSameAlias, h1, IHi]

private theorem issubalias_inter_self (n : Nat) (T : Types) (k : Nat)
    (IH : ∀ m, m < k → ∀ (L : Lattice) (a : Abs), sub m n T L a a ≠ some false)
    (s f : Nat) (vt ft : Abs) :
    issubalias k n T (.interMustAlias s f vt ft) (.interMustAlias s f vt ft) ≠ some false := by
  cases k with
  | zero => simp [issubalias]
  | succ i =>
    have IHi := IH i (Nat.lt_succ_self i)
    rcases nf_cases (IHi fallbackLattice vt) with h1 | h1 <;>
      simp [issubalias, isSameAlias, h1, IHi]

private theorem subCond_self (n : Nat) (T : Types) (k : Nat)
    (IH : ∀ m, m < k → ∀ (L : Lattice) (a : Abs), sub m n T L a a ≠ some false)
    (self p : Lattice) (isLocal : Bool) (a : Abs) :
    subCond k n T self p isLocal a a ≠ some false := by
  cases k with
  | zero => simp [subCond]
  | succ i =>
    have IHi := IH i (Nat.lt_succ_self i)
    have IH' : ∀ m, m < i → ∀ (L : Lattice) (a : Abs), sub m n T L a a ≠ some false :=
      fun m hm => IH m (Nat.lt_succ_of_lt hm)
    by_cases h1 : (a == absAny) = true
    · simp [subCond, h1]
    by_cases h3 : (a == absBottom) = true
    · simp [subCond, h1, h3]
    cases a with
    | conditional s d tt ee ai =>
      cases isLocal with
      | true =>
        have h := issubconditional_cond_self n T i IH' self true s d tt ee ai
        simp [subCond, h1, h3, h]
      | false => simp [subCond, h1, h3, IHi]
    | interConditional s tt ee =>
      cases isLocal with
      | true => simp [subCond, h1, h3, IHi]
      | false =>
        have h := issubconditional_icond_self n T i IH' self false s tt ee
        simp [subCond, h1, h3, h]
    | _ => simp [subCond, h1, h3, IHi]

private theorem subAlias_self (n : Nat) (T : Types) (k : Nat)
    (IH : ∀ m, m < k → ∀ (L : Lattice) (a : Abs), sub m n T L a a ≠ some false)
    (p : Lattice) (isLocal : Bool) (a : Abs) :
    subAlias k n T p isLocal a a ≠ some false := by
  cases k with
  | zero => simp [subAlias]
  | succ i =>
    have IHi := IH i (Nat.lt_succ_self i)
    have IH' : ∀ m, m < i → ∀ (L : Lattice) (a : Abs), sub m n T L a a ≠ some false :=
      fun m hm => IH m (Nat.lt_succ_of_lt hm)
    cases a with
    | mustAlias s d f vt ft =>
      cases isLocal with
      | true =>
        have h := issubalias_must_self n T i IH' s d f vt ft
        simp [subAlias, h]
      | false => simp [subAlias, IHi]
    | interMustAlias s f vt ft =>
      cases isLocal with
      | true => simp [subAlias, IHi]
      | false =>
        have h := issubalias_inter_self n T i IH' s f vt ft
        simp [subAlias, h]
    | _ => simp [subAlias, IHi]

private theorem subConsts_self (n : Nat) (T : Types) (k : Nat)
    (IH : ∀ m, m < k → ∀ (L : Lattice) (a : Abs), sub m n T L a a ≠ some false)
    (p : Lattice) (a : Abs) : subConsts k n T p a a ≠ some false := by
  cases k with
  | zero => simp [subConsts]
  | succ i =>
    have IHi := IH i (Nat.lt_succ_self i)
    cases a with
    | const av =>
      have hv : (av == av) = true := valBeqSelf av
      simp [subConsts, hv]
    | partialTypeVar tv lb ub =>
      have htv : (tv == tv) = true := valBeqSelf tv
      have hv : (Abs.partialTypeVar tv lb ub == Abs.partialTypeVar tv lb ub) = true := by
        show Abs.beq _ _ = true
        simp [Abs.beq, htv]
      simp [subConsts, hv]
    | _ => simp [subConsts, IHi]

/-- The `PartialStruct`/`PartialStruct` field loop (`Compiler/src/typelattice.jl:462-486`)
never leaves its initial state, except by failing, when both sides are the same element. -/
private theorem subPartials_ps_self (n : Nat) (T : Types) (i : Nat)
    (IHi : ∀ (L : Lattice) (a : Abs), sub i n T L a a ≠ some false)
    (self p : Lattice) (aty : Val) (au : List (Option Bool)) (af : List Abs) :
    subPartials (i + 1) n T self p (.partialStruct aty au af) (.partialStruct aty au af)
      ≠ some false := by
  rcases nf_cases (subtypeRun_self n T aty) with h | h
  · simp [subPartials, h]
  · simp only [subPartials, h, Option.bind_eq_bind, Option.bind_some, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
    refine forIn_option_nf _ _ _ _ ?_ ?_
    · intro j
      rcases hu : au[j]? with _ | ui
      · simp
      · rcases hf : af[j]? with _ | fi
        · simp
        · rcases nf_cases (IHi self fi) with hs | hs <;>
            by_cases hl : j + 1 = af.length <;>
            cases hv : isvarargAbs fi <;>
            simp [hs, hl, hv]
    · decide

private theorem subPartials_self (n : Nat) (T : Types) (k : Nat)
    (IH : ∀ m, m < k → ∀ (L : Lattice) (a : Abs), sub m n T L a a ≠ some false)
    (self p : Lattice) (a : Abs) : subPartials k n T self p a a ≠ some false := by
  cases k with
  | zero => simp [subPartials]
  | succ i =>
    have IHi := IH i (Nat.lt_succ_self i)
    cases a with
    | partialStruct aty au af => exact subPartials_ps_self n T i IHi self p aty au af
    | partialOpaque aty ae ap as_ =>
      rcases nf_cases (subtypeRun_self n T aty) with h | h <;>
        simp [subPartials, h, IHi]
    | partialTask af => simp [subPartials, IHi]
    | _ => simp [subPartials, IHi]

private theorem sub_inference_self (n : Nat) (T : Types) (i : Nat)
    (IHi : ∀ (L : Lattice) (a : Abs), sub i n T L a a ≠ some false)
    (p : Lattice) (a : Abs) : sub (i + 1) n T (.inference p) a a ≠ some false := by
  by_cases hl : ∃ t c, a = Abs.limited t c
  · obtain ⟨t, c, rfl⟩ := hl
    have hs := idSetSubset_self c
    rcases nf_cases (IHi p t) with h | h <;> simp [sub, ignorelimited, h, hs]
  · have hl' : ∀ t c, a ≠ Abs.limited t c := fun t c h => hl ⟨t, c, h⟩
    have e : ignorelimited a = a := by
      cases a with
      | limited t c => exact (hl' t c rfl).elim
      | _ => rfl
    rcases nf_cases (IHi p a) with h | h
    · simp [sub, e, h]
    · cases a with
      | limited t c => exact (hl' t c rfl).elim
      | _ => simp [sub, e, h]

/-- Reflexivity of `⊑` holds on every element and every lattice stack: with `a = b` every
branch of the mirrored order either recurses on the same pair, answers `true`, or calls
`jl_subtype(t, t)`, which answers `true` before recursing. -/
private theorem sub_self_ne_false (n : Nat) (T : Types) :
    ∀ (k : Nat) (L : Lattice) (a : Abs), sub k n T L a a ≠ some false := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro L a
    cases k with
    | zero => simp [sub]
    | succ i =>
      have IHi := ih i (Nat.lt_succ_self i)
      have IH' : ∀ m, m < i → ∀ (L : Lattice) (a : Abs), sub m n T L a a ≠ some false :=
        fun m hm => ih m (Nat.lt_succ_of_lt hm)
      cases L with
      | jlType =>
        cases a with
        | ty t => simp [sub, subtypeRun_self n T t]
        | _ => simp [sub]
      | consts p =>
        first
          | exact subConsts_self n T i IH' p a
          | (simp only [sub]; exact subConsts_self n T i IH' p a)
      | partials p =>
        first
          | exact subPartials_self n T i IH' (.partials p) p a
          | (simp only [sub]; exact subPartials_self n T i IH' (.partials p) p a)
      | conditionals p =>
        first
          | exact subCond_self n T i IH' (.conditionals p) p true a
          | (simp only [sub]; exact subCond_self n T i IH' (.conditionals p) p true a)
      | interConditionals p =>
        first
          | exact subCond_self n T i IH' (.interConditionals p) p false a
          | (simp only [sub]; exact subCond_self n T i IH' (.interConditionals p) p false a)
      | mustAliases p =>
        first
          | exact subAlias_self n T i IH' p true a
          | (simp only [sub]; exact subAlias_self n T i IH' p true a)
      | interMustAliases p =>
        first
          | exact subAlias_self n T i IH' p false a
          | (simp only [sub]; exact subAlias_self n T i IH' p false a)
      | inference p => exact sub_inference_self n T i IHi p a

theorem subRefl_proven : subRefl := fun fuel n T L a _ _ _ => sub_self_ne_false n T fuel L a

/-- The reflexivity law at reasonable fuel and C-model budgets. -/
def subReflReasonable : Prop :=
  ∀ (fuel n : Nat) (T : Types) (L : Lattice) (a : Abs),
    fuel ≤ 2 ^ 31 → n ≤ 2 ^ 31 →
    StdLattice L → ValidElem T L a → DomainWF T Env.default [a] [] →
    sub fuel n T L a a ≠ some false

theorem subReflReasonable_weaken : subRefl → subReflReasonable := by
  intro h fuel n T L a _ _
  exact h fuel n T L a

theorem subReflReasonable_proven : subReflReasonable :=
  subReflReasonable_weaken subRefl_proven

end SubRefl

private def fuelSource : String := "invariant: fuel and budget model Julia's stack depth only"

def latticeEntries : List JuliaLean.Registry.Entry := [
  { id := "compiler-lattice-sub-sound"
    juliaFile := "Compiler/src/typelattice.jl"
    juliaFns := ["⊑(::InferenceLattice, a, b)", "⊑(::AnyConditionalsLattice, a, b)",
      "⊑(::AnyMustAliasesLattice, a, b)", "⊑(::PartialsLattice, a, b)",
      "⊑(::ConstsLattice, a, b)", "⊑(::JLTypeLattice, a, b)"]
    statement := "On every standard lattice, if a ⊑ b then every runtime value described by a in a well-formed state is described by b."
    source := "Compiler/src/abstractlattice.jl:145-153; Compiler/src/typelattice.jl:401-567"
    status := .todo
    prop := ``subSound
    notes := "DomainWF ties exact variable names/bounds and mutable-address types across metadata, operands, values and reachable fields; ValidElem includes the parent-tuple Vararg invariant. Exact Union/UnionAll allocation identity is absent from Val, and Val.beq differs from full runtime egal on coherent alpha-equivalent types (coherent_alpha_equality_gap); no faithful === characterization is claimed." },
  { id := "compiler-lattice-sub-refl"
    juliaFile := "Compiler/src/typelattice.jl"
    juliaFns := ["⊑"]
    statement := "On every standard lattice, ⊑ never answers false on (a, a) for a valid, well-formed element a."
    source := "Compiler/src/abstractlattice.jl:144-150 (⊑ is the lattice partial order)"
    status := .proven
    prop := ``subRefl
    thm := some ``subRefl_proven
    rprop := some ``subReflReasonable
    rweaken := some ``subReflReasonable_weaken
    rstatus := .proven
    rthm := some ``subReflReasonable_proven },
  { id := "compiler-lattice-sub-trans"
    juliaFile := "Compiler/src/typelattice.jl"
    juliaFns := ["⊑"]
    statement := "On every standard lattice and valid elements, a ⊑ b and b ⊑ c imply that a ⊑ c never answers false."
    source := "Compiler/src/abstractlattice.jl:144-150 (⊑ is the lattice partial order)"
    status := .todo
    prop := ``subTrans },
  { id := "compiler-lattice-is-lattice-equal-mutual"
    juliaFile := "Compiler/src/typelattice.jl"
    juliaFns := ["is_lattice_equal"]
    statement := "On every standard lattice and valid elements, is_lattice_equal(a, b) agrees with a ⊑ b && b ⊑ a whenever all three answer."
    source := "Compiler/src/abstractlattice.jl:171-181 (is_lattice_equal docstring)"
    status := .todo
    prop := ``isLatticeEqualIffMutual },
  { id := "compiler-lattice-sub-antisymm-semantic"
    juliaFile := "Compiler/src/typelattice.jl"
    juliaFns := ["⊑"]
    statement := "On every standard lattice, mutually ordered elements describe the same runtime values."
    source := "Compiler/src/abstractlattice.jl:144-150 (⊑ is the lattice partial order)"
    status := .todo
    prop := ``subAntisymmSemantic },
  { id := "compiler-lattice-is-lattice-equal-sound"
    juliaFile := "Compiler/src/typelattice.jl"
    juliaFns := ["is_lattice_equal"]
    statement := "On every standard lattice, lattice-equal elements describe the same runtime values."
    source := "Compiler/src/abstractlattice.jl:171-181; Compiler/src/typelattice.jl:569-639"
    status := .todo
    prop := ``isLatticeEqualSound },
  { id := "compiler-lattice-sub-adequate"
    juliaFile := "Compiler/src/typelattice.jl"
    juliaFns := ["⊑"]
    statement := "With enough fuel and budget, ⊑ answers on valid elements of a standard lattice over a closed set of type names."
    source := "invariant: ⊑ terminates on well-formed elements"
    status := .todo
    prop := ``subAdequate },
  { id := "compiler-lattice-tmerge-sound"
    juliaFile := "Compiler/src/typelimits.jl"
    juliaFns := ["tmerge", "tmerge_limited", "tmerge_partial_struct", "tmerge_fast_path",
      "tmerge_types_slow", "tuplemerge", "issimplertype"]
    statement := "On every standard lattice, with sound field operations and a typed state, the tmerge result describes every runtime value either argument describes."
    source := "Compiler/src/abstractlattice.jl:116-124 (tmerge docstring)"
    status := .todo
    prop := ``tmergeSound
    notes := "The limited-accuracy join can choose a Conditional over Const(true) by lattice order even when the tracked slot is undefined in the runtime view." },
  { id := "compiler-lattice-tmeet-sound"
    juliaFile := "Compiler/src/typelattice.jl"
    juliaFns := ["tmeet"]
    statement := "On every standard lattice, with sound field operations and a typed state, a runtime value described by v and of type t is described by tmeet(v, t)."
    source := "Compiler/src/abstractlattice.jl:98-114 (tmeet docstring); Compiler/src/typelattice.jl:644-727"
    status := .todo
    prop := ``tmeetSound
    notes := "The layout table can mark Bool as having no concrete subtype despite the presence of a boxed Bool value." },
  { id := "compiler-lattice-widenconst-sound"
    juliaFile := "Compiler/src/typelattice.jl"
    juliaFns := ["widenconst"]
    statement := "widenconst(x) contains every runtime value that x describes."
    source := "Compiler/src/typelattice.jl:730-749 (widenconst docstring)"
    status := .todo
    prop := ``widenconstSound },
  { id := "compiler-lattice-tmerge-bottom-left"
    juliaFile := "Compiler/src/typelimits.jl"
    juliaFns := ["tmerge(::InferenceLattice, ...)", "tmerge(::AnyMustAliasesLattice, ...)",
      "tmerge(::ConditionalsLattice, ...)", "tmerge(::InterConditionalsLattice, ...)",
      "tmerge_fast_path", "tmerge_limited"]
    statement := "On both fallback lattices, tmerge(Union{}, b) returns b for every element b."
    source := "invariant: Union{} is the lattice bottom; Compiler/src/typelimits.jl:415,451,543,583,591-603"
    status := .proven
    prop := ``tmergeBottomLeft
    thm := some ``tmergeBottomLeft_proven
    notes := "RESTATING: Unfolding the source branch proves this identity; retained as a smoke check, not a semantic soundness result. The fuel bound 8 is the depth of the layer stack." },
  { id := "compiler-lattice-sub-fuel-mono"
    juliaFile := "Compiler/src/typelattice.jl"
    juliaFns := ["⊑"]
    statement := "More fuel and C-model budget never change a computed ⊑ answer."
    source := fuelSource
    status := .todo
    prop := ``subFuelMono },
  { id := "compiler-lattice-tmerge-fuel-mono"
    juliaFile := "Compiler/src/typelimits.jl"
    juliaFns := ["tmerge"]
    statement := "More fuel and C-model budget never change a computed tmerge result."
    source := fuelSource
    status := .todo
    prop := ``tmergeFuelMono },
  { id := "compiler-lattice-tmeet-fuel-mono"
    juliaFile := "Compiler/src/typelattice.jl"
    juliaFns := ["tmeet"]
    statement := "More fuel and C-model budget never change a computed tmeet result."
    source := fuelSource
    status := .todo
    prop := ``tmeetFuelMono },
  { id := "compiler-lattice-isa-budget-mono"
    juliaFile := "src/subtype.c"
    juliaFns := ["jl_isa"]
    statement := "A larger recursion budget never changes an answer of the modelled jl_isa."
    source := fuelSource
    status := .todo
    prop := ``isaBudgetMono },
  { id := "compiler-lattice-subtype-budget-mono"
    juliaFile := "src/subtype.c"
    juliaFns := ["jl_subtype"]
    statement := "A larger recursion budget never changes an answer of the modelled jl_subtype."
    source := fuelSource
    status := .todo
    prop := ``subtypeBudgetMono }
]

end JuliaLean.CompilerChecks.LatticeProperties
