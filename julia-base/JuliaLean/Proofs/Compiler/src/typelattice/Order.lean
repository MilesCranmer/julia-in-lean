import JuliaLean.Proofs.Compiler.src.typelattice.Common

/-!
Properties of the layered `⊑` of `Compiler/src/typelattice.jl:401-567`.
-/

namespace JuliaLean.Proofs.Compiler.src.typelattice

open JuliaLean.Compiler JuliaLean.C JuliaLean.Proofs.Compiler.Lattice

/-! ## Transitivity -/

/-- `⊑(𝕃, ·, ·)` is transitive: `a ⊑ b` and `b ⊑ c` imply `a ⊑ c`. Inference relies on this
when it compares a new state with an old one that was itself merged from earlier states
(`⊑` is "the lattice ordering (i.e. less-than-or-equal)", docstring at
`Compiler/src/abstractlattice.jl:144-150`). -/
def SqsubTransitive (L : Lattice) : Prop :=
  ∀ n₁ n₂ n₃ E a b c s₁ s₁' s₂ s₂',
    (sqsub n₁ E L a b).run s₁ = .ok (true, s₁') →
    (sqsub n₂ E L b c).run s₂ = .ok (true, s₂') →
    Returns (sqsub n₃ E L a c) (· = true)

/-- Transitivity on `typeinf_lattice(NativeInterpreter())`. -/
def SqsubTransitiveTypeinf : Prop := SqsubTransitive typeinfLattice

/-- `Conditional(slot, 0, Any, Union{})`. -/
def condAnyBot (slot : Int) : LElt := .conditional slot 0 (.ty anyType) (.ty .bottom) false

/-- Counterexample: `Conditional(1, 0, Any, Union{}) ⊑ Const(true)` and
`Const(true) ⊑ Conditional(2, 0, Any, Union{})`, but the two conditionals are incomparable: the
`Const(Bool)` cases of `⊑(::AnyConditionalsLattice, ...)`
(`Compiler/src/typelattice.jl:427-440`) ignore the slot, and `issubconditional` compares it. The
counterexample found at f755f49a9e41 (`Const(true) ⋢ Conditional(1, 0, Any, Int)`) is fixed. -/
theorem sqsubTransitiveTypeinf_refuted : ¬ SqsubTransitiveTypeinf := by
  intro h
  have h₃ := h 20 20 20 default (condAnyBot 1) (.const (boolVal true)) (condAnyBot 2) 0 0 0 0
    (by rfl) (by rfl) 0 false 0 (by rfl)
  exact Bool.false_ne_true h₃

/-- The case fixed since f755f49a9e41: `Const(true)` is below a `Conditional` whatever its else
type is, and `Const(false)` whatever its then type is. -/
def constAnyCond : Bool := Id.run do
  let c (t e : Val) : LElt := .conditional 1 0 (.ty t) (.ty e) false
  let le (a b : LElt) : Bool := match (sqsub 20 default typeinfLattice a b).run 0 with
    | .ok (r, _) => r | _ => false
  return le (.const (boolVal true)) (c anyType longType) && le (.const (boolVal false)) (c longType anyType)

theorem constAnyCond_true : constAnyCond = true := by rfl

/-! ## `Any` is the top element -/

/-- Every lattice element is `⊑ Any` (`Any` is the top of the native type lattice, and every
layer's element widens to a type). -/
def SqsubAnyTop (L : Lattice) : Prop :=
  ∀ n E x, Returns (sqsub n E L x (.ty anyType)) (· = true)

/-- `PartialTypeVar(T, true, true)` for the `TypeVar` with id 1. -/
def ptvT : LElt := .partialTypeVar (.typevar 1 "T" .bottom anyType) true true

def SqsubAnyTopOptimizer : Prop := SqsubAnyTop optimizerLattice
def SqsubAnyTopTypeinf : Prop := SqsubAnyTop typeinfLattice

theorem issub_any {n E a s r s'} (h : (issub n E a anyType).run s = .ok (r, s')) : r = true := by
  rcases n with _ | _ | n <;> (cases h; try rfl)

theorem issub_bottom {n E b s r s'} (h : (issub n E .bottom b).run s = .ok (r, s')) : r = true := by
  have hb : (Val.bottom == Val.bottom) = true := rfl
  rcases n with _ | _ | n
  · cases h
  · cases h
  · unfold issub jlSubtype jlSubtypeEnv at h
    simp only [hb, Bool.or_true, ↓reduceIte] at h
    cases h; rfl

theorem isa_any {n E a s r s'} (h : (isa n E a anyType).run s = .ok (r, s')) : r = true := by
  rcases n with _ | _ | n <;> (cases h; try rfl)

theorem sqsubJLType_any {n E a s r s'} (h : (sqsubJLType n E a (.ty anyType)).run s = .ok (r, s')) :
    r = true := by
  cases a <;> try (cases h; done)
  rename_i t
  unfold sqsubJLType at h
  dsimp only at h
  split at h
  · exact issub_any h
  · cases h

theorem sqsub_consts_any {n E a s r s'} (h : (sqsub n E .consts a (.ty anyType)).run s = .ok (r, s')) :
    r = true := by
  rcases n with _ | n
  · cases h
  · cases a
    case const v => exact isa_any h
    case ty t =>
      rcases n with _ | n
      · cases h
      · exact sqsubJLType_any (n := n) (a := .ty t) h
    case partialTypeVar tv l u =>
      rcases n with _ | n
      · cases h
      · exact sqsubJLType_any (n := n) (a := .ty tvarType) h
    all_goals (rcases n with _ | n <;> (cases h; done))

theorem sqsubAnyTopOptimizer_proven : SqsubAnyTopOptimizer := by
  intro n E x s r s' h
  rcases n with _ | n
  · cases h
  · cases x
    case partialStruct typ u fs ui fi => exact issub_any h
    all_goals exact sqsub_consts_any h

theorem sqsubAnyTopTypeinf_proven : SqsubAnyTopTypeinf := by
  intro n E x s r s' h
  cases x
  case limitedAccuracy t cs cid =>
    cases t <;> (rcases n with _ | _ | _ | k) <;> (cases h; try rfl)
  all_goals ((rcases n with _ | _ | _ | k) <;> (cases h; try rfl))

/-! ## `Union{}` is the bottom element -/

/-- `Union{}` is `⊑` every lattice element. -/
def SqsubBottomLeast (L : Lattice) : Prop :=
  ∀ n E x, Returns (sqsub n E L (.ty .bottom) x) (· = true)

def SqsubBottomLeastOptimizer : Prop := SqsubBottomLeast optimizerLattice

theorem sqsub_consts_bottom {n E b s r s'}
    (h : (sqsub n E .consts (.ty .bottom) b).run s = .ok (r, s')) : r = true := by
  rcases n with _ | n
  · cases h
  · cases b
    case const v => cases h; rfl
    case partialTypeVar tv l u => cases h; rfl
    case ty t =>
      rcases n with _ | n
      · cases h
      · change (sqsubJLType n E (.ty .bottom) (.ty t)).run s = _ at h
        unfold sqsubJLType at h
        dsimp only at h
        split at h
        · exact issub_bottom h
        · cases h
    all_goals (rcases n with _ | n <;> (cases h; done))

theorem sqsubBottomLeastOptimizer_proven : SqsubBottomLeastOptimizer := by
  intro n E x s r s' h
  rcases n with _ | n
  · cases h
  · cases x
    case partialStruct typ u fs ui fi => cases h; rfl
    case partialOpaque typ env p src => cases h; rfl
    case partialTask f => cases h; rfl
    all_goals exact sqsub_consts_bottom h

theorem sqsub_cond_bottom {m : Nat} {E : CEnv} {p : Lattice} {b : LElt} {s r s'}
    (h : (sqsub m E (.conditionals p) (.ty .bottom) b).run s = .ok (r, s')) : r = true := by
  rcases m with _ | k
  · cases h
  · rw [sqsub.eq_def] at h
    dsimp only at h
    split at h
    · cases h; rfl
    · cases h; rfl

theorem sqsub_ma_bottom {m : Nat} {E : CEnv} {p : Lattice} {b : LElt} {s r s'}
    (h : (sqsub m E (.mustAliases (.conditionals p)) (.ty .bottom) b).run s = .ok (r, s')) :
    r = true := by
  rcases m with _ | k
  · cases h
  · rw [sqsub.eq_def] at h
    dsimp only at h
    split at h
    · rename_i hc; simp [isMustAliasT, LElt.isMustAlias] at hc
    · split at h
      · cases h; rfl
      · exact sqsub_cond_bottom h

/-- On `typeinf_lattice`, `Union{}` is `⊑` every element that is not a `LimitedAccuracy` (a
`LimitedAccuracy(T)` is "ε smaller" than `T`, `Compiler/src/typelattice.jl:416 and 181`, so
`LimitedAccuracy(Union{})` is below `Union{}` by design). -/
def SqsubBottomLeastTypeinf : Prop :=
  ∀ n E x, x.isLimited = false → Returns (sqsub n E typeinfLattice (.ty .bottom) x) (· = true)

theorem sqsubBottomLeastTypeinf_proven : SqsubBottomLeastTypeinf := by
  intro n E x hx s r s' h
  rcases n with _ | k
  · cases h
  · rw [sqsub.eq_def] at h
    dsimp only [typeinfLattice, baseInferenceLattice, simpleInferenceLattice] at h
    obtain ⟨c, s₁, hle, hk⟩ := run_bind_inv h
    have hix : ignorelimited x = x := by cases x <;> first | rfl | simp [LElt.isLimited] at hx
    have hib : ignorelimited (LElt.ty .bottom) = .ty .bottom := rfl
    rw [hix, hib] at hle
    have hc : c = true := sqsub_ma_bottom hle
    subst hc
    cases x <;> first | (cases hk; rfl) | (simp [LElt.isLimited] at hx)

/-! ## `⊑` against native upper bounds -/

/-- `⊑` agrees with `widenconst` on native upper bounds: if `widenconst(a) <: T`, then
`a ⊑ T`, for every type `T`. Every layer's element is described by its widened type (`widenconst`
"widens extended lattice element `x` to native `Type` representation",
`Compiler/src/typelattice.jl:730-734`), so an element is below every supertype of its widening. -/
def SqsubWidenconstUpper (L : Lattice) : Prop :=
  ∀ n₁ n₂ n₃ E a w T s₁ s₁' s₂ s₂', T.isType = true → (widenconst n₁ E a).run s₁ = .ok (w, s₁') →
    (issub n₂ E w T).run s₂ = .ok (true, s₂') → Returns (sqsub n₃ E L a (.ty T)) (· = true)

/-- The universe of `Any` and `Int`. -/
def anyE : CEnv where
  types := { names := [
    { name := "Core.Any", abstract := true, mutable := false, wrapper := anyType, super := none },
    { name := "Core.Int64", abstract := false, mutable := false, wrapper := longType,
      super := some anyType } ], layouts := [] }

/-- `Union{Int, S} where S`. -/
def intOrAny : Val :=
  .unionall 1 "S" .bottom anyType (.union longType (.typevar 1 "S" .bottom anyType))

theorem any_sub_intOrAny : ∃ s', (issub 60 anyE anyType intOrAny).run 10 = .ok (true, s') := by
  have hb : (match (issub 60 anyE anyType intOrAny).run 10 with
      | .ok (true, _) => true | _ => false) = true := by decide +kernel
  split at hb
  · rename_i s' heq; exact ⟨s', heq⟩
  · cases hb

def SqsubWidenconstUpperTypeinf : Prop := SqsubWidenconstUpper typeinfLattice

/-- Counterexample on `typeinf_lattice`: `Any <: (Union{Int, S} where S)`, but
`Any ⋢ (Union{Int, S} where S)`, since `⊑(::AnyConditionalsLattice, ...)` answers `false` for
every `b` other than `Any` itself (`a === Any && return false`,
`Compiler/src/typelattice.jl:422-423`). The counterexample found at f755f49a9e41
(`PartialTypeVar(T) ⋢ Union{Nothing, TypeVar}`) is fixed. -/
theorem sqsubWidenconstUpperTypeinf_refuted : ¬ SqsubWidenconstUpperTypeinf := by
  intro h
  obtain ⟨s', hs⟩ := any_sub_intOrAny
  exact Bool.false_ne_true (h 10 60 10 anyE (.ty anyType) anyType intOrAny 0 0 10 s' rfl rfl
    hs 0 false 0 (by rfl))

/-- The answer `true` of `<:` does not depend on the model's fuel or fresh-name counter: Julia has
neither. -/
def SubTrueStable : Prop :=
  ∀ n₁ n₂ E a b s s', (issub n₁ E a b).run s = .ok (true, s') → Returns (issub n₂ E a b) (· = true)

/-- `Core.Typeof(v) <: T` implies `isa(v, T)`: `Core.Typeof` is documented as the type of `v` that
dispatch uses, and `widenconst(Const(v))` is that type. -/
def IsaOfTypeof : Prop :=
  ∀ n₁ n₂ n₃ E v w T s₁ s₁' s₂ s₂', T.isType = true →
    (widenconst n₁ E (.const v)).run s₁ = .ok (w, s₁') →
    (issub n₂ E w T).run s₂ = .ok (true, s₂') → Returns (isa n₃ E v T) (· = true)

/-- The ordinary case of `SqsubWidenconstUpperTypeinf`: given the two laws of subtyping above,
`a ⊑ T` whenever `widenconst(a) <: T`, for every `a` that does not widen to `Any` itself and every
type `T` other than `Union{}`. It covers a `PartialTypeVar`, which failed at f755f49a9e41. -/
def SqsubWidenconstUpperOrdinary : Prop :=
  SubTrueStable → IsaOfTypeof →
  ∀ n₁ n₂ n₃ E a w T s₁ s₁' s₂ s₂', T.isType = true → T ≠ .bottom → (w == anyType) = false →
    (widenconst n₁ E a).run s₁ = .ok (w, s₁') → (issub n₂ E w T).run s₂ = .ok (true, s₂') →
    Returns (sqsub n₃ E typeinfLattice a (.ty T)) (· = true)

theorem sqsubJLType_true {n E a b s r s'} (hS : Returns (issub n E a b) (· = true))
    (h : (sqsubJLType n E (.ty a) (.ty b)).run s = .ok (r, s')) : r = true := by
  unfold sqsubJLType at h
  dsimp only at h
  split at h
  · exact hS _ _ _ h
  · cases h

theorem widenconst_ty {n E t w s s'} (h : (widenconst n E (.ty t)).run s = .ok (w, s')) : w = t := by
  rcases n with _ | n
  · cases h
  · change (if t.isType then pure t else _ : CM Val).run s = _ at h
    split at h
    · cases h; rfl
    · split at h
      · cases h
      · split at h <;> cases h

section
variable (hS : SubTrueStable) (hI : IsaOfTypeof) {n₁ n₂ : Nat} {E : CEnv} {w T : Val}
  {s₁ s₁' s₂ s₂' : Nat} (hT : T.isType = true) (hsub : (issub n₂ E w T).run s₂ = .ok (true, s₂'))
include hS hsub

theorem consts_ty_upper {n₃ : Nat} : Returns (sqsub n₃ E .consts (.ty w) (.ty T)) (· = true) := by
  intro s r s' h
  rcases n₃ with _ | _ | n
  · cases h
  · cases h
  · exact sqsubJLType_true (n := n) (hS _ _ _ _ _ _ _ hsub) h

include hI hT

theorem consts_upper {n₃ : Nat} {a : LElt} (hw : (widenconst n₁ E a).run s₁ = .ok (w, s₁')) :
    Returns (sqsub n₃ E .consts a (.ty T)) (· = true) := by
  cases a
  case ty t => rw [← widenconst_ty hw]; exact consts_ty_upper hS hsub
  case const v =>
    intro s r s' h
    rcases n₃ with _ | n
    · cases h
    · change (if (!T.isType) = true then pure false else isa n E v T : CM Bool).run s = _ at h
      rw [hT] at h
      exact hI _ _ _ _ _ _ _ _ _ _ _ hT hw hsub _ _ _ h
  case partialTypeVar tv l u =>
    rcases n₁ with _ | n
    · cases hw
    · cases hw
      intro s r s' h
      rcases n₃ with _ | _ | n
      · cases h
      · cases h
      · exact sqsubJLType_true (n := n) (hS _ _ _ _ _ _ _ hsub) h
  all_goals
    intro s r s' h
    rcases n₃ with _ | _ | n <;> (cases h; done)

theorem partials_upper {n₃ : Nat} {a : LElt} (hw : (widenconst n₁ E a).run s₁ = .ok (w, s₁')) :
    Returns (sqsub n₃ E (.partials .consts) a (.ty T)) (· = true) := by
  intro s r s' h
  rcases n₃ with _ | n
  · cases h
  · cases a
    case partialStruct typ u fs ui fi =>
      rcases n₁ with _ | m
      · cases hw
      · cases hw
        change (if (!T.isType) = true then pure false else issub n E w T : CM Bool).run s = _ at h
        rw [hT] at h
        exact hS _ _ _ _ _ _ _ hsub _ _ _ h
    case partialOpaque typ env p src =>
      rcases n₁ with _ | m
      · cases hw
      · cases hw
        exact consts_ty_upper hS hsub _ _ _ h
    case partialTask f =>
      rcases n₁ with _ | m
      · cases hw
      · cases hw
        exact consts_ty_upper hS hsub _ _ _ h
    all_goals exact consts_upper hS hI hT hsub hw _ _ _ h

variable (hTb : T ≠ .bottom) (hwa : (w == anyType) = false)
include hTb hwa

theorem conditionals_upper {n₃ : Nat} {a : LElt} (hw : (widenconst n₁ E a).run s₁ = .ok (w, s₁')) :
    Returns (sqsub n₃ E (.conditionals (.partials .consts)) a (.ty T)) (· = true) := by
  intro s r s' h
  rcases n₃ with _ | n
  · cases h
  · rw [sqsub.eq_def] at h
    dsimp only at h
    split at h
    · cases h; rfl
    · split at h
      · rename_i ha
        exfalso
        cases a <;> try (cases ha; done)
        rename_i t
        rw [widenconst_ty hw] at hwa
        exact Bool.false_ne_true (hwa.symm.trans ha)
      · split at h
        · cases h; rfl
        · split at h
          · rename_i hb
            exfalso
            cases T <;> first | exact hTb rfl | cases hb
          · cases a
            case conditional slot d t e i =>
              rcases n₁ with _ | m
              · cases hw
              · cases hw
                exact partials_upper hS hI hT hsub (n₁ := 1) (s₁ := 0) (a := .ty boolTy) rfl _ _ _ h
            all_goals exact partials_upper hS hI hT hsub hw _ _ _ h

theorem mustAliases_upper {n₃ : Nat} {a : LElt} (hw : (widenconst n₁ E a).run s₁ = .ok (w, s₁')) :
    Returns (sqsub n₃ E baseInferenceLattice a (.ty T)) (· = true) := by
  intro s r s' h
  rcases n₃ with _ | n
  · cases h
  · cases a
    case mustAlias slot d v i f =>
      rcases n₁ with _ | m
      · cases hw
      · exact conditionals_upper hS hI hT hsub hTb hwa (n₁ := m) (a := f) hw _ _ _ h
    all_goals exact conditionals_upper hS hI hT hsub hTb hwa hw _ _ _ h
end

theorem sqsubWidenconstUpperOrdinary_proven : SqsubWidenconstUpperOrdinary := by
  intro hS hI n₁ n₂ n₃ E a w T s₁ s₁' s₂ s₂' hT hTb hwa hw hsub s r s' h
  have hal : a.isLimited = false := by
    cases a <;> try rfl
    rcases n₁ with _ | m <;> cases hw
  rcases n₃ with _ | n
  · cases h
  · rw [show typeinfLattice = .inference baseInferenceLattice from rfl, sqsub.eq_def] at h
    dsimp only at h
    obtain ⟨c, s₃, hle, hk⟩ := run_bind_inv h
    rw [ignorelimited_of_not_limited hal] at hle
    have hc : c = true := mustAliases_upper hS hI hT hsub hTb hwa hw _ _ _ hle
    subst hc
    cases hk; rfl

/-! ## `⊑(::InferenceLattice, ...)`: `LimitedAccuracy(T)` is ε below `T` -/

theorem sqsub_inference_eq (n : Nat) (E : CEnv) (p : Lattice) (a b : LElt) :
    sqsub (n + 1) E (.inference p) a b = (do
      if !(← sqsub n E p (ignorelimited a) (ignorelimited b)) then return false
      let .limitedAccuracy btyp bcauses _ := b | return true
      let abEq ← sqsub n E p btyp (ignorelimited a)
      if !abEq then
        return true
      let .limitedAccuracy _ acauses _ := a | return false
      return bcauses.all acauses.contains : CM Bool) := by
  first | rfl | (rw [sqsub.eq_def]; rfl) | rw [sqsub.eq_def]

/-- The `LimitedAccuracy` docstring (`Compiler/src/typelattice.jl:180-183`): "As a lattice
element, `LimitedAccuracy(T)` is considered ε smaller than the corresponding lattice element `T`,
but in particular, all lattice elements that are `⊑ T` (but not equal `T`) are also
`⊑ LimitedAccuracy(T)`." Stated for every parent layer `p` and every element `T` with `T ⊑ T` in
`p` (reflexivity is a hypothesis, not proven, see the coverage notes), and every non-limited `a`:

* elements that are not limited are compared by the parent layer;
* `LimitedAccuracy(T) ⊑ T`, and `T ⋢ LimitedAccuracy(T)` (ε smaller, not equal);
* `a ⊑ LimitedAccuracy(T)` when `a ⊑ T` and `T ⋢ a` in `p` (strictly below `T`);
* `LimitedAccuracy(T, ca) ⊑ LimitedAccuracy(T, cb)` exactly when `cb ⊆ ca` (a result limited by
  more causes is less precise). -/
def SqsubLimitedEpsilon : Prop :=
  ∀ n E p,
    (∀ a b s, a.isLimited = false → b.isLimited = false →
      (sqsub (n + 1) E (.inference p) a b).run s = (sqsub n E p a b).run s) ∧
    (∀ T cs cid, T.isLimited = false → AlwaysReturns (sqsub n E p T T) true →
      AlwaysReturns (sqsub (n + 1) E (.inference p) (.limitedAccuracy T cs cid) T) true ∧
      AlwaysReturns (sqsub (n + 1) E (.inference p) T (.limitedAccuracy T cs cid)) false) ∧
    (∀ a T cs cid, a.isLimited = false → AlwaysReturns (sqsub n E p a T) true →
      AlwaysReturns (sqsub n E p T a) false →
      AlwaysReturns (sqsub (n + 1) E (.inference p) a (.limitedAccuracy T cs cid)) true) ∧
    (∀ T ca ia cb ib, AlwaysReturns (sqsub n E p T T) true → ∀ s, ∃ r s',
      (sqsub (n + 1) E (.inference p) (.limitedAccuracy T ca ia) (.limitedAccuracy T cb ib)).run s =
        .ok (r, s') ∧ (r = true ↔ ∀ c ∈ cb, c ∈ ca))

theorem sqsubLimitedEpsilon_proven : SqsubLimitedEpsilon := by
  intro n E p
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b s ha hb
    rw [sqsub_inference_eq, ignorelimited_of_not_limited ha, ignorelimited_of_not_limited hb]
    cases h : (sqsub n E p a b).run s with
    | error e => exact run_bind_error h
    | ok q =>
      obtain ⟨c, s₁⟩ := q
      rw [run_bind_ok h]
      cases c
      · rfl
      · cases b <;> first | rfl | (simp [LElt.isLimited] at hb)
  · intro T cs cid hTl hT
    refine ⟨fun s => ?_, fun s => ?_⟩
    · obtain ⟨s₁, h₁⟩ := hT s
      refine ⟨s₁, ?_⟩
      rw [sqsub_inference_eq, ignorelimited_la, ignorelimited_of_not_limited hTl, run_bind_ok h₁]
      cases T <;> first | rfl | (simp [LElt.isLimited] at hTl)
    · obtain ⟨s₁, h₁⟩ := hT s
      obtain ⟨s₂, h₂⟩ := hT s₁
      refine ⟨s₂, ?_⟩
      rw [sqsub_inference_eq, ignorelimited_la, ignorelimited_of_not_limited hTl, run_bind_ok h₁]
      refine (run_bind_ok h₂).trans ?_
      cases T <;> first | rfl | (simp [LElt.isLimited] at hTl)
  · intro a T cs cid ha h1 h2 s
    obtain ⟨s₁, k₁⟩ := h1 s
    obtain ⟨s₂, k₂⟩ := h2 s₁
    refine ⟨s₂, ?_⟩
    rw [sqsub_inference_eq, ignorelimited_la, ignorelimited_of_not_limited ha, run_bind_ok k₁]
    refine (run_bind_ok k₂).trans ?_
    rfl
  · intro T ca ia cb ib hT s
    obtain ⟨s₁, h₁⟩ := hT s
    obtain ⟨s₂, h₂⟩ := hT s₁
    refine ⟨cb.all ca.contains, s₂, ?_, ?_⟩
    · rw [sqsub_inference_eq, ignorelimited_la, ignorelimited_la, run_bind_ok h₁]
      refine (run_bind_ok h₂).trans ?_
      rfl
    · rw [List.all_eq_true]
      exact ⟨fun h c hc => List.mem_of_elem_eq_true (h c hc),
        fun h c hc => List.elem_eq_true_of_mem (h c hc)⟩

/-! ## `⊑(::AnyMustAliasesLattice, ...)` -/

/-- `⊑` on the must-alias layers (`Compiler/src/typelattice.jl:446-457`), for every parent layer:
an alias stands for its field (`MustAlias` docstring), so

* only `Union{}` is below an alias among the elements that are not aliases;
* two aliases of different fields (not `is_same_alias`) are incomparable;
* an alias is compared with a non-alias through its field type `fldtyp`, in the parent layer. -/
def SqsubMustAliasSpec : Prop :=
  ∀ n E p s,
    (∀ a slot d v i f, a.isMustAlias = false →
      (sqsub (n + 1) E (.mustAliases p) a (.mustAlias slot d v i f)).run s = .ok (a.isBottom, s)) ∧
    (∀ s1 d1 v1 i1 f1 s2 d2 v2 i2 f2,
      isSameAlias (.mustAlias s1 d1 v1 i1 f1) (.mustAlias s2 d2 v2 i2 f2) = false →
      (sqsub (n + 1) E (.mustAliases p) (.mustAlias s1 d1 v1 i1 f1)
        (.mustAlias s2 d2 v2 i2 f2)).run s = .ok (false, s)) ∧
    (∀ slot d v i f b, b.isMustAlias = false →
      (sqsub (n + 1) E (.mustAliases p) (.mustAlias slot d v i f) b).run s =
        (sqsub n E p f b).run s) ∧
    (∀ a slot v i f, a.isInterMustAlias = false →
      (sqsub (n + 1) E (.interMustAliases p) a (.interMustAlias slot v i f)).run s =
        .ok (a.isBottom, s)) ∧
    (∀ s1 v1 i1 f1 s2 v2 i2 f2,
      isSameAlias (.interMustAlias s1 v1 i1 f1) (.interMustAlias s2 v2 i2 f2) = false →
      (sqsub (n + 1) E (.interMustAliases p) (.interMustAlias s1 v1 i1 f1)
        (.interMustAlias s2 v2 i2 f2)).run s = .ok (false, s)) ∧
    (∀ slot v i f b, b.isInterMustAlias = false →
      (sqsub (n + 1) E (.interMustAliases p) (.interMustAlias slot v i f) b).run s =
        (sqsub n E p f b).run s)

theorem sqsubMustAliasSpec_proven : SqsubMustAliasSpec := by
  intro n E p s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a slot d v i f ha
    cases a <;> first | rfl | (simp [LElt.isMustAlias] at ha)
  · intro s1 d1 v1 i1 f1 s2 d2 v2 i2 f2 h
    rw [sqsub.eq_def]; dsimp only
    unfold issubalias
    rw [h]
    rfl
  · intro slot d v i f b hb
    cases b <;> first | rfl | (simp [LElt.isMustAlias] at hb)
  · intro a slot v i f ha
    cases a <;> first | rfl | (simp [LElt.isInterMustAlias] at ha)
  · intro s1 v1 i1 f1 s2 v2 i2 f2 h
    rw [sqsub.eq_def]; dsimp only
    unfold issubalias
    rw [h]
    rfl
  · intro slot v i f b hb
    cases b <;> first | rfl | (simp [LElt.isInterMustAlias] at hb)

/-! ## `⊑(::PartialsLattice, ...)` outside the field loops -/

/-- `⊑` on the partials layer (`Compiler/src/typelattice.jl:459-544`), for every parent layer,
on the branches that do not run the field-by-field loops:

* a `PartialStruct` is below a type `T` exactly when its `typ <: T` (it is described by `typ`);
* a `PartialStruct` is not below another whose `typ` is not a supertype of its own, nor below one
  with a different number of fields;
* a `PartialOpaque` is below another exactly when they come from the same method and source,
  `typ <: typ'` and the environments are ordered; against any element that is not partial it is
  compared through its `typ` in the parent layer;
* a `PartialTask` is below another exactly when the fetch types are ordered; against any element
  that is not partial it is compared as `Task` in the parent layer.

The two field loops (`PartialStruct` against `PartialStruct`, and `Const` against
`PartialStruct`) are not stated. -/
def SqsubPartialsSpec : Prop :=
  ∀ n E p,
    (∀ typ u fs ui fi T s r s', T.isType = true → (issub n E typ T).run s = .ok (r, s') →
      (sqsub (n + 1) E (.partials p) (.partialStruct typ u fs ui fi) (.ty T)).run s =
        .ok (r, s')) ∧
    (∀ ta ua fa uia fia tb ub fb uib fib s s₁, (issub n E ta tb).run s = .ok (false, s₁) →
      (sqsub (n + 1) E (.partials p) (.partialStruct ta ua fa uia fia)
        (.partialStruct tb ub fb uib fib)).run s = .ok (false, s₁)) ∧
    (∀ ta ua fa uia fia tb ub fb uib fib s s₁, (issub n E ta tb).run s = .ok (true, s₁) →
      fa.length ≠ fb.length →
      (sqsub (n + 1) E (.partials p) (.partialStruct ta ua fa uia fia)
        (.partialStruct tb ub fb uib fib)).run s = .ok (false, s₁)) ∧
    (∀ ta ea pa sa tb eb pb sb s, (pa == pb && sa == sb) = false →
      (sqsub (n + 1) E (.partials p) (.partialOpaque ta ea pa sa)
        (.partialOpaque tb eb pb sb)).run s = .ok (false, s)) ∧
    (∀ ta ea pa sa tb eb pb sb s s₁, (pa == pb && sa == sb) = true →
      (issub n E ta tb).run s = .ok (false, s₁) →
      (sqsub (n + 1) E (.partials p) (.partialOpaque ta ea pa sa)
        (.partialOpaque tb eb pb sb)).run s = .ok (false, s₁)) ∧
    (∀ ta ea pa sa tb eb pb sb s s₁ r s₂, (pa == pb && sa == sb) = true →
      (issub n E ta tb).run s = .ok (true, s₁) →
      (sqsub n E (.partials p) ea eb).run s₁ = .ok (r, s₂) →
      (sqsub (n + 1) E (.partials p) (.partialOpaque ta ea pa sa)
        (.partialOpaque tb eb pb sb)).run s = .ok (r, s₂)) ∧
    (∀ ta ea pa sa b s r s', b.isPartialStruct = false → b.isPartialOpaque = false →
      (sqsub n E p (.ty ta) b).run s = .ok (r, s') →
      (sqsub (n + 1) E (.partials p) (.partialOpaque ta ea pa sa) b).run s = .ok (r, s')) ∧
    (∀ fa fb s r s', (sqsub n E (.partials p) fa fb).run s = .ok (r, s') →
      (sqsub (n + 1) E (.partials p) (.partialTask fa) (.partialTask fb)).run s = .ok (r, s')) ∧
    (∀ fa b s r s', b.isPartialStruct = false → b.isPartialOpaque = false →
      b.isPartialTask = false → (sqsub n E p (.ty taskType) b).run s = .ok (r, s') →
      (sqsub (n + 1) E (.partials p) (.partialTask fa) b).run s = .ok (r, s'))

theorem sqsubPartialsSpec_proven : SqsubPartialsSpec := by
  intro n E p
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro typ u fs ui fi T s r s' hT h
    rw [sqsub.eq_def]; dsimp only
    rw [hT]
    exact h
  · intro ta ua fa uia fia tb ub fb uib fib s s₁ h
    rw [sqsub.eq_def]; dsimp only
    refine (run_bind_ok h).trans ?_
    rfl
  · intro ta ua fa uia fia tb ub fb uib fib s s₁ h hlen
    have hne : (fa.length != fb.length) = true := by simpa using hlen
    rw [sqsub.eq_def]; dsimp only
    rw [run_bind_ok h]
    simp only [hne, Bool.not_true, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte]
    try rfl
  · intro ta ea pa sa tb eb pb sb s h
    rw [sqsub.eq_def]; dsimp only
    rw [h]
    rfl
  · intro ta ea pa sa tb eb pb sb s s₁ hps h
    rw [sqsub.eq_def]; dsimp only
    rw [hps]
    refine (run_bind_ok h).trans ?_
    rfl
  · intro ta ea pa sa tb eb pb sb s s₁ r s₂ hps h₁ h₂
    rw [sqsub.eq_def]; dsimp only
    rw [hps]
    refine (run_bind_ok h₁).trans ?_
    exact h₂
  · intro ta ea pa sa b s r s' hb1 hb2 h
    cases b <;>
      first
      | (rw [sqsub.eq_def]; dsimp only; exact h)
      | (simp [LElt.isPartialStruct, LElt.isPartialOpaque] at hb1 hb2)
  · intro fa fb s r s' h
    rw [sqsub.eq_def]; dsimp only
    exact h
  · intro fa b s r s' hb1 hb2 hb3 h
    cases b <;>
      first
      | (rw [sqsub.eq_def]; dsimp only; exact h)
      | (simp [LElt.isPartialStruct, LElt.isPartialOpaque, LElt.isPartialTask] at hb1 hb2 hb3)

end JuliaLean.Proofs.Compiler.src.typelattice
