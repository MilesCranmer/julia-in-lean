import JuliaLean.Compiler.src.abstractinterpretation
import JuliaLean.Proofs.Compiler.src.inferenceresult
import JuliaLean.Proofs.Compiler.src.typelattice.Wrappers
import JuliaLean.Proofs.Compiler.src.typelattice.Misc

/-!
What the entries of an inference state say about a run of the function.

A run gives each slot a value, or no value when it is undefined. The type `V` of values, the
membership `Mem x v` ("`v` is a value of the lattice element `x`") and the field read `fld` are
parameters of the statements. The laws a statement needs from them are in its hypotheses. They are
laws of the lattice and of subtyping, which have their own properties in `typelattice/`,
`typeutils/` and `CIntersect`.

A `Conditional` in the state says two things. Its value is a `Bool`. If its slot still has the
definition `ssadef`, the value of that slot is in the branch type that belongs to the `Bool`.
A `MustAlias` says that its value is a field of the slot's value under the same condition.
-/

namespace JuliaLean.Proofs.Compiler.src.abstractinterpretation

open JuliaLean.Compiler JuliaLean.C JuliaLean.Proofs.Compiler.Lattice
open JuliaLean.Proofs.Compiler.src.typelattice JuliaLean.Proofs.Compiler.src.inferenceresult

/-- Values of a run, and the meaning of the lattice elements that are not slot wrappers. -/
structure Sem where
  V : Type
  Mem : LElt → V → Prop
  /-- `true` and `false` -/
  tr : V
  fa : V
  /-- `getfield(x, i)` -/
  fld : V → Int → V

/-- The laws every statement needs: `Union{}` has no value, `Bool` and its two constants have
the values they name. -/
structure Sem.Laws (S : Sem) : Prop where
  ne : S.tr ≠ S.fa
  bot : ∀ v, ¬S.Mem (.ty .bottom) v
  boolT : ∀ v, S.Mem (.ty boolTy) v ↔ v = S.tr ∨ v = S.fa
  const : ∀ c b, asBool? c = some b → ∀ v, S.Mem (.const c) v ↔ v = if b then S.tr else S.fa

theorem Sem.Laws.constT {S : Sem} (L : S.Laws) (v : S.V) :
    S.Mem (.const (boolVal true)) v ↔ v = S.tr := L.const (boolVal true) true (by rfl) v

theorem Sem.Laws.constF {S : Sem} (L : S.Laws) (v : S.V) :
    S.Mem (.const (boolVal false)) v ↔ v = S.fa := L.const (boolVal false) false (by rfl) v

/-- The values of the slots, by slot number. -/
abbrev Env (S : Sem) := Int → Option S.V

/-- Not a slot wrapper and not a `LimitedAccuracy`: what the constructors of the slot wrappers
require of the types inside. -/
def Plain (x : LElt) : Prop := x.isSlotWrapper = false ∧ x.isLimited = false

/-- `v` is a possible value of `x`, for an `x` that is not a `LimitedAccuracy`. An
`InterConditional` or `InterMustAlias` is a return value and never stands in a state, and a
`LimitedAccuracy` is never nested. -/
def SatW (S : Sem) (σ : Env S) (δ : Int → Int) (x : LElt) (v : S.V) : Prop :=
  match x with
  | .conditional s d t e isdef =>
    Plain t ∧ Plain e ∧
    ((v = S.tr ∧ t.isBottom = false) ∨ (v = S.fa ∧ e.isBottom = false)) ∧
    (d = δ s →
      (v = S.tr → (∀ x, σ s = some x → S.Mem t x) ∧ (isdef = true → σ s ≠ none)) ∧
      (v = S.fa → (∀ x, σ s = some x → S.Mem e x)))
  | .mustAlias s d vt k f =>
    Plain vt ∧ Plain f ∧ S.Mem f v ∧
      (d = δ s → ∀ x, σ s = some x → S.Mem vt x ∧ v = S.fld x k)
  | .interConditional .. | .interMustAlias .. | .limitedAccuracy .. => False
  | x => S.Mem x v

/-- `v` is a possible value of `x` in a run with slot values `σ`, at a point where the state has
the definitions `δ`. A `LimitedAccuracy` stands for the type inside. -/
def Sat (S : Sem) (σ : Env S) (δ : Int → Int) (x : LElt) (v : S.V) : Prop :=
  SatW S σ δ (ignorelimited x) v

/-- The definition of a slot in a state (0 outside the table). -/
def ssadefs (vt : List VarState) (s : Int) : Int :=
  if s < 1 then 0 else ((vt[s.toNat - 1]?).map (·.ssadef)).getD 0

/-- The state `vt` is right about a run with slot values `σ`: the value of each slot is one its
type allows, and a slot without a value is marked `undef`. -/
def StateOk (S : Sem) (σ : Env S) (vt : List VarState) : Prop :=
  ∀ (i : Nat) (vs : VarState), vt[i]? = some vs →
    (∀ v, σ ((i : Int) + 1) = some v → Sat S σ (ssadefs vt) vs.typ v) ∧
    (σ ((i : Int) + 1) = none → vs.undef = true)

/-! ## Lemmas -/

theorem returns_elim {α : Type} {m : CM α} {P : α → Prop} (h : Returns m P) {s r s'}
    (hr : m.run s = .ok (r, s')) : P r := h s r s' hr

theorem returns_and {α : Type} {m : CM α} {P Q : α → Prop} (hp : Returns m P) (hq : Returns m Q) :
    Returns m (fun a => P a ∧ Q a) := fun s r s' h => ⟨hp s r s' h, hq s r s' h⟩

theorem returns_jlIndex {α : Type} [Inhabited α] (v : List α) (i : Nat) :
    Returns (jlIndex v i) (fun x => 1 ≤ i ∧ v[i - 1]? = some x) := by
  intro s r s' h
  refine ⟨?_, jlIndex_inv h⟩
  unfold jlIndex at h
  split at h
  · split at h
    · assumption
    · rw [jlThrow_run] at h; cases h
  · rw [jlThrow_run] at h; cases h

theorem returns_vtGet (vt : List VarState) (slot : Int) :
    Returns (vtGet vt slot) (fun x => 1 ≤ slot ∧ vt[slot.toNat - 1]? = some x) := by
  unfold vtGet
  refine returns_ite (fun _ => returns_jlThrow _ _ _) (fun h => ?_)
  exact returns_mono (returns_jlIndex _ _) (fun a ha => ⟨by omega, ha.2⟩)

theorem ssadefs_some {vt : List VarState} {s : Int} {vs : VarState} (h1 : 1 ≤ s)
    (h : vt[s.toNat - 1]? = some vs) : ssadefs vt s = vs.ssadef := by
  unfold ssadefs; rw [ite_eq_right (by omega), h]; rfl

theorem plain_ignore {x : LElt} (h : Plain x) : ignorelimited x = x := by
  cases x <;> first | rfl | cases h.2

theorem satW_plain {S : Sem} {σ : Env S} {δ : Int → Int} {x : LElt} {v : S.V} (h : Plain x) :
    SatW S σ δ x v ↔ S.Mem x v := by
  cases x <;> first | exact Iff.rfl | (cases h.1; done) | (cases h.2; done)

theorem sat_plain {S : Sem} {σ : Env S} {δ : Int → Int} {x : LElt} {v : S.V} (h : Plain x) :
    Sat S σ δ x v ↔ S.Mem x v := by
  unfold Sat; rw [plain_ignore h]; exact satW_plain h

theorem isBottom_iff {x : LElt} : x.isBottom = true ↔ x = .ty .bottom := by
  constructor
  · intro h
    cases x with
    | ty t => cases t <;> first | rfl | cases h
    | _ => cases h
  · rintro rfl; rfl

theorem mem_not_bottom {S : Sem} (L : S.Laws) {x : LElt} {v : S.V} (h : S.Mem x v) :
    x.isBottom = false := by
  cases hb : x.isBottom
  · rfl
  · rw [isBottom_iff.1 hb] at h; exact absurd h (L.bot v)

/-- `narrow_limited_typ` only adds causes. -/
theorem returns_narrowLimited (x y : LElt)
    (hx : x.isLimited = true → (ignorelimited x).isLimited = false) :
    Returns (narrowLimitedTyp x y) (fun r => ignorelimited r = ignorelimited x ∧
      (y.isLimited = false → r = x) ∧ (y.isLimited = true → r.isLimited = true)) := by
  intro s r s' h
  have sp := narrowLimitedTypSpec_proven x y hx s r s' h
  cases hy : y.isLimited
  · have := (sp.1 hy).1; subst this; exact ⟨rfl, fun _ => rfl, fun h => by cases h⟩
  · obtain ⟨-, cs, rfl, -⟩ := sp.2 hy
    exact ⟨rfl, fun h => (by cases h), fun _ => rfl⟩

theorem sat_congr {S : Sem} {σ : Env S} {δ : Int → Int} {x y : LElt} {v : S.V}
    (h : ignorelimited x = ignorelimited y) : Sat S σ δ x v ↔ Sat S σ δ y v := by
  unfold Sat; rw [h]

/-- What `Conditional(slot, d, t, e; isdefined)` says, when its parts are true. -/
theorem returns_mkConditional {S : Sem} (L : S.Laws) {σ : Env S} {δ : Int → Int}
    {slot d : Int} {t e : LElt} {isdef : Bool} {v : S.V}
    (hv : (v = S.tr ∧ t.isBottom = false) ∨ (v = S.fa ∧ e.isBottom = false))
    (h : d = δ slot →
      (v = S.tr → (∀ x, σ slot = some x → S.Mem t x) ∧ (isdef = true → σ slot ≠ none)) ∧
      (v = S.fa → (∀ x, σ slot = some x → S.Mem e x))) :
    Returns (mkConditional slot d t e isdef) (fun r => Sat S σ δ r v) := by
  intro s r s' hr
  have sp := conditionalCtorSpec_proven slot d t e isdef
  cases hw : (t.isSlotWrapper || e.isSlotWrapper)
  · cases hl : (t.isLimited || e.isLimited)
    · rw [sp.2.1 hw hl] at hr
      cases hr
      simp only [Bool.or_eq_false_iff] at hw hl
      exact ⟨⟨hw.1, hl.1⟩, ⟨hw.2, hl.2⟩, hv, h⟩
    · obtain ⟨cs, cid, rfl, -⟩ := sp.2.2 hw hl s r s' hr
      exact (L.boolT v).2 (hv.imp And.left And.left)
  · obtain ⟨msg, he⟩ := sp.1 hw s
    rw [he] at hr; cases hr

theorem returns_mkMustAlias {S : Sem} {σ : Env S} {δ : Int → Int}
    {slot d k : Int} {vt f : LElt} {v : S.V} (hf : Plain f) (hm : S.Mem f v)
    (h : d = δ slot → ∀ x, σ slot = some x → S.Mem vt x ∧ v = S.fld x k) :
    Returns (mkMustAlias slot d vt k f) (fun r => Sat S σ δ r v) := by
  intro s r s' hr
  have sp := mustAliasCtorSpec_proven slot d vt k f
  cases hw : (vt.isSlotWrapper || f.isSlotWrapper)
  · cases hl : (vt.isLimited || f.isLimited)
    · rw [sp.2.1 hw hl] at hr
      cases hr
      simp only [Bool.or_eq_false_iff] at hw hl
      exact ⟨⟨hw.1, hl.1⟩, hf, hm, h⟩
    · obtain ⟨cs, cid, rfl, -⟩ := sp.2.2 hw hl (fun h' => by rw [hf.2] at h'; cases h') s r s' hr
      show SatW S σ δ (ignorelimited f) v
      rw [plain_ignore hf]; exact (satW_plain hf).2 hm
  · obtain ⟨msg, he⟩ := sp.1 hw s
    rw [he] at hr; cases hr

theorem returns_widenconditional {S : Sem} (L : S.Laws) {σ : Env S} {δ δ' : Int → Int}
    {s d : Int} {t e : LElt} {isdef : Bool} {v : S.V} (h : SatW S σ δ (.conditional s d t e isdef) v) :
    Returns (widenconditional (.conditional s d t e isdef)) (fun r => SatW S σ δ' r v ∧ Plain r) := by
  obtain ⟨-, -, hv, -⟩ := h
  by_cases ht : t = .ty .bottom
  · subst ht
    refine returns_pure (?_ : SatW S σ δ' (.const (boolVal false)) v ∧ _)
    rcases hv with ⟨_, hb⟩ | ⟨h, _⟩
    · cases hb
    · exact ⟨(L.constF v).2 h, rfl, rfl⟩
  · by_cases he : e = .ty .bottom
    · subst he
      have : widenconditional (.conditional s d t (.ty .bottom) isdef) = pure (.const (boolVal true)) := by
        simp [widenconditional]
      rw [this]
      rcases hv with ⟨h, _⟩ | ⟨_, hb⟩
      · exact returns_pure ⟨(L.constT v).2 h, rfl, rfl⟩
      · cases hb
    · have : widenconditional (.conditional s d t e isdef) = pure (.ty boolTy) := by
        simp [widenconditional]
      rw [this]
      exact returns_pure ⟨(L.boolT v).2 (hv.imp And.left And.left), rfl, rfl⟩

/-- `widenslotwrapper` keeps the value and leaves no condition on a slot. -/
theorem returns_widenslotwrapper {S : Sem} (L : S.Laws) {σ : Env S} {δ δ' : Int → Int}
    {x : LElt} {v : S.V} (h : SatW S σ δ x v) :
    Returns (widenslotwrapper x) (fun r => SatW S σ δ' r v ∧ Plain r) := by
  cases x
  case conditional s d t e i =>
    have : widenslotwrapper (.conditional s d t e i) = widenconditional (.conditional s d t e i) := by
      simp [widenslotwrapper, LElt.isAnyConditional, LElt.isConditional]
    rw [this]
    exact returns_widenconditional L h
  case mustAlias s d vt k f =>
    refine returns_pure (?_ : SatW S σ δ' f v ∧ _)
    exact ⟨(satW_plain h.2.1).2 h.2.2.1, h.2.1⟩
  case interConditional => exact h.elim
  case interMustAlias => exact h.elim
  case limitedAccuracy => exact h.elim
  all_goals exact returns_pure ⟨h, rfl, rfl⟩

theorem sat_ignore_unlimited {S : Sem} {σ : Env S} {δ : Int → Int} {x : LElt} {v : S.V}
    (h : Sat S σ δ x v) : (ignorelimited x).isLimited = false := by
  unfold Sat at h
  cases hx : ignorelimited x <;> first | rfl | (rw [hx] at h; exact h.elim)

/-- `narrow_mustalias(x, y)`: the refined field type `x` goes into the alias `y`. -/
theorem returns_narrowMustalias {S : Sem} {σ : Env S} {δ : Int → Int} {n : Nat} {E : CEnv}
    {Lt : Lattice} {x y : LElt} {v : S.V} (hx : Plain x) (hm : S.Mem x v) (hy : Sat S σ δ y v) :
    Returns (narrowMustalias n E Lt x y) (fun r => Sat S σ δ r v) := by
  have hxs : Sat S σ δ x v := (sat_plain hx).2 hm
  unfold narrowMustalias
  simp only [plain_ignore hx]
  refine returns_ite (fun _ => returns_pure hxs) (fun hal => ?_)
  refine returns_ite (fun _ => returns_pure hxs) (fun _ => ?_)
  refine returns_ite (fun _ => returns_pure hxs) (fun _ => ?_)
  refine returns_ite (fun _ => returns_pure hxs) (fun _ => ?_)
  refine returns_bind (returns_true _) (fun c _ => ?_)
  refine returns_ite (fun _ => returns_pure hxs) (fun _ => ?_)
  unfold Sat at hy
  cases ha : ignorelimited y <;> rw [ha] at hy hal <;>
    try (exact absurd rfl hal)
  case interMustAlias => exact hy.elim
  case mustAlias s d vt k f =>
    refine returns_bind (Q := fun r => Sat S σ δ r v) (returns_mkMustAlias hx hm hy.2.2.2) (fun r hr => ?_)
    refine returns_bind (Q := fun r => Sat S σ δ r v) ?_ (fun r₂ hr₂ => ?_)
    · exact returns_mono (returns_narrowLimited _ _ (fun _ => sat_ignore_unlimited hr))
        (fun a ha => (sat_congr ha.1).2 hr)
    · exact returns_mono (returns_narrowLimited _ _ (fun _ => sat_ignore_unlimited hr₂))
        (fun a ha => (sat_congr ha.1).2 hr₂)

end JuliaLean.Proofs.Compiler.src.abstractinterpretation
