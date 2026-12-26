import JuliaLean.Proofs.Compiler.src.typelattice.Wrappers

/-!
Properties of `widenconst`, `widenconst_split`, `isalreadyconst`, the layered `tmeet`, the
state merge (`smerge`, `schanged`) and the sub-relations `issubconditional` and `issubalias` of
`Compiler/src/typelattice.jl`.
-/

namespace JuliaLean.Proofs.Compiler.src.typelattice

open JuliaLean.Compiler JuliaLean.C JuliaLean.Proofs.Compiler.Lattice

/-! ## `widenconst` -/

/-- `widenconst(x) -> t::Type` (docstring at `Compiler/src/typelattice.jl:730-734`) on each kind
of element: a conditional widens to `Bool`, an alias to the widening of its field type, a
`PartialTypeVar` to `TypeVar`, a `PartialStruct` and a `PartialOpaque` to their `typ`, a
`PartialTask` to `Task`, a type to itself; a `TypeVar`, a `Vararg` and a `LimitedAccuracy` are
an `ErrorException` ("unhandled ..."), and any other object is a `MethodError`. -/
def WidenconstSpec : Prop :=
  ∀ n E s,
    (∀ x, x.isAnyConditional = true → (widenconst (n + 1) E x).run s = .ok (boolTy, s)) ∧
    (∀ slot d v i f, (widenconst (n + 1) E (.mustAlias slot d v i f)).run s =
      (widenconst n E f).run s) ∧
    (∀ slot v i f, (widenconst (n + 1) E (.interMustAlias slot v i f)).run s =
      (widenconst n E f).run s) ∧
    (∀ tv l u, (widenconst (n + 1) E (.partialTypeVar tv l u)).run s = .ok (tvarType, s)) ∧
    (∀ typ u f ui fi, (widenconst (n + 1) E (.partialStruct typ u f ui fi)).run s = .ok (typ, s)) ∧
    (∀ typ env p src, (widenconst (n + 1) E (.partialOpaque typ env p src)).run s = .ok (typ, s)) ∧
    (∀ ft, (widenconst (n + 1) E (.partialTask ft)).run s = .ok (taskType, s)) ∧
    (∀ v, v.isType = false → (widenconst (n + 1) E (.const v)).run s = .ok (typeOf v, s)) ∧
    (∀ t, t.isType = true → (widenconst (n + 1) E (.ty t)).run s = .ok (t, s)) ∧
    (∀ t, t.isTypevar = true → ThrowsJulia "ErrorException" (widenconst (n + 1) E (.ty t))) ∧
    (∀ t, t.isVararg = true → ThrowsJulia "ErrorException" (widenconst (n + 1) E (.ty t))) ∧
    (∀ t cs cid, ThrowsJulia "ErrorException" (widenconst (n + 1) E (.limitedAccuracy t cs cid)))

theorem widenconstSpec_proven : WidenconstSpec := by
  intro n E s
  refine ⟨?_, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_, fun _ _ _ s => ⟨_, rfl⟩⟩
  · intro x hx
    cases x <;> first | rfl | (simp [LElt.isAnyConditional, LElt.isConditional,
      LElt.isInterConditional] at hx)
  · intro v hv
    show (if v.isType = true then _ else pure (typeOf v) : CM Val).run s = _
    rw [if_neg (by simp [hv])]; rfl
  · intro t ht
    show (if t.isType = true then pure t else _ : CM Val).run s = _
    rw [if_pos ht]; rfl
  · intro t ht s
    cases t <;> simp [Val.isTypevar] at ht
    exact ⟨"unhandled TypeVar", rfl⟩
  · intro t ht s
    cases t <;> simp [Val.isVararg] at ht
    exact ⟨"unhandled Vararg", rfl⟩

/-- `widenconst_split(x)` is a version of `widenconst` written for union splitting
(`Compiler/src/typelattice.jl:749-763`); it returns the same result as `widenconst` on every
element (given the one step of fuel `widenconst` needs). -/
def WidenconstSplitAgrees : Prop :=
  ∀ n E x s, 1 ≤ n → (widenconstSplit n E x).run s = (widenconst n E x).run s

theorem widenconstSplitAgrees_proven : WidenconstSplitAgrees := by
  intro n E x s hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  cases x
  case ty t =>
    cases ht : t.isType
    · unfold widenconstSplit
      simp only [ht]
      rfl
    · unfold widenconstSplit
      simp only [ht]
      show (pure t : CM Val).run s = (if t.isType = true then pure t else _ : CM Val).run s
      rw [if_pos ht]
  all_goals rfl

/-! ## `isalreadyconst` -/

/-- `isalreadyconst(t)` holds for every `Const`, and never for a lattice element that is neither
a `Const` nor a native type (a `PartialStruct` of constants, a slot wrapper, ... are not "already
constant"). A native type is already constant when it is a singleton type (its one instance is
known), and otherwise exactly when `isconstType` holds (a `Type{T}` that pins one type object). -/
def IsalreadyconstSpec : Prop :=
  ∀ n E,
    (∀ t, (t.isConst = true → ∀ s, (isalreadyconst n E t).run s = .ok (true, s)) ∧
      Returns (isalreadyconst n E t) fun r => r = true → t.isConst = true ∨ ∃ T, t = .ty T) ∧
    (∀ T s s₁, (issingletontype n E T).run s = .ok (true, s₁) →
      (isalreadyconst n E (.ty T)).run s = .ok (true, s₁)) ∧
    (∀ T s s₁, (issingletontype n E T).run s = .ok (false, s₁) →
      (isalreadyconst n E (.ty T)).run s = .ok (isconstType T, s₁))

theorem isalreadyconstSpec_proven : IsalreadyconstSpec := by
  intro n E
  refine ⟨fun t => ⟨fun h s => ?_, fun s r s' h => ?_⟩, fun T s s₁ h => ?_, fun T s s₁ h => ?_⟩
  · cases t <;> first | rfl | (simp [LElt.isConst] at h)
  · intro hr
    cases t
    case const => exact Or.inl rfl
    case ty T => exact Or.inr ⟨T, rfl⟩
    all_goals (cases h; cases hr)
  · refine (run_bind_ok h).trans ?_
    rfl
  · refine (run_bind_ok h).trans ?_
    rfl

/-! ## The layered `tmeet` -/

/-- `tmeet(::ConditionalsLattice, c::Conditional, t)`: the meet of a conditional with a type is
the conditional itself when `Bool <: t`, and `Union{}` otherwise (a `Bool` value is in `t` or not;
`Bool` has no proper subtype but `Union{}`). Which of the two is decided by `Bool <: t`, and an
element that is not a `Conditional` is met in the parent layer. -/
def TmeetConditionalSpec : Prop :=
  (∀ ops n E p v t, v.isConditional = true → t.isType = true →
    Returns (tmeet ops (n + 1) E (.conditionals p) v t) fun r => r = v ∨ r = .ty .bottom) ∧
  (∀ ops n E p v t s s₁, v.isConditional = true → t.isType = true →
    (issub n E boolTy t).run s = .ok (true, s₁) →
    (tmeet ops (n + 1) E (.conditionals p) v t).run s = .ok (v, s₁)) ∧
  (∀ ops n E p v t s s₁, v.isConditional = true → t.isType = true →
    (issub n E boolTy t).run s = .ok (false, s₁) →
    (tmeet ops (n + 1) E (.conditionals p) v t).run s = .ok (.ty .bottom, s₁)) ∧
  (∀ ops n E p v t s, v.isConditional = false → t.isType = true →
    (tmeet ops (n + 1) E (.conditionals p) v t).run s = (tmeet ops n E p v t).run s)

theorem tmeetConditionalSpec_proven : TmeetConditionalSpec := by
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left
  · intro ops n E p v t s s₁ hv ht h
    rw [tmeet.eq_def]; dsimp only; rw [if_neg (by simp [ht])]; (try dsimp only)
    rw [if_pos hv, run_bind_ok h]
    rfl
  · intro ops n E p v t s s₁ hv ht h
    rw [tmeet.eq_def]; dsimp only; rw [if_neg (by simp [ht])]; (try dsimp only)
    rw [if_pos hv, run_bind_ok h]
    rfl
  · intro ops n E p v t s hv ht
    rw [tmeet.eq_def]; dsimp only; rw [if_neg (by simp [ht])]; (try dsimp only)
    rw [if_neg (by simp [hv])]
  intro ops n E p v t hv ht s r s' h
  rw [tmeet.eq_def] at h
  dsimp only at h
  rw [if_neg (by simp [ht])] at h
  try dsimp only at h
  rw [if_pos hv] at h
  obtain ⟨c, s₁, _, hk⟩ := run_bind_inv h
  cases c
  · cases hk; exact Or.inr rfl
  · cases hk; exact Or.inl rfl

/-- `tmeet(::ConstsLattice, Const(x), t)`: the meet of a constant with a closed type is the
constant when `x isa t`, and `Union{}` otherwise; for a type with free type variables the
constant is kept. Any other element is widened by `widenconst_split` and met in `JLTypeLattice`. -/
def TmeetConstsSpec : Prop :=
  ∀ ops n E v t, t.isType = true →
    (∀ x, v = .const x →
      Returns (tmeet ops (n + 1) E .consts v t) fun r => r = v ∨ r = .ty .bottom) ∧
    (v.isConst = false → ∀ s,
      (tmeet ops (n + 1) E .consts v t).run s =
        (widenconstSplit n E v >>= fun w => tmeet ops n E .jlType (.ty w) t).run s) ∧
    (∀ x s s₁, JuliaLean.Compiler.hasFreeTypevars t = false →
      (isa n E x t).run s = .ok (true, s₁) →
      (tmeet ops (n + 1) E .consts (.const x) t).run s = .ok (.const x, s₁)) ∧
    (∀ x s s₁, JuliaLean.Compiler.hasFreeTypevars t = false →
      (isa n E x t).run s = .ok (false, s₁) →
      (tmeet ops (n + 1) E .consts (.const x) t).run s = .ok (.ty .bottom, s₁)) ∧
    (∀ x s, JuliaLean.Compiler.hasFreeTypevars t = true →
      (tmeet ops (n + 1) E .consts (.const x) t).run s = .ok (.const x, s))

theorem tmeetConstsSpec_proven : TmeetConstsSpec := by
  intro ops n E v t ht
  refine ⟨fun x hx s r s' h => ?_, fun hv s => ?_, fun x s s₁ hf h => ?_, fun x s s₁ hf h => ?_,
    fun x s hf => ?_⟩
  rotate_left 2
  · rw [tmeet.eq_def]; dsimp only; rw [if_neg (by simp [ht])]; (try dsimp only)
    rw [if_pos (by simp [hf]), run_bind_ok h]
    rfl
  · rw [tmeet.eq_def]; dsimp only; rw [if_neg (by simp [ht])]; (try dsimp only)
    rw [if_pos (by simp [hf]), run_bind_ok h]
    rfl
  · rw [tmeet.eq_def]; dsimp only; rw [if_neg (by simp [ht])]; (try dsimp only)
    rw [if_neg (by simp [hf])]
    rfl
  · subst hx
    rw [tmeet.eq_def] at h
    dsimp only at h
    rw [if_neg (by simp [ht])] at h
    try dsimp only at h
    split at h
    · obtain ⟨c, s₁, _, hk⟩ := run_bind_inv h
      cases c
      · cases hk; exact Or.inr rfl
      · cases hk; exact Or.inl rfl
    · cases h; exact Or.inl rfl
  · rw [tmeet.eq_def]
    dsimp only
    rw [if_neg (by simp [ht])]
    cases v <;> first | rfl | (simp [LElt.isConst] at hv)

/-- `tmeet(::InferenceLattice, v, t)` and `tmeet(::InterConditionalsLattice, v, t)` assert that
`v` is not a `LimitedAccuracy`, respectively not a conditional ("TODO: This can probably happen
and should be handled", `Compiler/src/typelattice.jl:718,724`); every other element is passed to
the parent layer unchanged. -/
def TmeetAssertSpec : Prop :=
  ∀ ops n E p v t, t.isType = true →
    (v.isLimited = true → ThrowsJulia "AssertionError" (tmeet ops (n + 1) E (.inference p) v t)) ∧
    (v.isLimited = false → ∀ s,
      (tmeet ops (n + 1) E (.inference p) v t).run s = (tmeet ops n E p v t).run s) ∧
    (v.isAnyConditional = true →
      ThrowsJulia "AssertionError" (tmeet ops (n + 1) E (.interConditionals p) v t)) ∧
    (v.isAnyConditional = false → ∀ s,
      (tmeet ops (n + 1) E (.interConditionals p) v t).run s = (tmeet ops n E p v t).run s)

theorem tmeetAssertSpec_proven : TmeetAssertSpec := by
  intro ops n E p v t ht
  have hnt : ¬ ((!t.isType) = true) := by simp [ht]
  refine ⟨fun hv s => ⟨"!isa(v, LimitedAccuracy)", ?_⟩, fun hv s => ?_,
    fun hv s => ⟨"!isa(v, AnyConditional)", ?_⟩, fun hv s => ?_⟩
  · rw [tmeet.eq_def]; dsimp only; rw [if_neg hnt]; (try dsimp only); rw [if_pos hv]; rfl
  · rw [tmeet.eq_def]; dsimp only; rw [if_neg hnt]; (try dsimp only)
    rw [if_neg (by simp [hv])]
  · rw [tmeet.eq_def]; dsimp only; rw [if_neg hnt]; (try dsimp only); rw [if_pos hv]; rfl
  · rw [tmeet.eq_def]; dsimp only; rw [if_neg hnt]; (try dsimp only)
    rw [if_neg (by simp [hv])]

/-! ## `renumber_slotwrapper` -/

/-- The `ssadef` of a `Conditional` or a `MustAlias`. -/
def wrapperSsadef : LElt → Option (Int × Int)
  | .conditional slot d .. | .mustAlias slot d .. => some (slot, d)
  | _ => none

/-- `renumber_slotwrapper(typ, from, to, join_pc)` ("renumber to the effective phi node where sound
or otherwise drop the wrapper", `Compiler/src/typelattice.jl:769-771`), for a `typ` that is not
limited and whose alias, if it is one, has no slot wrapper inside:

* an element that is neither a `Conditional` nor a `MustAlias` is returned unchanged;
* a wrapper that comes out has `ssadef` 0 (an argument), `join_pc` (the phi node), or the
  definition that its slot has in both tables;
* a `Conditional` that comes out has the slot, branch types and `isdefined` that went in. -/
def RenumberSlotwrapperSpec : Prop :=
  ∀ typ frm to pc, typ.isLimited = false →
    (wrapperSsadef typ = none → ∀ s, (renumberSlotwrapper typ frm to pc).run s = .ok (typ, s)) ∧
    Returns (renumberSlotwrapper typ frm to pc) fun r =>
      (∀ slot d v i f, typ = .mustAlias slot d v i f → f.isSlotWrapper = false) →
      (∀ slot d, wrapperSsadef r = some (slot, d) → d = 0 ∨ d = pc ∨
        ((frm[slot.toNat - 1]?).map (·.ssadef) = some d ∧
          (to[slot.toNat - 1]?).map (·.ssadef) = some d)) ∧
      (∀ slot d t e b, r = .conditional slot d t e b → ∃ d', typ = .conditional slot d' t e b)

theorem jlIndex_inv {α : Type} [Inhabited α] {v : List α} {i s r s'}
    (h : (jlIndex v i).run s = .ok (r, s')) : v[i - 1]? = some r := by
  unfold jlIndex at h
  split at h
  · rename_i x hx
    split at h <;> cases h
    exact hx
  · cases h

theorem mkConditional_inv {slot d : Int} {t e : LElt} {b : Bool} {s r s'}
    (h : (mkConditional slot d t e b).run s = .ok (r, s')) :
    r.isLimited = true ∨ r = .conditional slot d t e b := by
  unfold mkConditional at h
  obtain ⟨_, _, _, h⟩ := run_bind_inv h
  obtain ⟨_, _, _, h⟩ := run_bind_inv h
  obtain ⟨_, _, _, h⟩ := run_bind_inv h
  obtain ⟨l, _, _, h⟩ := run_bind_inv h
  split at h
  · rename_i hl; cases h; exact Or.inl hl
  · cases h; exact Or.inr rfl

theorem mkMustAlias_inv {slot d i : Int} {v f : LElt} {s r s'}
    (h : (mkMustAlias slot d v i f).run s = .ok (r, s')) :
    r.isLimited = true ∨ r = .mustAlias slot d v i f := by
  unfold mkMustAlias at h
  obtain ⟨_, _, _, h⟩ := run_bind_inv h
  obtain ⟨_, _, _, h⟩ := run_bind_inv h
  obtain ⟨l, _, _, h⟩ := run_bind_inv h
  split at h
  · rename_i hl; cases h; exact Or.inl hl
  · cases h; exact Or.inr rfl

theorem widenconditional_no_wrapper {x : LElt} {s r s'} (hx : x.isAnyConditional = true)
    (h : (widenconditional x).run s = .ok (r, s')) :
    wrapperSsadef r = none := by
  cases x <;> simp [LElt.isAnyConditional, LElt.isConditional, LElt.isInterConditional] at hx <;>
    (unfold widenconditional at h; dsimp only at h; split at h <;> (cases h; rfl))

theorem wrapperSsadef_limited {r : LElt} (h : r.isLimited = true) : wrapperSsadef r = none := by
  cases r <;> first | rfl | cases h

theorem conditional_of_no_wrapper {r : LElt} (h : wrapperSsadef r = none) {slot d t e b} :
    r ≠ .conditional slot d t e b := by
  rintro rfl; cases h

/-- The steps of `renumber_slotwrapper` on a wrapper of slot `slot` and definition `d`. -/
theorem renumber_wrapper_inv {typ : LElt} {slot d : Int} (hw : wrapperSsadef typ = some (slot, d))
    {frm to : List VarState} {pc : Int} {s r s'}
    (h : (renumberSlotwrapper typ frm to pc).run s = .ok (r, s')) :
    (r = typ ∧ (d = 0 ∨ ((frm[slot.toNat - 1]?).map (·.ssadef) = some d ∧
      (to[slot.toNat - 1]?).map (·.ssadef) = some d))) ∨
    (∃ s₁ s₂, (widenslotwrapper typ).run s₁ = .ok (r, s₂)) ∨
    (∃ s₁ s₂ t e b, typ = .conditional slot d t e b ∧
      (mkConditional slot pc t e b).run s₁ = .ok (r, s₂)) ∨
    (∃ s₁ s₂ v i f, typ = .mustAlias slot d v i f ∧
      (mkMustAlias slot pc v i f).run s₁ = .ok (r, s₂)) := by
  cases typ <;> simp only [wrapperSsadef, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hw
  case conditional slot' d' t e b =>
    obtain ⟨rfl, rfl⟩ := hw
    unfold renumberSlotwrapper at h
    simp only [ignorelimited, pure_bind] at h
    split at h
    · rename_i h0; cases h; exact Or.inl ⟨rfl, Or.inl (eq_of_beq h0)⟩
    · obtain ⟨vs, s₁, h1, h⟩ := run_bind_inv h
      have hf := jlIndex_inv h1
      by_cases hd : d' = vs.ssadef
      · have hb : (d' == vs.ssadef) = true := beq_iff_eq.mpr hd
        have hn : (d' != vs.ssadef) = false := by simp [hd]
        simp only [hb, hn, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨vt, s₂, h2, h⟩ := run_bind_inv h
        have ht := jlIndex_inv h2
        split at h
        · rename_i he
          cases h
          refine Or.inl ⟨rfl, Or.inr ⟨by simp [hf, hd], ?_⟩⟩
          simp [ht, hd, eq_of_beq he]
        · obtain ⟨w, s₃, h3, h⟩ := run_bind_inv h
          cases h
          exact Or.inr (Or.inr (Or.inl ⟨_, _, t, e, b, rfl, h3⟩))
      · have hb : (d' == vs.ssadef) = false := by simp [hd]
        have hn : (d' != vs.ssadef) = true := by simp [hd]
        simp only [hb, hn, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨w, s₃, h3, h⟩ := run_bind_inv h
        cases h
        exact Or.inr (Or.inl ⟨_, _, h3⟩)
  case mustAlias slot' d' v i f =>
    obtain ⟨rfl, rfl⟩ := hw
    unfold renumberSlotwrapper at h
    simp only [ignorelimited, pure_bind] at h
    split at h
    · rename_i h0; cases h; exact Or.inl ⟨rfl, Or.inl (eq_of_beq h0)⟩
    · obtain ⟨vs, s₁, h1, h⟩ := run_bind_inv h
      have hf := jlIndex_inv h1
      by_cases hd : d' = vs.ssadef
      · have hb : (d' == vs.ssadef) = true := beq_iff_eq.mpr hd
        have hn : (d' != vs.ssadef) = false := by simp [hd]
        simp only [hb, hn, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨vt, s₂, h2, h⟩ := run_bind_inv h
        have ht := jlIndex_inv h2
        split at h
        · rename_i he
          cases h
          refine Or.inl ⟨rfl, Or.inr ⟨by simp [hf, hd], ?_⟩⟩
          simp [ht, hd, eq_of_beq he]
        · obtain ⟨w, s₃, h3, h⟩ := run_bind_inv h
          cases h
          exact Or.inr (Or.inr (Or.inr ⟨_, _, v, i, f, rfl, h3⟩))
      · have hb : (d' == vs.ssadef) = false := by simp [hd]
        have hn : (d' != vs.ssadef) = true := by simp [hd]
        simp only [hb, hn, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨w, s₃, h3, h⟩ := run_bind_inv h
        cases h
        exact Or.inr (Or.inl ⟨_, _, h3⟩)

theorem renumberSlotwrapperSpec_proven : RenumberSlotwrapperSpec := by
  intro typ frm to pc hl
  have hid : wrapperSsadef typ = none → ∀ s, (renumberSlotwrapper typ frm to pc).run s = .ok (typ, s) := by
    intro hw s
    cases typ <;> first | rfl | (cases hw; done) | (cases hl; done)
  refine ⟨hid, ?_⟩
  intro s r s' h
  cases hw : wrapperSsadef typ with
  | none =>
    rw [hid hw] at h; cases h
    exact fun _ => ⟨fun _ _ h' => (absurd (hw.symm.trans h') (by simp)),
      fun _ _ _ _ _ h' => absurd h' (conditional_of_no_wrapper hw)⟩
  | some sd =>
    obtain ⟨slot, d⟩ := sd
    intro hma
    rcases renumber_wrapper_inv hw h with ⟨rfl, hd⟩ | ⟨s₁, s₂, h1⟩ | ⟨s₁, s₂, t, e, b, rfl, h1⟩ |
      ⟨s₁, s₂, v, i, f, rfl, h1⟩
    · refine ⟨fun slot' d' h' => ?_, fun slot' d' t e b h' => ⟨d', h'⟩⟩
      rw [hw] at h'
      cases h'
      rcases hd with hd | hd
      · exact Or.inl hd
      · exact Or.inr (Or.inr hd)
    · have hn : wrapperSsadef r = none := by
        cases typ <;> try (cases hw; done)
        case conditional slot' d' t e b =>
          exact widenconditional_no_wrapper (x := .conditional slot' d' t e b) (s := s₁) (s' := s₂) rfl h1
        case mustAlias slot' d' v i f =>
          have hr : r = f := by cases h1; rfl
          subst hr
          have := hma _ _ _ _ _ rfl
          cases r <;> first | rfl | cases this
      exact ⟨fun _ _ h' => (absurd (hn.symm.trans h') (by simp)),
        fun _ _ _ _ _ h' => absurd h' (conditional_of_no_wrapper hn)⟩
    · rcases mkConditional_inv h1 with hlim | rfl
      · have hn := wrapperSsadef_limited hlim
        exact ⟨fun _ _ h' => (absurd (hn.symm.trans h') (by simp)),
          fun _ _ _ _ _ h' => absurd h' (conditional_of_no_wrapper hn)⟩
      · exact ⟨fun _ _ h' => (by cases h'; exact Or.inr (Or.inl rfl)),
          fun _ _ _ _ _ h' => by cases h'; exact ⟨_, rfl⟩⟩
    · rcases mkMustAlias_inv h1 with hlim | rfl
      · have hn := wrapperSsadef_limited hlim
        exact ⟨fun _ _ h' => (absurd (hn.symm.trans h') (by simp)),
          fun _ _ _ _ _ h' => absurd h' (conditional_of_no_wrapper hn)⟩
      · exact ⟨fun _ _ h' => (by cases h'; exact Or.inr (Or.inl rfl)), fun _ _ _ _ _ h' => by cases h'⟩

end JuliaLean.Proofs.Compiler.src.typelattice
