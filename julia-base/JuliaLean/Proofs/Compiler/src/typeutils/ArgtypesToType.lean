import JuliaLean.Proofs.Compiler.src.typeutils.Split

/-!
`argtypes_to_type(argtypes)` (`Compiler/src/typeutils.jl:40-62`): its loop on any list of lattice
elements, and the whole function on arguments that are native types.
-/

namespace JuliaLean.Proofs.Compiler.src.typeutils

open JuliaLean.Compiler JuliaLean.C JuliaLean.Proofs.Compiler.Lattice

/-- A search loop that stops with `some v` exactly when its test answers `false`. -/
theorem forIn_test {γ : Type} (l : List Val) (test : Val → CM Bool) (v : γ)
    (f : Val → Option γ × Unit → CM (ForInStep (Option γ × Unit)))
    (hf : ∀ x ∈ l, ∀ s st s', (f x (none, ())).run s = .ok (st, s') →
      ∃ b, (test x).run s = .ok (b, s') ∧ st = if b then .yield (none, ()) else .done (some v, ())) :
    ∀ s r s', (forIn l (none, ()) f).run s = .ok (r, s') →
      (r.1 = none ∧ ∀ x ∈ l, ∃ s₁ s₂, (test x).run s₁ = .ok (true, s₂)) ∨
      (r.1 = some v ∧ ∃ x ∈ l, ∃ s₁ s₂, (test x).run s₁ = .ok (false, s₂)) := by
  induction l with
  | nil => intro s r s' h; cases h; exact .inl ⟨rfl, fun x hx => absurd hx List.not_mem_nil⟩
  | cons x l ih =>
    intro s r s' h
    obtain ⟨st, s₁, h1, h2⟩ := forIn_cons_run h
    obtain ⟨b, hb, rfl⟩ := hf x (List.mem_cons_self ..) s st s₁ h1
    cases b
    · obtain ⟨rfl, -⟩ := h2
      exact .inr ⟨rfl, x, List.mem_cons_self .., _, _, hb⟩
    · rcases ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) s₁ r s' h2 with ⟨h3, h4⟩ | ⟨h3, y, hy, h4⟩
      · refine .inl ⟨h3, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨_, _, hb⟩
        · exact h4 y hy
      · exact .inr ⟨h3, y, List.mem_cons_of_mem _ hy, h4⟩

/-- `valid_as_lattice(w, true)` returned `b`. -/
def ValidTag (n : Nat) (E : CEnv) (w : Val) (b : Bool) : Prop :=
  ∃ s₁ s₂, (validAsLattice n E w true).run s₁ = .ok (b, s₂)

/-- One argument of `argtypes_to_type` that is kept (`some w`) or dropped (`none`). -/
def KeptArg (n : Nat) (E : CEnv) (a : LElt) : Option Val → Prop
  | some w => (a.isVarargElt = true ∧ a = .ty w ∧ ValidTag n E (unwrapva w) true) ∨
      (a.isVarargElt = false ∧ (∃ s₁ s₂, (widenconstSplit n E a).run s₁ = .ok (w, s₂)) ∧
        ValidTag n E w true)
  | none => a.isVarargElt = true ∧ ∃ w, a = .ty w ∧ ValidTag n E (unwrapva w) false

/-- An argument that is not a `Vararg` and whose widened type is not a valid type tag. -/
def InvalidArg (n : Nat) (E : CEnv) (a : LElt) : Prop :=
  a.isVarargElt = false ∧ ∃ w, (∃ s₁ s₂, (widenconstSplit n E a).run s₁ = .ok (w, s₂)) ∧
    ValidTag n E w false

/-- The loop of `argtypes_to_type`: `none` (the early `return Bottom`) only for an invalid
argument, and otherwise the kept parameters in order. -/
theorem argtypesToTypeParams_spec (n : Nat) (E : CEnv) : ∀ (args : List LElt) s r s',
    (argtypesToTypeParams n E args).run s = .ok (r, s') →
    match r with
    | none => ∃ a ∈ args, InvalidArg n E a
    | some fs => ∃ ks, ListRel (KeptArg n E) args ks ∧ fs = ks.filterMap id := by
  intro args
  induction args with
  | nil => intro s r s' h; cases h; exact ⟨[], .nil, rfl⟩
  | cons a rest ih =>
    intro s r s' h
    -- the recursive call, and what it adds in front
    have hrec : ∀ (w : Val) s₁, KeptArg n E a (some w) →
        (do return (← argtypesToTypeParams n E rest).map (w :: ·) : CM _).run s₁ = .ok (r, s') →
        match (generalizing := false) r with
        | none => ∃ x ∈ a :: rest, InvalidArg n E x
        | some fs => ∃ ks, ListRel (KeptArg n E) (a :: rest) ks ∧ fs = ks.filterMap id := by
      intro w s₁ hk h
      obtain ⟨r', s₂, hr, h⟩ := run_bind_inv h
      have hi := ih s₁ r' s₂ hr
      cases h
      cases r' with
      | none => obtain ⟨x, hx, hx'⟩ := hi; exact ⟨x, List.mem_cons_of_mem _ hx, hx'⟩
      | some fs => obtain ⟨ks, h1, rfl⟩ := hi; exact ⟨some w :: ks, .cons hk h1, rfl⟩
    simp only [argtypesToTypeParams] at h
    cases hv : a.isVarargElt
    · simp only [hv, Bool.false_eq_true, if_false] at h
      obtain ⟨w, s₁, hw, h⟩ := run_bind_inv h
      obtain ⟨b, s₂, hb, h⟩ := run_bind_inv h
      cases b
      · simp only [Bool.not_false, if_true] at h
        cases h
        exact ⟨a, List.mem_cons_self .., hv, w, ⟨_, _, hw⟩, _, _, hb⟩
      · simp only [Bool.not_true, Bool.false_eq_true, if_false] at h
        exact hrec w s₂ (.inr ⟨hv, ⟨_, _, hw⟩, _, _, hb⟩) h
    · simp only [hv, if_true] at h
      cases a with
      | ty t =>
        obtain ⟨b, s₂, hb, h⟩ := run_bind_inv h
        cases b
        · simp only [Bool.not_false, if_true] at h
          have hi := ih s₂ r s' (by simpa using h)
          cases r with
          | none => obtain ⟨x, hx, hx'⟩ := hi; exact ⟨x, List.mem_cons_of_mem _ hx, hx'⟩
          | some fs =>
            obtain ⟨ks, h1, rfl⟩ := hi
            exact ⟨none :: ks, .cons ⟨hv, t, rfl, _, _, hb⟩ h1, rfl⟩
        · simp only [Bool.not_true, Bool.false_eq_true, if_false] at h
          exact hrec t s₂ (.inl ⟨hv, rfl, _, _, hb⟩) h
      | _ => simp [LElt.isVarargElt] at hv

/-- On native types (not `Vararg`s), `argtypes_to_type` is `Tuple{argtypes...}` when every
argument is a valid type tag (`valid_as_lattice(x, true)`), and `Union{}` only when one of them is
not, that is, when no tuple of values has those types. -/
def ArgtypesToTypeSpec : Prop :=
  ∀ n E (ts : List Val), (∀ t ∈ ts, t.isType = true ∧ t.isVararg = false) →
    Returns (argtypesToType n E (ts.map .ty)) (fun r =>
      ((∀ t ∈ ts, ∃ s₁ s₂, (validAsLattice n E t true).run s₁ = .ok (true, s₂)) ∧
        ∃ s₁ s₂, (jlTuple n E ts).run s₁ = .ok (r, s₂)) ∨
      (r = .bottom ∧ ∃ t ∈ ts, ∃ s₁ s₂, (validAsLattice n E t true).run s₁ = .ok (false, s₂)))

/-- The widened type of a native type is that type. -/
theorem widened_ty {n E t w} (ht : t.isType = true)
    (h : ∃ s₁ s₂, (widenconstSplit n E (.ty t)).run s₁ = .ok (w, s₂)) : w = t := by
  obtain ⟨s₁, s₂, h⟩ := h
  rw [widenconstSplit_ty_run n E t ht s₁] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact h.1.symm

theorem keptArgs_ty {n E} : ∀ (ts : List Val) ks, (∀ t ∈ ts, t.isType = true ∧ t.isVararg = false) →
    ListRel (KeptArg n E) (ts.map .ty) ks →
    ks.filterMap id = ts ∧ ∀ t ∈ ts, ValidTag n E t true := by
  intro ts
  induction ts with
  | nil => intro ks _ h; cases h; exact ⟨rfl, fun t ht => absurd ht List.not_mem_nil⟩
  | cons t ts ih =>
    intro ks hts h
    cases h with
    | cons hk h =>
      rename_i k ks
      obtain ⟨h1, h2⟩ := ih ks (fun x hx => hts x (List.mem_cons_of_mem _ hx)) h
      obtain ⟨ht, hv⟩ := hts t (List.mem_cons_self ..)
      have hv' : (LElt.ty t).isVarargElt = false := by simpa [LElt.isVarargElt] using hv
      cases k with
      | none => exact absurd hk.1 (by simp [hv'])
      | some w =>
        rcases hk with ⟨h3, -⟩ | ⟨-, hw, hb⟩
        · exact absurd h3 (by simp [hv'])
        · obtain rfl := widened_ty ht hw
          refine ⟨by simp [h1], fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hb
          · exact h2 x hx

theorem argtypesToTypeSpec_proven : ArgtypesToTypeSpec := by
  intro n E ts hts s r s' h
  simp only [argtypesToType] at h
  obtain ⟨o, s₁, ho, h⟩ := run_bind_inv h
  have key := argtypesToTypeParams_spec n E _ s o s₁ ho
  cases o with
  | none =>
    cases h
    obtain ⟨a, ha, -, w, hw, hb⟩ := key
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    obtain rfl := widened_ty (hts t ht).1 hw
    exact .inr ⟨rfl, _, ht, hb⟩
  | some fs =>
    obtain ⟨ks, hks, rfl⟩ := key
    obtain ⟨h1, h2⟩ := keptArgs_ty ts ks hts hks
    rw [h1] at h
    exact .inl ⟨h2, _, _, h⟩

end JuliaLean.Proofs.Compiler.src.typeutils
