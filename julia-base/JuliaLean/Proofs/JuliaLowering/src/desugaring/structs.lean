import JuliaLean.Registry.Types
import JuliaLean.JuliaLowering.src.desugaring.structs

/-!
`new` in inner constructors (`desugaring/structs.lean`): the type promises to initialize a number of
fields (`Base.datatype_min_ninitialized`), and every `new` must keep this promise.
-/

namespace JuliaLean.Proofs.JuliaLowering.src.desugaring.structs

open JuliaLean.JuliaLowering.structs

/-- The object has the promised number of fields and not too many, each with a value of the declared
type. The runtime never has to reject the allocation. -/
def Good (fields : List FTy) (minInit : Nat) : Except Err (List V) → Prop
  | .ok vs => minInit ≤ vs.length ∧ vs.length ≤ fields.length ∧ ∀ p ∈ vs.zip fields, p.1.isa p.2 = true
  | .error e => e ≠ .alloc

/-- Every `new` in a constructor keeps the promise of the type. -/
def newKeepsPromise : Prop :=
  ∀ (fields : List FTy) (news : List New) (i : Fin news.length) (log : List Int),
    Good fields (minInitialized fields news) ((construct fields news i).run log).1

/-- `struct X; a; b; X(a) = new(a;); end`, and the call `X(1)`. -/
theorem newKeepsPromise_refuted : ¬ newKeepsPromise := fun h =>
  h [.any, .any] [{ args := [.one 0 (.int 1)], semi := true }] ⟨0, by decide⟩ [] rfl

/-- `newKeepsPromise` when no `new` has a `;`. -/
def newKeepsPromisePlain : Prop :=
  ∀ (fields : List FTy) (news : List New) (i : Fin news.length) (log : List Int),
    (∀ c ∈ news, c.semi = false) →
    Good fields (minInitialized fields news) ((construct fields news i).run log).1

/-! ### Results of a computation -/

private def Spec (m : M α) (P : α → Prop) : Prop :=
  ∀ l, match (m.run l).1 with | .ok a => P a | .error e => e ≠ .alloc

private theorem Spec.pure {P : α → Prop} {a : α} (h : P a) : Spec (pure a) P := fun _ => h

private theorem Spec.throw {P : α → Prop} {e : Err} (h : e ≠ .alloc) : Spec (throw e : M α) P := fun _ => h

private theorem Spec.bind {m : M α} {f : α → M β} {P : α → Prop} {Q : β → Prop} (hm : Spec m P)
    (hf : ∀ a, P a → Spec (f a) Q) : Spec (m >>= f) Q := by
  intro l
  have hm := hm l
  have hb : ((m >>= f).run l) = match m.run l with
      | (.ok a, l) => (f a).run l
      | (.error e, l) => (.error e, l) := by
    show ExceptT.bindCont f (m.run l).1 (m.run l).2 = _
    rcases m.run l with ⟨r, l'⟩
    cases r <;> rfl
  rw [hb]
  rcases h : m.run l with ⟨r, l'⟩
  rw [h] at hm
  cases r with
  | ok a => exact hf a hm l'
  | error e => exact hm

private theorem spec_log (n : Int) : Spec (log n) fun _ => True := fun _ => trivial

private theorem spec_convert (t : FTy) (v : V) : Spec (newCallConvertArg t v) fun v => v.isa t = true := by
  unfold newCallConvertArg
  split
  · rename_i h; exact Spec.pure h
  · cases t <;> cases v <;> simp only [convert]
    all_goals first
      | exact Spec.pure rfl
      | exact Spec.throw (by simp)
      | (split
         · exact Spec.pure rfl
         · exact Spec.throw (by simp))

private def Typed (ts : List FTy) (vs : List V) : Prop := ∀ p ∈ vs.zip ts, p.1.isa p.2 = true

private theorem Typed.cons {t : FTy} {ts : List FTy} {v : V} {vs : List V} (h : v.isa t = true) (hs : Typed ts vs) :
    Typed (t :: ts) (v :: vs) := by
  intro p hp
  simp only [List.zip_cons_cons, List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact h
  · exact hs p hp

private theorem spec_convertArgs (as : List Arg) (ts : List FTy) (hs : as.any (·.isSplat) = false)
    (hn : as.length ≤ ts.length) : Spec (convertArgs ts as) fun vs => vs.length = as.length ∧ Typed ts vs := by
  induction as generalizing ts with
  | nil => cases ts <;> exact Spec.pure ⟨rfl, by simp [Typed]⟩
  | cons a as ih =>
    cases ts with
    | nil => simp at hn
    | cons t ts =>
      cases a with
      | splat => simp [Arg.isSplat] at hs
      | one n v =>
        refine Spec.bind (spec_log n) fun _ _ => Spec.bind (spec_convert t v) fun v hv => ?_
        refine Spec.bind (ih ts (by simpa [Arg.isSplat] using hs) (by simpa using hn)) fun vs hvs => ?_
        exact Spec.pure ⟨by simp [hvs.1], hvs.2.cons hv⟩

private theorem spec_convertAll (vs : List V) (ts : List FTy) (hn : vs.length = ts.length) :
    Spec (convertAll ts vs) fun ws => ws.length = ts.length ∧ Typed ts ws := by
  induction vs generalizing ts with
  | nil => cases ts <;> simp at hn; exact Spec.pure ⟨rfl, by simp [Typed]⟩
  | cons v vs ih =>
    cases ts with
    | nil => simp at hn
    | cons t ts =>
      refine Spec.bind (spec_convert t v) fun v hv => ?_
      refine Spec.bind (ih ts (by simpa using hn)) fun ws hws => ?_
      exact Spec.pure ⟨by simp [hws.1], hws.2.cons hv⟩

private theorem spec_tupleArgs (as : List Arg) : Spec (tupleArgs as) fun _ => True := by
  induction as with
  | nil => exact Spec.pure trivial
  | cons a as ih =>
    cases a <;>
      exact Spec.bind (spec_log _) fun _ _ => Spec.bind ih fun _ _ => Spec.pure trivial

private theorem spec_alloc {k : Nat} {vs : List V} {P : List V → Prop} (h : k ≤ vs.length) (hp : P vs) :
    Spec (alloc k vs) P := by
  unfold alloc
  rw [if_neg (by omega)]
  exact Spec.pure hp

/-! ### The number of fields -/

private theorem fold_le (news : List New) (m : Nat) :
    let r := news.foldl (fun m c => match newMinInitialized c with | none => m | some n => min m n) m
    r ≤ m ∧ ∀ c ∈ news, ∀ n, newMinInitialized c = some n → r ≤ n := by
  induction news generalizing m with
  | nil => simp
  | cons c news ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (match newMinInitialized c with | none => m | some n => min m n)
    refine ⟨Nat.le_trans h1 ?_, ?_⟩
    · split <;> omega
    · intro d hd n hn
      rcases List.mem_cons.1 hd with rfl | hd
      · rw [hn] at h1 ⊢; exact Nat.le_trans h1 (Nat.min_le_right ..)
      · exact h2 d hd n hn

theorem newKeepsPromisePlain_proven : newKeepsPromisePlain := by
  intro fields news i l hsemi
  have hmem : news[i] ∈ news := List.getElem_mem _
  obtain ⟨h1, h2⟩ := fold_le news fields.length
  change minInitialized fields news ≤ _ at h1
  change ∀ c ∈ news, ∀ n, newMinInitialized c = some n → minInitialized fields news ≤ n at h2
  have h2 := h2 _ hmem
  have hs := hsemi _ hmem
  unfold construct
  generalize minInitialized fields news = k at *
  generalize news[i] = c at *
  suffices h : Spec (runNew fields k c) fun vs => k ≤ vs.length ∧ vs.length ≤ fields.length ∧ Typed fields vs by
    have h := h l
    simp only [Good]
    split <;> simp_all [Typed]
  unfold runNew
  simp only [pure_bind]
  split
  · exact Spec.bind (P := fun _ => False) (Spec.throw (by simp)) fun _ h => h.elim
  rename_i hn
  by_cases hsp : c.args.any (·.isSplat) = true
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, if_false]
    refine Spec.bind (spec_tupleArgs _) fun vs _ => ?_
    split
    · exact Spec.bind (P := fun _ => False) (Spec.throw (by simp)) fun _ h => h.elim
    split
    · exact Spec.bind (P := fun _ => False) (Spec.throw (by simp)) fun _ h => h.elim
    refine Spec.bind (spec_convertAll vs fields (by omega)) fun ws hws => ?_
    exact spec_alloc (by omega) ⟨by omega, by omega, hws.2⟩
  · have hsp : c.args.any (·.isSplat) = false := by simpa using hsp
    have hf : c.args.filter (!·.isSplat) = c.args := by
      rw [List.filter_eq_self]
      intro a ha
      have := (List.any_eq_false.1 hsp) a ha
      simpa using this
    rw [hf] at hn
    have hk := h2 c.args.length (by simp [newMinInitialized, hsp, hs])
    simp only [hsp, Bool.not_false, if_true]
    refine Spec.bind (spec_convertArgs c.args fields hsp (by omega)) fun ws hws => ?_
    exact spec_alloc (by omega) ⟨by omega, by omega, hws.2⟩

/-! ### Registry -/

open JuliaLean.Registry

private def src : String := "JuliaLowering/src/desugaring.jl"
private def fns : List String := ["_constructor_min_initialized(ex)", "_new_call_convert_arg(ctx, full_struct_type, field_type, field_index, val)",
  "_rewrite_ctor_new_calls(ctx, ex0, global_struct_name, ctor_sparams, struct_typevars, ctor_self, field_types)"]

/-- Registry entries of the structs in `desugaring.jl`. -/
def entries : List Entry := [
  { id := "lowering-new-semicolon-min-initialized", juliaFile := src, juliaFns := fns,
    statement := "Every `new` in an inner constructor that returns an object initializes at least the number of fields that the type promises, and at most all fields. The values have the declared types, and the runtime never rejects the allocation.",
    source := "invariant: Base.datatype_min_ninitialized is a lower bound for every object", status := .refuted,
    prop := ``newKeepsPromise, thm := some ``newKeepsPromise_refuted,
    issue := "none found; related #62558 (queries in bugs/lowering-new-semicolon-min-initialized.yaml)",
    notes := "Counterexample: X(1) for struct X; a; b; X(a) = new(a;); end." },
  { id := "lowering-new-min-initialized", juliaFile := src, juliaFns := fns,
    statement := "The same, when no `new` has a semicolon.",
    source := "invariant: Base.datatype_min_ninitialized is a lower bound for every object", status := .proven,
    prop := ``newKeepsPromisePlain, thm := some ``newKeepsPromisePlain_proven,
    notes := "Covers splats and fields of the types Any, Int and Float64. Type parameters and a `new` inside another `new` are not in the model." }
]

end JuliaLean.Proofs.JuliaLowering.src.desugaring.structs
