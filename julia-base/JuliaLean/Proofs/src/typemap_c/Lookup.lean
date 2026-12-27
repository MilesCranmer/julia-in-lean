import Lean
import JuliaLean.Proofs.src.typemap_c.Post

/-!
Every entry that a lookup finds in a typemap was filed in it, and is valid in the world of the lookup.
-/

namespace JuliaLean.Proofs.src.typemap_c

open JuliaLean.C

variable {α β : Type}

/-- `e` is filed somewhere in the typemap. -/
inductive Mem (e : TypemapEntry) : Typemap → Prop
  | entries {es} : e ∈ es → Mem e (.entries es)
  | memory {l k m} : (k, m) ∈ l → Mem e m → Mem e (.memory l)
  | arg1 {a b c d l y k m} : (k, m) ∈ a → Mem e m → Mem e (.level a b c d l y)
  | targ {a b c d l y k m} : (k, m) ∈ b → Mem e m → Mem e (.level a b c d l y)
  | name1 {a b c d l y k m} : (k, m) ∈ c → Mem e m → Mem e (.level a b c d l y)
  | tname {a b c d l y k m} : (k, m) ∈ d → Mem e m → Mem e (.level a b c d l y)
  | linear {a b c d l y} : e ∈ l → Mem e (.level a b c d l y)
  | any {a b c d l y} : Mem e y → Mem e (.level a b c d l y)

def Live (w : Nat) (e : TypemapEntry) : Prop := e.minWorld ≤ w ∧ w ≤ e.maxWorld

theorem live_of {w : Nat} {e : TypemapEntry}
    (h : ¬(decide (w < e.minWorld) || decide (w > e.maxWorld)) = true) : Live w e := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at h
  exact ⟨h.1, h.2⟩

/-- A result of a scan of `es` in the world `w`. -/
def Found (es : List TypemapEntry) (w : Nat) (o : Option TypemapEntry) : Prop :=
  ∀ e, o = some e → e ∈ es ∧ Live w e

/-- Go through a computation that gives a result only at its `return`s. -/
macro "post_walk" : tactic => `(tactic| repeat' first
  | exact post_error
  | exact post_budget
  | refine post_ite (fun _ => ?_) (fun _ => ?_)
  | (refine post_pure ?_)
  | (refine post_bind' fun _ => ?_)
  | (dsimp only; split))

/-- `x` can give `a`. -/
def Gives {α : Type} (x : CM α) (a : α) : Prop := ∃ s s', x.run s = .ok (a, s')

theorem post_gives (x : CM α) : Post x (Gives x) := fun s _ s' h => ⟨s, s', h⟩

/-- The signature of `e` accepts the arguments, by the test that fits its kind. -/
def Accepts (T : Types) (ops : GfOps) (arg1 : Val) (args : List Val) (nargs : Nat) (e : TypemapEntry) :
    Prop :=
  if e.isleafsig then sigMatchLeaf arg1 args e.sig.params nargs = true
  else if e.issimplesig then
    ∃ n, Gives (sigMatchSimple n T ops arg1 args nargs e.sig.params e.va e.sig.nparams) true
  else Gives (ops.tuple1Isa arg1 args nargs e.sig) true

/-- `e` may serve the call: its signature accepts the arguments, and no guard signature does. -/
def Serves (T : Types) (ops : GfOps) (arg1 : Val) (args : List Val) (nargs : Nat) (e : TypemapEntry) :
    Prop :=
  Accepts T ops arg1 args nargs e ∧ ∀ g ∈ e.guardsigs, Gives (ops.tuple1Isa arg1 args nargs g) false

theorem post_guards {gs : List Val} {f : Val → CM Bool} :
    Post (forIn gs false fun g guarded => do
        if ← f g then pure (ForInStep.done true) else pure (ForInStep.yield guarded))
      fun r => r = false → ∀ g ∈ gs, Gives (f g) false := by
  induction gs with
  | nil => rw [List.forIn_nil]; exact post_pure (by simp)
  | cons a l ih =>
    rw [List.forIn_cons]
    refine post_bind (Q := fun r => r = .done true ∨ (r = .yield false ∧ Gives (f a) false)) ?_ ?_
    · refine post_bind (post_gives _) fun b hb => post_ite (fun _ => post_pure (.inl rfl)) fun h => ?_
      rw [Bool.not_eq_true] at h
      exact post_pure (.inr ⟨rfl, h ▸ hb⟩)
    · rintro _ (rfl | ⟨rfl, ha⟩)
      · exact post_pure (by simp)
      · refine ih.mono fun r hr h g hg => ?_
        rcases List.mem_cons.1 hg with rfl | hg
        · exact ha
        · exact hr h g hg

theorem accepts_leaf {T ops arg1 args nargs} {e : TypemapEntry} (h : e.isleafsig = true)
    (hm : sigMatchLeaf arg1 args e.sig.params nargs = true) : Accepts T ops arg1 args nargs e := by
  rw [Accepts, ite_eq_left h]; exact hm

theorem accepts_simple {n T ops arg1 args nargs} {e : TypemapEntry} {b : Bool} (h : ¬e.isleafsig = true)
    (h' : e.issimplesig = true)
    (hb : Gives (sigMatchSimple n T ops arg1 args nargs e.sig.params e.va e.sig.nparams) b) (ht : b = true) :
    Accepts T ops arg1 args nargs e := by
  subst ht; rw [Accepts, ite_eq_right h, ite_eq_left h']; exact ⟨n, hb⟩

theorem accepts_any {T ops arg1 args nargs} {e : TypemapEntry} {b : Bool} (h : ¬e.isleafsig = true)
    (h' : ¬e.issimplesig = true) (hb : Gives (ops.tuple1Isa arg1 args nargs e.sig) b) (ht : b = true) :
    Accepts T ops arg1 args nargs e := by
  subst ht; rw [Accepts, ite_eq_right h, ite_eq_right h']; exact hb

theorem entryAssocExact_found (n : Nat) (T : Types) (ops : GfOps) (es : List TypemapEntry)
    (arg1 : Val) (args : List Val) (nargs w : Nat) :
    Post (jlTypemapEntryAssocExact n T ops es arg1 args nargs w) fun o =>
      Found es w o ∧ ∀ e, o = some e → Serves T ops arg1 args nargs e := by
  unfold jlTypemapEntryAssocExact
  refine post_bind (Q := fun r => ∀ o, r.1 = some o →
    Found es w o ∧ ∀ e, o = some e → Serves T ops arg1 args nargs e) ?_ ?_
  · refine post_forIn _ (by simp) fun e he b _ => ?_
    dsimp only
    refine post_ite (fun _ => post_pure (by simp [stepState])) fun hw => ?_
    have hf : Serves T ops arg1 args nargs e → ∀ o, some (some e) = some o →
        Found es w o ∧ ∀ e, o = some e → Serves T ops arg1 args nargs e := by
      rintro hu _ ⟨⟩; exact ⟨by rintro _ ⟨⟩; exact ⟨he, live_of hw⟩, by rintro _ ⟨⟩; exact hu⟩
    repeat' first
      | refine post_ite (fun _ => ?_) (fun _ => ?_)
      | refine post_pure ?_
      | refine post_bind (post_guards (f := (ops.tuple1Isa arg1 args nargs ·))) fun r hr => ?_
      | refine post_bind (post_gives _) fun _ _ => ?_
    all_goals first
      | exact hf ⟨accepts_leaf ‹_› ‹_›, hr (by simpa using ‹(!_) = true›)⟩
      | exact hf ⟨accepts_simple ‹_› ‹_› ‹_› ‹_›, hr (by simpa using ‹(!_) = true›)⟩
      | exact hf ⟨accepts_any ‹_› ‹_› ‹_› ‹_›, hr (by simpa using ‹(!_) = true›)⟩
      | simp [stepState]
  · intro r hr
    dsimp only
    split
    · exact post_pure (hr _ ‹_›)
    · exact post_pure (by simp [Found])

theorem entryAssocByType_found (n : Nat) (T : Types) (ops : GfOps) (es : List TypemapEntry)
    (search : TypemapAssoc) :
    Post (jlTypemapEntryAssocByType n T ops es search) fun r =>
      Found es search.world r.1 ∧ r.2.world = search.world := by
  unfold jlTypemapEntryAssocByType
  dsimp only
  refine post_bind (Q := fun r => r.2.world = search.world ∧
      ∀ o, r.1 = some o → Found es search.world o.1 ∧ o.2.world = search.world) ?_ ?_
  · refine post_forIn _ (by simp) fun e he b hb => ?_
    refine post_ite (fun _ => post_pure (by simp [stepState, hb.1])) fun hw => ?_
    rw [hb.1] at hw
    have hf : ∀ s : TypemapAssoc, s.world = search.world →
        ∀ o, some (some e, s) = some o → Found es search.world o.1 ∧ o.2.world = search.world := by
      rintro s hs _ ⟨⟩; exact ⟨by rintro _ ⟨⟩; exact ⟨he, live_of hw⟩, hs⟩
    post_walk <;> first
      | exact ⟨hb.1, hf _ hb.1⟩
      | simp [stepState, hb.1]
  · intro r hr
    split
    · exact post_pure (hr.2 _ ‹_›)
    · exact post_pure ⟨by simp [Found], hr.1⟩

theorem entryLookupByType_found (ops : GfOps) (es : List TypemapEntry) (search : TypemapAssoc) :
    Post (jlTypemapEntryLookupByType ops es search) (Found es search.world) := by
  unfold jlTypemapEntryLookupByType
  refine post_bind (Q := fun r => ∀ o, r.1 = some o → Found es search.world o) ?_ ?_
  · refine post_forIn _ (by simp) fun e he b _ => ?_
    dsimp only
    refine post_ite (fun _ => post_pure (by simp [stepState])) fun hw => ?_
    have hf : ∀ o, some (some e) = some o → Found es search.world o := by
      rintro _ ⟨⟩ _ ⟨⟩; exact ⟨he, live_of hw⟩
    post_walk <;> first | exact hf | simp [stepState]
  · intro r hr
    dsimp only
    split
    · exact post_pure (hr _ ‹_›)
    · exact post_pure (by simp [Found])

/-- Every entry of `ml` is an entry of `map`. -/
abbrev Sub (ml map : Typemap) : Prop := ∀ e, Mem e ml → Mem e map

theorem sub_empty (map : Typemap) : Sub (.entries []) map := by
  rintro e (h | _); cases h

theorem sub_memory {l : List (MtKey × Typemap)} {map : Typemap} (h : Sub (.memory l) map) {k m}
    (hm : (k, m) ∈ l) : Sub m map := fun e he => h e (.memory hm he)

theorem hashLookup_sub {n : Nat} {T : Types} {l : List (MtKey × Typemap)} {key : MtKey} {map : Typemap}
    (h : ∀ k m, (k, m) ∈ l → Sub m map) : Post (mtcacheHashLookup n T l key) (Sub · map) := by
  unfold mtcacheHashLookup
  refine post_bind' fun p => ?_
  split
  · exact post_pure (sub_empty map)
  · refine post_pure ?_
    rename_i p
    by_cases hp : p < l.length
    · rw [getElem!_pos l p hp]
      exact h l[p].1 _ (List.getElem_mem hp)
    · rw [getElem!_neg l p hp]
      exact sub_empty map

/-- A result of a lookup in `map` for the world `w`, and the search state after it. -/
abbrev Res (map : Typemap) (w : Nat) (r : Option TypemapEntry × TypemapAssoc) : Prop :=
  (∀ e, r.1 = some e → Mem e map ∧ Live w e) ∧ r.2.world = w

theorem res_none {map : Typemap} {w : Nat} {s : TypemapAssoc} (h : s.world = w) : Res map w (none, s) :=
  ⟨by simp, h⟩

/-- The state of a loop that returns from the lookup. -/
abbrev LoopRes (map : Typemap) (w : Nat) (r : Option (Option TypemapEntry × TypemapAssoc)) : Prop :=
  ∀ o, r = some o → Res map w o

theorem loopRes_none {map : Typemap} {w : Nat} : LoopRes map w none := by simp [LoopRes]
theorem loopRes_some {map : Typemap} {w : Nat} {o} (h : Res map w o) : LoopRes map w (some o) := by
  rintro _ ⟨⟩; exact h

theorem res_found {map : Typemap} {es : List TypemapEntry} {w : Nat} {s : TypemapAssoc} {o}
    (h : Found es w o) (hm : ∀ e ∈ es, Mem e map) (hs : s.world = w) : Res map w (o, s) :=
  ⟨fun e he => ⟨hm e (h e he).1, (h e he).2⟩, hs⟩

theorem entryAssoc_res {n T ops} {map : Typemap} {es : List TypemapEntry} {w : Nat} {s : TypemapAssoc}
    (hm : ∀ e ∈ es, Mem e map) (hs : s.world = w) :
    Post (jlTypemapEntryAssocByType n T ops es s) (Res map w) := by
  subst hs
  exact (entryAssocByType_found n T ops es s).mono fun r hr => res_found hr.1 hm hr.2

theorem entryLookup_res {ops} {map : Typemap} {es : List TypemapEntry} {w : Nat} {s : TypemapAssoc}
    (hm : ∀ e ∈ es, Mem e map) (hs : s.world = w) :
    Post (jlTypemapEntryLookupByType ops es s) fun o => Res map w (o, s) := by
  subst hs
  exact (entryLookupByType_found ops es s).mono fun r hr => res_found hr hm rfl

/-- The invariants of the loops in a lookup: over a cache, and up a chain of supertypes. -/
theorem post_loop {map : Typemap} {w : Nat} {l : List α} {s : TypemapAssoc}
    {f : α → Option (Option TypemapEntry × TypemapAssoc) × TypemapAssoc → CM (ForInStep _)}
    {k : Option (Option TypemapEntry × TypemapAssoc) × TypemapAssoc → CM β} {P : β → Prop}
    (hs : s.world = w)
    (step : ∀ a ∈ l, ∀ r s, s.world = w → LoopRes map w r →
      Post (f a (r, s)) fun x => LoopRes map w (stepState x).1 ∧ (stepState x).2.world = w)
    (hk : ∀ r s, LoopRes map w r → s.world = w → Post (k (r, s)) P) :
    Post (forIn l (none, s) f >>= k) P :=
  post_bind (post_forIn (fun r : Option (Option TypemapEntry × TypemapAssoc) × TypemapAssoc =>
    LoopRes map w r.1 ∧ r.2.world = w) ⟨loopRes_none, hs⟩
    fun a ha b hb => step a ha b.1 b.2 hb.2 hb.1) fun r hr => hk r.1 r.2 hr.1 hr.2

theorem post_chain {map : Typemap} {w : Nat} {l : List α} {s : TypemapAssoc} {t : Option Val × Nat}
    {f : α → Option (Option TypemapEntry × TypemapAssoc) × TypemapAssoc × Option Val × Nat →
      CM (ForInStep _)}
    {k : Option (Option TypemapEntry × TypemapAssoc) × TypemapAssoc × Option Val × Nat → CM β}
    {P : β → Prop} (hs : s.world = w)
    (step : ∀ a ∈ l, ∀ r s t, s.world = w → LoopRes map w r →
      Post (f a (r, s, t)) fun x => LoopRes map w (stepState x).1 ∧ (stepState x).2.1.world = w)
    (hk : ∀ r s t, LoopRes map w r → s.world = w → Post (k (r, s, t)) P) :
    Post (forIn l (none, s, t) f >>= k) P :=
  post_bind (post_forIn (fun r : Option (Option TypemapEntry × TypemapAssoc) × TypemapAssoc × Option Val × Nat =>
    LoopRes map w r.1 ∧ r.2.1.world = w) ⟨loopRes_none, hs⟩
    fun a ha b hb => step a ha b.1 b.2.1 b.2.2 hb.2 hb.1) fun r hr => hk r.1 r.2.1 r.2.2 hr.1 hr.2

/-! A `do` block binds what follows an `if` or a `match` to a local function. These rules prove a claim about
that function once. -/

def letIn {α : Sort u} {γ : Sort v} (x : α) (f : α → γ) : γ := f x

open Lean Elab Tactic Meta in
/-- Write the `have x := v; b` at the start of the computation in the goal as `letIn v fun x => b` when
`v` is a function, and put `v` in the place of `x` otherwise. -/
elab "post_let" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let .app (.app p x) P := t | throwError "not a Post: {t}"
  let .letE n ty v b _ := x.consumeMData | throwError "no `have`"
  let x' ← if ty.isForall then mkAppM ``letIn #[v, .lam n ty b .default] else pure (b.instantiate1 v)
  replaceMainGoal [← g.replaceTargetDefEq (.app (.app p x') P)]

open Lean Elab Tactic Meta in
/-- Fail unless the computation in the goal is a call of `c`, or a bind whose first step is one. With `last`,
only a call will do. -/
elab "post_at " last:("last ")? c:ident : tactic => withMainContext do
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  let .app (.app _ x) _ := t | throwError "not a Post"
  let mut x := x.consumeMData
  let n ← realizeGlobalConstNoOverload c
  if last.isNone && n != ``Bind.bind && x.isAppOf ``Bind.bind then x := x.getArg! 4
  unless x.consumeMData.isAppOf n do throwError "not a call of {n}"

open Lean Elab Tactic Meta in
/-- The goal is about a call of a local function: apply the hypothesis about that function. -/
elab "post_jump" : tactic => withMainContext do
  let g ← getMainGoal
  let .app (.app _ x) _ := (← instantiateMVars (← g.getType)).consumeMData | throwError "not a Post"
  let f := x.getAppFn
  unless f.isFVar do throwError "not a call of a local function"
  for h in (← getLCtx) do
    let ty ← instantiateMVars h.type
    if let .app (.app p y) _ := ty.getForallBody then
      if p.getAppFn.isConstOf ``Post && y.getAppFn == f then
        replaceMainGoal (← g.apply h.toExpr)
        return
  throwError "no hypothesis"

theorem post_jp1 {α : Sort u} {g : α → CM β} {f : (α → CM β) → CM β} {P : β → Prop}
    (hg : ∀ a, Post (g a) P) (hf : ∀ jp : α → CM β, (∀ a, Post (jp a) P) → Post (f jp) P) :
    Post (letIn g f) P := hf g hg

theorem post_jp2 {α : Sort u} {γ : Sort v} {g : α → γ → CM β} {f : (α → γ → CM β) → CM β} {P : β → Prop}
    (hg : ∀ a b, Post (g a b) P) (hf : ∀ jp : α → γ → CM β, (∀ a b, Post (jp a b) P) → Post (f jp) P) :
    Post (letIn g f) P := hf g hg

theorem post_jp3 {α : Sort u} {γ : Sort v} {δ : Sort w} {g : α → γ → δ → CM β}
    {f : (α → γ → δ → CM β) → CM β} {P : β → Prop} (hg : ∀ a b c, Post (g a b c) P)
    (hf : ∀ jp : α → γ → δ → CM β, (∀ a b c, Post (jp a b c) P) → Post (f jp) P) :
    Post (letIn g f) P := hf g hg

theorem post_jpS (w : Nat) {α : Sort u} {g : α → TypemapAssoc → CM β}
    {f : (α → TypemapAssoc → CM β) → CM β} {P : β → Prop}
    (hg : ∀ a s, s.world = w → Post (g a s) P)
    (hf : ∀ jp : α → TypemapAssoc → CM β, (∀ a s, s.world = w → Post (jp a s) P) → Post (f jp) P) :
    Post (letIn g f) P := hf g hg

theorem post_jpM (map : Typemap) {α : Sort u} {g : α → Typemap → CM β}
    {f : (α → Typemap → CM β) → CM β} {P : β → Prop}
    (hg : ∀ a m, Sub m map → Post (g a m) P)
    (hf : ∀ jp : α → Typemap → CM β, (∀ a m, Sub m map → Post (jp a m) P) → Post (f jp) P) :
    Post (letIn g f) P := hf g hg

/-- `s.world` is the world of the lookup. -/
macro "world" : tactic => `(tactic| (first | assumption | exact Eq.refl _))
/-- The entries of a part of the typemap are entries of the typemap. -/
macro "sub" : tactic => `(tactic| (first
  | assumption
  | exact sub_memory (by assumption) (by assumption)
  | exact (fun _ _ h _ => .arg1 h) | exact (fun _ _ h _ => .targ h)
  | exact (fun _ _ h _ => .name1 h) | exact (fun _ _ h _ => .tname h)
  | exact fun _ h => .name1 (by assumption) h | exact fun _ h => .tname (by assumption) h
  | exact fun _ _ h => sub_memory (by assumption) h
  | exact (fun _ h => .any h) | exact (fun _ h => .linear h)))

set_option maxHeartbeats 2000000 in
theorem assocByType_res (n : Nat) (T : Types) (ops : GfOps) (map : Typemap) (search : TypemapAssoc)
    (offs : Nat) (subtype : Bool) :
    Post (jlTypemapAssocByType n T ops map search offs subtype) (Res map search.world) := by
  induction n generalizing map search offs subtype with
  | zero => unfold jlTypemapAssocByType; exact post_budget
  | succ n ih =>
    have ih' : ∀ {ml s offs sub}, Sub ml map → s.world = search.world →
        Post (jlTypemapAssocByType n T ops ml s offs sub) (Res map search.world) := by
      intro ml s offs sub h hs
      refine (ih ml s offs sub).mono fun r hr => ⟨fun e he => ?_, hr.2.trans hs⟩
      have := hr.1 e he
      exact ⟨h e this.1, hs ▸ this.2⟩
    unfold jlTypemapAssocByType
    cases map with
    | entries es =>
      dsimp only
      refine post_ite (fun _ => entryAssoc_res (fun _ h => .entries h) rfl) fun _ => ?_
      exact post_bind (entryLookup_res (fun _ h => .entries h) rfl) fun _ hr => post_pure hr
    | memory l =>
      dsimp only
      refine post_loop (map := .memory l) rfl (fun x hx r s hs hr => ?_) fun r s hr hs => ?_
      · refine post_bind (ih' (fun _ h => .memory hx h) hs) fun o ho => ?_
        exact post_ite (fun _ => post_pure ⟨loopRes_some ho, ho.2⟩)
          fun _ => post_pure ⟨loopRes_none, ho.2⟩
      · dsimp only
        split
        · exact post_pure (hr _ rfl)
        · exact post_pure (res_none hs)
    | level a b c d l y =>
      dsimp (config := { zeta := false, zetaHave := false }) only
      post_let
      repeat' with_reducible first
        | post_let
        | (post_jump <;> first | world | sub)
        | (post_at letIn; first
            | refine post_jpS search.world (fun _ s hs => ?_) fun jp hjp => ?_
            | refine post_jpM (.level a b c d l y) (fun _ ml hml => ?_) fun jp hjp => ?_
            | refine post_jp1 (fun _ => ?_) fun jp hjp => ?_
            | refine post_jp2 (fun _ _ => ?_) fun jp hjp => ?_
            | refine post_jp3 (fun _ _ _ => ?_) fun jp hjp => ?_)
        | refine post_ite (fun _ => ?_) (fun _ => ?_)
        | (post_at outOfBudget; first | exact post_budget | exact post_bind post_budget fun _ h => h.elim)
        | (post_at mtcacheHashLookup; refine post_bind (hashLookup_sub (map := .level a b c d l y) (by sub)) fun ml hml => ?_)
        | (post_at last jlTypemapAssocByType; refine ih' ?_ ?_ <;> first | world | sub)
        | (post_at jlTypemapAssocByType
           refine post_bind (ih' (by sub) (by world)) fun o ho => ?_
           have ho2 := ho.2; obtain ⟨li, s'⟩ := o)
        | (post_at jlTypemapEntryAssocByType
           refine post_bind (entryAssoc_res (map := .level a b c d l y) (w := search.world) (by sub) (by world)) fun o ho => ?_
           have ho2 := ho.2; obtain ⟨li, s'⟩ := o)
        | (post_at jlTypemapEntryLookupByType
           refine post_bind (entryLookup_res (map := .level a b c d l y) (w := search.world) (by sub) (by world)) fun o ho => ?_)
        | (post_at forIn; first
            | refine post_loop (map := .level a b c d l y) (w := search.world) (by world) (fun x hx r s hs hr => ?_)
                fun r s hr hs => ?_
            | refine post_chain (map := .level a b c d l y) (w := search.world) (by world) (fun x hx r s t hs hr => ?_)
                fun r s t hr hs => ?_)
        | (post_at last pure; refine post_pure ?_; try dsimp only [stepState]; first
            | assumption
            | (refine res_none ?_; world)
            | (refine ‹LoopRes _ _ _› _ ?_; first | exact Eq.refl _ | assumption)
            | (refine ⟨loopRes_none, ?_⟩; world)
            | (refine ⟨loopRes_some ?_, ?_⟩ <;> assumption))
        | (post_at Bind.bind; refine post_bind' fun _ => ?_)
        | split
        | dsimp only
      all_goals first | exact ho | exact res_none hs | exact hr _ ‹_›

/-- A result of a lookup by values in `map` for the world `w`. `U` says that the entry may serve the call. -/
abbrev Hit (U : TypemapEntry → Prop) (map : Typemap) (w : Nat) (o : Option TypemapEntry) : Prop :=
  ∀ e, o = some e → Mem e map ∧ Live w e ∧ U e

abbrev LoopHit (U : TypemapEntry → Prop) (map : Typemap) (w : Nat) (r : Option (Option TypemapEntry)) : Prop :=
  ∀ o, r = some o → Hit U map w o

theorem hit_none {U} {map : Typemap} {w : Nat} : Hit U map w none := by simp [Hit]
theorem loopHit_none {U} {map : Typemap} {w : Nat} : LoopHit U map w none := by simp [LoopHit]
theorem loopHit_some {U} {map : Typemap} {w : Nat} {o} (h : Hit U map w o) : LoopHit U map w (some o) := by
  rintro _ ⟨⟩; exact h

theorem post_loopHit (U) (map : Typemap) (w : Nat) {σ : Type} {l : List α} {s : σ}
    {f : α → Option (Option TypemapEntry) × σ → CM (ForInStep _)}
    {k : Option (Option TypemapEntry) × σ → CM β} {P : β → Prop}
    (step : ∀ a ∈ l, ∀ r s, LoopHit U map w r →
      Post (f a (r, s)) fun x => LoopHit U map w (stepState x).1)
    (hk : ∀ r s, LoopHit U map w r → Post (k (r, s)) P) :
    Post (forIn l (none, s) f >>= k) P :=
  post_bind (post_forIn (fun r : Option (Option TypemapEntry) × σ => LoopHit U map w r.1) loopHit_none
    fun a ha b hb => step a ha b.1 b.2 hb) fun r hr => hk r.1 r.2 hr

theorem entryExact_hit {n T ops arg1 args nargs} {map : Typemap} {es : List TypemapEntry} {w : Nat}
    (hm : ∀ e ∈ es, Mem e map) :
    Post (jlTypemapEntryAssocExact n T ops es arg1 args nargs w) (Hit (Serves T ops arg1 args nargs) map w) :=
  (entryAssocExact_found n T ops es arg1 args nargs w).mono fun _ h e he => ⟨hm e (h.1 e he).1, (h.1 e he).2, h.2 e he⟩

set_option maxHeartbeats 2000000 in
theorem assocExact_hit (n : Nat) (T : Types) (ops : GfOps) (map : Typemap) (arg1 : Val) (args : List Val)
    (nargs offs w : Nat) :
    Post (jlTypemapAssocExact n T ops map arg1 args nargs offs w) (Hit (Serves T ops arg1 args nargs) map w) := by
  induction n generalizing map offs with
  | zero => unfold jlTypemapAssocExact; exact post_budget
  | succ n ih =>
    have ih' : ∀ {ml offs}, Sub ml map →
        Post (jlTypemapAssocExact n T ops ml arg1 args nargs offs w) (Hit (Serves T ops arg1 args nargs) map w) := fun h =>
      (ih _ _).mono fun r hr e he => ⟨h e (hr e he).1, (hr e he).2⟩
    unfold jlTypemapAssocExact
    cases map with
    | entries es => exact entryExact_hit fun _ h => .entries h
    | memory l => exact post_pure hit_none
    | level a b c d l y =>
      dsimp (config := { zeta := false, zetaHave := false }) only
      repeat' with_reducible first
        | post_let
        | (post_jump <;> sub)
        | (post_at letIn; first
            | refine post_jpM (.level a b c d l y) (fun _ ml hml => ?_) fun jp hjp => ?_
            | refine post_jp1 (fun _ => ?_) fun jp hjp => ?_
            | refine post_jp2 (fun _ _ => ?_) fun jp hjp => ?_)
        | refine post_ite (fun _ => ?_) (fun _ => ?_)
        | (post_at outOfBudget; first | exact post_budget | exact post_bind post_budget fun _ h => h.elim)
        | (post_at mtcacheHashLookup
           refine post_bind (hashLookup_sub (map := .level a b c d l y) (by sub)) fun ml hml => ?_)
        | (post_at last jlTypemapAssocExact; refine ih' ?_; sub)
        | (post_at jlTypemapAssocExact; refine post_bind (ih' (by sub)) fun o ho => ?_)
        | (post_at jlTypemapEntryAssocExact
           refine post_bind (entryExact_hit (map := .level a b c d l y) (by sub)) fun o ho => ?_)
        | (post_at forIn
           refine post_loopHit (Serves T ops arg1 args nargs) (.level a b c d l y) w (fun x hx r s hr => ?_) fun r s hr => ?_)
        | (post_at last pure; refine post_pure ?_; try dsimp only [stepState])
        | (post_at Bind.bind; refine post_bind' fun _ => ?_)
        | split
        | dsimp only
      all_goals first | exact ho | exact loopHit_none | exact loopHit_some ho | exact hr _ ‹_›

end JuliaLean.Proofs.src.typemap_c
