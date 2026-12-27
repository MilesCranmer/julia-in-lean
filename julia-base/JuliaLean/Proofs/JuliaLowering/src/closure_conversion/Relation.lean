import JuliaLean.JuliaLowering.src.closure_conversion.Semantics

/-!
How the states of `evalS` and `evalT` belong together.

`β` says which cells of `evalS` have a box in `evalT`, and of which variable. A cell without a box is
a slot of its function. When a closure captured it, the cell is frozen, and the closure has a copy of
the value.
-/

namespace JuliaLean.Proofs.JuliaLowering.src.closure_conversion

open JuliaLean.JuliaLowering.scope

/-! ### Enough fuel -/

/-- `f` is `a` from some fuel on. -/
def Ev (f : Nat → α) (a : α) : Prop := ∃ m, ∀ k, m ≤ k → f k = a

theorem Ev.const (a : α) : Ev (fun _ => a) a := ⟨0, fun _ _ => rfl⟩

theorem Ev.succ {f : Nat → α} (h : Ev (fun k => f (k + 1)) a) : Ev f a := by
  obtain ⟨m, h⟩ := h
  refine ⟨m + 1, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact h j (by omega)

theorem Ev.bind {f : Nat → α} {g : Nat → α → γ} (h : Ev f a) (h' : Ev (fun k => g k a) b) :
    Ev (fun k => g k (f k)) b := by
  obtain ⟨m, h⟩ := h
  obtain ⟨m', h'⟩ := h'
  exact ⟨max m m', fun k hk => by
    show g k (f k) = b
    rw [h k (by omega)]; exact h' k (by omega)⟩

theorem Ev.congr {f g : Nat → α} (h : Ev f a) (e : ∀ k, g k = f k) : Ev g a := by
  obtain ⟨m, h⟩ := h
  exact ⟨m, fun k hk => by rw [e, h k hk]⟩

/-! ### Association lists -/

theorem look_put [BEq κ] [LawfulBEq κ] [DecidableEq κ] (d : List (κ × α)) (k k' : κ) (v : α) :
    look (put d k v) k' = if k' = k then some v else look d k' := by
  induction d with
  | nil =>
    by_cases h : k' = k
    · simp [look, put, List.lookup, h]
    · have : (k' == k) = false := by simpa using h
      simp [look, put, List.lookup, h, this]
  | cons p d ih =>
    obtain ⟨k₀, v₀⟩ := p
    simp only [look] at ih
    by_cases h : k₀ = k
    · subst h
      by_cases h' : k' = k₀
      · simp [look, put, List.lookup, h']
      · have : (k' == k₀) = false := by simpa using h'
        simp [look, put, List.lookup, h', this]
    · have e : (k₀ == k) = false := by simpa using h
      by_cases h' : k' = k₀
      · subst h'
        simp [look, put, List.lookup, h, e]
      · have : (k' == k₀) = false := by simpa using h'
        simp [look, put, List.lookup, e, this, ih]

theorem look_filter_ne (d : List (Nat × α)) (k k' : Nat) :
    look (d.filter (·.1 != k)) k' = if k' = k then none else look d k' := by
  induction d with
  | nil => simp [look, List.lookup]
  | cons p d ih =>
    obtain ⟨k₀, v₀⟩ := p
    simp only [look] at ih
    by_cases h : k₀ = k
    · subst h
      by_cases h' : k' = k₀
      · subst h'; simpa [look, List.filter] using ih
      · have : (k' == k₀) = false := by simpa using h'
        simp [look, List.filter, List.lookup, h', this, ih]
    · have e : (k₀ != k) = true := by simpa using h
      by_cases h' : k' = k₀
      · subst h'
        simp [look, List.filter, List.lookup, e, h]
      · have : (k' == k₀) = false := by simpa using h'
        simp [look, List.filter, List.lookup, e, this, ih]

/-! ### The heap -/

theorem load_store (w : W) (a a' : Nat) (v : Val) (h : a < w.heap.length) :
    (w.store a v).load a' = if a' = a then some v else w.load a' := by
  by_cases e : a' = a
  · subst e; simp [W.store, W.load, h]
  · simp [W.store, W.load, e, Ne.symm e]

theorem load_alloc (w : W) (a : Nat) (v : Option Val) :
    (w.alloc v).2.load a = if a = w.heap.length then v else w.load a := by
  simp only [W.alloc, W.load]
  by_cases e : a = w.heap.length
  · subst e; simp
  · by_cases h : a < w.heap.length
    · simp [List.getElem?_append_left h, e]
    · have : w.heap.length < a := by omega
      rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
      simp [e]

theorem load_lt {w : W} (h : w.load a = some v) : a < w.heap.length := by
  by_cases hl : a < w.heap.length
  · exact hl
  · simp [W.load, List.getElem?_eq_none (by omega : w.heap.length ≤ a)] at h

/-! ### Values -/

/-- What stays the same during the run. The pass chooses `ty`, `fname` and `cl`. -/
structure Glob where
  S : ProgS
  T : ProgT
  /-- The number of bindings before the pass. -/
  N : Nat
  /-- The type of a closure. -/
  ty : ClosureKey → Nat
  /-- The name of the field of a captured variable. -/
  fname : ClosureKey → Nat → String
  /-- The variable that has the closure between `:function_decl` and `:method_defs`. -/
  cl : ClosureKey → Nat

def Glob.boxed (G : Glob) (x : Nat) : Bool := isBoxed (G.S.info x)

/-- `getfield(v, n)` -/
def Glob.field (G : Glob) (v : Val) (n : String) : Option Val :=
  match v with
  | .obj ty vs => (G.T.fields ty).bind fun ns => (ns.zip vs).lookup n
  | _ => none

abbrev Boxes := Nat → Option (Nat × Nat)

/-- Values without cells. -/
def Val.atom : Val → Bool
  | .int _ | .bool _ | .nothing | .str _ | .sym _ | .fn _ => true
  | _ => false

/-- A value of `evalS` and one of `evalT`, for the heap `ld` and the frozen cells `fz` of `evalS`. -/
inductive VR (G : Glob) (β : Boxes) (ld : Nat → Option Val) (fz : List Nat) : Val → Val → Prop
  | atom (h : Val.atom v = true) : VR G β ld fz v v
  | clo (ck : ClosureKey) (cells : List (Nat × Nat)) (vs : List Val) (v w : Nat → Val)
      (dom : ∀ x, x ∈ G.S.captures ck ↔ look cells x ≠ none)
      (box : ∀ x a, look cells x = some a → G.boxed x = true →
        ∃ b, G.field (.obj (G.ty ck) vs) (G.fname ck x) = some (.box b) ∧ β a = some (b, x))
      (cell : ∀ x a, look cells x = some a → G.boxed x = false →
        a ∈ fz ∧ ld a = some (v x) ∧ G.field (.obj (G.ty ck) vs) (G.fname ck x) = some (w x))
      (val : ∀ x a, look cells x = some a → G.boxed x = false → VR G β ld fz (v x) (w x)) :
      VR G β ld fz (.clo ck cells) (.obj (G.ty ck) vs)

theorem VR.mono (h : VR G β ld fz v w) (hβ : ∀ a p, β a = some p → β' a = some p)
    (hf : ∀ a ∈ fz, a ∈ fz' ∧ ld' a = ld a) : VR G β' ld' fz' v w := by
  induction h with
  | atom h => exact .atom h
  | clo ck cells vs v w dom box cell _ ih =>
    refine .clo ck cells vs v w dom (fun x a h b => ?_) (fun x a h b => ?_) ih
    · obtain ⟨b, h1, h2⟩ := box x a h b
      exact ⟨b, h1, hβ _ _ h2⟩
    · obtain ⟨h1, h2, h3⟩ := cell x a h b
      exact ⟨(hf a h1).1, (hf a h1).2.trans h2, h3⟩

theorem VR.shown (h : VR G β ld fz v w) : v.shown = w.shown := by cases h <;> rfl

theorem VR.isa_eq (h : VR G β ld fz v w) (t : String) : isaT v t = isaT w t := by
  cases h with
  | atom h => rfl
  | clo => unfold JuliaLean.JuliaLowering.scope.isaT; split <;> rfl

/-- Lists of the same length, related one by one. -/
inductive All2 (R : α → β → Prop) : List α → List β → Prop
  | nil : All2 R [] []
  | cons : R a b → All2 R as bs → All2 R (a :: as) (b :: bs)

theorem All2.imp {R R' : α → β → Prop} (h : All2 R as bs) (i : ∀ a b, R a b → R' a b) : All2 R' as bs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (i _ _ h) ih

theorem All2.append {R : α → β → Prop} (h : All2 R as bs) (h' : All2 R cs ds) :
    All2 R (as ++ cs) (bs ++ ds) := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h ih

theorem All2.reverse {R : α → β → Prop} (h : All2 R as bs) : All2 R as.reverse bs.reverse := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => simpa using ih.append (.cons h .nil)

theorem All2.length {R : α → β → Prop} (h : All2 R as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

inductive OptR (R : α → β → Prop) : Option α → Option β → Prop
  | none : OptR R none none
  | some : R a b → OptR R (some a) (some b)

theorem OptR.imp {R R' : α → β → Prop} (h : OptR R a b) (i : ∀ a b, R a b → R' a b) : OptR R' a b := by
  cases h with
  | none => exact .none
  | some r => exact .some (i _ _ r)

/-- How evaluations end, except for the ones that `evalS` gives up on. -/
inductive OR (R : Val → Val → Prop) : Out → Out → Prop
  | val : R v w → OR R (.val v) (.val w)
  | brk : R v w → OR R (.brk l v) (.brk l w)
  | ret : R v w → OR R (.ret v) (.ret w)
  | thr : OR R (.thr e) (.thr e)

theorem OR.imp (h : OR R o o') (i : ∀ a b, R a b → R' a b) : OR R' o o' := by
  cases h with
  | val h => exact .val (i _ _ h)
  | brk h => exact .brk (i _ _ h)
  | ret h => exact .ret (i _ _ h)
  | thr => exact .thr

def Good : Out → Bool
  | .stuck | .bad => false
  | _ => true

/-! ### States -/

abbrev VRw (G : Glob) (β : Boxes) (w : W) : Val → Val → Prop := VR G β w.load w.frozen

/-- The value of a variable has the declared type. -/
def typed (G : Glob) (x : Nat) (v : Val) : Prop :=
  ∀ ty t, (G.S.info x).type = some ty → typeName G.S.info ty = some t → isaT v t = some true

structure WR (G : Glob) (β : Boxes) (w w' : W) : Prop where
  log : w.log = w'.log
  oracle : w.oracle = w'.oracle
  count : w.count = w'.count
  cls : All2 (VRw G β w) w.cls w'.cls
  box : ∀ a b x, β a = some (b, x) → a < w.heap.length ∧ b < w'.heap.length ∧
    OptR (VRw G β w) (w.load a) (w'.load b) ∧ ∀ v, w.load a = some v → typed G x v
  inj : ∀ a a' b x x', β a = some (b, x) → β a' = some (b, x') → a = a'
  frz : ∀ a ∈ w.frozen, β a = none ∧ (w.load a).isSome = true

/-- What the pass knows about a function: its scope, `#self#`, the captured variables of the closure
and the fields that have them. -/
structure Ctx where
  lam : Nat
  self : Nat
  caps : Nat → Bool
  fname : Nat → String

/-- The variables of a function. -/
structure FR (G : Glob) (Γ : Ctx) (β : Boxes) (w : W) (f : FrS) (f' : List (Nat × Val)) : Prop where
  lam : f.lam = Γ.lam
  lt : ∀ x a, look f.cells x = some a → a < w.heap.length
  dom : ∀ x, Γ.caps x = true → look f.cells x ≠ none
  captBox : ∀ x a, Γ.caps x = true → look f.cells x = some a → G.boxed x = true →
    ∃ v b, look f' Γ.self = some v ∧ G.field v (Γ.fname x) = some (.box b) ∧ β a = some (b, x)
  captCell : ∀ x a, Γ.caps x = true → look f.cells x = some a → G.boxed x = false →
    ∃ v u u', look f' Γ.self = some v ∧ G.field v (Γ.fname x) = some u' ∧ a ∈ w.frozen ∧
      w.load a = some u ∧ VRw G β w u u'
  box : ∀ x a, x ≤ G.N → Γ.caps x = false → look f.cells x = some a → G.boxed x = true →
    ∃ b, look f' x = some (.box b) ∧ β a = some (b, x)
  slot : ∀ x a, x ≤ G.N → Γ.caps x = false → look f.cells x = some a → G.boxed x = false →
    β a = none ∧ (∀ v, w.load a = some v → ∃ v', look f' x = some v' ∧ VRw G β w v v') ∧
      (w.load a = none → look f' x = none ∨ (G.S.info x).isAlwaysDefined = true)
  inj : ∀ x y a, x ≤ G.N → y ≤ G.N → Γ.caps x = false → Γ.caps y = false → G.boxed x = false →
    G.boxed y = false → look f.cells x = some a → look f.cells y = some a → x = y
  pend : ∀ x v, look f.pending x = some v →
    ∃ v', look f' (G.cl ⟨x, Γ.lam⟩) = some v' ∧ VRw G β w v v'

/-- What an evaluation does to the world, whichever function runs. -/
structure Grow (β : Boxes) (w : W) (β' : Boxes) (w' : W) : Prop where
  box : ∀ a p, β a = some p → β' a = some p
  len : w.heap.length ≤ w'.heap.length
  none : ∀ a, a < w.heap.length → β a = none → β' a = none
  frz : ∀ a ∈ w.frozen, a ∈ w'.frozen ∧ w'.load a = w.load a

theorem Grow.refl : Grow β w β w := ⟨fun _ _ h => h, Nat.le_refl _, fun _ _ h => h, fun _ h => ⟨h, rfl⟩⟩

theorem Grow.trans (h : Grow β w β' w') (h' : Grow β' w' β'' w'') : Grow β w β'' w'' where
  box a p e := h'.box a p (h.box a p e)
  len := Nat.le_trans h.len h'.len
  none a l e := h'.none a (Nat.lt_of_lt_of_le l h.len) (h.none a l e)
  frz a m := ⟨(h'.frz a (h.frz a m).1).1, ((h'.frz a (h.frz a m).1).2).trans (h.frz a m).2⟩

theorem Grow.vr (h : Grow β w β' w') (r : VRw G β w a b) : VRw G β' w' a b := r.mono h.box h.frz

/-- What an evaluation does to a function: it only changes the cells of its own variables without a box. -/
structure Step (G : Glob) (Γ : Ctx) (β : Boxes) (s : StS) (β' : Boxes) (s' : StS) : Prop
    extends Grow β s.w β' s'.w where
  keep : ∀ a, a < s.w.heap.length → β a = Option.none →
    (∀ x, x ≤ G.N → Γ.caps x = false → G.boxed x = false → look s.fr.cells x ≠ some a) →
    s'.w.load a = s.w.load a
  cells : ∀ x a, x ≤ G.N → Γ.caps x = false → G.boxed x = false → look s'.fr.cells x = some a →
    look s.fr.cells x = some a ∨ s.w.heap.length ≤ a

theorem Step.refl : Step G Γ β s β s := ⟨.refl, fun _ _ _ _ => rfl, fun _ _ _ _ _ h => .inl h⟩

theorem Step.trans (h : Step G Γ β s β' s') (h' : Step G Γ β' s' β'' s'') : Step G Γ β s β'' s'' where
  toGrow := h.toGrow.trans h'.toGrow
  keep a l e n := by
    rw [h'.keep a (Nat.lt_of_lt_of_le l h.len) (h.none a l e) fun x hx c b e' => ?_, h.keep a l e n]
    rcases h.cells x a hx c b e' with q | q
    · exact n x hx c b q
    · omega
  cells x a hx c b e := by
    rcases h'.cells x a hx c b e with q | q
    · exact h.cells x a hx c b q
    · exact .inr (Nat.le_trans h.len q)

structure Rel (G : Glob) (Γ : Ctx) (β : Boxes) (s : StS) (t : StT) : Prop where
  w : WR G β s.w t.w
  fr : FR G Γ β s.w s.fr t.fr

/-- When the reference ends properly, the converted program ends in the same way. -/
def Sim (G : Glob) (Γ : Ctx) (β : Boxes) (s : StS) (r : Res FrS) (g : Nat → Res (List (Nat × Val))) : Prop :=
  ∀ o s', r = some (o, s') → Good o = true → ∃ β' o' t', Ev g (some (o', t')) ∧
    Step G Γ β s β' s' ∧ Rel G Γ β' s' t' ∧ OR (VRw G β' s'.w) o o'

theorem Sim.ret (hr : Rel G Γ β s t) (h : Good o = true → OR (VRw G β s.w) o o') :
    Sim G Γ β s (some (o, s)) fun _ => some (o', t) := by
  intro o₁ s' e g
  cases e
  exact ⟨β, o', t, .const _, .refl, hr, h g⟩

theorem Sim.succ {g : Nat → Res (List (Nat × Val))} (h : Sim G Γ β s r fun k => g (k + 1)) : Sim G Γ β s r g := by
  intro o s' e gd
  obtain ⟨β', o', t', a, b⟩ := h o s' e gd
  exact ⟨β', o', t', a.succ, b⟩

theorem Sim.step (h : Step G Γ β s β' s') (h' : Sim G Γ β' s' r g) : Sim G Γ β s r g := by
  intro o s'' e gd
  obtain ⟨β'', o', t', a, b, c⟩ := h' o s'' e gd
  exact ⟨β'', o', t', a, h.trans b, c⟩

theorem Sim.congr {g g' : Nat → Res (List (Nat × Val))} (h : Sim G Γ β s r g) (e : ∀ k, g' k = g k) :
    Sim G Γ β s r g' := by
  have : g' = g := funext e
  rwa [this]

/-- Go on after a part of the evaluation, whatever it returned. -/
theorem Sim.then {g : Nat → Res (List (Nat × Val))} {K : Res FrS → Res FrS}
    {K' : Nat → Res (List (Nat × Val)) → Res (List (Nat × Val))} (h : Sim G Γ β s r g)
    (hn : K none = none)
    (hb : ∀ o s' o₁ s₁, Good o = false → K (some (o, s')) = some (o₁, s₁) → Good o₁ = false)
    (hk : ∀ β' o o' s' t', Step G Γ β s β' s' → Rel G Γ β' s' t' → OR (VRw G β' s'.w) o o' →
      Sim G Γ β' s' (K (some (o, s'))) fun k => K' k (some (o', t'))) :
    Sim G Γ β s (K r) fun k => K' k (g k) := by
  intro o₁ s₁ e gd
  match r with
  | none => simp [hn] at e
  | some (o, s') =>
    by_cases go : Good o = true
    · obtain ⟨β', o', t', a, b, c, d⟩ := h o s' rfl go
      obtain ⟨β'', o'', t'', a', b', c'⟩ := hk β' o o' s' t' b c d o₁ s₁ e gd
      exact ⟨β'', o'', t'', a.bind a', b.trans b', c'⟩
    · have := hb o s' o₁ s₁ (by simpa using go) e
      simp [this] at gd

theorem Sim.bind {k : Val → StS → Res FrS} {k' : Nat → Val → StT → Res (List (Nat × Val))}
    (h : Sim G Γ β s r g)
    (hk : ∀ β' v v' s' t', Step G Γ β s β' s' → Rel G Γ β' s' t' → VRw G β' s'.w v v' →
      Sim G Γ β' s' (k v s') fun n => k' n v' t') :
    Sim G Γ β s (bindV r k) fun n => bindV (g n) (k' n) := by
  refine Sim.then (K := fun r => bindV r k) (K' := fun n r => bindV r (k' n)) h rfl ?_ ?_
  · intro o s' o₁ s₁ hg e
    cases o <;> simp [Good, bindV] at hg e
    all_goals (rw [← e.1]; rfl)
  · intro β' o o' s' t' hs hr ho
    cases ho with
    | val hv => exact hk β' _ _ s' t' hs hr hv
    | brk hv => exact .ret hr fun _ => .brk hv
    | ret hv => exact .ret hr fun _ => .ret hv
    | thr => exact .ret hr fun _ => .thr

end JuliaLean.Proofs.JuliaLowering.src.closure_conversion
