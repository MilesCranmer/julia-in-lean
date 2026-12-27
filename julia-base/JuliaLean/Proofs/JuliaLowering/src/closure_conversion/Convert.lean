import JuliaLean.Proofs.JuliaLowering.src.closure_conversion.Control

/-!
Which trees closure conversion turns into which (`Conv`), and how the small pieces that it inserts run.
-/

namespace JuliaLean.Proofs.JuliaLowering.src.closure_conversion

open JuliaLean.JuliaLowering.scope

/-! ### Running inserted code -/

/-- `e` runs from `t` to `t'` and ends as `o`. -/
def EvT (P : ProgT) (e : Syn) (t : StT) (o : Out) (t' : StT) : Prop :=
  Ev (fun k => evalT P k e t) (some (o, t'))

theorem EvT.cst {e : Syn} (h : constant e = some v) (l : e.isLeaf = true) (c : e.children = []) :
    EvT P e t (.val v) t := by
  refine Ev.succ ((Ev.const _).congr fun k => ?_)
  obtain ⟨h', a, cs⟩ := e
  cases c
  simp only [Syn.isLeaf, Syn.attr] at l
  unfold constant at h
  simp only [Syn.head] at h
  split at h <;> first
    | (simp at h; done)
    | (simp only [evalT, stepT, JuliaLowering.scope.control, Syn.head, Syn.children, Syn.isLeaf, Syn.attr, l, ite_true, constant]
       try (rw [h])
       try (cases h; rfl))

theorem EvT.core (n : String) : EvT P (coreL n) t (.val (.fn n)) t := .cst rfl rfl rfl
theorem EvT.top (n : String) : EvT P (leaf .top n) t (.val (.fn n)) t :=
  EvT.cst (e := leaf .top n) rfl rfl rfl
theorem EvT.sym (n : String) : EvT P (symL n) t (.val (.sym n)) t := .cst rfl rfl rfl
theorem EvT.nothing : EvT P nothingL t (.val .nothing) t := .cst rfl rfl rfl
theorem EvT.tomb : EvT P tomb t (.val .nothing) t := .cst rfl rfl rfl
theorem EvT.latest : EvT P latestworldIfToplevel t (.val .nothing) t := .cst rfl rfl rfl

theorem EvT.slot (hk : (P.info x).kind ≠ .global) (h : look t.fr x = some v) :
    EvT P (bindingEx x) t (.val v) t := by
  refine Ev.succ ((Ev.const _).congr fun k => ?_)
  simp [evalT, stepT, bindingEx, Syn.head, Syn.attr, hk, h]

theorem EvT.undef (hk : (P.info x).kind ≠ .global) (h : look t.fr x = none) :
    EvT P (bindingEx x) t (.thr (.undef (P.info x).name)) t := by
  refine Ev.succ ((Ev.const _).congr fun k => ?_)
  simp [evalT, stepT, bindingEx, Syn.head, Syn.attr, hk, h]

theorem EvT.assign {x : Syn} (hx : x.head = .bindingid) (h : EvT P e t (.val v) t') :
    EvT P (node .assign [x, e]) t (.val v) { t' with fr := put t'.fr x.attr.id v } := by
  refine Ev.succ ?_
  simp only [evalT, stepT, Syn.head, Syn.children, node]
  refine Ev.bind (g := fun k r => bindV r _) h ((Ev.const _).congr fun k => ?_)
  obtain ⟨h', a, cs⟩ := x
  simp only [Syn.head] at hx
  subst hx
  rfl

theorem EvT.newvar {x : Syn} : EvT P (node (.other "newvar") [x]) t (.val .nothing)
    { t with fr := t.fr.filter (·.1 != x.attr.id) } :=
  Ev.succ ((Ev.const _).congr fun k => by simp [evalT, stepT, Syn.head, Syn.children, node])

/-- Statements that run one after the other. -/
inductive Runs (P : ProgT) : List Syn → StT → StT → Prop
  | nil : Runs P [] t t
  | cons : EvT P e t (.val v) t' → Runs P es t' t'' → Runs P (e :: es) t t''

theorem Runs.append (h : Runs P es t t') (h' : Runs P es' t' t'') : Runs P (es ++ es') t t'' := by
  induction h with
  | nil => exact h'
  | cons e _ ih => exact .cons e (ih h')

theorem Runs.seq (h : Runs P es t t') {e : Syn} {l : List Syn} (r : Res (List (Nat × Val)))
    (h' : ∀ v, Ev (fun k => seqV (evalT P k) (e :: l) v t') r) :
    ∀ v, Ev (fun k => seqV (evalT P k) (es ++ e :: l) v t) r := by
  induction h with
  | nil => exact h'
  | @cons e₀ t v₀ t' es t'' he _ ih =>
    intro v
    have e' : ∀ k, seqV (evalT P k) ((e₀ :: es) ++ e :: l) v t =
        bindV (evalT P k e₀ t) fun v s => seqV (evalT P k) (es ++ e :: l) v s := by
      intro k; cases es <;> rfl
    exact (Ev.bind (g := fun k r => bindV r _) he (ih h' v₀)).congr e'

theorem EvT.block {e : Syn} (h : Runs P es t t') (h' : EvT P e t' o t'') :
    EvT P (node .block (es ++ [e])) t o t'' :=
  Ev.succ (h.seq (l := []) (some (o, t'')) (fun _ => h') .nothing)

theorem EvT.if_ {c yes no : Syn} (h : EvT P c t (.val (.bool b)) t')
    (h' : EvT P (if b then yes else no) t' o t'') : EvT P (node .if_ [c, yes, no]) t o t'' := by
  refine Ev.succ ?_
  simp only [evalT, stepT, JuliaLowering.scope.control, Syn.head, Syn.children, node]
  refine Ev.bind (g := fun k r => bindV r _) h ?_
  cases b <;> exact h'

theorem EvT.args {es : List Syn} (h : All2 (fun e v => EvT P e t (.val v) t) es vs)
    {k : Nat → List Val → StT → Res (List (Nat × Val))}
    (h' : Ev (fun n => k n (vs₀.reverse ++ vs) t) r) :
    Ev (fun n => argsV (evalT P n) es vs₀ t (k n)) r := by
  induction h generalizing vs₀ with
  | nil => simpa [argsV] using h'
  | @cons e v es vs he _ ih =>
    refine Ev.bind (f := fun n => evalT P n e t) (g := fun n r => bindV r _) he ?_
    exact ih (vs₀ := v :: vs₀) (by simpa using h')

/-- Call the first value with the other ones. -/
def callK (P : ProgT) (k : Nat) (vs : List Val) (s : StT) : Res (List (Nat × Val)) :=
  match vs with
  | f :: args => match primT P f args s.w with
    | some (o, w) => some (o, { s with w })
    | none => applyV (fun | .obj ty _ => aritiesOf P.methods (· = ty) | _ => []) (callT P (evalT P k)) f args s
  | [] => some (.stuck, s)

theorem evalT_call (P : ProgT) {f : Syn} (hn : f.attr.str ≠ "eval_closure_type") (es : List Syn) (t : StT) (k : Nat)
    {a : Attr} : evalT P (k + 1) (.mk .call a (f :: es)) t = argsV (evalT P k) (f :: es) [] t (callK P k) := by
  obtain ⟨h', a', cs⟩ := f
  simp only [Syn.attr] at hn
  simp only [evalT, stepT, Syn.head, Syn.children]
  split <;> simp_all <;> rfl

theorem EvT.prim {f : Syn} (hf : EvT P f t (.val (.fn n)) t) (hn : f.attr.str ≠ "eval_closure_type")
    (h : All2 (fun e v => EvT P e t (.val v) t) es vs) (hp : primT P (.fn n) vs t.w = some (o, w)) :
    EvT P (callN f es) t o { t with w } := by
  refine Ev.succ (Ev.congr ?_ fun k => evalT_call P hn es t k)
  refine EvT.args (.cons hf h) (vs₀ := []) (k := callK P) ((Ev.const _).congr fun k => ?_)
  simp [callK, hp]

/-- `new(ty, args...)` -/
theorem EvT.new (h : All2 (fun e v => EvT P e t (.val v) t) es (.ty n :: vs)) :
    EvT P (node (.other "new") es) t (.val (.obj n vs)) t := by
  refine Ev.succ ?_
  have : ∀ k, evalT P (k + 1) (node (.other "new") es) t = argsV (evalT P k) es [] t fun
    | .ty n :: vs, s => some (.val (.obj n vs), s)
    | _, s => some (.stuck, s) := by
    intro k; rfl
  refine Ev.congr ?_ this
  exact EvT.args h (vs₀ := []) (k := fun k vs s => _) (Ev.const _)

/-! ### The trees that the pass returns -/

/-- Where a variable is: a field of the closure, or a slot. -/
def acc (Γ : Ctx) (x : Nat) : Syn :=
  if Γ.caps x then callN (coreL "getfield") [bindingEx Γ.self, symL (Γ.fname x)] else bindingEx x

/-- A variable that the pass made for one expression. -/
structure Tmp (G : Glob) (t : Nat) : Prop where
  new : G.N < t
  cl : ∀ ck, t ≠ G.cl ck
  kind : (G.T.info t).kind ≠ .global

/-- `x` is a local variable or an argument of the program. -/
structure Var (G : Glob) (x : Nat) : Prop where
  le : x ≤ G.N
  kind : (G.S.info x).kind ≠ .global
  info : G.T.info x = G.S.info x

/-- `ty'` is the converted form of the declared type `ty`. -/
def IsTy (G : Glob) (ty ty' : Syn) : Prop :=
  ∃ n, typeName G.S.info ty = some n ∧ ∀ t, EvT G.T ty' t (.val (.fn n)) t

/-- `get_box_contents` -/
def boxRead (box undef : Nat) (boxEx access : Syn) : Syn :=
  node .block [
    node .assign [bindingEx box, boxEx],
    node .if_ [callN (coreL "isdefined") [bindingEx box, symL "contents"], tomb,
      node .block [node (.other "newvar") [bindingEx undef], bindingEx undef]],
    access]

/-- `convert_for_type_decl` with a type assertion -/
def convDecl (tmp typeTmp : Nat) (ex type : Syn) : Syn :=
  node .block [
    node .assign [bindingEx typeTmp, type],
    node .assign [bindingEx tmp, ex],
    node .if_ [callN (coreL "isa") [bindingEx tmp, bindingEx typeTmp], nothingL,
      node .assign [bindingEx tmp, callN (coreL "typeassert")
        [callN (leaf .top "convert") [bindingEx typeTmp, bindingEx tmp], bindingEx typeTmp]]],
    bindingEx tmp]

/-- What has to be stored in the variable `x` when the new value is in `tmp`. -/
inductive Stored (G : Glob) (x tmp : Nat) : Syn → Prop
  | same : (G.S.info x).type = none → Stored G x tmp (bindingEx tmp)
  | conv : (G.S.info x).type = some ty → IsTy G ty ty' → Tmp G t → Tmp G tt → t ≠ tt → t ≠ tmp →
      tt ≠ tmp → Stored G x tmp (convDecl t tt (bindingEx tmp) ty')

/-- `convert_assignment` for the variable `x`, when `rhs` is converted. -/
inductive Asg (G : Glob) (Γ : Ctx) (x : Nat) (rhs : Syn) : Syn → Prop
  | plain : (G.S.info x).type = none → G.boxed x = false → Asg G Γ x rhs (node .assign [bindingEx x, rhs])
  | slot : G.boxed x = false → Tmp G tmp → Stored G x tmp v →
      Asg G Γ x rhs (node .block [node .assign [bindingEx tmp, rhs], node .assign [bindingEx x, v], bindingEx tmp])
  | box : G.boxed x = true → Tmp G tmp → Stored G x tmp v →
      Asg G Γ x rhs (node .block [node .assign [bindingEx tmp, rhs],
        callN (coreL "setfield!") [acc Γ x, symL "contents", v], bindingEx tmp])

/-- The forms that keep their head. -/
def ctrl : H → Bool
  | .call | .and | .or | .if_ | .elseif | .while_ | .doWhile | .trycatchelse | .tryfinally
  | .return_ | .other "removable" => true
  | _ => false

abbrev var (a : Attr) : Syn := .mk .bindingid a []

/-- `local x` for a variable with a box. The value of this statement is the box, which no code uses. -/
structure LocalBox (G : Glob) (Γ : Ctx) (a : Attr) : Prop where
  var : Var G a.id
  self : a.id ≠ Γ.self
  caps : Γ.caps a.id = false
  boxed : G.boxed a.id = true

/-- The statements of a block. -/
inductive Stmts (G : Glob) (Γ : Ctx) (Cv : Syn → Syn → Prop) : List Syn → List Syn → Prop
  | nil : Stmts G Γ Cv [] []
  | last : Cv e e' → Stmts G Γ Cv [e] [e']
  | cons : Cv e e' → Stmts G Γ Cv (c :: cs) (c' :: cs') → Stmts G Γ Cv (e :: c :: cs) (e' :: c' :: cs')
  | localBox : LocalBox G Γ a → Stmts G Γ Cv (c :: cs) (c' :: cs') → Stmts G Γ Cv (.mk .local_ b [var a] :: c :: cs)
      (node .assign [var a, callN (coreL "Box") []] :: c' :: cs')
  /-- `:method_defs` at the top level, where the definitions stay in place. The value of this
  statement is the closure, which no code uses. -/
  | methodDefs {a r b tvs defs pre} : Var G a.id → a.id ≠ Γ.self →
      (G.T.info (G.cl ⟨a.id, Γ.lam⟩)).kind ≠ .global → Asg G Γ a.id (bindingEx (G.cl ⟨a.id, Γ.lam⟩)) r →
      (∀ i ∈ pre, ∀ t, EvT G.T i t (.val .nothing) t) → Stmts G Γ Cv (c :: cs) (c' :: cs') →
      Stmts G Γ Cv (.mk .methodDefs b [var a, tvs, defs] :: c :: cs) (node .block (pre ++ [r]) :: c' :: cs')

/-- Closure conversion in the function `Γ` turns the first tree into the second one. -/
inductive Conv (G : Glob) (Γ : Ctx) : Syn → Syn → Prop
  | leaf : (constant e).isSome = true → e.isLeaf = true → e.children = [] → Conv G Γ e e
  | global {a} : (G.S.info a.id).kind = .global → G.T.info a.id = G.S.info a.id →
      G.T.fields a.id = none → Conv G Γ (var a) (bindingEx a.id)
  | var {a} : Var G a.id → G.boxed a.id = false → Conv G Γ (var a) (acc Γ a.id)
  | box {a b u} : Var G a.id → G.boxed a.id = true → (G.S.info a.id).type = none → Tmp G b → Tmp G u → b ≠ u →
      (G.T.info u).name = (G.S.info a.id).name →
      Conv G Γ (var a) (boxRead b u (acc Γ a.id) (callN (coreL "getfield") [bindingEx b, symL "contents"]))
  | boxTyped {a ty ty' b u} : Var G a.id → G.boxed a.id = true → (G.S.info a.id).type = some ty → IsTy G ty ty' →
      Tmp G b → Tmp G u → b ≠ u → (G.T.info u).name = (G.S.info a.id).name →
      Conv G Γ (var a) (boxRead b u (acc Γ a.id)
        (callN (coreL "typeassert") [callN (coreL "getfield") [bindingEx b, symL "contents"], ty']))
  | ctrl : ctrl h = true → (h = .call → ∀ f l, cs' = f :: l → f.attr.str ≠ "eval_closure_type") →
      All2 (Conv G Γ) cs cs' → Conv G Γ (.mk h a cs) (.mk h a cs')
  | block {a a' cs cs'} : Stmts G Γ (Conv G Γ) cs cs' → Conv G Γ (.mk .block a cs) (.mk .block a' cs')
  | sblock {e e' a l} : Conv G Γ e e' → Conv G Γ (.mk .symbolicblock a [l, e]) (.mk .symbolicblock a [l, e'])
  | brk : Conv G Γ (.mk .break_ a [l]) (.mk .break_ a [l])
  | brkVal {e e' a l} : Conv G Γ e e' → Conv G Γ (.mk .break_ a [l, e]) (.mk .break_ a [l, e'])
  /-- Statements without an effect before the tree. -/
  | wrap {pre e e'} : (∀ i ∈ pre, ∀ t, EvT G.T i t (.val .nothing) t) → Conv G Γ e e' →
      Conv G Γ e (node .block (pre ++ [e']))
  | drop {x e e' b} : x.head = .placeholder → Conv G Γ e e' → Conv G Γ (.mk .assign b [x, e]) (node .assign [x, e'])
  | assign {a e e' r b} : Var G a.id → a.id ≠ Γ.self → Conv G Γ e e' → Asg G Γ a.id e' r →
      Conv G Γ (.mk .assign b [var a, e]) r
  | isdefGlobal {a b m} : (G.S.info a.id).kind = .global →
      Conv G Γ (.mk .isdefined b [var a]) (callN (coreL "isdefinedglobal") [modL m, symL (G.S.info a.id).name])
  | isdefSlot {a b} : Var G a.id → G.boxed a.id = false → Γ.caps a.id = false →
      Conv G Γ (.mk .isdefined b [var a]) (.mk .isdefined b [var a])
  | isdefBox {a b} : Var G a.id → G.boxed a.id = true →
      Conv G Γ (.mk .isdefined b [var a]) (callN (coreL "isdefined") [acc Γ a.id, symL "contents"])
  | isdefCell {a b} : Var G a.id → G.boxed a.id = false → (G.S.info a.id).isCaptured = true →
      Conv G Γ (.mk .isdefined b [var a]) (valB true)
  | localSlot {a b} : Var G a.id → a.id ≠ Γ.self → Γ.caps a.id = false → G.boxed a.id = false →
      Conv G Γ (.mk .local_ b [var a]) (node (.other "newvar") [var a])
  | localNone {a b} : Var G a.id → a.id ≠ Γ.self → Γ.caps a.id = false → G.boxed a.id = false →
      (G.S.info a.id).isAlwaysDefined = true → Conv G Γ (.mk .local_ b [var a]) tomb
  | decl {b cs} : Conv G Γ (.mk .decl b cs) tomb
  /-- `convert_local_function_decl` for the closure `ck`. `ys` has the captured variables in the order
  of the fields, `ps` the type parameters. -/
  | functionDecl (ck : ClosureKey) (ys : List Nat) (ps : List Nat) :
      ck = ⟨a.id, Γ.lam⟩ → (∀ i ∈ pre, ∀ t, EvT G.T i t (.val .nothing) t) →
      (∀ y, y ∈ ys ↔ y ∈ G.S.captures ck) → (∀ y ∈ ys, Var G y) → (∀ y ∈ ps, y ∈ ys ∧ G.boxed y = false) →
      G.T.fields (G.ty ck) = some (ys.map (G.fname ck)) → (ys.map (G.fname ck)).Nodup →
      (G.T.info (G.ty ck)).kind = .global → Tmp G ct → G.N < G.cl ck → (G.T.info (G.cl ck)).kind ≠ .global →
      (∀ ck', G.cl ck' = G.cl ck → ck' = ck) →
      tyEx = (if ps.isEmpty then bindingEx (G.ty ck) else callN (coreL "apply_type") (bindingEx (G.ty ck) ::
        ps.map fun y => callN (coreL "_typeof_captured_variable") [acc Γ y])) →
      Conv G Γ (.mk .functionDecl b [var a]) (node .block (pre ++ [latestworldIfToplevel,
        node .assign [bindingEx ct, tyEx],
        node .assign [bindingEx (G.cl ck), node (.other "new") (bindingEx ct :: ys.map (acc Γ))], tomb]))
  | methodDefs {a r b tvs defs} : Var G a.id → a.id ≠ Γ.self → (G.T.info (G.cl ⟨a.id, Γ.lam⟩)).kind ≠ .global →
      Asg G Γ a.id (bindingEx (G.cl ⟨a.id, Γ.lam⟩)) r →
      Conv G Γ (.mk .methodDefs b [var a, tvs, defs]) (node .block [r, tomb])
  | later {b cs pre} : (∀ i ∈ pre, ∀ t, EvT G.T i t (.val .nothing) t) →
      Conv G Γ (.mk (.other "later_method_defs") b cs) (node .block pre)

end JuliaLean.Proofs.JuliaLowering.src.closure_conversion
