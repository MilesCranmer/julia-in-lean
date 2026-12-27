import JuliaLean.Proofs.JuliaLowering.src.closure_conversion.Simulation

/-!
`validate` compares the tree before closure conversion with the tree after it, and returns a proof that
they belong together (`Conv`, `Linked`) or nothing. So the simulation holds for each program that it
accepts. The difftest runs it on what the pass returns for programs from Julia.
-/

namespace JuliaLean.Proofs.JuliaLowering.src.closure_conversion

open JuliaLean.JuliaLowering.scope

/-! ### Trees are comparable -/

mutual
def synEq : (a b : Syn) → Decidable (a = b)
  | .mk h a cs, .mk h' a' cs' =>
    if e : h = h' ∧ a = a' then
      match synEqL cs cs' with
      | isTrue q => isTrue (by rw [e.1, e.2, q])
      | isFalse q => isFalse (by intro r; injection r with _ _ r; exact q r)
    else isFalse (by intro r; injection r with r₁ r₂ _; exact e ⟨r₁, r₂⟩)
def synEqL : (a b : List Syn) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by simp)
  | _ :: _, [] => isFalse (by simp)
  | a :: as, b :: bs =>
    match synEq a b, synEqL as bs with
    | isTrue p, isTrue q => isTrue (by rw [p, q])
    | isFalse p, _ => isFalse (by intro r; injection r with r _; exact p r)
    | _, isFalse q => isFalse (by intro r; injection r with _ r; exact q r)
end

instance : DecidableEq Syn := synEq
deriving instance DecidableEq for BindingInfo

/-! ### What the pass chose -/

mutual
/-- The type and the variable of each closure in a converted tree. -/
def clsOf : Syn → List (Nat × Nat)
  | .mk h _ cs => (if h = .block then clsBlock cs else []) ++ clsOfL cs
where
  clsBlock : List Syn → List (Nat × Nat)
    | .mk .assign _ [.mk .bindingid ct _, ty] :: .mk .assign _ [.mk .bindingid cl _, .mk (.other "new") _ (.mk .bindingid ct' _ :: _)] :: _ =>
      if ct.id = ct'.id then
        match ty with
        | .mk .bindingid a _ => [(a.id, cl.id)]
        | .mk .call _ (_ :: .mk .bindingid a _ :: _) => [(a.id, cl.id)]
        | _ => []
      else []
    | _ :: cs => clsBlock cs
    | [] => []
def clsOfL : List Syn → List (Nat × Nat)
  | [] => []
  | e :: es => clsOf e ++ clsOfL es
end

/-- The choices of the pass, read from its final state and its output. -/
structure Data where
  S : ProgS
  T : ProgT
  N : Nat
  infos : List (ClosureKey × ClosureInfo)
  cls : List (ClosureKey × Nat)

def Data.new (d : Data) : Nat := d.T.bindings.length + 1

def Data.glob (d : Data) : Glob where
  S := d.S
  T := d.T
  N := d.N
  ty ck := match look d.infos ck with | some ci => ci.typeName.attr.id | none => d.new
  fname ck x := match look d.infos ck with
    | some ci => (((look ci.fieldInds x).bind fun i => ci.fieldNames[i - 1]?).map (·.attr.str)).getD ""
    | none => ""
  cl ck := (look d.cls ck).getD d.new

def Data.of (st : St) (cs : CSt) (ex out : Syn) : Data where
  S := ProgS.of st ex
  T := ProgT.of cs out
  N := st.bindings.length
  infos := cs.infos
  cls := (clsOf out).filterMap fun (ty, cl) => (cs.infos.find? fun (_, ci) => ci.typeName.attr.id = ty).map fun (ck, _) => (ck, cl)

/-- A proof of `p`, or nothing. -/
def Chk (p : Prop) : Type := Option (PLift p)

def Chk.yes (h : p) : Chk p := some ⟨h⟩
def Chk.no : Chk p := none
def Chk.then (o : Chk p) (k : p → Chk q) : Chk q :=
  match o with
  | some ⟨h⟩ => k h
  | none => none
def chk (p : Prop) [Decidable p] : Chk p := if h : p then .yes h else .no

variable (d : Data)

def varB (x : Nat) : Chk (Var d.glob x) :=
  (chk (x ≤ d.glob.N)).then fun a =>
  (chk ((d.glob.S.info x).kind ≠ .global)).then fun b =>
  (chk (d.glob.T.info x = d.glob.S.info x)).then fun c =>
  .yes ⟨a, b, c⟩

theorem look_mem' {α : Type} {d : List (ClosureKey × α)} {k : ClosureKey} {v : α} (h : look d k = some v) : (k, v) ∈ d := by
  induction d with
  | nil => simp [look] at h
  | cons p d ih =>
    obtain ⟨k₀, v₀⟩ := p
    simp only [look, List.lookup_cons] at h
    split at h
    · next e => simp at e; subst e; simp_all
    · exact List.mem_cons_of_mem _ (ih h)

theorem cl_cases (ck : ClosureKey) : d.glob.cl ck = d.new ∨ (ck, d.glob.cl ck) ∈ d.cls := by
  show (look d.cls ck).getD d.new = _ ∨ (ck, (look d.cls ck).getD d.new) ∈ _
  cases h : look d.cls ck with
  | none => exact .inl rfl
  | some i => exact .inr (look_mem' h)

def tmpB (t : Nat) : Chk (Tmp d.glob t) :=
  (chk (d.N < t)).then fun a =>
  (chk (t ≠ d.new ∧ ∀ p ∈ d.cls, t ≠ p.2)).then fun b =>
  (chk ((d.glob.T.info t).kind ≠ .global)).then fun c =>
  .yes ⟨a, fun ck e => by
    rcases cl_cases d ck with h | h
    · exact b.1 (e.trans h)
    · exact b.2 _ h e, c⟩

def injB (ck : ClosureKey) : Chk (∀ ck', d.glob.cl ck' = d.glob.cl ck → ck' = ck) :=
  (chk (d.glob.cl ck ≠ d.new ∧ ∀ p ∈ d.cls, p.2 = d.glob.cl ck → p.1 = ck)).then fun a =>
  .yes fun ck' e => by
    rcases cl_cases d ck' with h | h
    · exact absurd (e.symm.trans h) a.1
    · exact a.2 _ h e

def wfB : Chk (Wf d.glob) :=
  (chk (d.N < d.new ∧ ∀ p ∈ d.cls, d.N < p.2)).then fun a =>
  .yes ⟨fun ck => by
    rcases cl_cases d ck with h | h
    · rw [h]; exact a.1
    · exact a.2 _ h⟩

/-! ### Code that does nothing -/

theorem nothing_seq {P : ProgT} {cs : List Syn} (h : ∀ i ∈ cs, ∀ t, EvT P i t (.val .nothing) t) (t : StT) :
    Ev (fun k => seqV (evalT P k) cs .nothing t) (some (.val .nothing, t)) :=
  runs_nothing (G := ⟨⟨[], [], fun _ => []⟩, P, 0, fun _ => 0, fun _ _ => "", fun _ => 0⟩) h t

def allB {q : Syn → Prop} (f : ∀ e, Chk (q e)) : (cs : List Syn) → Chk (∀ i ∈ cs, q i)
  | [] => .yes (by simp)
  | c :: cs => (f c).then fun h => (allB f cs).then fun h' => .yes (by simpa using ⟨h, h'⟩)

/-- The definitions that the pass moves to the top level. -/
def inertB (P : ProgT) : (n : Nat) → (e : Syn) → Chk (∀ t, EvT P e t (.val .nothing) t)
  | 0, _ => .no
  | n + 1, e =>
    if h : (match constant e with | some .nothing => true | _ => false) = true ∧ e.isLeaf = true ∧ e.children = [] then
      .yes fun _ => .cst (by
        have := h.1
        split at this
        · assumption
        · cases this) h.2.1 h.2.2
    else match e with
      | .mk .method a cs => .yes fun _ => Ev.succ (Ev.const _)
      | .mk .call a (.mk .core a' cs' :: cs) =>
        if h : a'.str = "eval_closure_type" then .yes fun _ => Ev.succ ((Ev.const _).congr fun _ => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ := a'
          cases h; rfl)
        else .no
      | .mk .block a cs => (allB (inertB P n) cs).then fun h => .yes fun t => Ev.succ (nothing_seq h t)
      | _ => .no

/-! ### Types and assignments -/

/-- The converted form of a declared type. -/
def isTyB (ty ty' : Syn) : Chk (IsTy d.glob ty ty') :=
  match h : typeName d.glob.S.info ty with
  | none => .no
  | some n =>
    (chk (["lg", "rnd", "fresh", "mt", "keep", "+", "call", "callall", "Any", "Int", "Bool", "Integer",
      "Real", "Number", "Function"].contains n = true)).then fun k =>
    match ty with
    | .mk .bindingid a cs =>
      (chk (ty' = bindingEx a.id ∧ (d.glob.T.info a.id).kind = .global ∧ (d.glob.T.info a.id).name = n ∧
        d.glob.T.fields a.id = none)).then fun e =>
      .yes ⟨n, h, fun t => by
        obtain ⟨rfl, e1, e2, e3⟩ := e
        refine Ev.succ ((Ev.const _).congr fun k' => ?_)
        simp only [evalT, stepT, bindingEx, Syn.head, Syn.attr, e1, e2, e3, if_true, readGlobal, k]
        rfl⟩
    | ty =>
      (chk (ty' = ty ∧ (match constant ty with | some (.fn m) => decide (m = n) | _ => false) = true ∧ ty.isLeaf = true ∧ ty.children = [])).then fun e =>
      .yes ⟨n, h, fun t => by 
        obtain ⟨rfl, e1, e2, e3⟩ := e
        refine .cst ?_ e2 e3
        split at e1
        · next m q => rw [q, of_decide_eq_true e1]
        · cases e1⟩

def sid (e : Syn) : Nat := e.attr.id
def arg (e : Syn) (i : Nat) : Syn := e.children.getD i tomb

def storedB (x tmp : Nat) (e : Syn) : Chk (Stored d.glob x tmp e) :=
  match h : (d.glob.S.info x).type with
  | none =>
    (chk (e = bindingEx tmp)).then fun q =>
    .yes (q ▸ .same h)
  | some ty =>
    let tt := sid (arg (arg e 0) 0)
    let ty' := arg (arg e 0) 1
    let t := sid (arg (arg e 1) 0)
    (chk (e = convDecl t tt (bindingEx tmp) ty' ∧ t ≠ tt ∧ t ≠ tmp ∧ tt ≠ tmp)).then fun q =>
    (isTyB d ty ty').then fun a =>
    (tmpB d t).then fun b =>
    (tmpB d tt).then fun c =>
    .yes (by rw [q.1]; exact .conv h a b c q.2.1 q.2.2.1 q.2.2.2)

def asgB (Γ : Ctx) (x : Nat) (rhs e : Syn) : Chk (Asg d.glob Γ x rhs e) :=
  if h : e = node .assign [bindingEx x, rhs] ∧ (d.glob.S.info x).type = none ∧ d.glob.boxed x = false then
    .yes (by rw [h.1]; exact .plain h.2.1 h.2.2)
  else
  let tmp := sid (arg e 2)
  (tmpB d tmp).then fun ht =>
  if hb : d.glob.boxed x = true then
    let v := arg (arg e 1) 3
    (chk (e = node .block [node .assign [bindingEx tmp, rhs],
        callN (coreL "setfield!") [acc Γ x, symL "contents", v], bindingEx tmp])).then fun q =>
    (storedB d x tmp v).then fun hs =>
    .yes (by rw [q]; exact .box hb ht hs)
  else
    let v := arg (arg e 1) 1
    (chk (e = node .block [node .assign [bindingEx tmp, rhs], node .assign [bindingEx x, v], bindingEx tmp])).then fun q =>
    (storedB d x tmp v).then fun hs =>
    .yes (by rw [q]; exact .slot (by simpa using hb) ht hs)

/-- The converted value of an assignment. -/
def asgRhs (e : Syn) : Syn := if e.head = .assign then arg e 1 else arg (arg e 0) 1

/-! ### Trees -/

def Chk.or (o : Chk p) (o' : Unit → Chk p) : Chk p :=
  match o with
  | some h => some h
  | none => o' ()

def all2B {R : Syn → Syn → Prop} (f : ∀ a b, Chk (R a b)) : (as bs : List Syn) → Chk (All2 R as bs)
  | [], [] => .yes .nil
  | a :: as, b :: bs => (f a b).then fun h => (all2B f as bs).then fun h' => .yes (.cons h h')
  | _, _ => .no

abbrev Inert (d : Data) (pre : List Syn) : Prop := ∀ i ∈ pre, ∀ t, EvT d.glob.T i t (.val .nothing) t
def inertsB (pre : List Syn) : Chk (Inert d pre) := allB (inertB d.glob.T 50) pre

def localBoxB (Γ : Ctx) (a : Attr) : Chk (LocalBox d.glob Γ a) :=
  (varB d a.id).then fun h =>
  (chk (a.id ≠ Γ.self ∧ Γ.caps a.id = false ∧ d.glob.boxed a.id = true)).then fun q =>
  .yes ⟨h, q.1, q.2.1, q.2.2⟩

def stmtsB (Γ : Ctx) {Cv : Syn → Syn → Prop} (f : ∀ a b, Chk (Cv a b)) : (cs cs' : List Syn) → Chk (Stmts d.glob Γ Cv cs cs')
  | [], [] => .yes .nil
  | [e], [e'] => (f e e').then fun h => .yes (.last h)
  | e :: c :: cs, e' :: c' :: cs' =>
    (stmtsB Γ f (c :: cs) (c' :: cs')).then fun rest =>
    ((f e e').then fun h => .yes (.cons h rest)).or fun _ =>
    match e with
    | .mk .local_ b [.mk .bindingid a []] =>
      (localBoxB d Γ a).then fun h =>
      (chk (e' = node .assign [var a, callN (coreL "Box") []])).then fun q => .yes (by rw [q]; exact .localBox h rest)
    | .mk .methodDefs b [.mk .bindingid a [], tvs, defs] =>
      let pre := e'.children.dropLast
      let r := e'.children.getLast?.getD tomb
      (varB d a.id).then fun h =>
      (chk (a.id ≠ Γ.self ∧ (d.glob.T.info (d.glob.cl ⟨a.id, Γ.lam⟩)).kind ≠ .global ∧
        e' = node .block (pre ++ [r]))).then fun q =>
      (asgB d Γ a.id (bindingEx (d.glob.cl ⟨a.id, Γ.lam⟩)) r).then fun h₁ =>
      (inertsB d pre).then fun h₂ => .yes (by rw [q.2.2]; exact .methodDefs h q.1 q.2.1 h₁ h₂ rest)
    | _ => .no
  | _, _ => .no

/-- The type parameters of a closure type in `apply_type`. -/
def paramsOf (Γ : Ctx) (ys : List Nat) (ty : Syn) : List Nat :=
  (ty.children.drop 2).filterMap fun p => ys.find? fun y => p = callN (coreL "_typeof_captured_variable") [acc Γ y]

def varsB : (ys : List Nat) → Chk (∀ y ∈ ys, Var d.glob y)
  | [] => .yes (by simp)
  | y :: ys => (varB d y).then fun h => (varsB ys).then fun h' => .yes (by simpa using ⟨h, h'⟩)

def functionDeclB (Γ : Ctx) (a b : Attr) (e' : Syn) :
    Chk (Conv d.glob Γ (.mk .functionDecl b [var a]) e') :=
  let ck : ClosureKey := ⟨a.id, Γ.lam⟩
  let ys := match look d.infos ck with | some ci => ci.fieldInds.map (·.1) | none => []
  let cs := e'.children
  let pre := cs.take (cs.length - 4)
  let l := cs.getD (cs.length - 3) tomb
  let ct := sid (arg l 0)
  let ty := arg l 1
  let ps := paramsOf Γ ys ty
  (chk (e' = node .block (pre ++ [latestworldIfToplevel, node .assign [bindingEx ct, ty],
    node .assign [bindingEx (d.glob.cl ck), node (.other "new") (bindingEx ct :: ys.map (acc Γ))], tomb]))).then fun q =>
  (chk (ty = (if ps.isEmpty then bindingEx (d.glob.ty ck) else callN (coreL "apply_type") (bindingEx (d.glob.ty ck) ::
    ps.map fun y => callN (coreL "_typeof_captured_variable") [acc Γ y])))).then fun qt =>
  (inertsB d pre).then fun hi =>
  (chk ((∀ y ∈ ys, y ∈ d.glob.S.captures ck) ∧ ∀ y ∈ d.glob.S.captures ck, y ∈ ys)).then fun h1 =>
  (varsB d ys).then fun h2 =>
  (chk (∀ y ∈ ps, y ∈ ys ∧ d.glob.boxed y = false)).then fun h3 =>
  (chk (d.glob.T.fields (d.glob.ty ck) = some (ys.map (d.glob.fname ck)) ∧ (ys.map (d.glob.fname ck)).Nodup ∧
    (d.glob.T.info (d.glob.ty ck)).kind = .global ∧ d.glob.N < d.glob.cl ck ∧
    (d.glob.T.info (d.glob.cl ck)).kind ≠ .global)).then fun h4 =>
  (tmpB d ct).then fun h5 =>
  (injB d ck).then fun h6 =>
  .yes (by
    rw [q]
    exact .functionDecl ck ys ps rfl hi (fun y => ⟨h1.1 y, h1.2 y⟩) h2 h3 h4.1 h4.2.1 h4.2.2.1 h5 h4.2.2.2.1
      h4.2.2.2.2 h6 qt)

def readB (Γ : Ctx) (a : Attr) (e' : Syn) : Chk (Conv d.glob Γ (var a) e') :=
  if h : (d.glob.S.info a.id).kind = .global then
    (chk (e' = bindingEx a.id ∧ d.glob.T.info a.id = d.glob.S.info a.id ∧ d.glob.T.fields a.id = none)).then fun q =>
    .yes (by rw [q.1]; exact .global h q.2.1 q.2.2)
  else
    (varB d a.id).then fun hx =>
    if hb : d.glob.boxed a.id = true then
      let b := sid (arg (arg e' 0) 0)
      let u := sid (arg (arg (arg e' 1) 2) 1)
      let get := callN (coreL "getfield") [bindingEx b, symL "contents"]
      (tmpB d b).then fun tb =>
      (tmpB d u).then fun tu =>
      (chk (b ≠ u ∧ (d.glob.T.info u).name = (d.glob.S.info a.id).name)).then fun q =>
      match ht : (d.glob.S.info a.id).type with
      | none => (chk (e' = boxRead b u (acc Γ a.id) get)).then fun r =>
        .yes (by rw [r]; exact .box hx hb ht tb tu q.1 q.2)
      | some ty =>
        let ty' := arg (arg e' 2) 2
        (isTyB d ty ty').then fun hty =>
        (chk (e' = boxRead b u (acc Γ a.id) (callN (coreL "typeassert") [get, ty']))).then fun r =>
        .yes (by rw [r]; exact .boxTyped hx hb ht hty tb tu q.1 q.2)
    else
      (chk (e' = acc Γ a.id)).then fun q => .yes (by rw [q]; exact .var hx (by simpa using hb))

def isdefB (Γ : Ctx) (a b : Attr) (e' : Syn) : Chk (Conv d.glob Γ (.mk .isdefined b [var a]) e') :=
  if h : (d.glob.S.info a.id).kind = .global then
    let m := (arg e' 1).attr.mod
    (chk (e' = callN (coreL "isdefinedglobal") [modL m, symL (d.glob.S.info a.id).name])).then fun q =>
    .yes (by rw [q]; exact .isdefGlobal h)
  else
    (varB d a.id).then fun hx =>
    if hb : d.glob.boxed a.id = true then
      (chk (e' = callN (coreL "isdefined") [acc Γ a.id, symL "contents"])).then fun q =>
      .yes (by rw [q]; exact .isdefBox hx hb)
    else if hc : (d.glob.S.info a.id).isCaptured = true then
      (chk (e' = valB true)).then fun q => .yes (by rw [q]; exact .isdefCell hx (by simpa using hb) hc)
    else
      (chk (e' = .mk .isdefined b [var a] ∧ Γ.caps a.id = false)).then fun q =>
      .yes (by rw [q.1]; exact .isdefSlot hx (by simpa using hb) q.2)

def localB (Γ : Ctx) (a b : Attr) (e' : Syn) : Chk (Conv d.glob Γ (.mk .local_ b [var a]) e') :=
  (varB d a.id).then fun hx =>
  (chk (a.id ≠ Γ.self ∧ Γ.caps a.id = false ∧ d.glob.boxed a.id = false)).then fun q =>
  if h : e' = node (.other "newvar") [var a] then .yes (by rw [h]; exact .localSlot hx q.1 q.2.1 q.2.2)
  else (chk (e' = tomb ∧ (d.glob.S.info a.id).isAlwaysDefined = true)).then fun r =>
    .yes (by rw [r.1]; exact .localNone hx q.1 q.2.1 q.2.2 r.2)

/-- `Conv`, for a tree without the statements that the pass puts before it. -/
def directB (f : (Γ : Ctx) → ∀ a b, Chk (Conv d.glob Γ a b)) (Γ : Ctx) (e e' : Syn) : Chk (Conv d.glob Γ e e') :=
  if h : e' = e ∧ (constant e).isSome = true ∧ e.isLeaf = true ∧ e.children = [] then
    .yes (by rw [h.1]; exact .leaf h.2.1 h.2.2.1 h.2.2.2)
  else match e, e' with
  | .mk .bindingid a [], e' => readB d Γ a e'
  | .mk .isdefined b [.mk .bindingid a []], e' => isdefB d Γ a b e'
  | .mk .local_ b [.mk .bindingid a []], e' => localB d Γ a b e'
  | .mk .decl b cs, e' => (chk (e' = tomb)).then fun q => .yes (by rw [q]; exact .decl)
  | .mk .functionDecl b [.mk .bindingid a []], e' => functionDeclB d Γ a b e'
  | .mk .methodDefs b [.mk .bindingid a [], tvs, defs], e' =>
    let r := arg e' 0
    (varB d a.id).then fun h =>
    (chk (a.id ≠ Γ.self ∧ (d.glob.T.info (d.glob.cl ⟨a.id, Γ.lam⟩)).kind ≠ .global ∧
      e' = node .block [r, tomb])).then fun q =>
    (asgB d Γ a.id (bindingEx (d.glob.cl ⟨a.id, Γ.lam⟩)) r).then fun h₁ =>
    .yes (by rw [q.2.2]; exact .methodDefs h q.1 q.2.1 h₁)
  | .mk (.other "later_method_defs") b cs, e' =>
    (chk (e' = node .block e'.children)).then fun q =>
    (inertsB d e'.children).then fun h => .yes (by rw [q]; exact .later h)
  | .mk .assign b [.mk .placeholder a cs, e], e' =>
    let r := arg e' 1
    (chk (e' = node .assign [.mk .placeholder a cs, r])).then fun q =>
    (f Γ e r).then fun h => .yes (by rw [q]; exact .drop rfl h)
  | .mk .assign b [.mk .bindingid a [], e], e' =>
    let r := asgRhs e'
    (varB d a.id).then fun hx =>
    (chk (a.id ≠ Γ.self)).then fun hs =>
    (f Γ e r).then fun h =>
    (asgB d Γ a.id r e').then fun ha => .yes (.assign hx hs h ha)
  | .mk .block a cs, .mk .block a' cs' => (stmtsB d Γ (f Γ) cs cs').then fun h => .yes (.block h)
  | .mk .symbolicblock a [l, e], .mk .symbolicblock a' [l', e'] =>
    (chk (a' = a ∧ l' = l)).then fun q => (f Γ e e').then fun h => .yes (by rw [q.1, q.2]; exact .sblock h)
  | .mk .break_ a [l], .mk .break_ a' [l'] => (chk (a' = a ∧ l' = l)).then fun q => .yes (by rw [q.1, q.2]; exact .brk)
  | .mk .break_ a [l, e], .mk .break_ a' [l', e'] =>
    (chk (a' = a ∧ l' = l)).then fun q => (f Γ e e').then fun h => .yes (by rw [q.1, q.2]; exact .brkVal h)
  | .mk h a cs, .mk h' a' cs' =>
    (chk (h' = h ∧ a' = a ∧ ctrl h = true ∧ (arg (.mk h' a' cs') 0).attr.str ≠ "eval_closure_type")).then fun q =>
    (all2B (f Γ) cs cs').then fun hc => .yes (by
      obtain ⟨rfl, rfl, q, r⟩ := q
      refine .ctrl q (fun _ f l e => ?_) hc
      subst e; exact r)

/-- `Conv`, with fuel. -/
def convB : Nat → (Γ : Ctx) → ∀ e e', Chk (Conv d.glob Γ e e')
  | 0, _, _, _ => .no
  | n + 1, Γ, e, e' => (directB d (convB n) Γ e e').or fun _ =>
    let pre := e'.children.dropLast
    let r := e'.children.getLast?.getD tomb
    (chk (e' = node .block (pre ++ [r]))).then fun q =>
    (inertsB d pre).then fun hp =>
    (convB n Γ e r).then fun h => .yes (by rw [q]; exact .wrap hp h)

/-! ### Methods -/

def boxingB : (ps : List Nat) → (bs : List Syn) →
    Chk (All2 (fun p b => ∃ a : Attr, a.id = p ∧ b = node .assign [var a, callN (coreL "Box") [var a]]) ps bs)
  | [], [] => .yes .nil
  | p :: ps, b :: bs =>
    let a := (arg b 0).attr
    (chk (a.id = p ∧ b = node .assign [var a, callN (coreL "Box") [var a]])).then fun h =>
    (boxingB ps bs).then fun h' => .yes (.cons ⟨a, h⟩ h')
  | _, _ => .no

def methB (n : Nat) (ck : ClosureKey) (m m' : Meth) : Chk (MethOk d.glob ck m m') :=
  match hm : m.params with
  | [] => .no
  | self :: rest =>
    let k := (m.params.filter d.glob.boxed).length
    let bs := m'.body.children.take k
    match hc : m'.body.children.drop k with
    | [] => .no
    | c :: cs =>
      (chk (m'.params = m.params ∧ m.params.Nodup ∧ d.glob.boxed self = false ∧
        m'.body = node .block (bs ++ c :: cs))).then fun q =>
      (varsB d m.params).then fun hv =>
      (chk (∀ p ∈ m.params, (d.glob.S.captures ck).contains p = false ∧ (d.glob.S.info p).type.isNone = true)).then fun hp =>
      (boxingB (m.params.filter d.glob.boxed) bs).then fun hb =>
      (convB d n (methCtx d.glob ck m.lam self) m.body (node .block (c :: cs))).then fun h =>
      .yes ⟨self, rest, bs, c, cs, hm, q.1, q.2.1, fun p m => ⟨hv p m, (hp p m).1, by simpa using (hp p m).2⟩, q.2.2.1,
        q.2.2.2, hb, h⟩

def methsB (n : Nat) (ck : ClosureKey) : (ms : List (ClosureKey × Meth)) → (ms' : List (Nat × Meth)) →
    Chk (All2 (fun p p' => MethOk d.glob ck p.2 p'.2) ms ms')
  | [], [] => .yes .nil
  | m :: ms, m' :: ms' => (methB d n ck m.2 m'.2).then fun h => (methsB n ck ms ms').then fun h' => .yes (.cons h h')
  | _, _ => .no

abbrev Same' (ck : ClosureKey) : Prop :=
  All2 (fun p p' => MethOk d.glob ck p.2 p'.2) (d.S.methods.filter fun (k, _) => k = ck)
    (d.T.methods.filter fun (k, _) => k = d.glob.ty ck)

def keysB (n : Nat) : (cks : List ClosureKey) → Chk (∀ ck ∈ cks, Same' d ck)
  | [] => .yes (by simp)
  | ck :: cks => (methsB d n ck _ _).then fun h => (keysB n cks).then fun h' => .yes (by simpa using ⟨h, h'⟩)

theorem All2.last {R : α → β → Prop} (h : All2 R as bs) : OptR R as.getLast? bs.getLast? := by
  have := h.reverse
  rw [← List.head?_reverse, ← List.head?_reverse]
  generalize as.reverse = x at this ⊢
  generalize bs.reverse = y at this ⊢
  cases this with
  | nil => exact .none
  | cons h _ => exact .some h

theorem All2.filter {R : α → β → Prop} (h : All2 R as bs) (e : ∀ a b, R a b → p a = q b) :
    All2 R (as.filter p) (bs.filter q) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    simp only [List.filter, e _ _ h]
    split
    · exact .cons h ih
    · exact ih

theorem pick_eq {κ : Type} [DecidableEq κ] (ms : List (κ × Meth)) (k₀ : κ) (n : Nat) : pick ms (· = k₀) n =
    (((ms.filter fun (k, _) => k = k₀).filter fun p => p.2.params.length == n + 1).getLast?).map (·.2) := by
  unfold pick
  rw [List.filter_filter]
  congr 2
  apply List.filter_congr
  intro p _
  exact Bool.and_comm _ _

theorem linked_of (hw : Wf d.glob) (h : ∀ ck ∈ d.infos.map (·.1) ++ d.S.methods.map (·.1), Same' d ck)
    (hn : ∀ p ∈ d.T.methods, p.1 ≠ d.new) : Linked d.glob := by
  have all : ∀ ck, Same' d ck := by
    intro ck
    by_cases m : ck ∈ d.infos.map (·.1) ++ d.S.methods.map (·.1)
    · exact h ck m
    · simp only [List.mem_append, not_or] at m
      have e1 : d.glob.ty ck = d.new := by
        show (match look d.infos ck with | some ci => ci.typeName.attr.id | none => d.new) = _
        cases q : look d.infos ck with
        | none => rfl
        | some ci => exact absurd (List.mem_map_of_mem (f := (·.1)) (look_mem' q)) m.1
      have e2 : (d.S.methods.filter fun (k, _) => k = ck) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp q
        exact m.2 (by have := of_decide_eq_true q; rw [← this]; exact List.mem_map_of_mem hp)
      have e3 : (d.T.methods.filter fun (k, _) => k = d.glob.ty ck) = [] := by
        rw [List.filter_eq_nil_iff, e1]
        intro p hp q
        exact hn p hp (of_decide_eq_true q)
      show All2 _ _ _
      rw [e2, e3]
      exact .nil
  refine ⟨hw, fun ck n => ?_, fun ck => ?_⟩
  · have := ((all ck).filter (p := fun p => p.2.params.length == n + 1) (q := fun p => p.2.params.length == n + 1)
      (fun a b ⟨_, _, _, _, _, _, e, _⟩ => by rw [e])).last
    rw [pick_eq d.glob.S.methods, pick_eq d.glob.T.methods]
    revert this
    show OptR _ (List.filter _ (List.filter _ d.glob.S.methods)).getLast? (List.filter _ (List.filter _ d.glob.T.methods)).getLast? → _
    generalize (List.filter _ (List.filter _ d.glob.S.methods)).getLast? = x
    generalize (List.filter _ (List.filter _ d.glob.T.methods)).getLast? = y
    intro h
    cases h with
    | none => rfl
    | some h => exact ⟨_, rfl, h⟩
  · show aritiesOf d.S.methods _ = aritiesOf d.T.methods _
    unfold aritiesOf
    have : ∀ {l : List (ClosureKey × Meth)} {l' : List (Nat × Meth)}, All2 (fun p p' => MethOk d.glob ck p.2 p'.2) l l' →
        l.map (fun (_, m) => m.params.length - 1) = l'.map fun (_, m) => m.params.length - 1 := by
      intro l l' h
      induction h with
      | nil => rfl
      | cons h _ ih =>
        obtain ⟨_, _, _, _, _, _, e, _⟩ := h
        simp only [List.map_cons, ih, e]
    exact this (all ck)

/-! ### Programs -/

def ctx0 : Ctx := { lam := 1, self := 0, caps := fun _ => false, fname := fun _ => "" }

/-- Compare a program with what the pass returned for it. -/
def validate (body body' : Syn) : Chk (Linked d.glob ∧ Conv d.glob ctx0 body body') :=
  (wfB d).then fun h =>
  (keysB d 200 (d.infos.map (·.1) ++ d.S.methods.map (·.1))).then fun h1 =>
  (chk (∀ p ∈ d.T.methods, p.1 ≠ d.new)).then fun h2 =>
  (convB d 200 ctx0 body body').then fun h3 => .yes ⟨linked_of d h h1 h2, h3⟩

/-- The tree that `runS` evaluates. -/
def prepS (ex : Syn) : Syn := dropUnused true ((dropDecls 1 ex).run ([], [])).1

/-- The tree that `runT` evaluates. -/
def prepT (out : Syn) : Syn := dropUnused true out

/-- The run of the reference: how it ends, and what it shows. -/
def refRun (fuel : Nat) (st : St) (ex : Syn) (oracle : List Bool) : Option (Out × Seen) :=
  let P := ProgS.of st ex
  (mainRes (evalS P fuel) (applyV (armsS P) (callS P (evalS P fuel))) (arg ex 3)
    { fr := { lam := 1 }, w := { oracle } }).map fun (o, s) => (o, { out := o.shown, log := s.w.log.reverse })

/-- The run of the converted program. -/
def convRun (fuel : Nat) (cs : CSt) (out : Syn) (oracle : List Bool) : Option Seen :=
  let P := ProgT.of cs out
  (mainRes (evalT P fuel) (applyV (armsT P) (callT P (evalT P fuel))) (arg out 3)
    { fr := [], w := { oracle } }).map fun (o, s) => { out := o.shown, log := s.w.log.reverse }

theorem runS_eq (h : (prepS ex).children = [a, b, c, e]) :
    runS fuel st ex oracle = (refRun fuel st (prepS ex) oracle).map (·.2) := by
  unfold runS refRun runMain
  have : arg (prepS ex) 3 = e := by simp [arg, h]
  rw [this]
  unfold prepS at *
  simp only [h, Option.map_map]
  rfl

theorem runT_eq (h : (prepT out).children = [a, b, c, e]) :
    runT fuel cs out oracle = convRun fuel cs (prepT out) oracle := by
  unfold runT convRun runMain
  have : arg (prepT out) 3 = e := by simp [arg, h]
  rw [this]
  unfold prepT at *
  simp only [h]
  rfl

/-- Does `validate` accept what the pass returned for `ex`? -/
def accepted (st : St) (ex : Syn) (cs : CSt) (out : Syn) : Bool :=
  (validate (Data.of st cs ex out) (arg ex 3) (arg out 3)).isSome

theorem OR.shown (h : OR (VR G β ld fz) o o') : o.shown = o'.shown := by
  cases h with
  | val h => exact VR.shown h
  | ret h => exact VR.shown h
  | brk | thr => rfl

/-- An accepted program does what the reference does. -/
theorem accepted_runs (h : accepted st ex cs out = true) (hr : refRun fuel st ex oracle = some (o, r)) (hg : Good o = true) :
    ∃ fuel', convRun fuel' cs out oracle = some r := by
  unfold accepted at h
  unfold refRun at hr
  dsimp only at hr
  obtain ⟨⟨L, hc⟩, -⟩ := Option.isSome_iff_exists.1 h
  let d := Data.of st cs ex out
  have hf : Fn d.glob ctx0 := ⟨⟨Nat.zero_le _, rfl⟩, fun _ h => by cases h⟩
  let s0 : StS := { fr := { lam := 1 }, w := { oracle } }
  let t0 : StT := { fr := [], w := { oracle } }
  have hr0 : Rel d.glob ctx0 (fun _ => none) s0 t0 := by
    refine ⟨⟨rfl, rfl, rfl, .nil, ?_, ?_, ?_⟩, ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> intros <;>
      simp_all [s0, t0, look, ctx0]
  have ih := sim L fuel
  have ap : ∀ {β s t f f' as as'}, Rel d.glob ctx0 β s t → VRw d.glob β s.w f f' → All2 (VRw d.glob β s.w) as as' →
      Sim d.glob ctx0 β s (applyV (armsS d.S) (callS d.S (evalS d.S fuel)) f as s)
        fun k => applyV (armsT d.T) (callT d.T (evalT d.T k)) f' as' t := fun hr hv ha =>
    applyV_sim' (callT' := fun k => callT d.T (evalT d.T k)) (fun hr hv ha => call_sim L hr hv ha ih) (arms_eq L) hr hv ha
  have main : Sim d.glob ctx0 (fun _ => none) s0
      (mainRes (evalS d.S fuel) (applyV (armsS d.S) (callS d.S (evalS d.S fuel))) (arg ex 3) s0)
      fun k => mainRes (evalT d.T k) (applyV (armsT d.T) (callT d.T (evalT d.T k))) (arg out 3) t0 :=
    (ih ctx0 hf _ _ _ _ _ hc hr0).bind fun _ _ _ _ _ _ hr hv => (ap hr hv .nil).bind fun _ _ _ _ _ _ hr hv =>
      (ap hr (.atom rfl) .nil).bind fun _ _ _ _ _ st hr _ => .ret hr fun _ => .val (st.toGrow.vr hv)
  obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 hr
  obtain ⟨o₁, s₁⟩ := p
  cases e
  obtain ⟨β', o', t', ⟨k, hk⟩, -, hr', ho⟩ := main o₁ s₁ hp hg
  refine ⟨k, ?_⟩
  unfold convRun
  dsimp only
  have e := hk k (Nat.le_refl _)
  dsimp only [d, Data.of] at e
  dsimp only [t0] at e
  rw [e]
  simp only [Option.map_some, ho.shown, hr'.w.log]

/-- `accepted_runs` for the evaluators that the difftest compares with Julia. -/
theorem runS_runT (h : accepted st (prepS ex) cs (prepT out) = true) (ha : (prepS ex).children = [a, b, c, e])
    (ha' : (prepT out).children = [a', b', c', e']) (hr : refRun fuel st (prepS ex) oracle = some (o, r)) (hg : Good o = true) :
    runS fuel st ex oracle = some r ∧ ∃ fuel', runT fuel' cs out oracle = some r := by
  refine ⟨by rw [runS_eq ha, hr]; rfl, ?_⟩
  obtain ⟨k, hk⟩ := accepted_runs h hr hg
  exact ⟨k, by rw [runT_eq ha', hk]⟩

end JuliaLean.Proofs.JuliaLowering.src.closure_conversion
