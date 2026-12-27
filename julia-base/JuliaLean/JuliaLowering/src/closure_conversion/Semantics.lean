import JuliaLean.JuliaLowering.src.closure_conversion

/-!
What programs do before and after closure conversion.

`evalS` runs the tree that `convert_closures` gets. It is the reference: a variable is a cell in the
heap, `:local` makes a new cell, and a closure holds the cells of the variables that it captures. So
a closure and the scope around it share their variables, as the manual says.

`evalT` runs the tree that the pass returns. A variable is a slot of its function, `Core.Box` is a
cell in the heap, and a closure is a struct with the values of its fields.

Both share the control flow (`control`), the functions that a program can call (`prim`) and the
world `W`: a log, a list of `Bool`s that decides what `rnd` and `mt` do, a counter, and the closures
that `keep` stored for `callall`.

The pass relies on three claims of `binding_analysis.jl` and `scope_analysis.jl`. `evalS` checks them
and stops with `Out.bad` when one is wrong:

* a captured variable without a box has a value when a closure captures it and when `@isdefined` asks,
  and is not assigned after a closure captured it;
* a variable that is marked as always defined has a value when it is read;
* the scope of a captured variable has started when the closure is made, and the scope of a variable
  with a box has started when it is assigned;
* a closure has been made when its first method definition runs.

Left out (`Out.stuck`): global assignments, static parameters, opaque closures, `@goto`, methods with
argument types other than `Any`, and declared types that are not the name of a type in `isaT`.
A closure can be called before the definition of one of its methods runs, as in Julia: the methods of
all closures are defined before the program starts.
-/

namespace JuliaLean.JuliaLowering.scope

/-- Exceptions. -/
inductive Exc where
  | undef (name : String) | err | typeError | methodError
  deriving DecidableEq, Repr, Inhabited

/-- Values of both evaluators. -/
inductive Val where
  | int (n : Int) | bool (b : Bool) | nothing | str (s : String) | sym (s : String)
  /-- A global function or type. -/
  | fn (name : String)
  /-- A closure of `evalS`: which local function it is, and the cells of its variables. -/
  | clo (ck : ClosureKey) (cells : List (Nat × Nat))
  /-- A `Core.Box`. -/
  | box (addr : Nat)
  /-- A closure of `evalT`: the binding of its type, and its fields. -/
  | obj (ty : Nat) (fields : List Val)
  /-- A closure type, or the type of a captured variable. -/
  | ty (id : Nat)
  deriving Repr, Inhabited

structure W where
  heap : List (Option Val) := []
  /-- Cells whose value was copied into a closure. Only `evalS` uses it. -/
  frozen : List Nat := []
  log : List String := []
  oracle : List Bool := []
  count : Nat := 0
  /-- The newest one first. -/
  cls : List Val := []
  deriving Repr, Inhabited

/-- How an evaluation ends. -/
inductive Out where
  | val (v : Val) | brk (l : String) (v : Val) | ret (v : Val) | thr (e : Exc)
  | stuck
  /-- Only in `evalS`: a claim that closure conversion relies on is wrong. -/
  | bad
  deriving Repr, Inhabited

/-- The state of a function call: its variables `fr`, and the world. -/
structure Sta (φ : Type) where
  fr : φ
  w : W

abbrev Res (φ : Type) := Option (Out × Sta φ)

/-- Go on with the value, if there is one. `none` is running out of fuel. -/
def bindV (r : Res φ) (k : Val → Sta φ → Res φ) : Res φ :=
  match r with
  | some (.val v, s) => k v s
  | r => r

/-! ### Functions that programs call -/

/-- What `lg` writes for a value. -/
def Val.shown : Val → String
  | .int n => toString n
  | .bool b => toString b
  | .nothing => "nothing"
  | .str s | .sym s | .fn s => s
  | .clo _ _ | .obj _ _ => "fn"
  | .box _ | .ty _ => "?"

/-- `v isa T`, for the names of some types. -/
def isaT (v : Val) (t : String) : Option Bool :=
  match t with
  | "Any" => some true
  | "Int" => some (match v with | .int _ => true | _ => false)
  | "Bool" => some (match v with | .bool _ => true | _ => false)
  | "Integer" | "Real" | "Number" => some (match v with | .int _ | .bool _ => true | _ => false)
  | "Function" => some (match v with | .fn _ | .clo _ _ | .obj _ _ => true | _ => false)
  | _ => none

/-- `convert(T, v)::T` -/
def convertT (v : Val) (t : String) : Out :=
  match isaT v t with
  | none => .stuck
  | some true => Out.val v
  | some false => match t, v with
    | "Int", .bool b => .val (.int (if b then 1 else 0))
    | "Bool", .int 0 => .val (.bool false)
    | "Bool", .int 1 => .val (.bool true)
    | "Bool", .int _ => .thr .err
    | _, _ => .thr .methodError

/-- Take the next answer. An empty list says `false`. -/
def W.ask (w : W) : Bool × W := (w.oracle.headD false, { w with oracle := w.oracle.tail })

/-- Global functions that do not call closures. -/
def prim (f : String) (args : List Val) (w : W) : Out × W :=
  match f, args with
  | "lg", args => (.val .nothing, { w with log := " ".intercalate (args.map (·.shown)) :: w.log })
  | "rnd", [] => (.val (.bool w.ask.1), w.ask.2)
  | "fresh", [] => (.val (.int (w.count + 1)), { w with count := w.count + 1 })
  | "mt", [] => (if w.ask.1 then .thr .err else .val .nothing, w.ask.2)
  | "keep", [f] => (.val .nothing, { w with cls := f :: w.cls })
  | "+", [.int a, .int b] => (.val (.int (a + b)), w)
  | _, _ => (.stuck, w)

/-- Read a global: the functions above, `callall`, `call`, and the types that `isaT` knows. -/
def readGlobal (name : String) : Out :=
  if ["lg", "rnd", "fresh", "mt", "keep", "+", "call", "callall", "Any", "Int", "Bool", "Integer",
      "Real", "Number", "Function"].contains name then .val (.fn name) else .thr (.undef name)

/-- `isdefinedglobal` -/
def globalDefined (name : String) : Val := .bool (match readGlobal name with | .val _ => true | _ => false)

/-! ### Control flow -/

section Control
variable {φ : Type} (ev : Syn → Sta φ → Res φ)

/-- Statements in order. The value is the last one. -/
def seqV : List Syn → Val → Sta φ → Res φ
  | [], v, s => some (.val v, s)
  | [e], _, s => ev e s
  | e :: es, _, s => bindV (ev e s) fun v s => seqV es v s

/-- Arguments from left to right. -/
def argsV : List Syn → List Val → Sta φ → (List Val → Sta φ → Res φ) → Res φ
  | [], vs, s, k => k vs.reverse s
  | e :: es, vs, s, k => bindV (ev e s) fun v s => argsV es (v :: vs) s k

/-- The terms of `&&` (`stop = false`) or `||` (`stop = true`). -/
def termsV (stop : Bool) : List Syn → Sta φ → Res φ
  | [], s => some (.val (.bool !stop), s)
  | [e], s => ev e s
  | e :: es, s => bindV (ev e s) fun
    | .bool b, s => if b = stop then some (.val (.bool stop), s) else termsV stop es s
    | _, s => some (.thr .typeError, s)

/-- Go on with a condition. -/
def condV (v : Val) (s : Sta φ) (yes no : Sta φ → Res φ) : Res φ :=
  match v with
  | .bool true => yes s
  | .bool false => no s
  | _ => some (.thr .typeError, s)

/-- Leaves that stand for a constant. -/
def constant (e : Syn) : Option Val :=
  match e.head with
  | .value => some (if e.attr.str = "true" then .bool true else if e.attr.str = "false" then .bool false
      else match e.attr.str.toInt? with | some n => .int n | none => .str e.attr.str)
  | .symbol => some (.sym e.attr.str)
  | .core | .top => some (.fn e.attr.str)
  | .nothing | .tombstone | .inbounds | .meta_ | .loopinfo
  | .other "latestworld_if_toplevel" => some .nothing
  | _ => none

/-- The forms that closure conversion does not change. `app` calls a function. -/
def control (app : Val → List Val → Sta φ → Res φ) (e : Syn) (s : Sta φ) : Res φ :=
  match e.head, e.children with
  | .block, es => seqV ev es .nothing s
  | .call, es => argsV ev es [] s fun vs s => match vs with
    | f :: args => app f args s
    | [] => some (.stuck, s)
  | .and, es => termsV ev false es s
  | .or, es => termsV ev true es s
  | .if_, c :: t :: el | .elseif, c :: t :: el => bindV (ev c s) fun v s => condV v s (ev t) fun s =>
      match el with
      | [] => some (.val .nothing, s)
      | el :: _ => ev el s
  | .while_, [c, body] => bindV (ev c s) fun v s => condV v s
      (fun s => bindV (ev body s) fun _ s => ev e s) fun s => some (.val .nothing, s)
  | .doWhile, [body, c] => bindV (ev body s) fun _ s => bindV (ev c s) fun v s =>
      condV v s (ev e) fun s => some (.val .nothing, s)
  | .symbolicblock, [l, body] => match ev body s with
    | some (.brk l' v, s) => some (if l.attr.str = l' then .val v else .brk l' v, s)
    | r => r
  | .break_, [l] => some (.brk l.attr.str .nothing, s)
  | .break_, [l, x] => bindV (ev x s) fun v s => some (.brk l.attr.str v, s)
  | .return_, [x] => bindV (ev x s) fun v s => some (.ret v, s)
  | .other "removable", [x] => ev x s
  | .trycatchelse, t :: c :: el => match ev t s, el with
    | some (.thr _, s), _ => ev c s
    | some (.val _, s), el :: _ => ev el s
    | r, _ => r
  | .tryfinally, [t, f] => match ev t s with
    | some (.stuck, s) => some (.stuck, s)
    | some (.bad, s) => some (.bad, s)
    | some (o, s) => match ev f s with
      | some (.val _, s) => some (o, s)
      | r => r
    | none => none
  | _, _ => match if e.isLeaf then constant e else none with
    | some v => some (.val v, s)
    | none => some (.stuck, s)

/-- `call(f)`: call `f` with as many arguments as one of its methods takes. -/
def callAuto (arities : Val → List Nat) (callC : Val → List Val → Sta φ → Res φ) (f : Val)
    (s : Sta φ) : Res φ :=
  let (b, w) := s.w.ask
  let s := { s with w }
  if !b then some (.val (.int 0), s)
  else if (arities f).contains 0 then callC f [] s
  else if (arities f).contains 1 then callC f [.int 1] s
  else if (arities f).contains 2 then callC f [.int 2, .int 3] s
  else some (.val (.int 0), s)

/-- `call` each closure in turn. -/
def callEach (arities : Val → List Nat) (callC : Val → List Val → Sta φ → Res φ) :
    List Val → Sta φ → Res φ
  | [], s => some (.val .nothing, s)
  | f :: fs, s => bindV (callAuto arities callC f s) fun _ s => callEach arities callC fs s

/-- Call a function. `callC` calls a closure. -/
def applyV (arities : Val → List Nat) (callC : Val → List Val → Sta φ → Res φ) (f : Val)
    (args : List Val) (s : Sta φ) : Res φ :=
  match f, args with
  | .fn "call", [f] => callAuto arities callC f s
  | .fn "callall", [] =>
    let (b, w) := s.w.ask
    if b then callEach arities callC w.cls.reverse { s with w } else some (.val (.bool false), { s with w })
  | .fn name, args => let (o, w) := prim name args s.w; some (o, { s with w })
  | f, args => callC f args s

end Control

/-- The value that a call returns. -/
def returned (r : Res φ) (fr : ψ) : Res ψ :=
  match r with
  | none => none
  | some (.val v, s) | some (.ret v, s) => some (.val v, { fr, w := s.w })
  | some (.brk _ _, s) => some (.stuck, { fr, w := s.w })
  | some (o, s) => some (o, { fr, w := s.w })

/-- A method: its arguments with `#self#`, and its body. -/
structure Meth where
  lam : Nat := 0
  params : List Nat
  body : Syn
  deriving Repr, Inhabited

/-- The method of `ms` for `n` arguments. The last definition wins. -/
def pick (ms : List (κ × Meth)) (same : κ → Bool) (n : Nat) : Option Meth :=
  ((ms.filter fun (k, m) => same k && m.params.length == n + 1).getLast?).map (·.2)

def aritiesOf (ms : List (κ × Meth)) (same : κ → Bool) : List Nat :=
  (ms.filter fun (k, _) => same k).map fun (_, m) => m.params.length - 1

/-! ### The reference -/

/-- The program for `evalS`. -/
structure ProgS where
  bindings : List BindingInfo
  methods : List (ClosureKey × Meth)
  /-- The captured variables of a closure. -/
  captures : ClosureKey → List Nat

def ProgS.info (P : ProgS) (id : Nat) : BindingInfo := (P.bindings[id - 1]?).getD default

/-- The variables of a function: the cell of each one, and the closures that `:function_decl` made
and that `:method_defs` has not assigned yet. -/
structure FrS where
  lam : Nat
  cells : List (Nat × Nat) := []
  pending : List (Nat × Val) := []

abbrev StS := Sta FrS

def W.alloc (w : W) (v : Option Val) : Nat × W := (w.heap.length, { w with heap := w.heap ++ [v] })
def W.load (w : W) (a : Nat) : Option Val := (w.heap[a]?).join
def W.store (w : W) (a : Nat) (v : Val) : W := { w with heap := w.heap.set a (some v) }

/-- A new cell for a variable. -/
def newCell (id : Nat) (v : Option Val) (s : StS) : StS :=
  let (a, w) := s.w.alloc v
  { fr := { s.fr with cells := put s.fr.cells id a }, w }

/-- New cells for the arguments of a call. -/
def newCells : List (Nat × Val) → StS → StS
  | [], s => s
  | (id, v) :: l, s => newCells l (newCell id (some v) s)

/-- The name of a declared type. -/
def typeName (info : Nat → BindingInfo) (ty : Syn) : Option String :=
  match ty.head with
  | .bindingid => if (info ty.attr.id).kind = .global then some (info ty.attr.id).name else none
  | .core => some ty.attr.str
  | _ => none

/-- Assign a variable. -/
def assignS (P : ProgS) (id : Nat) (v : Val) (s : StS) : Out × StS :=
  let b := P.info id
  if b.kind = .global then (.stuck, s) else
  if (look s.fr.cells id).isNone && isBoxed b then (.bad, s) else
  let converted : Out := match b.type with
    | none => .val v
    | some ty => match typeName P.info ty with
      | some t => convertT v t
      | none => .stuck
  match converted with
  | .val x =>
    let s := if (look s.fr.cells id).isSome then s else newCell id none s
    match look s.fr.cells id with
    | none => (.stuck, s)
    | some a =>
      if s.w.frozen.contains a then (.bad, s) else (.val v, { s with w := s.w.store a x })
  | o => (o, s)

/-- Take the cells of the captured variables. -/
def captureS (P : ProgS) (s : StS) : List Nat → List (Nat × Nat) → List Nat → Option (List (Nat × Nat) × List Nat)
  | [], cells, frozen => some (cells.reverse, frozen)
  | id :: ids, cells, frozen =>
    match look s.fr.cells id with
    | none => none
    | some a =>
      if isBoxed (P.info id) then captureS P s ids ((id, a) :: cells) frozen
      else if (s.w.load a).isSome then captureS P s ids ((id, a) :: cells) (a :: frozen)
      else none

/-- Call a closure. -/
def callS (P : ProgS) (ev : Syn → StS → Res FrS) (f : Val) (args : List Val) (s : StS) : Res FrS :=
  match f with
  | .clo ck cells => match pick P.methods (· = ck) args.length with
    | none => some (.thr .methodError, s)
    | some m =>
      returned (ev m.body (newCells (m.params.zip (f :: args)) { fr := { lam := m.lam, cells }, w := s.w })) s.fr
  | _ => some (.stuck, s)

def stepS (P : ProgS) (ev : Syn → StS → Res FrS) (e : Syn) (s : StS) : Res FrS :=
  match e.head, e.children with
  | .bindingid, _ =>
    let id := e.attr.id
    let b := P.info id
    if b.kind = .global then some (readGlobal b.name, s) else
    match (look s.fr.cells id).map s.w.load with
    | some (some v) => some (.val v, s)
    | some none => some (if b.isAlwaysDefined then .bad else .thr (.undef b.name), s)
    | none => some (.stuck, s)
  | .assign, [x, rhs] => bindV (ev rhs s) fun v s =>
      if x.head = .bindingid then some (assignS P x.attr.id v s)
      else if x.head = .placeholder then some (.val v, s) else some (.stuck, s)
  | .isdefined, [x] =>
    let b := P.info x.attr.id
    if x.head != .bindingid then some (.stuck, s) else
    if b.kind = .global then some (.val (globalDefined b.name), s) else
    match (look s.fr.cells x.attr.id).map s.w.load with
    | some (some _) => some (.val (.bool true), s)
    | some none =>
      some (if b.isAlwaysDefined || (b.isCaptured && !isBoxed b) then .bad else .val (.bool false), s)
    | none => some (.stuck, s)
  | .local_, [x] => some (.val .nothing, newCell x.attr.id none s)
  | .decl, _ => some (.val .nothing, s)
  | .functionDecl, [name] =>
    let ck : ClosureKey := ⟨name.attr.id, s.fr.lam⟩
    match captureS P s (P.captures ck) [] s.w.frozen with
    | none => some (.bad, s)
    | some (cells, frozen) => some (.val .nothing, {
        fr := { s.fr with pending := put s.fr.pending name.attr.id (.clo ck cells) }
        w := { s.w with frozen } })
  | .methodDefs, [name, _, _] =>
    match look s.fr.pending name.attr.id with
    | none => some (.bad, s)
    | some f =>
      match assignS P name.attr.id f { s with fr := { s.fr with
        pending := s.fr.pending.filter (·.1 != name.attr.id) } } with
      | (.val _, s) => some (.val .nothing, s)
      | r => some r
  | .other "later_method_defs", _ => some (.val .nothing, s)
  | _, _ => control ev (applyV (fun | .clo ck _ => aritiesOf P.methods (· = ck) | _ => []) (callS P ev)) e s

/-- Run a tree before closure conversion. `none` is running out of fuel. -/
def evalS (P : ProgS) : Nat → Syn → StS → Res FrS
  | 0, _, _ => none
  | n + 1, e, s => stepS P (evalS P n) e s

mutual
/-- The methods of the local functions in a tree of the lambda `lam`. -/
def methodsS (lam : Nat) : Syn → List (ClosureKey × Meth)
  | .mk h _ cs =>
    match h, cs with
    | .method, [name, _, .mk _ _ [lbs, args, _, body]] =>
      (⟨name.attr.id, lam⟩, { lam := lbs.attr.id, params := args.children.map (·.attr.id), body }) ::
        methodsS lbs.attr.id body
    | _, cs => methodsSL lam cs
def methodsSL (lam : Nat) : List Syn → List (ClosureKey × Meth)
  | [] => []
  | e :: es => methodsS lam e ++ methodsSL lam es
end

mutual
/-- Only the first `:function_decl` of a local function makes its closure, and only the first
`:method_defs` after it assigns the closure to the name, in the order of the source. The manual says
not to define methods of local functions conditionally, which is where this shows. So the reference
runs a tree without the later ones. `ds` has the closures so far, `ms` the ones with methods. A
definition in another lambda makes another closure. -/
def dropDecls (lam : Nat) : Syn → StateM (List ClosureKey × List ClosureKey) Syn
  | .mk h a cs => do
    let (ds, ms) ← get
    match h, cs with
    | .functionDecl, [name] =>
      let ck : ClosureKey := ⟨name.attr.id, lam⟩
      if ds.contains ck then return tomb
      set (ck :: ds, ms)
      return .mk h a cs
    | .lambda, lbs :: cs => return .mk h a (lbs :: (← dropDeclsL lbs.attr.id cs))
    | .methodDefs, name :: cs =>
      let ck : ClosureKey := ⟨name.attr.id, lam⟩
      set (ds, ck :: ms)
      return .mk (if ms.contains ck then .other "later_method_defs" else h) a (name :: (← dropDeclsL lam cs))
    | _, cs => return .mk h a (← dropDeclsL lam cs)
def dropDeclsL (lam : Nat) : List Syn → StateM (List ClosureKey × List ClosureKey) (List Syn)
  | [] => return []
  | e :: es => return (← dropDecls lam e) :: (← dropDeclsL lam es)
end

/-! ### The converted program -/

/-- The program for `evalT`. -/
structure ProgT where
  bindings : List BindingInfo
  /-- The methods of each closure type. -/
  methods : List (Nat × Meth)
  /-- The names of the fields of each closure type. -/
  fields : Nat → Option (List String)

def ProgT.info (P : ProgT) (id : Nat) : BindingInfo := (P.bindings[id - 1]?).getD default

/-- The slots of a function. -/
abbrev StT := Sta (List (Nat × Val))

/-- Functions of `Core` that closure conversion inserts. -/
def primT (P : ProgT) (f : Val) (args : List Val) (w : W) : Option (Out × W) :=
  match f, args with
  | .fn "Box", [] => some (.val (.box (w.alloc none).1), (w.alloc none).2)
  | .fn "Box", [v] => some (.val (.box (w.alloc (some v)).1), (w.alloc (some v)).2)
  | .fn "getfield", [.box a, .sym "contents"] => some (((w.load a).map Out.val).getD .stuck, w)
  | .fn "getfield", [.obj ty vs, .sym n] =>
    some ((((P.fields ty).bind fun ns => ((ns.zip vs).lookup n)).map Out.val).getD .stuck, w)
  | .fn "isdefined", [.box a, .sym "contents"] => some (.val (.bool (w.load a).isSome), w)
  | .fn "setfield!", [.box a, .sym "contents", v] => some (.val v, w.store a v)
  | .fn "isa", [v, .fn t] => some (((isaT v t).map fun b => Out.val (.bool b)).getD .stuck, w)
  | .fn "typeassert", [v, .fn t] => some (match isaT v t with
    | some true => Out.val v
    | some false => .thr .typeError
    | none => .stuck, w)
  | .fn "isdefinedglobal", [_, .sym n] => some (.val (globalDefined n), w)
  | .fn "convert", [.fn t, v] => some (convertT v t, w)
  | .fn "_typeof_captured_variable", [_] => some (.val (.ty 0), w)
  | .fn "apply_type", .ty n :: _ => some (.val (.ty n), w)
  | _, _ => none

/-- Call a closure. -/
def callT (P : ProgT) (ev : Syn → StT → Res (List (Nat × Val))) (f : Val) (args : List Val)
    (s : StT) : Res (List (Nat × Val)) :=
  match f with
  | .obj ty _ => match pick P.methods (· = ty) args.length with
    | none => some (.thr .methodError, s)
    | some m => returned (ev m.body { fr := m.params.zip (f :: args), w := s.w }) s.fr
  | _ => some (.stuck, s)

def stepT (P : ProgT) (ev : Syn → StT → Res (List (Nat × Val))) (e : Syn) (s : StT) :
    Res (List (Nat × Val)) :=
  match e.head, e.children with
  | .bindingid, _ =>
    let b := P.info e.attr.id
    if b.kind = .global then
      some (if (P.fields e.attr.id).isSome then .val (.ty e.attr.id) else readGlobal b.name, s) else
    match look s.fr e.attr.id with
    | some v => some (.val v, s)
    | none => some (.thr (.undef b.name), s)
  | .assign, [x, rhs] => bindV (ev rhs s) fun v s =>
      if x.head = .bindingid then some (.val v, { s with fr := put s.fr x.attr.id v })
      else if x.head = .placeholder then some (.val v, s) else some (.stuck, s)
  | .isdefined, [x] => some (.val (.bool (look s.fr x.attr.id).isSome), s)
  | .other "newvar", [x] => some (.val .nothing, { s with fr := s.fr.filter (·.1 != x.attr.id) })
  | .other "new", es => argsV ev es [] s fun
    | .ty n :: vs, s => some (.val (.obj n vs), s)
    | _, s => some (.stuck, s)
  | .method, _ => some (.val .nothing, s)
  | .call, .mk .core { str := "eval_closure_type", .. } _ :: _ => some (.val .nothing, s)
  | _, _ => control ev (fun f args s => match primT P f args s.w with
      | some (o, w) => some (o, { s with w })
      | none => applyV (fun | .obj ty _ => aritiesOf P.methods (· = ty) | _ => []) (callT P ev) f args s) e s

/-- Run a tree after closure conversion. `none` is running out of fuel. -/
def evalT (P : ProgT) : Nat → Syn → StT → Res (List (Nat × Val))
  | 0, _, _ => none
  | n + 1, e, s => stepT P (evalT P n) e s

/-- The type in the signature of a method of a closure. -/
def selfType : Syn → Option Nat
  | .mk .call _ (_ :: .mk .call _ (_ :: ty :: _) :: _) =>
    match ty with
    | .mk .bindingid a _ => some a.id
    | .mk .call _ (_ :: .mk .bindingid a _ :: _) => some a.id
    | _ => none
  | _ => none

mutual
/-- The methods of closures that a converted tree defines. -/
def methodsT : Syn → List (Nat × Meth)
  | .mk h _ cs =>
    (match h, cs with
      | .method, [_, sig, .mk _ _ [_, args, _, body]] =>
        match selfType sig with
        | some ty => [(ty, { params := args.children.map (·.attr.id), body })]
        | none => []
      | _, _ => []) ++ methodsTL cs
def methodsTL : List Syn → List (Nat × Meth)
  | [] => []
  | e :: es => methodsT e ++ methodsTL es
end

/-! ### Whole programs -/

mutual
/-- `linear_ir.jl` leaves out a `:removable` whose value is not used, for example the value of a method
definition. `used` says if the value of the tree is used. -/
def dropUnused (used : Bool) : Syn → Syn
  | .mk h a cs =>
    match h, cs with
    | .other "removable", cs => if used then .mk h a (dropUnusedL true true cs) else tomb
    | .block, cs => .mk h a (dropUnusedL false used cs)
    | .and, cs | .or, cs => .mk h a (dropUnusedL true used cs)
    | .if_, c :: cs | .elseif, c :: cs => .mk h a (dropUnused true c :: dropUnusedL used used cs)
    | .while_, [c, body] => .mk h a [dropUnused true c, dropUnused false body]
    | .doWhile, [body, c] => .mk h a [dropUnused false body, dropUnused true c]
    | .symbolicblock, [l, body] => .mk h a [l, dropUnused used body]
    | .trycatchelse, [t, c, el] => .mk h a [dropUnused false t, dropUnused used c, dropUnused used el]
    | .trycatchelse, cs => .mk h a (dropUnusedL used used cs)
    | .tryfinally, [t, f] => .mk h a [dropUnused used t, dropUnused false f]
    | _, cs => .mk h a (dropUnusedL true true cs)
/-- `used` is for the last tree, `first` for the other ones. -/
def dropUnusedL (first used : Bool) : List Syn → List Syn
  | [] => []
  | [e] => [dropUnused used e]
  | e :: es => dropUnused first e :: dropUnusedL first used es
end

/-- What a run shows. -/
structure Seen where
  out : String
  log : List String
  deriving DecidableEq, Repr

def Out.shown : Out → String
  | .val v | .ret v => v.shown
  | .thr (.undef x) => "UndefVarError " ++ x
  | .thr .err => "ErrorException"
  | .thr .typeError => "TypeError"
  | .thr .methodError => "MethodError"
  | .stuck => "stuck"
  | .bad => "bad"
  | .brk _ _ => "break"

/-- Evaluate the top-level tree, call the function that it returns, and then `callall()`. -/
def mainRes (eval : Syn → Sta φ → Res φ) (app : Val → List Val → Sta φ → Res φ) (body : Syn)
    (s : Sta φ) : Res φ :=
  bindV (eval body s) fun f s => bindV (app f [] s) fun v s =>
    bindV (app (.fn "callall") [] s) fun _ s => some (.val v, s)

def runMain (eval : Syn → Sta φ → Res φ) (app : Val → List Val → Sta φ → Res φ) (body : Syn)
    (s : Sta φ) : Option Seen :=
  (mainRes eval app body s).map fun (o, s) => { out := o.shown, log := s.w.log.reverse }

def ProgS.of (st : St) (ex : Syn) : ProgS where
  bindings := st.bindings
  methods := methodsS 1 ex
  captures := fun ck => match look st.closureBindings ck with
    | none => []
    | some cbs => sortBy ltNat ((cbs.lambdas.flatMap fun lb =>
        (((st.scopes[lb - 1]?.bind (·.localsCapt)).getD []).filter (·.2)).map (·.1)).foldl ins [])

def ProgT.of (s : CSt) (out : Syn) : ProgT where
  bindings := s.st.bindings
  methods := methodsT out
  fields := fun ty => (s.infos.find? fun (_, ci) => ci.typeName.attr.id == ty).map fun (_, ci) =>
    ci.fieldNames.map (·.attr.str)

/-- The pass without its last step, `flatten_blocks`. -/
def convertRaw (mod : Nat) (st : St) (ex : Syn) (fuel : Nat := defaultFuel) : Option (Syn × CSt) :=
  match ex.children with
  | lbs :: _ :: sps :: _ =>
    let lb := lambdaBindings lbs
    let c : CCtx := { mod, top := lb, lam := lb, toplevel := false, lifted := true, toplevelPure := true }
    match (closureConvertLambda (convertClosuresRec fuel) c ex sps.children).run { st } with
    | .ok r => some r
    | .error _ => none
  | _ => none

/-- Run the tree that `resolve_scopes` returned. -/
def runS (fuel : Nat) (st : St) (ex : Syn) (oracle : List Bool) : Option Seen :=
  let ex := dropUnused true ((dropDecls 1 ex).run ([], [])).1
  let P := ProgS.of st ex
  let ev := evalS P fuel
  match ex.children with
  | [_, _, _, body] => runMain ev
      (applyV (fun | .clo ck _ => aritiesOf P.methods (· = ck) | _ => []) (callS P ev)) body
      { fr := { lam := 1 }, w := { oracle } }
  | _ => none

/-- Run the tree that `convert_closures` returned. -/
def runT (fuel : Nat) (s : CSt) (out : Syn) (oracle : List Bool) : Option Seen :=
  let out := dropUnused true out
  let P := ProgT.of s out
  let ev := evalT P fuel
  match out.children with
  | [_, _, _, body] => runMain ev
      (applyV (fun | .obj ty _ => aritiesOf P.methods (· = ty) | _ => []) (callT P ev)) body
      { fr := [], w := { oracle } }
  | _ => none

end JuliaLean.JuliaLowering.scope
