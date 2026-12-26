import JuliaLean.JuliaLowering.src.scope_analysis

/-!
The scope rules of the manual (`doc/src/manual/variables-and-scoping.md`), written down directly:
which scope owns a name. This is the reference for `scope_analysis.jl`. It has no bindings, no
state and no tables: `owner` only reads the scopes around a name, from the inside out.

So it does not depend on sibling scopes at all, and names from different macro layers never meet,
because a name is a pair of a string and a layer.
-/

namespace JuliaLean.JuliaLowering.scope.Rules

inductive Decl where
  /-- `local x`, an argument or a static parameter -/
  | loc
  /-- `global x` -/
  | glob
  /-- a type variable of a method signature -/
  | typevar
  deriving DecidableEq, Repr

/-- What is written directly in one scope, without the scopes inside it. -/
structure Scope where
  id : Nat
  /-- `for`, `while` and `try` make soft scopes; functions, `let` and comprehensions hard ones. -/
  soft : Bool
  /-- The global scope, that is top-level code. -/
  toplevel : Bool
  decls : List (NameKey × Decl)
  assigned : List NameKey
  deriving Repr

inductive Owner where
  | loc (scope : Nat)
  /-- `global x` in a local scope around the name -/
  | declaredGlobal
  | global
  deriving DecidableEq, Repr

structure World where
  /-- `true` in the REPL and notebooks, where soft scopes assign to existing globals -/
  interactive : Bool
  /-- the global exists before this expression runs -/
  exists_ : NameKey → Bool
  /-- the name comes from a macro and is not escaped, so it is no global of the user -/
  hygienic : NameKey → Bool

/-- The scope that owns `x`, seen from the innermost scope of the list. -/
def owner (w : World) (x : NameKey) : List Scope → Owner
  | [] => .global
  | s :: outer =>
    match look s.decls x with
    | some .glob => if s.toplevel then .global else .declaredGlobal
    | some _ => .loc s.id
    | none =>
      let around := owner w x outer
      if !s.assigned.contains x then around
      else match around with
      -- an assignment uses the local variable around it, or the declared global
      | .loc i => .loc i
      | .declaredGlobal => .declaredGlobal
      | .global =>
        if s.toplevel then if w.hygienic x then .loc s.id else .global
        else
          -- a soft scope that is not inside a hard one
          let soft := s.soft && outer.all fun o => o.soft || o.toplevel
          let known := w.exists_ x || outer.any fun o => o.toplevel &&
            (o.assigned.contains x || look o.decls x == some .glob)
          if soft && w.interactive && known && !w.hygienic x then .global else .loc s.id

/-! ### Reading the scopes from a desugared tree -/

def isScope (h : H) : Bool :=
  h == .scopeBlock || h == .lambda || h == .toplevelLambda || h == .generatedLambda || h == .methodDefs
def names (cs : List Syn) : List NameKey := (cs.filter (·.head = .identifier)).map (·.nameKey)

/-- Declarations and assignments in `e`, without the scopes inside it. -/
def written : Nat → Syn → List (NameKey × Decl) × List NameKey
  | 0, _ => ([], [])
  | n + 1, e =>
    let below := if needsResolution e && !isScope e.head then e.children.map (written n) else []
    let first := names (e.children.take 1)
    let mine : List (NameKey × Decl) × List NameKey := match e.head with
      | .local_ => (first.map (·, .loc), [])
      | .global => (first.map (·, .glob), [])
      | .functionDecl | .assign | .constdecl | .assignOrConstdeclIfGlobal =>
        ([], names ((e.children.take 1).filter (·.attr.mod.isNone)))
      | _ => ([], [])
    (mine :: below).foldl (fun a b => (a.1 ++ b.1, a.2 ++ b.2)) ([], [])

/-- The scope that the node `e` opens. -/
def open_ (n id : Nat) (e : Syn) : Scope :=
  let w := e.children.map (written n)
  let own := match e.head, e.children with
    | .methodDefs, _ :: tvs :: _ =>
      (names (tvs.children.flatMap fun t => t.children.take 1)).map (·, Decl.typevar)
    | .lambda, args :: sps :: _ | .toplevelLambda, args :: sps :: _
    | .generatedLambda, args :: sps :: _ => (names (args.children ++ sps.children)).map (·, Decl.loc)
    | _, _ => []
  { id
    soft := e.head == .scopeBlock && (e.children.head?.map (·.head == .neutralScope)).getD false
    toplevel := e.head == .toplevelLambda
    decls := own ++ w.flatMap (·.1)
    assigned := w.flatMap (·.2) }

/-- Every name in `e` with the scopes around it. The number of a scope is its place in the tree. -/
def uses : Nat → List Scope → Syn → StateM Nat (List (NameKey × List Scope))
  | 0, _, _ => return []
  | n + 1, around, e => do
    if e.head = .identifier then
      return if e.attr.mod.isSome then [] else [(e.nameKey, around)]
    if !needsResolution e then return []
    if isScope e.head then
      let id ← modifyGet fun i => (i + 1, i + 1)
      let s := open_ n id e
      return (← e.children.mapM (uses n (s :: around))).flatten
    return (← e.children.mapM (uses n around)).flatten

/-- The owner of `x` in the tables that the pass leaves, seen from the scope `sid`. -/
def tableOwner (st : St) (x : NameKey) : Nat → Nat → Owner
  | 0, _ => .global
  | n + 1, sid =>
    match st.scopes[sid - 1]? with
    | none => .global
    | some s =>
      if sid = 0 then .global
      else match look s.vars x with
      | some b =>
        if ((st.bindings[b - 1]?).map (·.kind)) = some .global then
          if s.nodeIsToplevel then .global else .declaredGlobal
        else .loc sid
      | none => tableOwner st x n s.parentId

def world (env : Env) (st : St) (fuel : Nat) (e : Syn) : World where
  interactive := env.enableSoftScopes || containsSoftscopeMarker fuel e
  exists_ x := match st.layers[x.layer]? with
    | some (m, _) => env.defined.contains (m, x.name)
    | none => false
  hygienic x := match st.layers[x.layer]? with
    | some (_, escaped) => escaped && x.layer != env.ctxLayer
    | none => false

/-- The names whose owner in the tables is not the one that the rules give. Names that a scope
around them has as a type variable are left out: a lambda in `:method_defs` has its own copy. -/
def wrong (env : Env) (st0 st : St) (fuel : Nat) (e : Syn) : List (NameKey × Owner × Owner) :=
  let isLambda := e.head == .lambda || e.head == .toplevelLambda || e.head == .generatedLambda
  let top := if isLambda then e else node .toplevelLambda [node .block [], node .block [], e]
  let us := ((uses fuel [] top).run 0).1
  let w := world env st0 fuel e
  us.filterMap fun (x, around) =>
    if around.any fun s => look s.decls x == some .typevar then none
    else
      let a := owner w x around
      let b := tableOwner st x (st.scopes.length + 1) ((around.head?.map (·.id)).getD 0)
      if a = b then none else some (x, a, b)

end JuliaLean.JuliaLowering.scope.Rules
