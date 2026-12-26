import JuliaLean.JuliaLowering.src.scope_analysis.Paths

/-!
Facts about the trees that scope analysis hands to `binding_analysis.jl`. The properties of the
def-use analysis assume them, and `difftest/compiler/scope_paths.jl` counts how often they hold.
-/

namespace JuliaLean.JuliaLowering.scope

mutual
/-- Bindings that `e` assigns, without the bodies of nested lambdas. -/
def assignsE : Syn → List Nat
  | .mk h _ cs =>
    (match h, cs with
      | .assign, lhs :: _ => if lhs.head = .bindingid then [lhs.attr.id] else []
      | .methodDefs, name :: _ => if name.head = .bindingid then [name.attr.id] else []
      | .noMethodDefs, name :: _ => [name.attr.id]
      | _, _ => []) ++ (if h = .lambda then [] else assignsL cs)
def assignsL : List Syn → List Nat
  | [] => []
  | e :: es => assignsE e ++ assignsL es
end

mutual
/-- Bindings that `e` declares with `local`, and names of local functions in `:function_decl`. -/
def startsE : Syn → List Nat
  | .mk h _ cs =>
    (match h, cs with
      | .local_, cs => (cs.filter (·.head = .bindingid)).map (·.attr.id)
      | .functionDecl, name :: _ => [name.attr.id]
      | _, _ => []) ++ (if h = .lambda then [] else startsL cs)
def startsL : List Syn → List Nat
  | [] => []
  | e :: es => startsE e ++ startsL es
end

mutual
/-- Names of the local functions that `e` defines. -/
def fnamesE : Syn → List Nat
  | .mk h _ cs =>
    (match h, cs with
      | .methodDefs, name :: _ => [name.attr.id]
      | _, _ => []) ++ (if h = .lambda then [] else fnamesL cs)
def fnamesL : List Syn → List Nat
  | [] => []
  | e :: es => fnamesE e ++ fnamesL es
end

/-- No form declares a candidate that an earlier form assigned. Scope analysis puts `:local` at
the start of the scope of a variable, and `:function_decl` comes before `:method_defs`. -/
def ordered (cands : List Nat) : List Syn → Bool
  | [] => true
  | e :: es => (assignsE e).all (fun w => !cands.contains w || !(startsL es).contains w) &&
      ordered cands es

/-- The children that the passes before give to a node. A `while` loop whose condition is a block is
left out: `exec` does not know which value such a condition has. -/
def shape (h : H) (cs : List Syn) : Bool :=
  match h with
  | .assign | .decl => cs.length == 2
  | .return_ => decide (cs.length ≤ 1)
  | .functionType => cs.length == 1
  | .trycatchelse => decide (2 ≤ cs.length)
  | .while_ => match cs with
    | c :: _ :: _ => c.head != .block
    | _ => false
  | .symboliclabel | .label => cs.isEmpty
  | .tryfinally | .if_ | .elseif | .lambda | .functionDecl | .noMethodDefs
  | .break_ | .symbolicblock => decide (1 ≤ cs.length)
  | .method => match cs with
    | c :: _ => (assignsE c).isEmpty
    | [] => false
  | .methodDefs => match cs with
    | c :: _ => (assignsE c).isEmpty && !(startsL cs).contains c.attr.id
    | [] => false
  | _ => true

mutual
/-- `e` has the shape that scope analysis leaves, and every head in it satisfies `ok`. -/
def wfE (ok : H → Bool) (cands : List Nat) : Syn → Bool
  | .mk h a cs => ok h && shape h cs && (!a.leaf || cs.isEmpty) &&
      (h = .lambda || (ordered cands cs && wfL ok cands cs))
def wfL (ok : H → Bool) (cands : List Nat) : List Syn → Bool
  | [] => true
  | e :: es => wfE ok cands e && wfL ok cands es
end

def noBreakH (h : H) : Bool := h != .break_
/-- Heads that make control jump. -/
def jumps : H → Bool
  | .symboliclabel | .label | .break_ | .symbolicgoto | .while_ | .doWhile | .symbolicblock => true
  | _ => false
def straightH (h : H) : Bool := !jumps h
/-- `@label name begin ... end`, which every loop has around it, and label names. -/
def labelH (h : H) : Bool := straightH h || h == .symbolicblock || h == .symboliclabel
def loopH (h : H) : Bool := labelH h || h == .while_ || h == .doWhile
def gotoH (h : H) : Bool := labelH h || h == .symbolicgoto
def blockH (h : H) : Bool := labelH h || h == .break_

/-- The body of a lambda and a variable of it, as `_analyze_lambda_vars!` sees them: `cands` are the
locals and arguments with one assignment, `args` the arguments among them. -/
structure Input where
  env : DuEnv
  cands : List Nat
  body : List Syn
  v : Nat

/-- What scope analysis promises about the input. The name of a local function is left out: the pass
assigns it before it visits the methods. -/
def Input.wf (ok : H → Bool) (i : Input) : Bool :=
  wfL ok i.cands i.body && ordered i.cands i.body && i.cands.contains i.v &&
  decide (((assignsL i.body).filter (· = i.v)).length ≤ 1) && !(fnamesL i.body).contains i.v

/-- The pass gives `v` no box and marks it as always defined. -/
def Input.claimed (i : Input) : Prop :=
  ∃ n h s, duList (duVisit i.env n) i.body false (.init i.cands i.env.args) = some (h, s) ∧
    i.v ∈ s.seen ∧ (i.v ∈ s.live ∨ i.v ∈ s.unused)

/-- `evs` are the events of one run of the body. -/
def Input.runs (i : Input) (evs : List Ev) : Prop :=
  ∃ n ch x ch', seqE (exec i.env n) i.body ch = some (evs, x, ch')

/-- A local that the pass marks as always defined has a value at every read and capture. -/
def DefinedOn (ok : H → Bool) : Prop :=
  ∀ i : Input, i.wf ok = true → i.claimed → i.v ∉ i.env.args →
    ∀ evs, i.runs evs → definedOk i.v false evs = true

/-- A variable without a box does not change after a closure captured it. -/
def FrozenOn (ok : H → Bool) : Prop :=
  ∀ i : Input, i.wf ok = true → i.claimed →
    ∀ evs, i.runs evs → frozenOk i.v false evs = true

end JuliaLean.JuliaLowering.scope
