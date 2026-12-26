import JuliaLean.JuliaLowering.src.binding_analysis

/-!
What a lambda body can do to its variables when it runs. This is the reference for
`binding_analysis.jl`: it knows nothing about the `unused` and `live` sets.

`exec` walks one path through a resolved body and lists the events on it:

* `asg v`: `v` gets a value;
* `use v`: `v` is read, or `@isdefined(v)` asks for it (closure conversion answers `true` for a
  captured variable without a box, so that must be right too);
* `cap v`: a closure that captures `v` is created;
* `decl v`: control reaches `local v`, which makes a new variable.

`[:method f ...]` and `[:function_type f]` name the type of the closure `f`, so they do not read `f`.
A closure is created at its `:function_decl`, and its name is assigned at the end of `:method_defs`.

A list of choices picks the path. One choice is read by each condition, by each `&&` or `||`
between two terms, by each round of a loop, and by each call, which may throw. So both branches of
every condition count as possible, also when the condition is a constant. The body of
`while a && b` only runs when all terms ran.

`@goto l` is followed when `@label l` is a statement of a block around it. A jump into a nested
form is not followed: the path stops there. So a path that `exec` lists is a path of the program,
but some paths that jump into other forms are missing.
-/

namespace JuliaLean.JuliaLowering.scope

inductive Ev where
  | use (v : Nat) | cap (v : Nat) | asg (v : Nat) | decl (v : Nat)
  deriving DecidableEq, Repr, Inhabited

inductive Exit where
  | normal | brk (l : NameKey) | ret | thr | goto (l : NameKey)
  deriving DecidableEq, Repr, Inhabited

/-- The events, how control leaves the form, and the choices that are left. -/
abbrev Path := List Ev × Exit × List Bool

/-- Run one form after the other until one does not end normally. -/
def seqE (f : Syn → List Bool → Option Path) : List Syn → List Bool → Option Path
  | [], ch => some ([], .normal, ch)
  | e :: es, ch =>
    match f e ch with
    | none => none
    | some (ev, .normal, ch) =>
      match seqE f es ch with
      | none => none
      | some (ev', x, ch) => some (ev ++ ev', x, ch)
    | some r => some r

/-- The terms of `&&` or `||`: after each one, stop or go on. -/
def termsE (f : Syn → List Bool → Option Path) : List Syn → List Bool → Option Path
  | [], ch => some ([], .normal, ch)
  | e :: es, ch =>
    match f e ch with
    | none => none
    | some (ev, .normal, ch) =>
      match es, ch with
      | [], ch => some (ev, .normal, ch)
      | _ :: _, false :: ch => some (ev, .normal, ch)
      | _ :: _, true :: ch =>
        match termsE f es ch with
        | none => none
        | some (ev', x, ch) => some (ev ++ ev', x, ch)
      | _ :: _, [] => none
    | some r => some r

/-- The statements after `@label l`, if it is one of the statements. -/
def afterLabel (l : NameKey) : List Syn → Option (List Syn)
  | [] => none
  | e :: es => if e.head = .symboliclabel ∧ e.nameKey = l then some es else afterLabel l es

/-- A block: `all` are its statements, `cur` those from the current one on. -/
def blockE (f : Syn → List Bool → Option Path) (all : List Syn) :
    Nat → List Syn → List Bool → Option Path
  | 0, _, _ => none
  | n + 1, cur, ch =>
    match seqE f cur ch with
    | some (ev, .goto l, ch) =>
      match afterLabel l all with
      | none => some (ev, .goto l, ch)
      | some rest =>
        match blockE f all n rest ch with
        | none => none
        | some (ev', x, ch) => some (ev ++ ev', x, ch)
    | r => r

/-- A loop whose round is `f`. `f` returns `false` when the loop ends. -/
def loopE (f : List Bool → Option (Bool × Path)) : Nat → List Bool → Option Path
  | 0, _ => none
  | n + 1, ch =>
    match f ch with
    | none => none
    | some (true, ev, .normal, ch) =>
      match loopE f n ch with
      | none => none
      | some (ev', x, ch) => some (ev ++ ev', x, ch)
    | some (_, r) => some r

def thenE (r : Option Path) (k : List Bool → Option Path) : Option Path :=
  match r with
  | none => none
  | some (ev, .normal, ch) =>
    match k ch with
    | none => none
    | some (ev', x, ch) => some (ev ++ ev', x, ch)
  | some r => some r

def one (evs : List Ev) (ch : List Bool) : Option Path := some (evs, .normal, ch)

/-- The terms of an `&&` condition. It is true when all of them are. -/
def andE (f : Syn → List Bool → Option Path) : List Syn → List Bool → Option (Bool × Path)
  | [], ch => some (true, [], .normal, ch)
  | e :: es, ch =>
    match f e ch with
    | none => none
    | some (_, .normal, []) => none
    | some (ev, .normal, false :: ch) => some (false, ev, .normal, ch)
    | some (ev, .normal, true :: ch) =>
      match andE f es ch with
      | none => none
      | some (b, ev', x, ch) => some (b, ev ++ ev', x, ch)
    | some r => some (false, r)

/-- The condition of a `while` loop. -/
def condE (f : Syn → List Bool → Option Path) (n : Nat) (c : Syn) (ch : List Bool) :
    Option (Bool × Path) :=
  if c.head = .and then
    match flattenEx .and n c.children with
    | none => none
    | some ts => andE f ts ch
  else andE f [c] ch

/-- One path through `e`. -/
def exec (env : DuEnv) : Nat → Syn → List Bool → Option Path
  | 0, _, _ => none
  | n + 1, e, ch =>
    let run := exec env n
    match e.head, e.children with
    | .bindingid, _ => one [.use e.attr.id] ch
    | .symbolicgoto, _ => some ([], .goto e.nameKey, ch)
    | .break_, l :: val => thenE (seqE run val ch) fun ch => some ([], .brk l.nameKey, ch)
    | .return_, cs => thenE (seqE run cs ch) fun ch => some ([], .ret, ch)
    | .assign, lhs :: rhs :: _ =>
      thenE (run rhs ch) (one (if lhs.head = .bindingid then [.asg lhs.attr.id] else []))
    | .lambda, lbs :: _ => one ((env.captured lbs.attr.id).map .cap) ch
    | .local_, cs => one ((cs.filter (·.head = .bindingid)).map fun c => .decl c.attr.id) ch
    | .decl, _ :: ty :: _ => run ty ch
    | .decl, _ => one [] ch
    | .functionDecl, name :: _ =>
      match env.closure ⟨name.attr.id, env.lambdaId⟩ with
      | some lams => one ((lams.flatMap env.captured).map .cap) ch
      | none => one [] ch
    | .methodDefs, name :: cs =>
      thenE (seqE run cs ch) (one (if name.head = .bindingid then [.asg name.attr.id] else []))
    | .noMethodDefs, name :: _ => one [.asg name.attr.id] ch
    | .method, _ :: cs => seqE run cs ch
    | .functionType, c :: _ => if c.head = .bindingid then one [] ch else run c ch
    | .call, cs => thenE (seqE run cs ch) fun
      | true :: ch => some ([], .thr, ch)
      | false :: ch => one [] ch
      | [] => none
    | .and, cs | .or, cs =>
      match flattenEx e.head n cs with
      | none => none
      | some ts => termsE run ts ch
    | .if_, c :: cs | .elseif, c :: cs => thenE (run c ch) fun
      | true :: ch => match cs with | t :: _ => run t ch | [] => one [] ch
      | false :: ch => match cs with | _ :: f :: _ => run f ch | _ => one [] ch
      | [] => none
    | .trycatchelse, b :: c :: rest =>
      match run b ch with
      | some (ev, .thr, ch) =>
        match run c ch with
        | none => none
        | some (ev', x, ch) => some (ev ++ ev', x, ch)
      | r => thenE r (seqE run rest)
    | .tryfinally, b :: fin =>
      match run b ch with
      | none => none
      | some (ev, x, ch) =>
        match seqE run fin ch with
        | none => none
        | some (ev', .normal, ch) => some (ev ++ ev', x, ch)
        | some (ev', y, ch) => some (ev ++ ev', y, ch)
    | .while_, c :: cs => loopE (fun ch =>
        match condE run n c ch with
        | some (true, r) => (thenE (some r) (seqE run cs)).map (true, ·)
        | r => r) n ch
    | .doWhile, cs => loopE (fun ch =>
        match seqE run cs ch with
        | none => none
        | some (ev, .normal, b :: ch) => some (b, ev, .normal, ch)
        | some (_, .normal, []) => none
        | some r => some (false, r)) n ch
    | .symbolicblock, l :: cs =>
      match seqE run cs ch with
      | some (ev, .brk k, ch) => some (ev, if k = l.nameKey then .normal else .brk k, ch)
      | r => r
    | .block, cs => blockE run cs n cs ch
    | _, cs => if duIgnored e then one [] ch else seqE run cs ch

/-- `v` is never read or captured before it has a value. `a`: `v` has a value. -/
def definedOk (v : Nat) : Bool → List Ev → Bool
  | _, [] => true
  | a, .use w :: evs | a, .cap w :: evs => (w != v || a) && definedOk v a evs
  | a, .asg w :: evs => definedOk v (a || w == v) evs
  | a, .decl w :: evs => definedOk v (a && w != v) evs

/-- `v` does not change after a closure captures it. `c`: a closure holds the current `v`. -/
def frozenOk (v : Nat) : Bool → List Ev → Bool
  | _, [] => true
  | c, .use _ :: evs => frozenOk v c evs
  | c, .cap w :: evs => frozenOk v (c || w == v) evs
  | c, .asg w :: evs => (w != v || !c) && frozenOk v c evs
  | c, .decl w :: evs => frozenOk v (c && w != v) evs

/-- The tables that `_analyze_lambda_vars!` gives to the visitor. -/
def St.duEnv (st : St) (scope : Nat) (args : List Nat) : DuEnv where
  lambdaId := scope
  args := args
  captured := fun sid => (((st.scopes[sid - 1]?.bind (·.localsCapt)).getD []).filter (·.2)).map (·.1)
  closure := fun ck => (look st.closureBindings ck).map (·.lambdas)

end JuliaLean.JuliaLowering.scope
