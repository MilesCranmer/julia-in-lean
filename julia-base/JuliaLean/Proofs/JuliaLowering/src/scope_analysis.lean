import JuliaLean.Registry.Types
import JuliaLean.JuliaLowering.src.scope_analysis.Rules

/-!
`scope_analysis.jl` against the scope rules of the manual (`scope_analysis/Rules.lean`).
-/

namespace JuliaLean.Proofs.JuliaLowering.src.scope_analysis

open JuliaLean.JuliaLowering.scope

/-- When scope analysis accepts a program, every name in it belongs to the scope that the rules of the
manual give. -/
def resolvesByRules : Prop :=
  ∀ (env : Env) (bindings : List BindingInfo) (layers : List (Nat × Bool)) (fuel : Nat) (e out : Syn)
    (st : St), (resolveOnly env fuel e).run { bindings, layers } = .ok (out, st) →
    Rules.wrong env { bindings, layers } st fuel e = []

private def x (layer : Nat) : Syn := .mk .identifier { str := "x", layer, leaf := true } []

/-- What a scope does with `x` before the inner scope: nothing, `x = 0`, `local x`, `global x`. -/
private def stmts (layer : Nat) : List (List Syn) :=
  [[], [node .assign [x layer, leaf .value "0"]], [node .local_ [x layer]], [node .global [x layer]]]

private def around (inner : List Syn) : List (List Syn) :=
  [ [node .scopeBlock (leaf .neutralScope :: inner)], [node .scopeBlock (leaf .hardScope :: inner)],
    [node .lambda [node .block [], node .block [], node .block inner]] ]

/-- Programs with `depth` nested scopes. Each scope can use `x` of the user or of a macro, and has one
of the first `k` of `stmts`. -/
private def programs (layers : List Nat) (k : Nat) : Nat → List (List Syn)
  | 0 => layers.flatMap fun l => ((stmts l).take k).map (· ++ [x l])
  | n + 1 => layers.flatMap fun l => ((stmts l).take k).flatMap fun s =>
      (programs layers k n).flatMap fun p => (around p).map fun a => s ++ a ++ [x l]

/-- Layer 0 is the code of the user, layer 1 a macro. `x` is a global before the program or not. -/
private def envs : List Env :=
  [true, false].flatMap fun soft => [[], [(0, "x")]].map fun defined =>
    { ctxLayer := 0, enableSoftScopes := soft, defined }

private def agrees (env : Env) (p : List Syn) : Bool :=
  match (resolveOnly env 12 (node .block p)).run { layers := [(0, false), (0, true)] } with
  | .ok (_, st) => (Rules.wrong env { layers := [(0, false), (0, true)] } st 12 (node .block p)).isEmpty
  | .error _ => false

/-- With and without interactive soft scopes. Two nested scopes inside the
program only without declarations, and with `x` defined before. -/
private def small : List (Env × List Syn) :=
  envs.flatMap fun env => (programs [0, 1] 4 0 ++ programs [0, 1] 4 1 ++
    if env.defined.isEmpty then [] else programs [0] 2 2).map (env, ·)

/-- `resolvesByRules` for the programs in `small`. -/
def resolvesByRulesSmall : Prop := ∀ q ∈ small, agrees q.1 q.2 = true

set_option maxRecDepth 100000 in
private theorem small_ok : (small.all fun q => agrees q.1 q.2) = true := by decide +kernel

theorem resolvesByRulesSmall_proven : resolvesByRulesSmall := by
  simpa [resolvesByRulesSmall, List.all_eq_true] using small_ok

open JuliaLean.Registry (Entry)

private def src : String := "JuliaLowering/src/scope_analysis.jl"
private def fns : List String := ["resolve_name(ctx, ex; exclude_toplevel_globals)", "enter_scope!(ctx, ex)",
  "_find_scope_decls!(ctx, scope, ex)", "_resolve_scopes(ctx, ex, scope)"]
private def manual : String := "doc/src/manual/variables-and-scoping.md; doc/src/manual/metaprogramming.md (hygiene)"

/-- Registry entries of `JuliaLowering/src/scope_analysis.jl`. -/
def entries : List Entry := [
  { id := "lowering-scope-rules-small", juliaFile := src, juliaFns := fns,
    statement := "Bounded to 944 cases. A program does nothing, assigns x, or declares it local or global, then has at most one scope (soft, hard, or a function) that does the same; each x can come from the user or from a macro. In 72 more programs, up to two scopes inside each other do nothing or assign x. Each program runs with and without interactive soft scopes, the first 200 also with and without a global x defined before. Scope analysis accepts the program, and every x belongs to the scope that the rules of the manual give.",
    source := manual, status := .proven, prop := ``resolvesByRulesSmall, thm := some ``resolvesByRulesSmall_proven,
    notes := "Bounded: exhaustive check by kernel evaluation. The rules (scope_analysis/Rules.lean) look only at the scopes around a name, so the owner of a name cannot depend on sibling scopes or on names of other macro layers. The warning for an ambiguous assignment in a file is not part of it." },
  { id := "lowering-scope-rules", juliaFile := src, juliaFns := fns,
    statement := "When scope analysis accepts a program, every name in it belongs to the scope that the rules of the manual give.",
    source := manual, status := .todo, prop := ``resolvesByRules,
    notes := "Open. scope_analysis.jl --op rules found no counterexample in random programs and in the source of Base, the compiler, JuliaLowering and the standard libraries. Names that a scope around them has as a type variable of a method signature are left out." }
]

end JuliaLean.Proofs.JuliaLowering.src.scope_analysis
