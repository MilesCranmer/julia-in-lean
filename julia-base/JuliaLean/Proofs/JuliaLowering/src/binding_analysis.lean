import JuliaLean.Registry.Types
import JuliaLean.Proofs.JuliaLowering.src.binding_analysis.Straight

/-!
Claims of `binding_analysis.jl` about variables: without a `Core.Box`, and always defined.

They hold for code without jumps (`binding_analysis/Straight.lean`). Below are the small programs
that break them with loops, `@goto`, `@label` blocks and `break name value`.
-/

namespace JuliaLean.Proofs.JuliaLowering.src.binding_analysis

open JuliaLean.JuliaLowering.scope

/-- `x`, `x = 0`, `local x`, `() -> x` and an unknown condition. -/
private abbrev x : Syn := bindingEx 1
private abbrev setx : Syn := node .assign [x, leaf .value "0"]
private abbrev localx : Syn := node .local_ [x]
private abbrev clo : Syn := node .lambda [.mk .lambdabindings { leaf := true, id := 2 } []]
private abbrev cond : Syn := leaf .value "c"
private abbrev lbl (h : H) : Syn := leaf h "l"

private abbrev input (body : List Syn) : Input where
  env := { lambdaId := 1, args := [], captured := fun s => if s = 2 then [1] else [], closure := fun _ => none }
  cands := [1]
  body := body
  v := 1

private theorem runs {ok body} (n h s ch evs y ch') (hw : (input body).wf ok = true)
    (hd : duList (duVisit (input body).env n) body false (.init [1] []) = some (h, s))
    (hs : 1 ∈ s.seen ∧ (1 ∈ s.live ∨ 1 ∈ s.unused))
    (hr : seqE (exec (input body).env n) body ch = some (evs, y, ch')) :
    (input body).wf ok = true ∧ (input body).claimed ∧ (input body).runs evs :=
  ⟨hw, ⟨n, h, s, hd, hs⟩, ⟨n, ch, y, ch', hr⟩⟩

/-- `while c; x = 0; () -> x; end`: the second round assigns the captured `x`. -/
def frozenLoop : Prop := FrozenOn loopH
theorem frozenLoop_refuted : ¬ frozenLoop := by
  intro h
  have ⟨a, b, c⟩ := runs (ok := loopH) (body := [localx, node .while_ [cond, node .block [setx, clo]]])
    9 _ _ [true, true, false] _ _ _ (by decide +kernel) rfl (by decide +kernel) rfl
  exact absurd (h _ a b _ c) (by decide +kernel)

/-- `@label l; x = 0; () -> x; c && @goto l`: the same loop with `@goto`. -/
def frozenGoto : Prop := FrozenOn gotoH
theorem frozenGoto_refuted : ¬ frozenGoto := by
  intro h
  have ⟨a, b, c⟩ := runs (ok := gotoH) (body := [node .block [localx, lbl .symboliclabel, setx, clo,
      node .and [cond, lbl .symbolicgoto]]])
    9 _ _ [true, false] _ _ _ (by decide +kernel) rfl (by decide +kernel) rfl
  exact absurd (h _ a b _ c) (by decide +kernel)

/-- `@label l begin c && break l; x = 0 end; x`: the pass forgets that `break` skips `x = 0`. -/
def definedBlock : Prop := DefinedOn blockH
theorem definedBlock_refuted : ¬ definedBlock := by
  intro h
  have ⟨a, b, c⟩ := runs (ok := blockH) (body := [localx, node .symbolicblock [lbl .symboliclabel,
      node .and [cond, node .break_ [lbl .symboliclabel]], setx], x])
    9 _ _ [true] _ _ _ (by decide +kernel) rfl (by decide +kernel) rfl
  exact absurd (h _ a b (by simp) _ c) (by decide +kernel)

/-- `@label l begin c && break l (() -> x) end; x = 0`: the pass does not visit the value. -/
def frozenBlock : Prop := FrozenOn blockH
theorem frozenBlock_refuted : ¬ frozenBlock := by
  intro h
  have ⟨a, b, c⟩ := runs (ok := blockH) (body := [localx, node .symbolicblock [lbl .symboliclabel,
      node .and [cond, node .break_ [lbl .symboliclabel, clo]]], setx])
    9 _ _ [true] _ _ _ (by decide +kernel) rfl (by decide +kernel) rfl
  exact absurd (h _ a b _ c) (by decide +kernel)

/-- With loops, a local that is marked as always defined has a value at every read. -/
def definedLoop : Prop := DefinedOn loopH
/-- With `@goto`, a local that is marked as always defined has a value at every read. -/
def definedGoto : Prop := DefinedOn gotoH

open JuliaLean.Registry (Entry)

private def src : String := "JuliaLowering/src/binding_analysis.jl"
private def fns : List String := ["du_visit!(ctx, state::DefUseState, e)", "du_visit_test!(ctx, state, e)",
  "_analyze_lambda_vars!(ctx, ex)"]
private def comment : String := "comment JuliaLowering/src/binding_analysis.jl:1-22"
private def assumed : String := "The paths are those of an evaluator that takes both branches of every condition and lets every call throw. Assumed of the lambda body, as Input.wf: the shape that scope analysis leaves, at most one assignment of the variable, and no declaration of a candidate after its assignment. This held for every candidate in the difftest (--op wf). Names of local functions are left out, and so is the claim that :always_defined makes for let."

/-- Registry entries of `JuliaLowering/src/binding_analysis.jl`. -/
def entries : List Entry := [
  { id := "lowering-box-defined-straight", juliaFile := src, juliaFns := fns,
    statement := "In every lambda body without loops, @goto and labeled blocks, a local that the def-use analysis marks as always defined has a value at every read, @isdefined and capture, on every path, also with return, try, catch, else and finally.",
    source := comment, status := .proven, prop := ``definedOnStraight, thm := some ``definedStraight, notes := assumed },
  { id := "lowering-box-frozen-straight", juliaFile := src, juliaFns := fns,
    statement := "In every lambda body without loops, @goto and labeled blocks, a local or argument that the def-use analysis leaves without a Core.Box is not assigned after a closure captured it, on every path.",
    source := comment, status := .proven, prop := ``frozenOnStraight, thm := some ``frozenStraight, notes := assumed },
  { id := "lowering-box-loop-capture", juliaFile := src, juliaFns := fns ++ ["du_leave_loop!(state, prev)"],
    statement := "The same as lowering-box-frozen-straight for bodies with loops.",
    source := comment, status := .refuted, prop := ``frozenLoop, thm := some ``frozenLoop_refuted,
    issue := "#37690 (related)",
    notes := "local x; while c; x = 0; () -> x; end. Wrong since 1.14.0-alpha1 (#60597), right in 1.10 to 1.13. " ++ assumed },
  { id := "lowering-box-goto-capture", juliaFile := src, juliaFns := fns,
    statement := "The same as lowering-box-frozen-straight for bodies with @goto and @label.",
    source := comment, status := .refuted, prop := ``frozenGoto, thm := some ``frozenGoto_refuted,
    issue := "#37690", notes := "@label l; x = 0; () -> x; c && @goto l. Known. " ++ assumed },
  { id := "lowering-box-labeled-break", juliaFile := src, juliaFns := fns,
    statement := "The same as lowering-box-defined-straight for bodies with labeled blocks and break.",
    source := comment, status := .refuted, prop := ``definedBlock, thm := some ``definedBlock_refuted,
    issue := "none found", notes := "local x; @label l begin c && break l; x = 0 end; x. " ++ assumed },
  { id := "lowering-box-break-value", juliaFile := src, juliaFns := fns,
    statement := "The same as lowering-box-frozen-straight for bodies with labeled blocks and break.",
    source := comment, status := .refuted, prop := ``frozenBlock, thm := some ``frozenBlock_refuted,
    issue := "none found", notes := "local x; @label l begin c && break l (() -> x) end; x = 0. " ++ assumed },
  { id := "lowering-box-defined-loop", juliaFile := src, juliaFns := fns,
    statement := "The same as lowering-box-defined-straight for bodies with loops, without break and continue.",
    source := comment, status := .todo, prop := ``definedLoop,
    notes := "Open. The random programs of difftest/compiler/scope_paths.jl gave no counterexample." },
  { id := "lowering-box-defined-goto", juliaFile := src, juliaFns := fns,
    statement := "The same as lowering-box-defined-straight for bodies with @goto and @label.",
    source := comment, status := .todo, prop := ``definedGoto,
    notes := "Open. The evaluator does not follow a jump into a nested form." }
]

end JuliaLean.Proofs.JuliaLowering.src.binding_analysis
