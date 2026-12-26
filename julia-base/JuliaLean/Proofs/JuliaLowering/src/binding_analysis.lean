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

end JuliaLean.Proofs.JuliaLowering.src.binding_analysis
