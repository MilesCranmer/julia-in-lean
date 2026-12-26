import JuliaLean.Registry.Types
import JuliaLean.Compiler.src.ssair.passes

/-! The loop of `cfg_simplify!` that numbers the blocks does not end when an empty block that
only jumps to itself is dropped. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.passes

open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.passes JuliaLean.Registry

/-- Every block has its successors in range, and a dropped block has exactly one, which
`cfg_simplify!` checks (`length(bb.succs) == 1`) before it drops the block. Block 1 is not dropped. -/
def InputOK (inp : RenameInput) : Prop :=
  1 ≤ inp.succs.size ∧ 1 ∉ inp.dropped ∧
  (∀ l ∈ inp.succs, ∀ x ∈ l, 1 ≤ x ∧ x ≤ inp.succs.size) ∧
  ∀ d ∈ inp.dropped, 1 ≤ d ∧ d ≤ inp.succs.size ∧ (inp.succs.getD (d - 1).toNat []).length = 1

/-- The loop ends. -/
def RenameLoopEnds : Prop :=
  ∀ inp, InputOK inp → ∃ fuel, renameLoop inp fuel (renameStart inp.succs.size) ≠ .error "outOfBudget"

/-- Block 1 goes to 2 and 3, and 2 is an empty block that jumps to itself. -/
def selfLoop : RenameInput := ⟨[2], #[[2, 3], [2], []]⟩

/-- The state after the first visit of block 2. The next visit gives it again. -/
def stuck : RenameState := ⟨⟨[3], 2, true, 3⟩, #[1, -2, 0], 2⟩

theorem stuck_step (fuel : Nat) : renameLoop selfLoop (fuel + 1) stuck = renameLoop selfLoop fuel stuck := rfl

theorem stuck_forever : ∀ fuel, renameLoop selfLoop fuel stuck = .error "outOfBudget"
  | 0 => rfl
  | fuel + 1 => (stuck_step fuel).trans (stuck_forever fuel)

theorem renameLoopEnds_refuted : ¬ RenameLoopEnds := by
  intro h
  obtain ⟨fuel, h1⟩ := h selfLoop (by unfold InputOK; decide)
  match fuel, h1 with
  | 0, h1 => exact h1 rfl
  | 1, h1 => exact h1 rfl
  | fuel + 2, h1 => exact h1 (stuck_forever fuel)

/-- Registry entries of `Compiler/src/ssair/passes.jl`. -/
def entries : List Entry := [
  { id := "compiler-passes-cfg-simplify-self-loop-hang", juliaFile := "Compiler/src/ssair/passes.jl",
    juliaFns := ["cfg_simplify!(ir::IRCode)"],
    statement := "The loop of cfg_simplify! that gives the blocks their new numbers (while !isempty(worklist)) ends for every CFG and every set of dropped blocks with one successor.",
    source := "invariant: optimizing a method terminates",
    status := .refuted, prop := ``RenameLoopEnds, thm := some ``renameLoopEnds_refuted,
    issue := "none found",
    notes := "An empty block that only jumps to itself is dropped when other blocks jump to it. When the loop pops it, it pushes its successor, which is the same block, so the state repeats. The Lean model covers this loop alone, simplified (no merged blocks) and without a difftest. The evidence is repro/compiler-passes-cfg-simplify-self-loop-hang.jl, which hangs the compiler on 1.13.4 and at fde6b21ac5; the SIGQUIT backtrace points into this loop (passes.jl:2523)." }
]

end JuliaLean.Proofs.Compiler.src.ssair.passes
