import JuliaLean.Registry.Types
import JuliaLean.Proofs.Compiler.src.ssair.passes.Refuted
import JuliaLean.Proofs.Compiler.src.ssair.passes.Number
import JuliaLean.Proofs.Compiler.src.ssair.passes.Mutable

/-! The properties of `cfg_simplify!`, for the pinned code and for the fix of JuliaLang/julia#66136. -/

namespace JuliaLean.Proofs.Compiler.src.ssair.passes

open JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.passes JuliaLean.Registry

def NumberingEndsPinned : Prop := NumberingEnds .pinned
def NumberingEndsFixed : Prop := NumberingEnds .fixed
def PhiEdgesUniquePinned : Prop := PhiEdgesUnique .pinned
def PhiEdgesUniqueFixed : Prop := PhiEdgesUnique .fixed
def NoAssertionPinned : Prop := NoAssertion .pinned
def SimplifyEndsFixed : Prop := SimplifyEnds .fixed

theorem numberingEndsPinned_refuted : ¬ NumberingEndsPinned := numberingEnds_pinned_refuted
theorem numberingEndsFixed : NumberingEndsFixed := numberingEnds_fixed
theorem phiEdgesUniquePinned_refuted : ¬ PhiEdgesUniquePinned := phiEdgesUnique_pinned_refuted
theorem noAssertionPinned_refuted : ¬ NoAssertionPinned := noAssertion_refuted .pinned

/-- Registry entries of `Compiler/src/ssair/passes.jl`. -/
def entries : List Entry := [
  { id := "compiler-passes-cfg-simplify-self-loop-hang", juliaFile := "Compiler/src/ssair/passes.jl",
    juliaFns := ["cfg_simplify!(ir::IRCode)"],
    statement := "The loops of cfg_simplify! that give the blocks their new numbers (while !isempty(worklist) and while !resolved_all) end for every valid IR.",
    source := "invariant: optimizing a method terminates",
    status := .refuted, prop := ``NumberingEndsPinned, thm := some ``numberingEndsPinned_refuted,
    issue := "66077, 66136",
    notes := "An empty block that only jumps to itself is dropped when other blocks jump to it. When the loop pops it, it pushes its successor, which is the same block, so the state repeats." },
  { id := "compiler-passes-cfg-simplify-double-phi-edge", juliaFile := "Compiler/src/ssair/passes.jl",
    juliaFns := ["cfg_simplify!(ir::IRCode)"],
    statement := "After cfg_simplify!, a φ node has at most one edge from each block, for every valid IR.",
    source := "invariant: verify_ir refuses a φ node with two edges from one block",
    status := .refuted, prop := ``PhiEdgesUniquePinned, thm := some ``phiEdgesUniquePinned_refuted,
    issue := "66136",
    notes := "A branch reaches the φ node directly and through two empty blocks. The check for φ nodes does not look through the block that was dropped first. The conditional jump then becomes a plain one, and the compiled function returns a wrong result." },
  { id := "compiler-passes-cfg-simplify-numbering-assertion", juliaFile := "Compiler/src/ssair/passes.jl",
    juliaFns := ["cfg_simplify!(ir::IRCode)"],
    statement := "No assertion of cfg_simplify! fails, for every valid IR.",
    source := "invariant: the @assert statements of the function",
    status := .refuted, prop := ``NoAssertionPinned, thm := some ``noAssertionPinned_refuted,
    issue := "none found",
    notes := "@assert bb_rename_succ[curr] == 0 fails when a jump numbered a block before the block that falls through to it. The fix of JuliaLang/julia#66136 does not change this: noAssertion_refuted holds for both versions." },
  { id := "compiler-passes-cfg-simplify-fixed-numbering-ends", juliaFile := "Compiler/src/ssair/passes.jl",
    juliaFns := ["cfg_simplify!(ir::IRCode)"],
    statement := "With the change of JuliaLang/julia#66136, the loops of cfg_simplify! that give the blocks their new numbers end for every valid IR.",
    source := "invariant: optimizing a method terminates",
    status := .proven, prop := ``NumberingEndsFixed, thm := some ``numberingEndsFixed,
    notes := "The model of the proposed code, not of the pinned one. The statement covers the numbering loops, when the first loop gives a result." },
  { id := "compiler-passes-cfg-simplify-fixed-ends", juliaFile := "Compiler/src/ssair/passes.jl",
    juliaFns := ["cfg_simplify!(ir::IRCode)"],
    statement := "With the change of JuliaLang/julia#66136, every loop of cfg_simplify! ends within the fuel of the model, for every valid IR.",
    source := "invariant: optimizing a method terminates",
    status := .todo, prop := ``SimplifyEndsFixed,
    notes := "The numbering loops are done. The walks over predecessors in the first loop and after the numbering are open." },
  { id := "compiler-passes-cfg-simplify-fixed-phi-edges", juliaFile := "Compiler/src/ssair/passes.jl",
    juliaFns := ["cfg_simplify!(ir::IRCode)"],
    statement := "With the change of JuliaLang/julia#66136, a φ node has at most one edge from each block after cfg_simplify!, for every valid IR.",
    source := "invariant: verify_ir refuses a φ node with two edges from one block",
    status := .todo, prop := ``PhiEdgesUniqueFixed },
  { id := "compiler-passes-finalizer-runs-in-loop", juliaFile := "Compiler/src/ssair/passes.jl",
    juliaFns := ["try_resolve_finalizer!", "_update_finalizer_insert!", "reachable_blocks"],
    statement := "On every path that returns, a finalizer that SROA inlines runs as often as it was registered.",
    source := "docstring of finalizer: f(x) is called when there are no more references to x",
    status := .refuted, prop := ``Mutable.FinalizerRunsOnce, thm := some ``Mutable.finalizerRunsOnce_refuted,
    issue := "66088, 65809",
    notes := "The place is the nearest block that post-dominates all uses. When that block is in a loop and the registration is before the loop, the finalizer runs once per turn. JuliaLang/julia#66088 (open) changes this. The driver difftest/compiler/sroa_mutables.jl also finds paths where it runs without a registration, too early, or never." },
  { id := "compiler-passes-sroa-load-reads-last-store", juliaFile := "Compiler/src/ssair/passes.jl",
    juliaFns := ["sroa_mutables!", "compute_value_for_use", "compute_value_for_block", "has_safe_def"],
    statement := "A load of a mutable field that SROA replaces gets the value of the last store to that field, on every path.",
    source := "invariant: an optimization keeps the result",
    status := .todo, prop := ``Mutable.LoadReadsLastStore,
    notes := "Needs that the iterated dominance frontier has every join of two stores. difftest/compiler/sroa_mutables.jl runs the IR before and after the pass on random paths and finds no difference." },
  { id := "compiler-passes-sroa-same-block-store", juliaFile := "Compiler/src/ssair/passes.jl",
    juliaFns := ["find_def_for_use", "find_curblock"],
    statement := "find_def_for_use gives the last store before the use when the block of the use has one.",
    source := "comment: Find the last def before our use",
    status := .proven, prop := ``Mutable.SameBlockStore, thm := some ``Mutable.sameBlockStore }
]

end JuliaLean.Proofs.Compiler.src.ssair.passes
