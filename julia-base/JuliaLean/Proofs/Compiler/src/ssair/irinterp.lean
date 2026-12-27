import JuliaLean.Registry.Types
import JuliaLean.Proofs.Compiler.src.ssair.irinterp.Refuted
import JuliaLean.Proofs.Compiler.src.ssair.irinterp.Scan
import JuliaLean.Proofs.Compiler.src.ssair.irinterp.Converge
import JuliaLean.Proofs.Compiler.src.ssair.irinterp.Types
import JuliaLean.Proofs.Compiler.src.ssair.irinterp.Effects
import JuliaLean.Proofs.Compiler.src.ssair.irinterp.Kill

/-!
Properties of `Compiler/src/ssair/irinterp.jl`: semi-concrete evaluation, which runs abstract
interpretation again over optimized IR with better argument types. The model is
`JuliaLean/Compiler/src/ssair/irinterp.lean`.

Files under `irinterp/`: `Input` (which IR is well formed), `Refuted` (the bugs), `Steps` (every
change to the IR is one of a few small steps), `Scan` (the order of the blocks), `Converge` (phase
2), `Types`, `Effects` and `Kill`.
-/

namespace JuliaLean.Proofs.Compiler.src.ssair.irinterp

open JuliaLean.Registry JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR JuliaLean.Compiler.ssair.irinterp

/-- The def-use map that phase 2 starts with lists every use in the blocks that can be reached, if
`scan!` visits each block once. -/
def DefUseComplete : Prop :=
  ∀ (ir : IRCode) (given : Array Ty) (sv s : IRSV) (stmtIp : JuliaLean.Compiler.inferencestate.BSBMP)
    (completed : Bool) (blocks : List Int),
    inputOk smallInterp ir given = true → IRSV.new smallInterp ir given = .ok sv →
    phase2Start smallInterp sv = .ok (some (stmtIp, s)) → visits s.ir false = .ok (completed, blocks) →
    blocks.Nodup →
    ∀ bb ∈ blocks, ∀ b idx inst d, aget s.ir.cfg.blocks bb = .ok b → b.first ≤ idx → idx ≤ b.last →
      s.ir.get idx = .ok inst → .ssa d ∈ inst.stmt.ops → ∃ uses, s.tpdum.uses d = .ok uses ∧ idx ∈ uses

private def src : String := "Compiler/src/ssair/irinterp.jl"
private def main : String := "ir_abstract_constant_propagation(interp::AbstractInterpreter, irsv::IRInterpretationState; externally_refined)"
private def reprocess : String := "reprocess_instruction!(interp::AbstractInterpreter, inst::Instruction, idx::Int, bb::Union{Int,Nothing}, irsv::IRInterpretationState)"
private def scanFn : String := "scan!(callback, scanner::BBScanner, forwards_only::Bool)"
private def terminator : String := "process_terminator!(@nospecialize(stmt), bb::Int, scanner::BBScanner)"
private def populate : String := "populate_def_use_map!(tpdum::TwoPhaseDefUseMap, scanner::BBScanner)"
private def updatePhiFn : String := "update_phi!(irsv::IRInterpretationState, from::Int, to::Int)"
private def killBlockFn : String := "kill_block!(ir::IRCode, bb::Int)"
private def killEdgeFn : String := "kill_edge!(irsv::IRInterpretationState, from::Int, to::Int)"

/-- Registry entries of `Compiler/src/ssair/irinterp.jl`. -/
def entries : List Entry := [
  { id := "compiler-irinterp-scans-cover-edges", juliaFile := src, juliaFns := [scanFn, terminator, populate, main],
    statement := "For every interpreter and every IR without empty or overlapping blocks whose jumps stay in the CFG, whenever the two scans of ir_abstract_constant_propagation finish: together they visit block 1 and every successor of each block they visit, so the switch from the first loop to the second misses no edge. If the first loop runs to its end, each successor was visited after its block, so there was no backedge. populate_def_use_map! also visits block 1 and every successor of each block it visits.",
    source := "comments Compiler/src/ssair/irinterp.jl:378-380 and 435",
    status := .proven, prop := ``ScansCoverEdges, thm := some ``scansCoverEdges,
    notes := "General. Successors are those of the last statement when process_terminator! sees it. scan_logged proves that the log of the visits does not change the scan. The worklist can lose its greatest element (compiler-inferencestate-bsbmp-push-loses-max); process_terminator! never pushes in the order that does that. That a block is visited once is false (compiler-irinterp-scan-once)." },
  { id := "compiler-irinterp-uses-visited", juliaFile := src, juliaFns := [main, reprocess],
    statement := "For every interpreter: when phase 2 ends, it has visited every statement that was on the worklist, and after each visit that returned true, every use of that statement that the def-use map lists, apart from the last statement of the IR.",
    source := "comment Compiler/src/ssair/irinterp.jl:463",
    status := .proven, prop := ``UsesVisited, thm := some ``usesVisited,
    notes := "General. The def-use map must only name statements of the IR. The last statement is excepted because the worklist can lose its greatest element; it is a terminator, so nothing uses its type. Phase 2 may not end (compiler-irinterp-terminates)." },
  { id := "compiler-irinterp-types-narrow", juliaFile := src, juliaFns := [main, reprocess, updatePhiFn, killBlockFn],
    statement := "For every monotone interpreter, IR whose statement types are no narrower than what the interpreter gives, and argument types no wider than those of the IR: the type of every statement in the result is no wider than before, and is again no narrower than what the interpreter gives.",
    source := "invariant: a type is only replaced by a better one, Compiler/src/ssair/irinterp.jl:252-271",
    status := .proven, prop := ``TypesNarrow, thm := some ``typesNarrow,
    notes := "General. Monotone: narrower operand types give a narrower type, tmerge and tmeet are monotone, and tmerge(a, b) is no narrower than a. flatInterp_monotone shows that such interpreters exist. Julia's own inference is not monotone everywhere (type size limits)." },
  { id := "compiler-irinterp-effects-sound", juliaFile := src, juliaFns := [main, reprocess, killBlockFn],
    statement := "For every interpreter: if the returned nothrow is true, then each statement of the input was replaced by nothing or by an unreachable ReturnNode(), or came with IR_FLAG_NOTHROW, or is a GotoIfNot whose condition was found to be a constant Bool, or is an expression for which the interpreter gave the effect nothrow. If noub is true, then each was replaced by nothing, or came with IR_FLAG_NOUB, or is an expression for which the interpreter gave noub.",
    source := "invariant: the callers use the returned effects, computed at Compiler/src/ssair/irinterp.jl:495-506",
    status := .proven, prop := ``EffectsSound, thm := some ``effectsSound,
    notes := "General. The difftest also ran the IR on concrete arguments: no call threw when nothrow was returned." },
  { id := "compiler-irinterp-update-phi", juliaFile := src, juliaFns := [updatePhiFn],
    statement := "update_phi!(irsv, from, to), when block to still has a predecessor: every φ-node of the block loses the edge from, with its value, and keeps all other pairs of edge and value in order. This includes φ-nodes behind statements that are already constants. No other statement changes.",
    source := "JuliaLang/julia#66086; comment Compiler/src/ssair/irinterp.jl:119",
    status := .proven, prop := ``UpdatePhiSpec, thm := some ``updatePhiSpec,
    notes := "General. Before #66086 the loop stopped at the first constant, and a later φ-node kept an edge that was gone." },
  { id := "compiler-irinterp-kills-only-unreachable", juliaFile := src, juliaFns := [killEdgeFn, killBlockFn, updatePhiFn],
    statement := "kill_edge!(irsv, from, to) on IR with a reducible CFG, after any earlier kill_edge! calls: every statement stays as it is, apart from the edges and values of φ-nodes, or is in a block that no path from block 1 reaches over the edges that are left. Assumptions on the CFG as in compiler-tarjan-kill-edges-reducible.",
    source := "docstring Compiler/src/ssair/tarjan.jl:268-276",
    status := .proven, prop := ``KillsOnlyUnreachable, thm := some ``killsOnlyUnreachable,
    notes := "General for reducible CFGs. For irreducible ones it needs compiler-tarjan-kill-edge (todo)." },
  { id := "compiler-irinterp-terminates", juliaFile := src, juliaFns := [main, reprocess],
    statement := "Semi-concrete evaluation of well-formed IR ends.",
    source := "invariant: compiling a method terminates",
    status := .refuted, prop := ``Terminates, thm := some ``terminates_refuted,
    issue := "none found",
    notes := "Counterexample: twoLoops, 9 statements. Two φ-nodes that are both the constant 3 put each other on the worklist for ever, because reprocess_instruction! returns true for every constant (irinterp.jl:265)." },
  { id := "compiler-irinterp-dead-catch-return", juliaFile := src, juliaFns := [main],
    statement := "Semi-concrete evaluation of well-formed IR throws no error.",
    source := "invariant: inference does not throw",
    status := .refuted, prop := ``NeverThrows, thm := some ``neverThrows_refuted,
    issue := "none found",
    notes := "Counterexample: skippedTry, 8 statements: UndefRefError for the ReturnNode() of a dead catch block, which keeps its virtual predecessor 0." },
  { id := "compiler-irinterp-handles-heads", juliaFile := src, juliaFns := [reprocess],
    statement := "reprocess_instruction! handles every expression head that is_relevant_expr lists for IR.",
    source := "comment Compiler/src/ssair/irinterp.jl:200 (COMBAK); Compiler/src/ssair/ir.jl:675-683",
    status := .refuted, prop := ``HandlesHeads, thm := some ``handlesHeads_refuted,
    issue := "none found",
    notes := "Counterexample: invoke_modify, which the inliner makes of @atomic x.f += y. cfunction, new_opaque_closure, copyast and pop_exception are not handled either; no call that gets there was found for them." },
  { id := "compiler-irinterp-fixpoint", juliaFile := src, juliaFns := [main, updatePhiFn],
    statement := "The result is a fixpoint: interpreting a statement of a block with predecessors again, with the types of the result, does not give a narrower type.",
    source := "comments Compiler/src/ssair/irinterp.jl:378-380 and 463",
    status := .refuted, prop := ``Fixpoint, thm := some ``fixpoint_refuted,
    issue := "none found",
    notes := "Counterexample: oneIteration, 4 statements. A φ-node that loses its backedge is not visited again. The result is only less precise, not wrong." },
  { id := "compiler-irinterp-scan-once", juliaFile := src, juliaFns := [scanFn, populate],
    statement := "scan! visits each block at most once.",
    source := "invariant: populate_def_use_map! fills the space that the first scans counted",
    status := .refuted, prop := ``ScanOnce, thm := some ``scanOnce_refuted,
    issue := "none found",
    notes := "Counterexample: jumpBack, 5 blocks with a jump to a lower number that is not a backedge. scan!(..., true) then also reports a backedge in an acyclic CFG (jumpBack_false_backedge). None of 24737 optimized IRs of Base and Compiler has such a jump." },
  { id := "compiler-irinterp-defuse-complete", juliaFile := src, juliaFns := [populate, main],
    statement := "The def-use map that phase 2 starts with lists every use in the reachable blocks, if scan! visits each block once.",
    source := "comments Compiler/src/ssair/irinterp.jl:435 and 459",
    status := .todo, prop := ``DefUseComplete,
    notes := "Needs that the first two scans count at least the uses that are left, across the edits between them. In 60000 random cases with kill_def_use! and scan! repaired, no use was lost." }
]

end JuliaLean.Proofs.Compiler.src.ssair.irinterp
