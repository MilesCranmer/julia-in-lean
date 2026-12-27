import JuliaLean.Registry.Types
import JuliaLean.Proofs.Compiler.src.ssair.IncrementalCompact.Bounded
import JuliaLean.Proofs.Compiler.src.ssair.IncrementalCompact.Counts

/-!
Properties of `IncrementalCompact` in `Compiler/src/ssair/ir.jl`: how `compact!` renumbers
statements, places new nodes, counts uses and kills edges. The model is
`JuliaLean/Compiler/src/ssair/IncrementalCompact.lean`.

Files under `IncrementalCompact/`: `Checks` (`verify_ir`, an interpreter for the IR, and use
counts), `Family` (the IR of the bounded checks), `Bounded` (these checks and the refuted
statements) and `Counts` (general proofs).
-/

namespace JuliaLean.Proofs.Compiler.src.ssair.IncrementalCompact

open JuliaLean.Registry JuliaLean.Compiler.ssair JuliaLean.Compiler.ssair.IR

/-- `compact!` without CFG transforms is right for IR of any size. -/
def PlainAll : Prop :=
  ∀ ir out, ir.newNodes = #[] → Valid ir →
    (∀ i ∈ ir.stmts.toList, i.ty = .any ∧ (i.stmt.isTerminator = true → i.flag = 0)) →
    compact! ir = .ok out → wellFormed out = true ∧ ∀ n steps, sameRuns n steps ir out = true

private def src : String := "Compiler/src/ssair/ir.jl"

/-- Registry entries of `IncrementalCompact`. -/
def entries : List Entry := [
  { id := "compact-new-node-perm", juliaFile := src, juliaFns := ["IncrementalCompact(code::IRCode, cfg_transform::CFGTransformState)"],
    statement := "For all new nodes, the perm of the constructor has every index 1..n exactly once and is strictly sorted by new_node_order: by position, attach_after nodes after the statement, PhiNodes first at a position, then insertion order.",
    source := "comment Compiler/src/ssair/ir.jl:411-416",
    status := .proven, prop := ``PermSorted, thm := some ``permSorted,
    notes := "General. PhiNodes first is new at this pin." },
  { id := "compact-setindex-counts", juliaFile := src, juliaFns := ["setindex!(compact::IncrementalCompact, @nospecialize(v), ssa::Union{SSAValue, NewSSAValue})", "kill_current_uses!(compact::IncrementalCompact, @nospecialize(stmt))", "kill_current_use!(compact::IncrementalCompact, @nospecialize(val))", "_count_added_node!(compact::IncrementalCompact, @nospecialize(val))", "count_added_node!(compact::IncrementalCompact, @nospecialize(v))", "getindex(compact::IncrementalCompact, ssa::SSAValue)", "getindex(compact::IncrementalCompact, ssa::NewSSAValue)"],
    statement := "For every compaction state whose used_ssas and new_new_used_ssas are the true numbers of uses in the compacted statements and the new nodes: if setindex!(compact, v, ssa) for an SSAValue or NewSSAValue returns, the counts are again the true numbers.",
    source := "invariant of _oracle_check, Compiler/src/ssair/ir.jl",
    status := .proven, prop := ``SetKeepsCounts, thm := some ``setKeepsCounts,
    notes := "General, for any statement and any state. It rests on two facts: count_added_node! adds and kill_current_uses! subtracts the number of uses of each value." },
  { id := "compact-plain-small", juliaFile := src, juliaFns := ["IncrementalCompact(code::IRCode, cfg_transform::CFGTransformState)", "IncrementalCompact(code::IRCode, allow_cfg_transforms::Bool=false)", "CFGTransformState!(blocks::Vector{BasicBlock}, allow_cfg_transforms::Bool=false)", "process_phinode_value(old_values::Vector{Any}, i::Int, late_fixup::Vector{Int}, already_inserted, result_idx::Int, ssa_rename::Vector{Any}, used_ssas::Vector{Int}, new_new_used_ssas::Vector{Int}, do_rename_ssa::Bool, mark_refined!::Union{Refiner, Nothing})", "process_phinode_values(old_values::Vector{Any}, late_fixup::Vector{Int}, already_inserted, result_idx::Int, ssa_rename::Vector{Any}, used_ssas::Vector{Int}, new_new_used_ssas::Vector{Int}, do_rename_ssa::Bool, mark_refined!::Union{Refiner, Nothing})", "renumber_ssa2(val::SSAValue, ssanums::Vector{Any}, used_ssas::Vector{Int}, new_new_used_ssas::Vector{Int}, do_rename_ssa::Bool, mark_refined!::Union{Refiner, Nothing})", "renumber_ssa2!(@nospecialize(stmt), ssanums::Vector{Any}, used_ssas::Vector{Int}, new_new_used_ssas::Vector{Int}, late_fixup::Vector{Int}, result_idx::Int, do_rename_ssa::Bool, mark_refined!::Union{Refiner, Nothing})", "process_node!(compact::IncrementalCompact, result_idx::Int, inst::Instruction, idx::Int, processed_idx::Int, active_bb::Int, do_rename_ssa::Bool)", "finish_current_bb!(compact::IncrementalCompact, active_bb::Int, old_result_idx::Int=compact.result_idx, unreachable::Bool=false)", "iterate(it::CompactPeekIterator, (idx, aidx, bidx)::NTuple{3, Int}=(it.start_idx, it.compact.new_nodes_idx, 1))", "iterate(compact::IncrementalCompact, state=nothing)", "iterate_compact(compact::IncrementalCompact)", "maybe_erase_unused!(compact::IncrementalCompact, idx::Int, in_worklist::Bool, extra_worklist::Vector{Int})", "maybe_erase_unused!(callback::Function, compact::IncrementalCompact, idx::Int, in_worklist::Bool, extra_worklist::Vector{Int})", "fixup_phinode_values!(compact::IncrementalCompact, old_values::Vector{Any}, reify_new_nodes::Bool)", "fixup_node(compact::IncrementalCompact, @nospecialize(stmt), reify_new_nodes::Bool)", "just_fixup!(compact::IncrementalCompact, new_new_nodes_offset::Union{Int, Nothing} = nothing, late_fixup_offset::Union{Int, Nothing} = nothing)", "simple_dce!(compact::IncrementalCompact)", "simple_dce!(callback::T, compact::IncrementalCompact) where {T<:Function}", "null_dce_callback(x::SSAValue)", "non_dce_finish!(compact::IncrementalCompact)", "finish(compact::IncrementalCompact)", "complete(compact::IncrementalCompact)", "compact!(code::IRCode, allow_cfg_transforms::Bool=false)", "CompactPeekIterator(compact::IncrementalCompact, start_idx::Int)", "CompactPeekIterator(compact::IncrementalCompact, start_idx::Int, end_idx::Int)", "entry_at_idx(entry::NewNodeInfo, idx::Int, start_idx::Int, include_stmts_before_start::Bool)"],
    statement := "Bounded to every one of the 108 ways in which three blocks can end (return, goto, gotoifnot with an unknown, true or false condition) without a jump to block 1; a block with a predecessor starts with a φ-node, then has a call that uses it and must stay, a deletable call, and the terminator. compact!(ir) returns, the use counts are exact after every step and after finish, no new node is left, the result passes the checks of verify_ir, it does the same calls with the same values as ir for every choice of branches (4 blocks deep), and it has the same edges.",
    source := "invariant: verify_ir and _oracle_check; compact! must keep the meaning",
    status := .proven, prop := ``PlainSmall, thm := some ``plainSmall,
    notes := "Bounded: exhaustive check by kernel evaluation. The general statement is compact-plain (todo)." },
  { id := "compact-new-nodes-small", juliaFile := src, juliaFns := ["process_newnode!(compact::IncrementalCompact, new_idx::Int, new_node_entry::Instruction, new_node_info::NewNodeInfo, idx::Int, active_bb::Int, do_rename_ssa::Bool)", "stmts_awaiting_insertion(compact::IncrementalCompact, idx::Int)", "process_node!(compact::IncrementalCompact, result_idx::Int, inst::Instruction, idx::Int, processed_idx::Int, active_bb::Int, do_rename_ssa::Bool)", "iterate_compact(compact::IncrementalCompact)"],
    statement := "Bounded to four 3-block CFGs (a diamond, a loop, a branch that is always and one that is never taken) with one new call before or after any statement, which the return of its block uses (68 IRs): compact!(ir) is right as in compact-plain-small, and compact!(ir, true) returns well formed IR without new nodes that does the same as ir.",
    source := "docstring of NewNodeInfo, Compiler/src/ssair/ir.jl:405-410",
    status := .proven, prop := ``NewNodesSmall, thm := some ``newNodesSmall,
    notes := "Bounded: exhaustive check by kernel evaluation." },
  { id := "compact-transform-small", juliaFile := src, juliaFns := ["kill_edge_terminator!(compact::IncrementalCompact, active_bb::Int, from::Int, to::Int)", "compacted_stmt_range(compact::IncrementalCompact, bb::BasicBlock, active_bb::Int, to::Int)", "may_replace_phi(values::Vector{Any}, phi_bb::BasicBlock, idx::Int)", "process_node!(compact::IncrementalCompact, result_idx::Int, inst::Instruction, idx::Int, processed_idx::Int, active_bb::Int, do_rename_ssa::Bool)"],
    statement := "Bounded to the 108 IRs of compact-plain-small: compact!(ir, true) returns well formed IR that does the same as ir, or it throws the BoundsError of compact-kill-edge-dead-block-twice (6 of the 108).",
    source := "invariant: verify_ir; comments in kill_edge_terminator!",
    status := .proven, prop := ``TransformSmall, thm := some ``transformSmall,
    notes := "Bounded: exhaustive check by kernel evaluation. No block jumps to block 1; see compact-phi-entry-edge." },
  { id := "compact-transform-edges-small", juliaFile := src, juliaFns := ["kill_edge_terminator!(compact::IncrementalCompact, active_bb::Int, from::Int, to::Int)", "compacted_stmt_range(compact::IncrementalCompact, bb::BasicBlock, active_bb::Int, to::Int)", "may_replace_phi(values::Vector{Any}, phi_bb::BasicBlock, idx::Int)", "CFGTransformState!(blocks::Vector{BasicBlock}, allow_cfg_transforms::Bool=false)"],
    statement := "Bounded to the 108 CFGs of compact-plain-small, and except for the 6 that throw: after compact!(ir, true) the edges are exactly those of the CFG with every known branch folded and the edges out of unreachable blocks deleted; blocks that were unreachable before are gone, the others keep their order.",
    source := "comments Compiler/src/ssair/ir.jl:1515-1550",
    status := .proven, prop := ``EdgesSmall, thm := some ``edgesSmall,
    notes := "Bounded: exhaustive check by kernel evaluation. The expected edges come from plain reachability, so this also compares the kill_edge! of compaction with the edit of a CFG." },
  { id := "compact-twice-small", juliaFile := src, juliaFns := ["compact!(code::IRCode, allow_cfg_transforms::Bool=false)", "finish(compact::IncrementalCompact)"],
    statement := "Bounded to the 108 CFGs of compact-plain-small, with φ-nodes that use the deletable call of block 1: after two rounds of compact!, a third one changes neither the statements nor the edges.",
    source := "invariant: compaction reaches a fixed point",
    status := .proven, prop := ``TwiceSmall, thm := some ``twiceSmall,
    notes := "Bounded: exhaustive check by kernel evaluation. One round is not enough: finish leaves nothing where it deletes unused statements, and the next round drops these." },
  { id := "compact-phi-entry-edge", juliaFile := src, juliaFns := ["process_node!(compact::IncrementalCompact, result_idx::Int, inst::Instruction, idx::Int, processed_idx::Int, active_bb::Int, do_rename_ssa::Bool)"],
    statement := "For valid IR, if compact!(ir, true) returns, the result does the same as ir.",
    source := "invariant: compact! must keep the meaning; the map! in process_node! keeps edge 0",
    status := .refuted, prop := ``TransformKeepsRuns, thm := some ``transformKeepsRuns_refuted,
    issue := "none found",
    notes := "Counterexample: a loop whose header is block 1. The φ-node loses its value for the function entry (edge 0)." },
  { id := "compact-kill-edge-dead-block-twice", juliaFile := src, juliaFns := ["kill_edge_terminator!(compact::IncrementalCompact, active_bb::Int, from::Int, to::Int)"],
    statement := "For valid IR, compact!(ir, true) returns.",
    source := "invariant: the optimizer does not throw",
    status := .refuted, prop := ``TransformReturns, thm := some ``transformReturns_refuted,
    issue := "JuliaLang/julia#66042 (open PR)",
    notes := "Counterexample: block 1 always goes to 3, and the dead block 2 is a loop. kill_edge_terminator! comes to block 2 again and reads result_bbs[-2]." },
  { id := "compact-killed-phi-use-counts", juliaFile := src, juliaFns := ["kill_edge_terminator!(compact::IncrementalCompact, active_bb::Int, from::Int, to::Int)"],
    statement := "For valid IR, the use counts are exact after every step of compact!(ir, true).",
    source := "_oracle_check, Compiler/src/ssair/ir.jl",
    status := .refuted, prop := ``TransformCounts, thm := some ``transformCounts_refuted,
    issue := "none found",
    notes := "Counterexample: a loop φ-node uses a value of block 1 over a back edge that is never taken. The entry is deleted, but the use stays counted." },
  { id := "compact-attach-after-phi", juliaFile := src, juliaFns := ["process_node!(compact::IncrementalCompact, result_idx::Int, inst::Instruction, idx::Int, processed_idx::Int, active_bb::Int, do_rename_ssa::Bool)"],
    statement := "For valid IR with new nodes, if compact!(ir) returns, the result is well formed.",
    source := "invariant: verify_ir",
    status := .refuted, prop := ``PlainWellFormed, thm := some ``plainWellFormed_refuted,
    issue := "none found",
    notes := "Counterexample: a loop φ-node that uses a new node attached after it. No pass builds this." },
  { id := "compact-plain", juliaFile := src, juliaFns := ["compact!(code::IRCode, allow_cfg_transforms::Bool=false)"],
    statement := "For all valid IR of any size without new nodes, with types Any and terminators without flags: if compact!(ir) returns, the result is well formed and does the same as ir for every choice of branches and any number of blocks.",
    source := "invariant: compact! must keep the meaning",
    status := .todo, prop := ``PlainAll,
    notes := "Needs an invariant over iterate_compact that links ssa_rename to the runs. The bounded case is compact-plain-small." }
]

end JuliaLean.Proofs.Compiler.src.ssair.IncrementalCompact
