import JuliaLean.Registry.Types
import JuliaLean.Proofs.Compiler.src.ssair.tarjan.Bounded

/-!
Properties of `Compiler/src/ssair/tarjan.jl`: the blocks that are reachable from block 1, the
irreducible loops, and their update when edges are deleted. The model is
`JuliaLean/Compiler/src/ssair/tarjan.lean`.

Files under `tarjan/`: `Spec` (paths, dominance, and the general statement for reducible CFGs),
`Reducible` (its proof), `Checks` (the bounded checks and their CFGs) and `Bounded`.
-/

namespace JuliaLean.Proofs.Compiler.src.ssair.tarjan

open JuliaLean.Registry

private def src : String := "Compiler/src/ssair/tarjan.jl"
private def kill : String := "kill_edge!(reach::CFGReachability, cfg::CFG, from::Int, to::Int, edge_callback=nothing, block_callback=nothing)"
private def enqueue : String := "enqueue_if_unreachable!(reach::CFGReachability, cfg::CFG, bb::Int)"
private def newFn : String := "CFGReachability(cfg::CFG, domtree::DomTree)"
private def tarjanFn : String := "tarjan!(reach::CFGReachability, cfg::CFG; root::Int=1, filter = (from::Int,to::Int)->true)"
private def unreach : String := "bb_unreachable(reach::CFGReachability, bb::Int)"
private def irr : String := "bb_in_irreducible_loop(reach::CFGReachability, bb::Int)"
private def ext : String := "_bb_externally_reachable(reach::CFGReachability, cfg::CFG, bb::Int; filter)"
private def scan : String := "scan_subgraph!(reach::CFGReachability, cfg::CFG, root::Int, filter, action)"

/-- Registry entries of `Compiler/src/ssair/tarjan.jl`. -/
def entries : List Entry := [
  { id := "compiler-tarjan-kill-edges-reducible", juliaFile := src, juliaFns := [kill, enqueue, unreach],
    statement := "For every reducible CFG of any size and any sequence of kill_edge! calls for distinct edges, in any order: no call fails, and afterwards bb_unreachable(b) is true exactly when no path from block 1 leads to b over the edges that are left. Reducible means that the blocks can be numbered so that the number grows along every edge that does not lead back to a dominator of its source. Assumed: predecessor and successor lists match and have no repeated block, the domtree answers dominance for the CFG at the start, the state at the start is right for it, and no edge leads from an unreachable block to a reachable one.",
    source := "docstring Compiler/src/ssair/tarjan.jl:268-276; comment lines 247-248",
    status := .proven, prop := ``KillEdgesReducible, thm := some ``killEdgesReducible,
    notes := "General, by an invariant of the worklist loop: a live block keeps a forward edge into it, and a block on the worklist is unreachable. That the start state is right is compiler-tarjan-new, and that the domtree is right is compiler-domtree-construct. The last assumption is needed: kill_edge! takes any forward edge as proof that a block is live. It held for all 9012 optimized IRs of Base in the difftest." },
  { id := "compiler-tarjan-new-small", juliaFile := src, juliaFns := [newFn, tarjanFn, unreach, irr, ext, scan],
    statement := "Bounded to newCFGs (306 CFGs: every CFG with 1 or 2 blocks, the 3-block CFGs whose block 1 goes on to 2 or to 2 and 3, 27 CFGs of 4 to 9 blocks from the domtree checks, all 32 three-block shapes with an irreducible loop of blocks 2 and 3, and 19 irreducible CFGs of 4 to 6 blocks): CFGReachability(cfg, domtree) returns, bb_unreachable is true exactly for the blocks no path from block 1 reaches, two reachable blocks have the same scc exactly when each reaches the other without edges back to a dominator, scc is the number of a block of that component, and bb_in_irreducible_loop is true exactly for the blocks of a component with more than one block.",
    source := "docstring Compiler/src/ssair/tarjan.jl:77-90",
    status := .proven, prop := ``NewSmall, thm := some ``newSmall_proven,
    notes := "Bounded: exhaustive check by kernel evaluation. The general statement is compiler-tarjan-new (todo)." },
  { id := "compiler-tarjan-kill-edge-small", juliaFile := src, juliaFns := [kill, enqueue, tarjanFn, unreach, irr, ext, scan],
    statement := "Bounded to the CFGs with 1 or 2 blocks (any two calls), and to 96 CFGs of 3 to 6 blocks with irreducible loops, 44 of them with a catch block in the loop (any one call): kill_edge! returns, the CFG loses that edge and every edge out of a block that becomes unreachable, block_callback runs once for each such block and for no other, and the state is right as in compiler-tarjan-new-small, with the dominance of the CFG at the start. Skipped are CFGs with an edge from an unreachable block to a reachable one.",
    source := "docstring Compiler/src/ssair/tarjan.jl:268-276",
    status := .proven, prop := ``KillEdgeSmall, thm := some ``killEdgeSmall_proven,
    notes := "Bounded: exhaustive check by kernel evaluation. The CFGs were chosen so that some calls split a component, make a part of it unreachable, and prove a block live that tarjan! first took for dead. bb_unreachable after a call equals that of a rebuild, since both are exact. scc and irreducible can differ from a rebuild: deleting an edge can add dominance, and the domtree is not updated, so an irreducible loop that becomes reducible keeps its flag. That only costs a rescan." },
  { id := "compiler-tarjan-kill-cfg-edge", juliaFile := src, juliaFns := ["kill_cfg_edge!(cfg::CFG, from::Int, to::Int)"],
    statement := "For a CFG with matching predecessor and successor lists without repeated blocks and an edge f -> t, kill_cfg_edge! returns, deletes that edge from both lists and nothing else, and the lists still match.",
    source := "comment Compiler/src/ssair/tarjan.jl:282",
    status := .proven, prop := ``KillCfgEdgeSpec, thm := some ``killCfgEdgeSpec_proven,
    notes := "General." },
  { id := "compiler-tarjan-catch-in-irreducible-loop", juliaFile := src, juliaFns := [kill, ext],
    statement := "kill_edge! returns for every edge of every CFG whose unreachable blocks have no edge into a reachable one.",
    source := "invariant: inference does not throw; comment Compiler/src/ssair/tarjan.jl:250-252 on the virtual edge",
    status := .todo, prop := ``KillEdgeReturns,
    notes := "Refuted at fde6b21ac586 by succs [[3,2],[4,3],[2,5],[3],[]] with catch block 4 and kill 1 -> 2: _bb_externally_reachable read scc[0] for the virtual predecessor 0 and threw a BoundsError. Fixed on master 66a914b83c, which skips the 0. compiler-tarjan-kill-edge-small checks this CFG and 43 others with a catch block in an irreducible loop, and killEdgesReducible proves it for reducible CFGs. The general case needs the proof of tarjan!, like compiler-tarjan-kill-edge." },
  -- General, open.
  { id := "compiler-tarjan-new", juliaFile := src, juliaFns := [newFn, tarjanFn],
    statement := "compiler-tarjan-new-small for every CFG.",
    source := "docstring Compiler/src/ssair/tarjan.jl:77-90",
    status := .todo, prop := ``NewAll,
    notes := "Needs a proof of Tarjan's algorithm over the model, and that construct_domtree is right (compiler-domtree-construct). 98024 difftest cases compare Julia with plain graph searches and found no difference." },
  { id := "compiler-tarjan-kill-edge", juliaFile := src, juliaFns := [kill, tarjanFn],
    statement := "compiler-tarjan-kill-edge-small for every CFG without repeated successors and any number of calls.",
    source := "docstring Compiler/src/ssair/tarjan.jl:268-276",
    status := .todo, prop := ``KillEdgeAll,
    notes := "Proven for reducible CFGs (compiler-tarjan-kill-edges-reducible). Irreducible loops need the proof of tarjan! from a root inside the loop." }
]

end JuliaLean.Proofs.Compiler.src.ssair.tarjan
