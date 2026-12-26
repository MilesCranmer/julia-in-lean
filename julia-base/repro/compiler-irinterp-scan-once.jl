# scan! visits a block twice when a jump goes to a lower block number that it has not seen yet
# (Compiler/src/ssair/irinterp.jl:325-342). push! of the exact minimum leaves the block in the
# BitSet of the worklist too (Compiler/src/inferencestate.jl:48-59), and a later push! of a lower
# number brings it back. The CFG here is 1 -> 3, 3 -> 5, 3 -> 4, 4 -> 5, 5 -> 2. It has no cycle, but
# scan!(..., true) reports one. Such a second visit in populate_def_use_map! writes more uses than
# were counted, which can throw a BoundsError or hide uses.
const CC = Base.Compiler
id = "compiler-irinterp-scan-once"
code = Any[Core.GotoNode(3), Core.ReturnNode(1), Core.GotoIfNot(Core.Argument(1), 5), Core.GotoNode(5), Core.GotoNode(2)]
succs = [[3], Int[], [5, 4], [5], [2]]
preds = [[0], [5], [1], [3], [3, 4]]
cfg = CC.CFG([CC.BasicBlock(CC.StmtRange(b, b), preds[b], succs[b]) for b in 1:5], collect(2:5))
stmts = CC.InstructionStream(code, Any[Any for _ in 1:5], CC.CallInfo[CC.NoCallInfo() for _ in 1:5],
                             zeros(Int32, 15), zeros(UInt32, 5))
ir = CC.IRCode(stmts, cfg, CC.DebugInfoStream(stmts.line), Any[Any], Expr[], CC.VarState[])
visited = Int[]
acyclic = try
    CC.scan!((inst, lstmt, bb) -> (push!(visited, bb); true), CC.BBScanner(ir), true)
catch e
    e       # Julia versions with another scanner
end
println("visited ", visited, ", scan! returned ", acyclic)
println(visited == [1, 3, 4, 5, 2, 5] && acyclic === false ? "REPRODUCED $id" : "NOT REPRODUCED $id")
