# `compact!` gives wrong IR if a loop φ-node uses, over the back edge, a new node that is attached
# after that φ-node. `_already_inserted_ssa` compares only the position, so it takes the new node
# for inserted, and the φ-node keeps the old number of the new node.
#
# This needs `insert_node!` calls that no pass of the compiler makes.

const CC = Base.Compiler
using Core: SSAValue, Argument, PhiNode, GotoIfNot, ReturnNode

ci = copy(code_lowered(() -> 1, ())[1])
ci.code = Any[nothing, PhiNode(Int32[1, 4], Any[1, 1]), Expr(:call, GlobalRef(Core, :tuple), SSAValue(2)),
    GotoIfNot(Argument(2), 2), ReturnNode(SSAValue(2))]
n = length(ci.code)
ci.ssaflags = zeros(UInt32, n)
ci.ssavaluetypes = Any[Any for _ in 1:n]
ci.debuginfo = Core.DebugInfo(:none)
ci.slotnames = [:a, :b]
ci.slotflags = UInt8[0, 0]
ir = CC.inflate_ir(ci, Any[Any, Any])
inst = CC.NewInstruction(Expr(:call, GlobalRef(Core, :typeof), SSAValue(2)), Any)
new = CC.insert_node!(ir, SSAValue(2), inst, #=attach_after=#true)
ir.stmts[2][:stmt] = PhiNode(Int32[1, 2], Any[1, new])
CC.verify_ir(ir)

out = CC.compact!(ir)
istypeof(s) = Meta.isexpr(s, :call) && s.args[1] == GlobalRef(Core, :typeof)
phi = only(s for s in out.stmts.stmt if s isa PhiNode)
used = phi.values[2]
println("value of the φ-node on the back edge: ", used, " = ", out.stmts[used.id][:stmt])
println("the inserted call is still there: ", any(istypeof, out.stmts.stmt))
istypeof(out.stmts[used.id][:stmt]) || println("REPRODUCED compact-attach-after-phi")
