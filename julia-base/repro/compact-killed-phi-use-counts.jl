# `kill_edge_terminator!` deletes the φ entries of a killed edge, but does not lower the use counts
# of their values. `used_ssas` is then too high, and the deletion of unused statements in the same
# round misses statements.

const CC = Base.Compiler
using Core: SSAValue, Argument, PhiNode, GotoIfNot, ReturnNode

# %1 is used only by the φ-node, over a back edge that is never taken.
ci = copy(code_lowered(() -> 1, ())[1])
ci.code = Any[Expr(:call, GlobalRef(Core, :tuple), Argument(2)), Core.GotoNode(3),
    PhiNode(Int32[2, 5], Any[0, SSAValue(1)]), Expr(:call, GlobalRef(Core, :println), SSAValue(3)),
    GotoIfNot(true, 3), ReturnNode(nothing)]
n = length(ci.code)
ci.ssaflags = zeros(UInt32, n)
ci.ssaflags[1] = CC.IR_FLAGS_REMOVABLE
ci.ssavaluetypes = Any[Any for _ in 1:n]
ci.debuginfo = Core.DebugInfo(:none)
ci.slotnames = [:a, :b]
ci.slotflags = UInt8[0, 0]
ir = CC.inflate_ir(ci, Any[Any, Any])
CC.verify_ir(ir)

compact = CC.IncrementalCompact(ir, true)
for _ in compact end
real = count(s -> s isa PhiNode && any(i -> isassigned(s.values, i) && s.values[i] == SSAValue(1), eachindex(s.values)),
    (compact.result[i][:stmt] for i in 1:compact.result_idx-1))
println("uses of %1: ", real, ", used_ssas[1] = ", compact.used_ssas[1])
kept(ir) = count(s -> Meta.isexpr(s, :call) && s.args[1] == GlobalRef(Core, :tuple), ir.stmts.stmt)
once = CC.finish(compact)
println("the unused call is kept after compact!: ", kept(once) == 1, ", after a second one: ", kept(CC.compact!(once)) == 1)
real == 0 && compact.used_ssas[1] == 1 && println("REPRODUCED compact-killed-phi-use-counts")
