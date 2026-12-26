# Compaction with CFG transforms (`compact!(ir, true)`, `adce_pass!`) drops the value that a φ-node
# in the first block has for the function entry (edge 0). A loop at the first statement then never
# sees its initial state.
#
# Lowered Julia code has a statement in front of such a loop, so this needs a generated function
# that returns a `CodeInfo` (or IR made by hand).

const TEMPLATE = code_lowered(r -> (y = r; y), (Any,))[1]
function generate(world, source, self, r)
    ci = copy(TEMPLATE)
    slot, ssa = Core.SlotNumber, Core.SSAValue
    ci.code = Any[
        Expr(:isdefined, slot(3)),                            # 1: loop header: is `y` defined?
        Core.GotoIfNot(ssa(1), 5),
        slot(3),
        Core.ReturnNode(ssa(3)),                              #    then return it
        Expr(:call, GlobalRef(Base, :setindex!), slot(2), 1), # 5: r[] = 1
        Expr(:(=), slot(3), 42),                              #    y = 42
        Core.GotoNode(1)]
    n = length(ci.code)
    ci.ssavaluetypes = n
    ci.ssaflags = zeros(UInt32, n)
    ci.debuginfo = Core.DebugInfo(:none)
    ci.slotnames = [Symbol("#self#"), :r, :y]
    ci.slotflags = UInt8[0, 8, 8]
    ci.nargs = 2
    ci.isva = false
    return ci
end
@eval function f(r)
    $(Expr(:meta, :generated, generate))
    $(Expr(:meta, :generated_only))
end

# The function must store 1 before it can return.
r = Ref(0)
f(r)
println("r[] = ", r[], " (expected 1)")

# The same on the IR.
const CC = Base.Compiler
ir = first(only(Base.code_ircode(f, (Base.RefValue{Int},); optimize_until="CC: COMPACT_1")))
entry_edges(ir) = count(s -> s isa Core.PhiNode && 0 in s.edges, ir.stmts.stmt)
before = entry_edges(ir)
after = entry_edges(CC.compact!(CC.copy(ir), true))
println("φ-nodes with an entry edge: ", before, " before, ", after, " after compact!(ir, true)")

r[] == 0 && before > 0 && after == 0 && println("REPRODUCED compact-phi-entry-edge")
