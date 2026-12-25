phi = Core.PhiNode(Int32[1, 3], Any[Core.SSAValue(1), Core.SlotNumber(2)])
code1 = Any[phi]
Meta.partially_inline!(code1, Any[:REPLACED], Tuple{}, Any[], 10, 5, :propagate)
println("PhiNode (slot_offset=10, statement_offset=5):")
println("  edges  = ", phi.edges, " (expected Int32[6, 8])")
println("  values = ", phi.values, " (expected Any[SSAValue(6), SlotNumber(12)])")

phic = Core.PhiCNode(Any[Core.SSAValue(1), Core.SlotNumber(1)])
code2 = Any[phic]
Meta.partially_inline!(code2, Any[:REPLACED], Tuple{}, Any[], 10, 5, :propagate)
println("PhiCNode (slot_replacements=[:REPLACED], slot_offset=10, statement_offset=5):")
println("  values = ", phic.values, " (expected Any[SSAValue(6), :REPLACED])")

if phi.edges == Int32[11, 13] &&
   phi.values == Any[Core.SSAValue(6), Core.SlotNumber(12)] &&
   phic.values == Any[Core.SSAValue(1), Core.SlotNumber(1)]
    println("REPRODUCED meta-partially-inline-phi-corrupt")
end
