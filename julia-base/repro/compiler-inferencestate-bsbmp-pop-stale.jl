# An element can still be `in` a BitSetBoundedMinPrioritySet after popfirst! returned it, and
# popfirst! can return it again. push! makes the lower bound `min` exact without taking the same
# element out of `elems` (Compiler/src/inferencestate.jl:48-59).
const CC = Base.Compiler
id = "compiler-inferencestate-bsbmp-pop-stale"
s = CC.BitSetBoundedMinPrioritySet(5)
CC.push!(s, 1); CC.push!(s, 2)
CC.popfirst!(s)
CC.push!(s, 2)              # 2 is in the set already
m = CC.popfirst!(s)
stale = CC.in(2, s)
CC.push!(s, 1)
again = (CC.popfirst!(s), CC.popfirst!(s))
println("popfirst! = ", m, ", then 2 in s = ", stale)
println("after push!(s, 1): popfirst! twice = ", again)
println(m == 2 && stale && again == (1, 2) ? "REPRODUCED $id" : "NOT REPRODUCED $id")
