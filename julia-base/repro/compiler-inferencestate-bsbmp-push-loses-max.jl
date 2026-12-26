# push! on a BitSetBoundedMinPrioritySet loses the element `max` when it is the exact minimum and a
# lower element is pushed (Compiler/src/inferencestate.jl:50 has `<` where it needs `<=`).
const CC = Base.Compiler
id = "compiler-inferencestate-bsbmp-push-loses-max"
s = CC.BitSetBoundedMinPrioritySet(5)
CC.push!(s, 5)
CC.push!(s, 3)
m = CC.popfirst!(s)
e = CC.isempty(s)
println("push 5, push 3, popfirst! = ", m, ", isempty = ", e)
println(m == 3 && e ? "REPRODUCED $id" : "NOT REPRODUCED $id")
