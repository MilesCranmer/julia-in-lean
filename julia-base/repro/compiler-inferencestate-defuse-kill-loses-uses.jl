# kill_def_use! compares an index into `data` with lastindex(range), which is the length of the range
# (Compiler/src/inferencestate.jl:149). For a later definition the shift loop does not run, so the
# killed use leaves a 0 in the middle and hides the uses after it.
const CC = Base.Compiler
id = "compiler-inferencestate-defuse-kill-loses-uses"
t = CC.TwoPhaseDefUseMap(2)
uses = [(1, 5), (2, 6), (2, 7), (2, 8)]
for (d, _) in uses
    CC.count!(t, Core.SSAValue(d))
end
CC.complete!(t)
for (d, u) in uses
    CC.push!(t[d], u)
end
before = [t[2][i] for i in 1:length(t[2])]
CC.kill_def_use!(t, 2, 6)
after = [t[2][i] for i in 1:length(t[2])]
println("uses of %2 = ", before, ", after kill_def_use!(tpdum, 2, 6) = ", after)
println(before == [6, 7, 8] && after == [7] ? "REPRODUCED $id" : "NOT REPRODUCED $id")
