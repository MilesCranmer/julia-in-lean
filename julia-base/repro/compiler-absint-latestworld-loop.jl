# A `latestworld` statement in a loop does not make inference look at the start of the loop again:
# `update_bbstate!` sets `bb_saw_latestworld` but does not report the change
# (Compiler/src/abstractinterpretation.jl:4679-4698). `g()` keeps its old inferred value.
id = "compiler-absint-latestworld-loop"
g() = 1
const R = Ref(0)
const SEEN = Any[]
while R[] < 3
    push!(SEEN, (g(), Base.invokelatest(g)))
    include_string(Main, "g() = 2")
    R[] += 1
    Core.@latestworld
end
println("(g(), invokelatest(g)) in each iteration: ", SEEN, "   (expected [(1, 1), (2, 2), (2, 2)])")
println(SEEN == Any[(1, 1), (1, 2), (1, 2)] ? "REPRODUCED $id" : "NOT REPRODUCED $id")
