# `x = x isa Bool` in a loop keeps the result of the first iteration. `lift_comparison_leaves!`
# replaces the comparison before `finish_phi_nest!` looks it up as an incoming value of the new
# ϕ-node, so the ϕ-node loses the edge from the loop (Compiler/src/ssair/passes.jl:640-645).
id = "compiler-passes-lift-comparison-loop"
function f(x)
    for _ in 1:3
        x = x isa Bool
    end
    return x
end
g(x) = (for _ in 1:3; x = x === nothing; end; x)
r, s = f(2.0), g(nothing)
println("f(2.0) = ", r, "   (expected true)")
println("g(nothing) = ", s, "   (expected false)")
println(r === false || s === true ? "REPRODUCED $id" : "NOT REPRODUCED $id")
