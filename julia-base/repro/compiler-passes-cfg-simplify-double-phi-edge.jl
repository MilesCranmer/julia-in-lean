# The compiler gives a wrong result when a branch reaches a φ node directly and also through two
# empty blocks. cfg_simplify! (Compiler/src/ssair/passes.jl:2484-2497) drops both blocks, because it
# does not look through the block it dropped first. The φ node then has two edges from the same block,
# and the conditional jump becomes a plain one. `f` is the same code, compiled without that step.
id = "compiler-passes-cfg-simplify-double-phi-edge"
@noinline ask(x) = Base.inferencebarrier(x)::Bool
Base.@constprop :aggressive @inline function f(a, b, c, d, n)
    r = 1
    if ask(a)
        ask(b) && @goto e1
        ask(c) && @goto e2
        return 0
    end
    if ask(d)
        @label j
        return r + n
    else
        @label e1
        n + 1          # not used, so this block becomes empty
        @label e2
        r = 2
        @goto j
    end
end
g(a, b, c, d) = f(a, b, c, d, 3)
got = g(false, false, false, true)
want = f(false, false, false, true, 3)
println("g(false, false, false, true) = ", got, ", without the inlining: ", want)
println(got == 5 && want == 4 ? "REPRODUCED $id" : "NOT REPRODUCED $id")
