# Inference throws an internal UndefRefError for a call that skips a `try` because of a constant
# argument, when the `catch` block returns and a loop comes first. The loop makes irinterp take its
# slow path, which notes the `return` before it finds that the `try` is dead. The dead catch block
# keeps its virtual predecessor 0, so the test at Compiler/src/ssair/irinterp.jl:486 does not skip
# it, and line 491 reads the missing `val` of `ReturnNode()`.
id = "compiler-irinterp-dead-catch-return"
Base.@assume_effects :terminates_locally @inline function h(k::Int, x::Int, d::Int, check::Bool)
    s = 0
    for i in 1:k
        s += i
    end
    if check
        try
            s += div(x, d)
        catch
            return -1
        end
    end
    return s
end
f(k, x, d) = h(k, x, d, false)
err = try
    code_typed(f, (Int, Int, Int))
    nothing
catch e
    e
end
println("code_typed(f, (Int, Int, Int)) throws ", err === nothing ? "nothing" : first(split(sprint(showerror, err), '\n')))
println(err isa UndefRefError ? "REPRODUCED $id" : "NOT REPRODUCED $id")
