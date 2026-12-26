# Compares two variables of a loop with `nothing`. The new value of `x` goes through a φ-node with
# one edge, which the dead loop leaves. SROA lifts both comparisons, and compaction fails an
# assertion on the lifted φ-node, so inference prints an internal error.

@inline function same(@nospecialize x)
    y = x
    while Ref(false)[]
        y = nothing
    end
    return y
end
function f(n)
    x = nothing
    y = 1
    for i in 1:n
        Base.inferencebarrier(y === nothing)
        x === nothing || Base.inferencebarrier(1)
        x = same(y)
        y = iseven(i) ? 3 : nothing
    end
    return x
end

println("JULIA ", VERSION, " ", Base.GIT_VERSION_INFO.commit)
err = try
    code_typed(f, (Int,)); nothing
catch e
    e
end
println("optimizing f: ", err === nothing ? "ok" : first(sprint(showerror, err), 100))
err === nothing || println("REPRODUCED compiler-passes-sroa-single-value-phi")
