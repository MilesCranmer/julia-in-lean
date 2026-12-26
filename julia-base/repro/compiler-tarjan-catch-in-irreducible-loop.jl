# Inference throws an internal BoundsError for a `try` in a loop with two entries.
# _bb_externally_reachable (Compiler/src/ssair/tarjan.jl:69) reads scc[0] for the virtual
# predecessor 0 of a catch block. It runs when irinterp deletes an edge into the loop.
id = "compiler-tarjan-catch-in-irreducible-loop"
@noinline op(n::Int) = n > 100 ? throw(DomainError(n)) : n - 1
Base.@assume_effects :terminates_locally @inline function h(b::Bool, n::Int)
    b && @goto A
    @goto B
    @label A
    try
        n = op(n)
    catch
        n = 3
    end
    @label B
    n -= 1
    n > 0 && @goto A
    return n
end
k(n) = h(false, n)      # `b` is constant, so the edge to A is deleted
err = try
    code_typed(k, (Int,))
    nothing
catch e
    e
end
println("code_typed(k, (Int,)) throws ", err === nothing ? "nothing" : first(split(sprint(showerror, err), '\n')))
println(err isa BoundsError ? "REPRODUCED $id" : "NOT REPRODUCED $id")
