# Inference throws "reprocess_instruction!: unhandled expression found" for a :foldable function with
# an `@atomic x.f += y`, when `y` is constant. The inliner turns the update into an
# Expr(:invoke_modify), which reprocess_instruction! (Compiler/src/ssair/irinterp.jl:184-230) does
# not handle. The comment at line 200 says it should.
id = "compiler-irinterp-handles-heads"
mutable struct Counter
    @atomic n::Int
end
Base.@assume_effects :foldable function add(x, y)
    c = Counter(x)
    @atomic c.n += y
    return @atomic c.n
end
f(x) = add(x, 3)
err = try
    redirect_stdout(devnull) do     # Julia prints the statement
        code_typed(f, (Int,))
    end
    nothing
catch e
    e
end
println("code_typed(f, (Int,)) throws ", err === nothing ? "nothing" : first(split(sprint(showerror, err), '\n')))
println(err isa ErrorException && occursin("unhandled expression", err.msg) ? "REPRODUCED $id" : "NOT REPRODUCED $id")
