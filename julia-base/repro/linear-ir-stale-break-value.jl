# `break name` without a value makes a labeled block evaluate to the value that the block had in an
# earlier round of the loop around it. It should be `nothing`, as in the first round.
id = "linear-ir-stale-break-value"
# The labels are Julia 1.14 syntax, so the program is a string: Julia 1.13 gives a ParseError.
program = """
function f()
    r = Any[]
    for i in 1:3
        v = @label foo begin
            i == 2 && break foo
            i
        end
        push!(r, v)
    end
    return r
end
"""
result = try
    include_string(Main, program)
    Core.eval(Main, :(f()))
catch e
    e isa LoadError ? typeof(e.error) : typeof(e)
end
println("f() = ", result)
println(isequal(result, Any[1, 1, 3]) ? "REPRODUCED $id" : "NOT REPRODUCED $id")
