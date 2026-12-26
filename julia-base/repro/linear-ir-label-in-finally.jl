# A label in a `finally` block: the block is compiled twice, and the second copy is reported as a
# second definition of the label. Julia 1.10 and 1.11 accept it.
id = "linear-ir-label-in-finally"
program = """
function f()
    r = 0
    try
        r = 1
    finally
        @label again
        r += 1
        r < 4 && @goto again
    end
    return r
end
"""
result = try
    include_string(Main, program)
    Core.eval(Main, :(f()))
catch e
    first(split(sprint(showerror, e isa LoadError ? e.error : e), "\nStacktrace"))
end
println("f() = ", result)
println(result isa AbstractString && occursin("defined multiple times", result) ? "REPRODUCED $id" : "NOT REPRODUCED $id")
