# A closure in the value of `break name value` captures a variable before it is assigned.
# The syntax is new in Julia 1.14; `include_string` keeps this file readable for older versions.
r = try
    f = include_string(Main, """
    c -> begin
        local x
        g = @label blk begin
            c && break blk (() -> x)
            () -> 0
        end
        x = 1
        return g()
    end""")
    Base.invokelatest(f, true)
catch e
    first(split(sprint(showerror, e), '\n'))
end
println("the closure reads x = 1 as: ", r)
r isa AbstractString && startswith(r, "UndefVarError: `x` not defined") && println("REPRODUCED lowering-box-break-value")
