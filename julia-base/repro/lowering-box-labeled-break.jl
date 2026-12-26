# `break name` skips an assignment, but lowering takes the variable as assigned.
# The syntax is new in Julia 1.14; `include_string` keeps this file readable for older versions.
r = try
    f = include_string(Main, """
    c -> begin
        local x
        @label blk begin
            c && break blk
            x = 1
        end
        g = () -> x
        return (@isdefined(x), try g() catch e; e isa UndefVarError ? :undefined : e end)
    end""")
    Base.invokelatest(f, true)
catch e
    first(split(sprint(showerror, e), '\n'))
end
println("(@isdefined(x), x) with x never assigned: ", r)
r == (true, 1) && println("REPRODUCED lowering-box-labeled-break")
