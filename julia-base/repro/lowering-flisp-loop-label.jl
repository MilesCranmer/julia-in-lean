# The older flisp lowering takes `a = 1` in a loop with a label as done, also when the loop never runs.
isdefined(Base, :JuliaLowering) && isdefined(Base.JuliaLowering, :activate!) &&
    Base.JuliaLowering.activate!(false)
include_string(Main, """
function loop_label(n)
    local a
    i = 0
    while i < n
        i += 1
        i == 2 && @goto skip
        i += 1
        @label skip
        a = 1
    end
    f = () -> a
    return f()
end""")
r = try Base.invokelatest(loop_label, 0) catch e; e isa UndefVarError ? :undefined : e end
println("a, which was never assigned: ", r)
r === 1 && println("REPRODUCED lowering-flisp-loop-label")
