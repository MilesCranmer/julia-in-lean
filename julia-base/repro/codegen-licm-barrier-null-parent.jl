# A guarded `x.g = a` in a loop crashes when an earlier loop has replaced the mutable object `x`.
# The `x::M` part of the slot is a null pointer then, and the guard keeps the store from running.
# `JuliaLICM` moves the write barrier in front of the loop without its guard, and the barrier reads
# the type tag of the null pointer (src/llvm-julia-licm.cpp:278-310).
id = "codegen-licm-barrier-null-parent"
child = raw"""
mutable struct M; g::Any; end
function f(a, n)
    x = a
    i = 0
    while i < n
        i += 1
        x = nothing
    end
    j = 0
    while j < n
        j += 1
        x isa M && (x.g = a)
    end
    return nothing
end
print(f(M(1), 3) === nothing)
"""
out = IOBuffer()
p = run(pipeline(ignorestatus(`$(Base.julia_cmd()) --startup-file=no -e $child`), stdout=out, stderr=devnull))
println("f(M(1), 3) === nothing: ", String(take!(out)), "   (expected true)")
println("exit code ", p.exitcode, ", signal ", p.termsignal, "   (expected 0 and 0)")
println(p.termsignal in (6, 11) ? "REPRODUCED $id" : "NOT REPRODUCED $id")
