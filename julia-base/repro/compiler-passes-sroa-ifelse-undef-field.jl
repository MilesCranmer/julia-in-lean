# Reads a field through `ifelse`, where one of the two structs leaves the field undefined.
# SROA fails an assertion, so inference prints an internal error and the function is not optimized.

struct MaybeB
    a
    b
    MaybeB(a) = new(a)
    MaybeB(a, b) = new(a, b)
end
f(c, x, y) = ifelse(c, MaybeB(x, y), MaybeB(x)).b

println("JULIA ", VERSION, " ", Base.GIT_VERSION_INFO.commit)
err = try
    code_typed(f, (Bool, Int, Int)); nothing
catch e
    e
end
println("optimizing f: ", err === nothing ? "ok" : first(sprint(showerror, err), 100))
err === nothing || println("REPRODUCED compiler-passes-sroa-ifelse-undef-field")
