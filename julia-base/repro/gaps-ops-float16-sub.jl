# Pinned source: base/broadcast.jl, scalar StepRangeLen specialization.
# Same counterexample as the complete-domain Lean property gaps-ops-float16-sub.
# Optimized range arithmetic retains Float64 storage until output rounding.
const id = "gaps-ops-float16-sub"
try
    T = Float16
    U = UInt16
    r = range(T(0.1); step=T(0.1), length=3)
    c = T(0.1)
    s = r .- c
    got = s[1]
    elementwise = r[1] - c
    ok = r isa StepRangeLen{T,Float64,Float64} &&
        length(s) == length(r) == 3 &&
        reinterpret(U, got) == 0x019a &&
        reinterpret(U, elementwise) == 0x0000 && got != elementwise
    println("VERSION=", VERSION, " optimized=", repr(got),
            " elementwise=", repr(elementwise), " element_type=", T)
    println((ok ? "REPRODUCED " : "NOT_REPRODUCED ") * id)
catch e
    println("error=", sprint(showerror, e))
    println("NOT_REPRODUCED " * id)
end
