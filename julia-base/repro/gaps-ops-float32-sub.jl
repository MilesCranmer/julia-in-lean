# Pinned source: base/broadcast.jl, scalar StepRangeLen specialization.
# Same counterexample as the complete-domain Lean property gaps-ops-float32-sub.
# Optimized range arithmetic retains Float64 storage until output rounding.
const id = "gaps-ops-float32-sub"
try
    T = Float32
    U = UInt32
    r = range(T(0.1); step=T(0.1), length=3)
    c = T(0.1)
    s = r .- c
    got = s[1]
    elementwise = r[1] - c
    ok = r isa StepRangeLen{T,Float64,Float64} &&
        length(s) == length(r) == 3 &&
        reinterpret(U, got) == 0xb0cccccd &&
        reinterpret(U, elementwise) == 0x00000000 && got != elementwise
    println("VERSION=", VERSION, " optimized=", repr(got),
            " elementwise=", repr(elementwise), " element_type=", T)
    println((ok ? "REPRODUCED " : "NOT_REPRODUCED ") * id)
catch e
    println("error=", sprint(showerror, e))
    println("NOT_REPRODUCED " * id)
end
