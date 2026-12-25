# Pinned source: base/broadcast.jl, scalar StepRangeLen specialization.
# Same counterexample as the complete-domain Lean property gaps-ops-float32-mul.
# Optimized range arithmetic retains Float64 storage until output rounding.
const id = "gaps-ops-float32-mul"
try
    T = Float32
    U = UInt32
    r = range(T(0.1); step=T(0.1), length=3)
    c = T(3)
    s = r .* c
    got = s[3]
    elementwise = r[3] * c
    ok = r isa StepRangeLen{T,Float64,Float64} &&
        length(s) == length(r) == 3 &&
        reinterpret(U, got) == 0x3f666666 &&
        reinterpret(U, elementwise) == 0x3f666667 && got != elementwise
    println("VERSION=", VERSION, " optimized=", repr(got),
            " elementwise=", repr(elementwise), " element_type=", T)
    println((ok ? "REPRODUCED " : "NOT_REPRODUCED ") * id)
catch e
    println("error=", sprint(showerror, e))
    println("NOT_REPRODUCED " * id)
end
