# Pinned source: base/broadcast.jl, scalar StepRangeLen specialization.
# Same counterexample as the complete-domain Lean property gaps-ops-float32-add.
# Optimized range arithmetic retains Float64 storage until output rounding.
const id = "gaps-ops-float32-add"
try
    T = Float32
    U = UInt32
    r = range(T(0); step=T(0.1), length=7)
    c = T(0.1)
    s = r .+ c
    got = s[7]
    elementwise = r[7] + c
    ok = r isa StepRangeLen{T,Float64,Float64} &&
        length(s) == length(r) == 7 &&
        reinterpret(U, got) == 0x3f333333 &&
        reinterpret(U, elementwise) == 0x3f333334 && got != elementwise
    println("VERSION=", VERSION, " optimized=", repr(got),
            " elementwise=", repr(elementwise), " element_type=", T)
    println((ok ? "REPRODUCED " : "NOT_REPRODUCED ") * id)
catch e
    println("error=", sprint(showerror, e))
    println("NOT_REPRODUCED " * id)
end
