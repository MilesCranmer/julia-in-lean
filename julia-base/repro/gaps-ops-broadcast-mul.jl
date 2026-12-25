# Pinned source: base/broadcast.jl, scalar StepRangeLen specialization.
# This checks observable staging; compensated information can explain the difference.
const id = "gaps-ops-broadcast-mul"
try
    r = range(0.1; step=0.1, length=3)
    c = 3.0
    s = r .* c
    got = s[1]
    elementwise = r[1] * c
    ok = length(s) == length(r) &&
        reinterpret(UInt64, got) == 0x3fd3333333333333 &&
        reinterpret(UInt64, elementwise) == 0x3fd3333333333334 && got != elementwise
    println("VERSION=", VERSION, " optimized=", repr(got),
            " elementwise=", repr(elementwise))
    println((ok ? "REPRODUCED " : "NOT_REPRODUCED ") * id)
catch e
    println("error=", sprint(showerror, e))
    println("NOT_REPRODUCED " * id)
end
