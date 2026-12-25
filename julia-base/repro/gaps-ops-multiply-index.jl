# Array-scalar value consistency, not a claim that compensated precision is wrong.
# Pinned source: base/twiceprecision.jl:535-537.
const id = "gaps-ops-multiply-index"
try
    r = range(0.1; step=0.1, length=3)
    s = 3.0 * r
    got = s[1]
    elementwise = 3.0 * r[1]
    ok = length(r) == 3 && length(s) == 3 &&
        reinterpret(UInt64, got) == 0x3fd3333333333333 &&
        reinterpret(UInt64, elementwise) == 0x3fd3333333333334 &&
        got != elementwise
    println("VERSION=", VERSION, " range_product=", repr(got),
            " element_product=", repr(elementwise))
    println((ok ? "REPRODUCED " : "NOT_REPRODUCED ") * id)
catch e
    println("error=", sprint(showerror, e))
    println("NOT_REPRODUCED " * id)
end
