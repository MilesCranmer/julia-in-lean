# Pinned source: base/range.jl:1475-1484.
# The range has two distinct finite values; its last value must belong to it.
const id = "gaps-ops-membership-index"
try
    r = range(1.0; step=1.2e-16, length=2)
    x = r[2]
    actual = x in r
    materialized = x in collect(r)
    ok = length(r) == 2 && r[1] != r[2] &&
        reinterpret(UInt64, x) == 0x3ff0000000000001 &&
        actual === false && materialized === true
    println("VERSION=", VERSION, " values=", collect(r),
            " range_membership=", actual, " collected_membership=", materialized)
    println((ok ? "REPRODUCED " : "NOT_REPRODUCED ") * id)
catch e
    println("error=", sprint(showerror, e))
    println("NOT_REPRODUCED " * id)
end

show_try(label, f) = println(label, ": ", try repr(f()) catch e; first(sprint(showerror, e), 200) end)
r16 = Base.StepRangeLen{Float16}(64.03125f0, 0.02f0, 2)
x16 = last(r16)
println("typeof(r) = ", typeof(r16))
show_try("collect(r)", () -> collect(r16))
show_try("step(r)", () -> step(r16))
show_try("(x - first(r)) / step(r) + 1", () -> (x16 - first(r16)) / step(r16) + 1)
show_try("x in r", () -> x16 in r16)
!(x16 in r16) && x16 in collect(r16) &&
    println("REPRODUCED gaps-ops-membership-index-steprangelen-f16")
