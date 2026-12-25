# Three finite, sorted values; the middle and final indexed elements coincide.
id = "gaps-sort-lin-f16"
try
    a, b = Float16(1000.5), Float16(1001)
    r = LinRange(a, b, 3)
    v = collect(r)
    actual = searchsortedfirst(r, b)
    expected = searchsortedfirst(v, b)
    matches = v == Float16[a, b, b] && issorted(v) &&
              reinterpret(UInt16, a) == 0x63d1 && reinterpret(UInt16, b) == 0x63d2 &&
              actual == 3 && expected == 2
    println("Julia ", VERSION, ": values=", repr(v), ", range answer=", actual,
            ", vector answer=", expected)
    println(matches ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
catch e
    println("Unexpected error: ", typeof(e), ": ", sprint(showerror, e))
    println("NOT_REPRODUCED $id")
end
