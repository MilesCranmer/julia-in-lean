# Adjacent binary64 endpoints around 1 produce a rounded duplicate at index 2.
id = "gaps-sort-lin-f64"
try
    a = nextfloat(1.0)
    b = nextfloat(a)
    r = LinRange(a, b, 3)
    v = collect(r)
    actual = searchsortedfirst(r, b)
    expected = searchsortedfirst(v, b)
    matches = v == Float64[a, b, b] && issorted(v) &&
              reinterpret(UInt64, a) == 0x3ff0000000000001 &&
              reinterpret(UInt64, b) == 0x3ff0000000000002 && actual == 3 && expected == 2
    println("Julia ", VERSION, ": values=", repr(v), ", range answer=", actual,
            ", vector answer=", expected)
    println(matches ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
catch e
    println("Unexpected error: ", typeof(e), ": ", sprint(showerror, e))
    println("NOT_REPRODUCED $id")
end
