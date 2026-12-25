# The requested lower bound is 2, because the last value already occurs there.
id = "gaps-sort-lin-f32"
try
    a, b = 10000001f0, 10000002f0
    r = LinRange(a, b, 3)
    v = collect(r)
    actual = searchsortedfirst(r, b)
    expected = searchsortedfirst(v, b)
    matches = v == Float32[a, b, b] && issorted(v) && actual == 3 && expected == 2
    println("Julia ", VERSION, ": values=", repr(v), ", range answer=", actual,
            ", vector answer=", expected)
    println(matches ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
catch e
    println("Unexpected error: ", typeof(e), ": ", sprint(showerror, e))
    println("NOT_REPRODUCED $id")
end
