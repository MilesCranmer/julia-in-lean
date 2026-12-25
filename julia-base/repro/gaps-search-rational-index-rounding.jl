# Pinned model: base/twiceprecision.jl:251-256, 380-394, 480-488.
# No allocation proportional to the range's length.
id = "gaps-search-rational-index-rounding"
try
    r = Base.floatrange(Float64, 1, 1, 1_000_000_000, 10)
    ordinary = range(0.1; step=0.1, length=1_000_000_000)
    i = 999_999_999
    actual = r[i]
    expected = Float64(i // 10)
    matches = reinterpret(UInt64, actual) == 0x4197d783ff999999 &&
              reinterpret(UInt64, expected) == 0x4197d783ff99999a &&
              ordinary[i] == actual
    println("Julia ", VERSION, ": actual=", repr(actual), ", expected=", repr(expected),
            ", length=", length(r), ", index=", i)
    println(matches ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
catch e
    println("Unexpected error: ", typeof(e), ": ", sprint(showerror, e))
    println("NOT_REPRODUCED $id")
end
