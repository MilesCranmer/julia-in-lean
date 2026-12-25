# Exact arithmetic on the stored binary values; no decimal interpretation.
id = "gaps-search-stored-index-rounding"
try
    r = Base.floatrange(Float64, 1, 1, 1_000_000_000, 10)
    i = 999_999_999
    exact = Rational{BigInt}(r.ref.hi) + Rational{BigInt}(r.ref.lo) +
            (i-r.offset) * (Rational{BigInt}(r.step.hi) + Rational{BigInt}(r.step.lo))
    actual, expected = r[i], Float64(exact)
    matches = reinterpret(UInt64, actual) == 0x4197d783ff999999 &&
              reinterpret(UInt64, expected) == 0x4197d783ff99999a
    println("Julia ", VERSION, ": actual=", repr(actual), ", exact-stored rounded=", repr(expected))
    println(matches ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
catch e
    println("Unexpected error: ", typeof(e), ": ", sprint(showerror, e))
    println("NOT_REPRODUCED $id")
end
