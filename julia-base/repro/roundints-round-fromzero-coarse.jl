# Base-only check of the exact Lean witness and nearby public API cases.
println("Julia ", VERSION, " commit=", Base.GIT_VERSION_INFO.commit)
id = "roundints-round-fromzero-coarse"
x = 1.0
away = round(x, RoundFromZero; digits=-1024, base=2)
up = round(x, RoundUp; digits=-1024, base=2)
println("x=", x, " digits=-1024 base=2 scale=", 2.0^1024,
        " away=", repr(away), " up=", repr(up))
matches = isinf(2.0^1024) && isequal(away, 0.0) && isequal(up, Inf)
println(matches ? "REPRODUCED $id" : "NOT_REPRODUCED $id")
for T in (Float16, Float32, Float64)
    xmax = floatmax(T)
    println(T, " floatmax sigdigits=1 base=2: away=",
        round(xmax, RoundFromZero; sigdigits=1, base=2), " up=",
        round(xmax, RoundUp; sigdigits=1, base=2), " nearest=",
        round(xmax, RoundNearest; sigdigits=1, base=2))
end
