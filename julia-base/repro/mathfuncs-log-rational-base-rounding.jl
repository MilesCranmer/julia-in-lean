setprecision(BigFloat, 256) do
    d = Int64(1) << 53
    base = (d + 1) // d
    got = log(base, 2)
    expected = Float64(log(BigFloat(2)) / log(BigFloat(numerator(base)) / BigFloat(denominator(base))))
    control = log(3//2, 2)
    control_expected = Float64(log(BigFloat(2)) / log(BigFloat(3) / BigFloat(2)))

    println("base = ", base, "; Float64(base) = ", Float64(base))
    println("log(base, 2) = ", repr(got), "; expected = ", repr(expected))
    println("log(3//2, 2) = ", repr(control), "; expected = ", repr(control_expected))

    @assert isinf(got) && isfinite(expected)
    @assert control == control_expected
    println("REPRODUCED mathfuncs-log-rational-base-rounding")
end
