setprecision(BigFloat, 256) do
    for (f, denom) in ((sech, cosh), (csch, sinh))
        x = Int64(711)
        got = f(x)
        float_control = f(Float64(x))
        expected = Float64(inv(denom(BigFloat(x))))
        small = f(Int64(1))
        small_expected = Float64(inv(denom(BigFloat(1))))
        println("$f(711) = ", got, "; $f(711.0) = ", float_control, "; expected = ", expected)
        println("$f(1) = ", small, "; expected = ", small_expected)
        @assert got === 0.0 && 0 < expected < floatmin(Float64)
        @assert isapprox(float_control, expected; rtol=1e-12)
        @assert isapprox(small, small_expected; rtol=1e-12)
    end
    println("REPRODUCED trig-hyperbolic-reciprocal-integer-underflow")
end
