setprecision(BigFloat, 256) do
    reference(y) = (t = BigFloat(pi) * y; Float64(sinh(t) / t))
    got = sinc(227.0im)
    expected = reference(227)
    control = sinc(1.0im)
    control_expected = reference(1)
    println("sinc(227.0im) = ", repr(got), "; expected = ", expected)
    println("sinc(1.0im) = ", repr(control), "; expected = ", control_expected)
    @assert real(got) === Inf && isnan(imag(got)) && isfinite(expected) && expected > 0
    @assert isapprox(control, control_expected; rtol=1e-12)
    println("REPRODUCED trig-sinc-imaginary-intermediate-overflow")
end
