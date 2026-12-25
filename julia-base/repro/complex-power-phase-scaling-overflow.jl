setprecision(BigFloat, 256) do
    exponent = complex(1024.0, inv(log(2.0)))
    got = 2.0^exponent
    expected = ComplexF64(BigFloat(2)^Complex{BigFloat}(exponent))

    control_exponent = complex(10.0, inv(log(2.0)))
    control = 2.0^control_exponent
    control_expected = ComplexF64(BigFloat(2)^Complex{BigFloat}(control_exponent))

    println("2.0^", repr(exponent), " = ", repr(got), "; expected = ", repr(expected))
    println("2.0^", repr(control_exponent), " = ", repr(control), "; expected = ", repr(control_expected))

    @assert isinf(real(got)) && isinf(imag(got))
    @assert isfinite(real(expected)) && isfinite(imag(expected))
    @assert isapprox(control, control_expected; rtol=1e-14)

    println("REPRODUCED complex-power-phase-scaling-overflow")
end
