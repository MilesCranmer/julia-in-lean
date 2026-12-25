setprecision(BigFloat, 256) do
    cases = (
        (exp2, complex(1024.0, 1.0), complex(10.0, 1.0)),
        (exp10, complex(308.3, 1.0), complex(10.0, 1.0)),
        (cispi, complex(0.25, -226.0), complex(0.25, 1.0)),
    )

    for (f, z, control_z) in cases
        got = f(z)
        expected = ComplexF64(f(Complex{BigFloat}(z)))
        control = f(control_z)
        control_expected = ComplexF64(f(Complex{BigFloat}(control_z)))

        println("$f($z) = ", repr(got), "; expected = ", repr(expected))
        println("$f($control_z) = ", repr(control), "; expected = ", repr(control_expected))

        @assert isfinite(real(expected)) && isfinite(imag(expected))
        @assert !isfinite(real(got)) || !isfinite(imag(got))
        @assert isapprox(control, control_expected; rtol=1e-14)
    end

    integer_phase = complex(0.0, -227.0)
    integer_got = cispi(integer_phase)
    integer_expected = ComplexF64(cispi(Complex{BigFloat}(integer_phase)))
    println("cispi($integer_phase) = ", repr(integer_got), "; expected = ", repr(integer_expected))
    @assert isinf(real(integer_got)) && isnan(imag(integer_got))
    @assert isinf(real(integer_expected)) && iszero(imag(integer_expected))

    println("REPRODUCED complex-exp2-exp10-cispi-intermediate-overflow")
end
