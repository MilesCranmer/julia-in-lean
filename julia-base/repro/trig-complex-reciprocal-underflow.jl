setprecision(BigFloat, 256) do
    cases = (
        (sec, complex(0.5, 711.0)),
        (csc, complex(0.5, 711.0)),
        (sech, complex(711.0, 0.5)),
        (csch, complex(711.0, 0.5)),
    )
    for (f, z) in cases
        got = f(z)
        expected = ComplexF64(f(Complex{BigFloat}(z)))
        control = f(complex(1.0, 0.5))
        control_expected = ComplexF64(f(Complex{BigFloat}(complex(1.0, 0.5))))
        println(f, "(", repr(z), ") = ", repr(got), "; expected = ", repr(expected))
        println(f, " control = ", repr(control), "; expected = ", repr(control_expected))
        @assert iszero(got)
        @assert !iszero(real(expected)) && !iszero(imag(expected))
        @assert max(abs(real(expected)), abs(imag(expected))) < floatmin(Float64)
        @assert isapprox(control, control_expected; rtol=5eps(Float64))
    end
end
println("REPRODUCED trig-complex-reciprocal-underflow")
