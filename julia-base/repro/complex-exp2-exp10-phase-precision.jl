setprecision(BigFloat, 512) do
    z = complex(0.0, 1.0e12)
    control = complex(0.0, 1.0)

    for f in (exp2, exp10)
        got = f(z)
        expected = ComplexF64(f(Complex{BigFloat}(z)))
        control_got = f(control)
        control_expected = ComplexF64(f(Complex{BigFloat}(control)))

        println(nameof(f), "(", z, ") = ", got)
        println("expected = ", expected)
        println("absolute error = ", abs(got - expected))
        println("control error = ", abs(control_got - control_expected))

        @assert abs(got - expected) > 1.0e-6
        @assert isapprox(control_got, control_expected; rtol=2eps(Float64))
    end
end

println("REPRODUCED complex-exp2-exp10-phase-precision")
