setprecision(BigFloat, 256) do
    tiny = nextfloat(0.0)
    huge = floatmax(Float64)

    small = complex(tiny, 0.0)
    small_got = rad2deg(small)
    small_expected = ComplexF64(Complex{BigFloat}(small) * (big(180) / big(pi)))

    large = complex(huge, 0.0)
    large_got = deg2rad(large)
    large_expected = ComplexF64(Complex{BigFloat}(large) * (big(pi) / big(180)))

    rad_control = rad2deg(complex(Float64(pi), Float64(pi) / 3))
    deg_control = deg2rad(complex(180.0, 60.0))

    println("rad2deg(", repr(small), ") = ", repr(small_got), "; expected = ", repr(small_expected))
    println("deg2rad(", repr(large), ") = ", repr(large_got), "; expected = ", repr(large_expected))
    println("rad2deg control = ", repr(rad_control), "; deg2rad control = ", repr(deg_control))

    @assert iszero(small_got) && small_expected == complex(2.8e-322, 0.0)
    @assert isinf(real(large_got)) && iszero(imag(large_got)) && isfinite(large_expected)
    @assert rad_control ≈ complex(180.0, 60.0)
    @assert deg_control ≈ complex(Float64(pi), Float64(pi) / 3)

    println("REPRODUCED mathfuncs-complex-angle-conversion-scaling")
end
