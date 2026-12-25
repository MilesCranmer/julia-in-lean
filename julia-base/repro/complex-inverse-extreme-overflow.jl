setprecision(BigFloat, 256)
M = floatmax(Float64)
z = complex(M, M)

results = map((asin, acos, acosh, asinh)) do f
    got = f(z)
    reference = ComplexF64(f(Complex{BigFloat}(z)))
    println(nameof(f), "(complex(M, M)): ", got, "    BigFloat: ", reference)
    got, reference
end

bad = isinf(imag(results[1][1])) && isfinite(imag(results[1][2])) &&
      isinf(imag(results[2][1])) && isfinite(imag(results[2][2])) &&
      isinf(real(results[3][1])) && isfinite(real(results[3][2])) &&
      isinf(real(results[4][1])) && isfinite(real(results[4][2]))
bad && println("REPRODUCED complex-inverse-extreme-overflow")
