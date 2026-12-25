setprecision(BigFloat, 256)

phase = 0.7853981633974483
scale = 710.6
cases = (
    ("sin", sin, complex(phase, scale)),
    ("cos", cos, complex(phase, scale)),
    ("sinh", sinh, complex(scale, phase)),
    ("cosh", cosh, complex(scale, phase)),
)

reproduced = true
for (name, f, z) in cases
    result = f(z)
    reference = ComplexF64(f(Complex{BigFloat}(z)))
    println(name, "(", z, ") = ", result, "; BigFloat reference = ", reference)
    global reproduced &= (!isfinite(real(result)) || !isfinite(imag(result))) &&
                  isfinite(real(reference)) && isfinite(imag(reference))
end
reproduced && println("REPRODUCED complex-trig-hyperbolic-intermediate-overflow")
