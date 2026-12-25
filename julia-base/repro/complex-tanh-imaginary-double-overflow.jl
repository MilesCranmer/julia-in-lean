setprecision(BigFloat, 256)
M = floatmax(Float64)
tanh_input = complex(200.0, M)
tanh_result = try
    tanh(tanh_input)
catch e
    e
end
tanh_reference = ComplexF64(tanh(Complex{BigFloat}(tanh_input)))
control = tanh(complex(200.0, 1.0e300))

tan_result = try
    tan(complex(M, -200.0))
catch e
    e
end

tanh_shown = tanh_result isa Exception ? replace(sprint(showerror, tanh_result), '\n' => ' ') : repr(tanh_result)
tan_shown = tan_result isa Exception ? replace(sprint(showerror, tan_result), '\n' => ' ') : repr(tan_result)
println("tanh(complex(200.0, M)): ", tanh_shown, "    BigFloat: ", tanh_reference)
println("tanh(complex(200.0, 1.0e300)): ", control)
println("tan(complex(M, -200.0)): ", tan_shown)
if tanh_result isa DomainError && isfinite(real(tanh_reference)) &&
        isfinite(imag(tanh_reference)) && control == complex(1.0, 0.0) &&
        tan_result isa DomainError
    println("REPRODUCED complex-tanh-imaginary-double-overflow")
end
