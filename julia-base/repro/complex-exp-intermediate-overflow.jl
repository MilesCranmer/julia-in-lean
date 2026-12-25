setprecision(BigFloat, 256)
inputs = (complex(710.0, 1e-308), complex(709.0, 1e-300),
          complex(710.0, 1e-300), complex(709.9, 1.0))
reproduced = true

for (name, f) in (("exp", exp), ("expm1", expm1))
    for z in inputs
        got = f(z)
        ref = f(Complex{BigFloat}(z))
        ref_imag = Float64(imag(ref))
        ref_real = Float64(real(ref))
        println(name, "(", z, ") = ", got,
                "; BigFloat imag = ", ref_imag,
                "; BigFloat real = ", ref_real)
        if real(z) == 710.0
            global reproduced &= isinf(imag(got)) && isfinite(ref_imag)
        elseif real(z) == 709.9
            global reproduced &= isinf(real(got)) && isinf(imag(got)) &&
                                 isfinite(ref_real) && isfinite(ref_imag)
        end
    end
end


z_nan = complex(709.5, 1e-200)
got_nan = expm1(z_nan)
ref_nan = ComplexF64(expm1(Complex{BigFloat}(z_nan)))
println("expm1(", z_nan, ") = ", got_nan,
        "; BigFloat = ", ref_nan, "; exp = ", exp(z_nan))

z_inf = complex(709.5, 1e-100)
got_inf = expm1(z_inf)
ref_inf = ComplexF64(expm1(Complex{BigFloat}(z_inf)))
println("expm1(", z_inf, ") = ", got_inf, "; BigFloat = ", ref_inf)

z_control = complex(709.0, 1e-100)
got_control = expm1(z_control)
println("expm1(", z_control, ") = ", got_control)

reproduced &= isnan(real(got_nan)) && isfinite(real(ref_nan))
reproduced &= isinf(real(got_inf)) && isfinite(real(ref_inf))
reproduced && println("REPRODUCED complex-exp-intermediate-overflow")
