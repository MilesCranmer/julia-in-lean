show_result(x) = x isa DomainError ? "DomainError: $(x.msg)" : repr(x)
capture(f) = try
    f()
catch e
    e
end

exp_result = exp(complex(0.0, Inf))
exp2_result = capture(() -> exp2(complex(0.0, Inf)))
exp10_result = capture(() -> exp10(complex(0.0, Inf)))

println("exp(complex(0.0, Inf)): ", show_result(exp_result))
println("exp2(complex(0.0, Inf)): ", show_result(exp2_result))
println("exp10(complex(0.0, Inf)): ", show_result(exp10_result))

if isnan(real(exp_result)) && isnan(imag(exp_result)) &&
        exp2_result isa DomainError && exp10_result isa DomainError
    println("REPRODUCED complex-exp2-exp10-infinite-phase-domainerrors")
end
