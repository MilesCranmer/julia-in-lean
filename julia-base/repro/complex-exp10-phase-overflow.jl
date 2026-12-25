M = floatmax(Float64)
result = try
    exp10(complex(0.0, M))
catch e
    e
end

shown = result isa DomainError ? "DomainError: $(result.msg)" : repr(result)
println("exp10(complex(0.0, M)): ", shown)
result isa DomainError && println("REPRODUCED complex-exp10-phase-overflow")
