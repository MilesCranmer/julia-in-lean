using LinearAlgebra

D = Diagonal([-1.0, 2.0])
result = try
    log(D)
catch e
    e
end
dense_result = log(Matrix(D))
symmetric_result = log(Symmetric(Matrix(D)))

println("VERSION ", VERSION)
println("log(D) = ", result isa Exception ? "throws $(typeof(result)): $(sprint(showerror, result))" : repr(result))
println("log(Matrix(D))[1,1] = ", repr(dense_result[1, 1]))
println("log(Symmetric(Matrix(D)))[1,1] = ", repr(symmetric_result[1, 1]))

@assert result isa DomainError
@assert dense_result[1, 1] == pi * im
@assert symmetric_result[1, 1] == pi * im
println("REPRODUCED linearalgebra-diagonal-log-negative")
