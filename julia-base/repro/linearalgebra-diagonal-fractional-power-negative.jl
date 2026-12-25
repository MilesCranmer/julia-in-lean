using LinearAlgebra

D = Diagonal([-1.0, 2.0])
result = try
    D ^ 0.5
catch e
    e
end
dense_result = Matrix(D) ^ 0.5
symmetric_result = Symmetric(Matrix(D)) ^ 0.5

println("VERSION ", VERSION)
println("D^0.5 = ", result isa Exception ? "throws $(typeof(result)): $(sprint(showerror, result))" : repr(result))
println("Matrix(D)^0.5[1,1] = ", repr(dense_result[1, 1]))
println("Symmetric(Matrix(D))^0.5[1,1] = ", repr(symmetric_result[1, 1]))

@assert result isa DomainError
@assert dense_result[1, 1] == im
@assert symmetric_result[1, 1] == im
println("REPRODUCED linearalgebra-diagonal-fractional-power-negative")
