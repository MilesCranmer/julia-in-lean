using LinearAlgebra
using SparseArrays

println("VERSION ", VERSION)

A = sparse([1.0 1.0 0.0; 0.0 2.0 1.0; 0.0 0.0 4.0])
result = try
    pinv(A)
catch e
    e
end
dense = pinv(Matrix(A))

println("pinv(A) result type = ", typeof(result))
println("dense control = ", repr(dense))

@assert result isa MethodError
@assert Matrix(A) * dense ≈ I
println("REPRODUCED sparse-pinv-nondiagonal-methoderror")
