using LinearAlgebra

A = Tridiagonal([0.0], [-0.0, 1.0], [0.0])
result = det(A)
dense_result = det(Matrix(A))
diagonal_result = det(Diagonal([-0.0, 1.0]))
bidiagonal_result = det(Bidiagonal([-0.0, 1.0], [0.0], :U))

println("VERSION ", VERSION)
println("det(A) = ", repr(result), ", bits = ", bitstring(result))
println("det(Matrix(A)) = ", repr(dense_result), ", bits = ", bitstring(dense_result))
println("det(Diagonal(...)) = ", repr(diagonal_result), ", bits = ", bitstring(diagonal_result))
println("det(Bidiagonal(...)) = ", repr(bidiagonal_result), ", bits = ", bitstring(bidiagonal_result))

@assert iszero(result) && !signbit(result)
@assert iszero(dense_result) && signbit(dense_result)
@assert iszero(diagonal_result) && signbit(diagonal_result)
@assert iszero(bidiagonal_result) && signbit(bidiagonal_result)
println("REPRODUCED linearalgebra-tridiagonal-det-signed-zero")
