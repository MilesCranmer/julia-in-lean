using SparseArrays
using LinearAlgebra

A = sparse([1], [1], [1.0], 2, 2)
B = [2.0 Inf; NaN 3.0]
result_sparse_sparse = dot(A, sparse(B))
result_sparse_dense = dot(A, B)
reference = dot(Matrix(A), B)

println("VERSION ", VERSION)
println("A = ", Matrix(A))
println("B = ", B)
println("dot(A, sparse(B)) = ", result_sparse_sparse)
println("dot(A, B) = ", result_sparse_dense)
println("dense reference = ", reference)
@assert isnan(reference)
@assert result_sparse_sparse == result_sparse_dense == 2.0
println("REPRODUCED sparse-dot-nonfinite-implicit-zero")
