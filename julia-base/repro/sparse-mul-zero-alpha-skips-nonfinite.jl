using SparseArrays, LinearAlgebra

A = sparse([1], [1], [Inf], 1, 1)
B = ones(1, 1)
C_sparse = zeros(1, 1)
C_dense = zeros(1, 1)
mul!(C_sparse, A, B, 0.0, 1.0)
mul!(C_dense, Matrix(A), B, 0.0, 1.0)
println("sparse mul!: ", C_sparse, " dense mul!: ", C_dense)
if isnan(C_sparse[1]) && iszero(C_dense[1])
    println("REPRODUCED sparse-mul-zero-alpha-skips-nonfinite")
else
    error("unexpected sparse/dense mul! results")
end
