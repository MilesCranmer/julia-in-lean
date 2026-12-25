using SparseArrays
using LinearAlgebra

A = spzeros(1, 1)
B = sparse([Inf;;])
result = Matrix(kron(A, B))
reference = kron(Matrix(A), Matrix(B))

println("VERSION ", VERSION)
println("A = ", Matrix(A))
println("B = ", Matrix(B))
println("Matrix(kron(A, B)) = ", result)
println("dense reference = ", reference)
@assert result == zeros(1, 1)
@assert isnan(only(reference))
println("REPRODUCED sparse-kron-nonfinite-implicit-zero")
