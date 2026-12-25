using LinearAlgebra

matrices = (
    UpperTriangular(zeros(0, 0)),
    LowerTriangular(zeros(0, 0)),
    UnitUpperTriangular(zeros(0, 0)),
    UnitLowerTriangular(zeros(0, 0)),
)

println("VERSION ", VERSION)
for A in matrices, p in (1, Inf)
    result = cond(A, p)
    reference = cond(Matrix(A), p)
    println(typeof(A), " p=", p, " => ", result, "; dense reference = ", reference)
    @assert result == 1.0
    @assert reference == 0.0
end
println("REPRODUCED linearalgebra-empty-triangular-cond")
