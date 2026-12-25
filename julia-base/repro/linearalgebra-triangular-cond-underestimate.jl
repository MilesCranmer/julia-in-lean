using LinearAlgebra

println("VERSION ", VERSION)

A = UpperTriangular([4.0 1.0 2.0; 0.0 5.0 3.0; 0.0 0.0 6.0])
structured1 = cond(A, 1)
structured_inf = cond(A, Inf)
dense1 = cond(Matrix(A), 1)
dense_inf = cond(Matrix(A), Inf)

println("cond(A, 1) = ", structured1, "; dense reference = ", dense1)
println("cond(A, Inf) = ", structured_inf, "; dense reference = ", dense_inf)

@assert structured1 == 2.75
@assert dense1 == 3.5749999999999993
@assert structured_inf == 1.8222222222222222
@assert dense_inf == 2.8666666666666667
println("REPRODUCED linearalgebra-triangular-cond-underestimate")
