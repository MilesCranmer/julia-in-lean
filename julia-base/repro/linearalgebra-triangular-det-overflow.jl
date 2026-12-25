using LinearAlgebra

values = [ldexp(1.0, 600), ldexp(1.0, 600), ldexp(1.0, -600), ldexp(1.0, -600)]
upper = UpperTriangular(Diagonal(values))
lower = LowerTriangular(Diagonal(values))
upper_result = det(upper)
lower_result = det(lower)
reordered = prod(values[[1, 3, 2, 4]])
reference = Float64(det(UpperTriangular(Diagonal(BigFloat.(values)))))
control = det(UpperTriangular(Diagonal([8.0, 8.0, 1/8, 1/8])))

println("VERSION ", VERSION)
println("values = ", values)
println("det(UpperTriangular(Diagonal(values))) = ", upper_result)
println("det(LowerTriangular(Diagonal(values))) = ", lower_result)
println("reordered product = ", reordered)
println("BigFloat reference rounded to Float64 = ", reference)
println("small control = ", control)

@assert isinf(upper_result)
@assert isinf(lower_result)
@assert reordered == reference == control == 1.0
println("REPRODUCED linearalgebra-triangular-det-overflow")
