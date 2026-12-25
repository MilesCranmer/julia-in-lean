using LinearAlgebra

values = Float16[1024, 1024, 1/1024, 1/1024]
D = Diagonal(values)
result = det(D)
control = prod(values[[1, 3, 2, 4]])
reference = Float16(det(Diagonal(BigFloat.(values))))

println("VERSION ", VERSION)
println("values = ", values)
println("det(Diagonal(values)) = ", result)
println("reordered product = ", control)
println("BigFloat reference rounded to Float16 = ", reference)

@assert isinf(result)
@assert control === Float16(1)
@assert reference === Float16(1)
println("REPRODUCED linearalgebra-diagonal-det-overflow")
