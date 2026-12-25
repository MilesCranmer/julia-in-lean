using LinearAlgebra

x = Float16[300, 300]
y = Float16[300, -300]
A = reshape(x, 1, 2)
B = reshape(y, 2, 1)
C = zeros(Float16, 1, 1)

result_dot = dot(x, y)
result_product = A * B
mul!(C, A, B)
result_cross = cross(Float16[300, 300, 300], Float16[300, 300, 300])

control_dot = dot(Float32.(x), Float32.(y))
control_product = Float32.(A) * Float32.(B)
control_cross = cross(Float32[300, 300, 300], Float32[300, 300, 300])

println("VERSION ", VERSION)
println("dot = ", result_dot, "; Float32 control = ", control_dot)
println("A*B = ", result_product, "; Float32 control = ", control_product)
println("mul! = ", C)
println("cross = ", result_cross, "; Float32 control = ", control_cross)

@assert isnan(result_dot)
@assert all(isnan, result_product)
@assert all(isnan, C)
@assert all(isnan, result_cross)
@assert iszero(control_dot)
@assert all(iszero, control_product)
@assert all(iszero, control_cross)
println("REPRODUCED linearalgebra-float16-bilinear-overflow")
