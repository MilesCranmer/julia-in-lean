using LinearAlgebra

x = Float16[60000, 60000]
result = normalize(x)
result_inplace = normalize!(copy(x))
control = Float16.(normalize(Float32.(x)))
reference = fill(Float16(inv(sqrt(2.0))), 2)

println("VERSION ", VERSION)
println("x = ", x)
println("norm(x) = ", norm(x))
println("normalize(x) = ", result, "; norm(result) = ", norm(result))
println("normalize!(copy(x)) = ", result_inplace, "; norm(result) = ", norm(result_inplace))
println("Float32 control rounded to Float16 = ", control)
println("analytic reference = ", reference)

@assert all(iszero, result)
@assert all(iszero, result_inplace)
@assert control == reference
@assert all(!iszero, control)
println("REPRODUCED linearalgebra-normalize-finite-overflow")
