using Statistics

x = [-1.0e200, 1.0e200]
result = std(x)
result_with_mean = stdm(x, 0.0)
scaled_control = std(x ./ 1.0e200) * 1.0e200
reference = Float64(std(BigFloat.(x)))

println("VERSION ", VERSION)
println("x = ", x)
println("std(x) = ", result)
println("stdm(x, 0.0) = ", result_with_mean)
println("scaled control = ", scaled_control)
println("BigFloat reference rounded to Float64 = ", reference)

@assert isinf(result)
@assert isinf(result_with_mean)
@assert isfinite(reference)
@assert scaled_control == reference
println("REPRODUCED statistics-std-intermediate-overflow")
