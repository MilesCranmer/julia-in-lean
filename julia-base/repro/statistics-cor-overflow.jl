using Statistics

x = [-1.0e200, 1.0e200]
y = [-1.0e100, 1.0e100]
result = cor(x, y)
scaled_control = cor(x ./ 1.0e100, y)
reference = Float64(cor(BigFloat.(x), BigFloat.(y)))

println("VERSION ", VERSION)
println("x = ", x)
println("y = ", y)
println("cor(x, y) = ", result)
println("cor(x ./ 1.0e100, y) = ", scaled_control)
println("BigFloat reference rounded to Float64 = ", reference)

@assert isnan(result)
@assert scaled_control == reference == 1.0
println("REPRODUCED statistics-cor-overflow")
