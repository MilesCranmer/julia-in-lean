using Statistics

n = 50_000
values = Float64.(1:n)
p = Float16(1 / 3)
result = quantile(values, p)
control = quantile(values, Float64(p))
expected = 1 + (n - 1) * Float64(p)
println("VERSION ", VERSION)
println("n = ", n, ", p = ", repr(p), ", exact p = ", Float64(p))
println("quantile(values, p) = ", result)
println("Float64-p control = ", control)
println("linear-data expected = ", expected)
@assert result == 16656.0
@assert control == expected == 16663.264404296875
println("REPRODUCED statistics-quantile-float16-probability")
