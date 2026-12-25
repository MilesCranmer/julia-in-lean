using Statistics

println("VERSION ", VERSION)

values = [1.0, 2.0, Inf]
result = quantile(values, 0.5)
singleton = quantile([Inf], 0.5)
control = quantile([1.0, 2.0, 3.0], 0.5)

println("quantile([1.0, 2.0, Inf], 0.5) = ", result)
println("quantile([Inf], 0.5) = ", singleton)
println("finite control = ", control)

@assert isnan(result)
@assert isnan(singleton)
@assert control == 2.0
println("REPRODUCED statistics-quantile-nonfinite-exact-node")
