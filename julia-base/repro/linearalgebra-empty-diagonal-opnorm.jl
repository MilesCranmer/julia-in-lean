using LinearAlgebra

D = Diagonal(Float64[])
result = try
    opnorm(D)
catch e
    e
end
control = opnorm(Matrix(D))
println("VERSION ", VERSION)
println("size(D) = ", size(D))
println("norm(D) = ", norm(D))
println("opnorm(D) = ", result isa Exception ? "throws $(typeof(result)): $(sprint(showerror, result))" : repr(result))
println("dense control = ", control)
@assert result isa ArgumentError
@assert control == norm(D) == 0.0
println("REPRODUCED linearalgebra-empty-diagonal-opnorm")
