using LinearAlgebra

D = Diagonal([NaN])
result = rank(D)
dense_result = try
    rank(Matrix(D))
catch e
    e
end
println("VERSION ", VERSION)
println("svdvals(D) = ", svdvals(D))
println("rank(D) = ", result)
println("dense rank = ", dense_result isa Exception ? "throws $(typeof(dense_result)): $(sprint(showerror, dense_result))" : repr(dense_result))
@assert result == 0
@assert dense_result isa ArgumentError
println("REPRODUCED linearalgebra-rank-diagonal-nan")
