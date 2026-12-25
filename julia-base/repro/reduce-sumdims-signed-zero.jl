A = [-0.0]
with_dims = only(sum(A; dims=1))
without_dims = sum(A)

println("sum(A; dims=1) = ", repr(with_dims))
println("sum(A) = ", repr(without_dims))
println("isequal = ", isequal(with_dims, without_dims))

if isequal(with_dims, 0.0) && isequal(without_dims, -0.0)
    println("REPRODUCED reduce-sumdims-signed-zero")
end
