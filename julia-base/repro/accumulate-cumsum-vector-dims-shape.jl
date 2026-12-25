v = [1, 2, 3]

out_mat = zeros(Int, 2, 2)
res_mat = cumsum!(out_mat, v; dims=2)
println("cumsum!(zeros(Int, 2, 2), [1, 2, 3]; dims=2) = ", repr(res_mat))

out_vec5 = zeros(Int, 5)
res_vec5 = cumsum!(out_vec5, v; dims=2)
println("cumsum!(zeros(Int, 5), [1, 2, 3]; dims=2)    = ", repr(res_vec5))

err_short = try
    cumsum!(zeros(Int, 2), v; dims=2)
    nothing
catch e
    e
end
println("cumsum!(zeros(Int, 2), [1, 2, 3]; dims=2)    = ", typeof(err_short))

err_acc = try
    accumulate!(Base.add_sum, zeros(Int, 2, 2), v; dims=2)
    nothing
catch e
    e
end
println("accumulate!(add_sum, zeros(Int, 2, 2), [1, 2, 3]; dims=2) = ", typeof(err_acc))

err_d1 = try
    cumsum!(zeros(Int, 2, 2), v; dims=1)
    nothing
catch e
    e
end
println("cumsum!(zeros(Int, 2, 2), [1, 2, 3]; dims=1) = ", typeof(err_d1))

if res_mat == [1 3; 2 0] && res_vec5 == [1, 2, 3, 0, 0] &&
        err_short isa BoundsError && err_acc isa DimensionMismatch &&
        err_d1 isa DimensionMismatch
    println("REPRODUCED accumulate-cumsum-vector-dims-shape")
end
