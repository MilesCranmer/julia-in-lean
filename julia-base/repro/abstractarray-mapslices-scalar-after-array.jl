println("dim_mask .& size(R) .> 1 for mask (true, true), size (2, 3): ", (true, true) .& (2, 3) .> 1)
A = [1 2; 3 4]
v = 98765432123
# The first slice returns a 2-vector, the second a scalar.
fresh(x) = x[1] == 1 ? ["a", "a"] : "b"
reuse(x) = x[1] == 1 ? [7, 7] : v
S = mapslices(fresh, A; dims=1)
R = mapslices(reuse, A; dims=1)
println("non-reuse path (String results): ", S)
println("reuse path (Int results): R[:, 2] = ", R[:, 2], "; R[2, 2] was never written")
if S[:, 2] == ["b", "b"] && R[1, 2] == v && R[2, 2] != v
    println("REPRODUCED abstractarray-mapslices-scalar-after-array")
end
