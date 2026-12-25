r = range(1.0; step=NaN, length=3)
v = collect(r)
range_sorted = issorted(r)
vector_sorted = issorted(v)
range_perm = sortperm(r)
vector_perm = sortperm(v)

println("range = ", repr(v))
println("issorted(range) = ", range_sorted)
println("issorted(collect(range)) = ", vector_sorted)
println("sortperm(range) = ", repr(range_perm))
println("sortperm(collect(range)) = ", repr(vector_perm))

if !range_sorted && vector_sorted && collect(range_perm) == [3, 2, 1] && vector_perm == [1, 2, 3]
    println("REPRODUCED sort-range-nan-issorted-sortperm")
end
