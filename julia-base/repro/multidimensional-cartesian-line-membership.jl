x = CartesianIndex(typemax(Int))
r = StepRangeLen(x, CartesianIndex(1), 2)
elements = collect(r)
contained = x in r
println("elements = ", elements)
println("first element is in range = ", contained)
@assert length(r) == 2 && elements == [x, CartesianIndex(typemin(Int))]
@assert first(r) == x && r[1] == x && !contained
println("REPRODUCED multidimensional-cartesian-line-membership")
