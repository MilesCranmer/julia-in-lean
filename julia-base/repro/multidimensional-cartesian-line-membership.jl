x = CartesianIndex(typemax(Int))
r = StepRangeLen(x, CartesianIndex(1), 2)
elements = collect(r)
first_contained = first(r) in r
last_contained = last(r) in r

control = StepRangeLen(CartesianIndex(1), CartesianIndex(1), 2)
control_elements = collect(control)
control_contained = first(control) in control

println("elements = ", elements)
println("first element is in range = ", first_contained)
println("last element is in range = ", last_contained)
println("control elements = ", control_elements)
println("control first element is in range = ", control_contained)
@assert length(r) == 2 && elements == [x, CartesianIndex(typemin(Int))]
@assert first(r) == x && r[1] == x && !first_contained && !last_contained
@assert control_elements == [CartesianIndex(1), CartesianIndex(2)] && control_contained
println("REPRODUCED multidimensional-cartesian-line-membership")
