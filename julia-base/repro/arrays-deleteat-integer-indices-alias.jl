input = [5, 7, 9, 11, 13, 12, 60, 70, 80, 90, 100, 110, 120, 130, 140]
indices = copy(input[1:5])

detached = copy(input)
deleteat!(detached, indices)

aliased = copy(input)
aliased_indices = view(aliased, 1:5)
deleteat!(aliased, aliased_indices)

println("indices        = ", indices)
println("detached result = ", detached)
println("aliased result  = ", aliased)

if aliased != detached && detached == [5, 7, 9, 11, 12, 70, 90, 110, 130, 140]
    println("REPRODUCED arrays-deleteat-integer-indices-alias")
end
