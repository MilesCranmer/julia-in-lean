input = Bool[false, true, false, true, false]

aliased = copy(input)
mask = view(aliased, length(aliased):-1:1)
deleteat!(aliased, mask)

detached = copy(input)
detached_mask = reverse(copy(detached))
deleteat!(detached, detached_mask)

println("input                    = ", input)
println("aliased reversed mask    = ", collect(reverse(input)))
println("deleteat! aliased result = ", aliased)
println("deleteat! copied result  = ", detached)

if aliased != detached && detached == Bool[false, false, false]
    println("REPRODUCED deleteat-bool-mask-alias")
end
