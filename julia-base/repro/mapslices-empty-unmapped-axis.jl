using Test

A = Matrix{Int}(undef, 0, 3)
result = try
    mapslices(sum, A; dims=2)
catch e
    e
end
expected = sum(A; dims=2)
println("mapslices result: ", typeof(result), " ", result)
println("reduction shape: ", size(expected), " ", expected)
if result isa BoundsError && size(expected) == (0, 1)
    println("REPRODUCED mapslices-empty-unmapped-axis")
else
    error("mapslices did not fail on the empty unmapped axis")
end
