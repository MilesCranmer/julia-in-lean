a = falses(1)
push!(vec(reshape(a, 1, 1)), true)
b = falses(1)

logical = cmp(collect(a), collect(b))
packed = cmp(a, b)
println("logical cmp: ", logical, "; packed cmp: ", packed)
if a.chunks == UInt64[2] && b.chunks == UInt64[0] && logical == 0 && packed == 1
    println("REPRODUCED bitarray-comparison-alias-full")
else
    println("NOT_REPRODUCED bitarray-comparison-alias-full")
end
