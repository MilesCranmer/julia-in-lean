make_view() = view(reshape([1, 2], 2, 1), [1, 1, 2], :)

expected = vec(reverse(copy(make_view()); dims=1))

tuple_dims = make_view()
reverse!(tuple_dims; dims=(1,))
tuple_result = vec(collect(tuple_dims))

converted_dims = make_view()
reverse!(converted_dims; dims=Int32(1))
converted_result = vec(collect(converted_dims))

println("reverse! dims=(1,) = ", tuple_result)
println("reverse! dims=Int32(1) = ", converted_result)
println("reverse copy = ", expected)

if tuple_result == [2, 2, 1] && converted_result == [2, 2, 1] &&
    expected == [2, 1, 1]
    println("REPRODUCED arraymath-reverse-repeated-view-alias")
end
