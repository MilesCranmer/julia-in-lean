a_iter = [1, 2, 3]
prepend!(a_iter, Iterators.reverse(a_iter))

a_view = [1, 2, 3]
prepend!(a_view, view(a_view, 3:-1:1))

a_copy = [1, 2, 3]
prepend!(a_copy, collect(Iterators.reverse(a_copy)))

println("prepend!(a, Iterators.reverse(a))      = ", a_iter)
println("prepend!(a, view(a, 3:-1:1))           = ", a_view)
println("prepend!(a, collect(Iterators.reverse)) = ", a_copy)

if a_iter == [3, 1, 1, 1, 2, 3] && a_view == [3, 2, 1, 1, 2, 3] && a_copy == [3, 2, 1, 1, 2, 3]
    println("REPRODUCED array-prepend-reverse-iterator-alias")
end
