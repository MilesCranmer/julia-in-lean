stateful = Iterators.Stateful([1, 2])
product1 = Iterators.product(stateful, [10, 20])
advertised_trait = Base.IteratorSize(typeof(product1))
actual1 = collect(product1)
expected1 = [(1, 10), (2, 10), (1, 20), (2, 20)]

stateful_last = Iterators.Stateful([10, 20])
product2 = Iterators.product([1, 2], stateful_last)
actual2 = collect(product2)
expected2 = [(1, 10), (2, 10), (1, 20), (2, 20)]

io = IOBuffer("a\nb\n")
streamed = collect(Iterators.product(eachline(io), 1:2))

println("Stateful last control: actual = ", repr(actual2), ", expected = ", repr(expected2))
println("Stateful first: trait = ", advertised_trait, ", actual = ", repr(actual1), ", expected = ", repr(expected1))
println("eachline first: actual = ", repr(streamed), ", expected = ", repr([("a", 1), ("b", 1), ("a", 2), ("b", 2)]))

if actual1 != expected1 && actual2 == expected2 && streamed == [("a", 1), ("b", 1)]
    println("REPRODUCED iterators-product-stateful-truncates")
end
