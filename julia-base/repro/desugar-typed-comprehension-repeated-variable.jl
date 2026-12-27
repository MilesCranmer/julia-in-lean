# With one name for two loops, a typed comprehension uses the first value and others the last.
typed = Int[i for i in 1:2, i in 3:4]
untyped = [i for i in 1:2, i in 3:4]
println("Int[i for i in 1:2, i in 3:4] = ", typed)
println("[i for i in 1:2, i in 3:4] = ", untyped)
typed == untyped || println("REPRODUCED desugar-typed-comprehension-repeated-variable")
