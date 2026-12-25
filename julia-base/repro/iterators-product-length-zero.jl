# length(product(...)) throws OverflowError for an empty product whose earlier factors overflow
r = 1:(2^21)
p_reasonable = Iterators.product(r, r, r, 1:0)
l_reasonable = try length(p_reasonable) catch e; e end
println("length(product(1:2^21, 1:2^21, 1:2^21, 1:0)) = ",
        l_reasonable isa Exception ? sprint(showerror, l_reasonable) : repr(l_reasonable))
println("reasonable isempty = ", isempty(p_reasonable),
        ", empty-first length = ", length(Iterators.product(1:0, r, r, r)))

p = Iterators.product(1:2^32, 1:2^32, 1:0)
l = try length(p) catch e; e end
println("length(product(1:2^32, 1:2^32, 1:0)) = ", l isa Exception ? sprint(showerror, l) : repr(l))
println("isempty = ", isempty(p), ", size = ", size(p), ", length(collect) = ", length(collect(p)))
println("length(product(1:0, 1:2^32, 1:2^32)) = ", length(Iterators.product(1:0, 1:2^32, 1:2^32)))
l isa OverflowError && l_reasonable isa OverflowError && isempty(p) &&
    isempty(p_reasonable) && println("REPRODUCED iterators-product-length-zero")
