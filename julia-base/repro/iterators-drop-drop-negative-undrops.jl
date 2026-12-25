# Reproducer for iterators-drop-drop-negative-undrops
# Iterators.drop(::Drop, n) adds Int(n) + xs.n without validating n >= 0,
# so negative n with -xs.n <= n < 0 silently succeeds and resurrects dropped elements.

direct_err = try
    Iterators.drop([4], -1)
    nothing
catch e
    e
end

d = Iterators.drop([1, 2, 3, 4], 3)
d_neg = Iterators.drop(d, -1)
d_neg_vals = collect(d_neg)

t = Iterators.take(d, 1)
t_neg = Iterators.drop(t, -2)
t_neg_vals = collect(t_neg)

println("Iterators.drop([4], -1) => ", typeof(direct_err), ": ", direct_err)
println("collect(Iterators.drop([1, 2, 3, 4], 3)) => ", repr(collect(d)))
println("collect(Iterators.drop(Iterators.drop([1, 2, 3, 4], 3), -1)) => ", repr(d_neg_vals))
println("collect(Iterators.drop(Iterators.take(Iterators.drop([1, 2, 3, 4], 3), 1), -2)) => ", repr(t_neg_vals))

if direct_err isa ArgumentError && d_neg_vals == [3, 4] && t_neg_vals == [2, 3, 4]
    println("REPRODUCED iterators-drop-drop-negative-undrops")
else
    println("NOT REPRODUCED")
end
