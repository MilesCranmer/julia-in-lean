# Source target: f755f49a9e41380d7da126b3c1db9fe7f83dd027.
# A billion-element range is lazy; this performs only one indexed calculation.
id = "gaps-f64-high-product-exact"
matched = try
    r = range(0.1; step=0.1, length=10^9)
    i = 999999999
    u = i - r.offset
    actual = u * r.step.hi
    exact = u * Rational{BigInt}(r.step.hi)
    error = Rational{BigInt}(actual) - exact
    println("high-product error = ", error)
    u == 999999998 && error == -(big(1) // big(268435456))
catch err
    println("unexpected exception: ", typeof(err))
    false
end
println((matched ? "REPRODUCED " : "NOT_REPRODUCED ") * id)
