x = complex(NaN, 1.0)
y = complex(NaN, 2.0)
z = complex(2.0, NaN)

same_position = isapprox(x, y; nans=true)
different_positions = isapprox(x, z; nans=true)
matching = isapprox(x, x; nans=true)
array_control = isapprox([NaN, 1.0], [NaN, 2.0]; nans=true)

println("isapprox(NaN + 1im, NaN + 2im; nans=true) = ", same_position)
println("isapprox(NaN + 1im, 2 + NaN*im; nans=true) = ", different_positions)
println("matching complex control = ", matching)
println("array control = ", array_control)

@assert same_position && different_positions
@assert matching && !array_control
println("REPRODUCED floatfuncs-isapprox-complex-nans")
