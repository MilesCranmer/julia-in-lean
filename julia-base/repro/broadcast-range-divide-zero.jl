r = -3:3

got = collect(r ./ 0)
expected = collect(r) ./ 0
control = collect(r ./ 2)
control_expected = collect(r) ./ 2

println("range ./ 0       = ", got)
println("collected ./ 0   = ", expected)
println("range ./ 2       = ", control)
println("collected ./ 2   = ", control_expected)

if !isequal(got, expected) && isequal(control, control_expected)
    println("REPRODUCED broadcast-range-divide-zero")
end
