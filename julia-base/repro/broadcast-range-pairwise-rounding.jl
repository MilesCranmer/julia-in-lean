a = -3:3
b = LinRange(-1.0, 1.0, 7)

got = collect(a .+ b)
expected = collect(a) .+ collect(b)
control = collect((1:3) .+ (4:6))
control_expected = collect(1:3) .+ collect(4:6)

println("range .+ range     = ", got)
println("vectors .+ vectors = ", expected)
println("equal elements     = ", isequal.(got, expected))
println("integer control    = ", control, " vs ", control_expected)

if !isequal(got, expected) && isequal(control, control_expected)
    println("REPRODUCED broadcast-range-pairwise-rounding")
end
