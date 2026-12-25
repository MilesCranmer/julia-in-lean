r = -3.0:1.0:3.0

got = collect(.-r)
expected = .-collect(r)
control = collect(.-(1.0:1.0:3.0))
control_expected = .-collect(1.0:1.0:3.0)

println("broadcast range    = ", got)
println("broadcast vector   = ", expected)
println("middle signbits    = ", signbit(got[4]), " vs ", signbit(expected[4]))
println("positive control   = ", control, " vs ", control_expected)

if !isequal(got, expected) && isequal(control, control_expected)
    println("REPRODUCED broadcast-range-negate-signed-zero")
end
