x = Int8(-20) // Int8(1)
y = Int8(17) // Int8(7)
expected = Int8(-123) // Int8(7)
control = Rational{Int16}(x) + Rational{Int16}(y)

result = try
    x + y
catch e
    e
end

println("x + y = ", result)
println("expected = ", expected)
println("Int16 control = ", control)

@assert result isa OverflowError
@assert control == expected
println("REPRODUCED rational-add-intermediate-overflow")
