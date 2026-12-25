function reproduces()
    y = 1.0
    ordinary = rem(-1.0e-17, y, RoundDown)
    power = rem(-2.0^-55, y, RoundDown)
    subnormal = rem(-nextfloat(0.0), y, RoundDown)
    println("rem(-1.0e-17, 1.0, RoundDown) = ", repr(ordinary))
    println("rem(-2.0^-55, 1.0, RoundDown) = ", repr(power))
    ordinary == y && power == y && subnormal == y && !(0 <= ordinary < y)
end

matched = try reproduces() catch; false end
println(matched ? "REPRODUCED float-rem-down-bound-v2" :
                  "NOT_REPRODUCED float-rem-down-bound-v2")
