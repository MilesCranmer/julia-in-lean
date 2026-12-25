y = 1.0
x_ordinary = -1.0e-17
x_power = -2.0^-55
x_subnormal = -nextfloat(0.0)

r_ordinary = rem(x_ordinary, y, RoundDown)
m_ordinary = mod(x_ordinary, y)
r_power = rem(x_power, y, RoundDown)
m_power = mod(x_power, y)
r_subnormal = rem(x_subnormal, y, RoundDown)

println("rem(-1.0e-17, 1.0, RoundDown) = ", repr(r_ordinary))
println("mod(-1.0e-17, 1.0) = ", repr(m_ordinary))
println("rem(-2.0^-55, 1.0, RoundDown) = ", repr(r_power))
println("mod(-2.0^-55, 1.0) = ", repr(m_power))
println("rem(-5.0e-324, 1.0, RoundDown) = ", repr(r_subnormal))
println("0.0 <= r < 1.0 = ", 0.0 <= r_ordinary < 1.0)

if r_ordinary == y && m_ordinary == y && r_power == y && m_power == y &&
        r_subnormal == y
    println("REPRODUCED float-rem-down-bound")
end
