x = Int8(2)
y = Int8(-2)
atol = Int64(0)
rtol = typemin(Int64)

expected = x == y || abs(BigInt(x) - BigInt(y)) <=
    max(BigInt(atol), BigInt(rtol) * max(abs(BigInt(x)), abs(BigInt(y))))
actual = isapprox(x, y; atol, rtol, norm=abs)

println("VERSION ", VERSION)
println("INPUT x=", x, " y=", y, " atol=", atol, " rtol=", rtol)
println("ACTUAL ", actual)
println("EXACT ", expected)

if actual === true && expected === false
    println("REPRODUCED floatfuncs-int-isapprox-exact-all-widths")
else
    println("NOT_REPRODUCED floatfuncs-int-isapprox-exact-all-widths")
end
