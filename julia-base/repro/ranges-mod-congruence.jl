i = typemin(Int)
r = 1:3
y = mod(i, r)
expected = Int(mod(big(i) - first(r), big(length(r))) + first(r))
println("mod(typemin(Int), 1:3) = ", y)
println("expected = ", expected)
y == 2 && expected == 1 && println("REPRODUCED ranges-mod-congruence")

function check_case(name, x, r, wrong, want)
    y = mod(x, r)
    exact = mod(big(x) - big(first(r)), big(length(r))) + big(first(r))
    println("mod(", repr(x), ", ", repr(r), ") = ", repr(y))
    println("exact = ", exact)
    y == wrong && exact == want && println("REPRODUCED ranges-mod-congruence-", name)
end

check_case("uint8", 0x00, 0x01:0x03, 0x01, 3)
check_case("int8", Int8(-128), Int8(1):Int8(3), Int8(2), 1)
check_case("int16", Int16(-32768), Int16(1):Int16(3), Int16(2), 1)
check_case("uint64", UInt64(0), UInt64(1):UInt64(3), UInt64(1), 3)
println("control mod(0, 1:3) = ", mod(0, 1:3))
