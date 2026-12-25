a = UInt64(4)
x = typemax(UInt64)
logarithm = log(a, x)
seed = floor(Integer, logarithm)
result = prevpow(a, x)
expected = UInt64(1) << 62
@show a x logarithm seed result typeof(result) expected
println("PREVPOW_RESULT_MATCHES=", result == expected)
@assert expected <= x && big(expected) * a > x
@assert logarithm == 32.0 && seed == 32
@assert result isa UInt64 && iszero(result)
println("REPRODUCED intfuncs-prevpow-unsigned-overflow")
