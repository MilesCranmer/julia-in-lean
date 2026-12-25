a = nextfloat(Float16(1))
x = Float16(1024)
logarithm = log(a, x)
seed = ceil(Integer, logarithm)
p = a^(seed - 1)
wp = a^seed
wwp = a^(seed + 1)
result = nextpow(a, x)
println("base = ", Float64(a))
println("input = ", Float64(x))
println("logarithm = ", Float64(logarithm))
println("seed = ", seed)
println("trial powers = ", (Float64(p), Float64(wp), Float64(wwp)))
println("result = ", Float64(result))
@assert isfinite(a) && a > 1 && isfinite(x) && x > 0
@assert reinterpret(UInt16, a) == 0x3c01 && reinterpret(UInt16, x) == 0x6400
@assert seed == 7100 && (p, wp, wwp) == (Float16(1021.5), Float16(1022.5), Float16(1023.5))
@assert result isa Float16 && reinterpret(UInt16, result) == 0x63ff
@assert isfinite(result) && result < x
println("REPRODUCED intfuncs-nextpow-float16-near-one")
